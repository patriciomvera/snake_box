import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s37297 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 1130533260654116912) (lf 57349)) (node (lf 1369155862660497452) (lf 13087653934) (lf 882787996242837526) (lf 1369155862660497452)) (node (lf 1513271053890756684) (lf 7084360458003596869660) (lf 9445804936808404729936) (lf 1513271053890756684)) (node (lf 139104127393965) (lf 7896071254737473241142) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1450125) (lf 3318163) (lf 1130538760359821392) (lf 1450125)) (node (lf 135802102669491) (lf 116561319460936) (lf 1044925280483475492) (lf 135802102669491)) (node (lf 53332287234073) (lf 7527082316872943042590) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445818464106941382832) (lf 1135030259721961544) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 990878240020267148) (lf 98966985670680) (lf 9445624755439914237964) (lf 990878240020267148)) (node (lf 8389107757) (lf 1134992876326060056) (lf 9076680886557006659632) (lf 8389107757)) (node (lf 17114587295) (lf 8855247897879028072492) (lf 17114587295) (lf 17114587295)) (node (lf 140753999036600) (lf 1130512367516958732) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1908921) (lf 878297595452440606) (lf 9002758786880050085908) (lf 1908921)) (node (lf 97926681079912863791333380) (lf 954868679756480536) (lf 9445804923614265196600) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 1135002771931070510) (lf 7449944167) (lf 7449944167)) (node (lf 141304224686273) (lf 1130538756467507222) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4630683653) (lf 3473723) (lf 1130533261190987832) (lf 4630683653)) (node (lf 12953460909) (lf 1080962877555081268) (lf 1153003976569585686) (lf 12953460909)) (node (lf 1744981) (lf 8855301932278463594524) (lf 9445804950002544263272) (lf 1744981)) (node (lf 140203773452463) (lf 8265096208204882935862) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801155093) (lf 3309929) (lf 1071984265065775208) (lf 46732801155093)) (node (lf 35737953542169) (lf 14227767363) (lf 8781442903887011250214) (lf 35737953542169)) (node (lf 1810643) (lf 7896071241543333707806) (lf 1810643) (lf 1810643)) (node (lf 16443662549) (lf 9298167931624653324364) (lf 16443662549) (lf 16443662549))) (node (node (lf 4362330137) (lf 123156241842200) (lf 8781325797102559870990) (lf 4362330137)) (node (lf 4362592287) (lf 783720896249823256) (lf 1044931877553242160) (lf 4362592287)) (node (lf 140752589668560) (lf 11543314476) (lf 140752589668560) (lf 140752589668560)) (node (lf 141304224719085) (lf 1152998479011733516) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 26941055082509) (lf 954849988058832926) (lf 882786896731209748) (lf 26941055082509)) (node (lf 126458200121538) (lf 1080976068271767576) (lf 1044942872669519940) (lf 126458200121538)) (node (lf 16577781959) (lf 9371900848231422787630) (lf 16577781959) (lf 16577781959)) (node (lf 3547567) (lf 137999715860516) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7453250302387237781643) (lf 3227975) (lf 1130533261996294212) (lf 7453250302387237781643)) (node (lf 1482805) (lf 1080971125167358006) (lf 7674638258362913259556) (lf 1482805)) (node (lf 1098995421161226388) (lf 131951865233436) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 70926084202545) (lf 116561118134336) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 84023517546408279848181766) (lf 3252619) (lf 1153059509825962102) (lf 84023517546408279848181766)) (node (lf 499763) (lf 1144030864524427348) (lf 9445624769733565399078) (lf 499763)) (node (lf 6510321741) (lf 131951999451166) (lf 6510321741) (lf 6510321741)) (node (lf 65427854778423) (lf 139654083887216) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1351717) (lf 878297595318222876) (lf 7305739393590442262542) (lf 1351717)) (node (lf 17114325167) (lf 918829986595848216) (lf 9445804919216218685488) (lf 17114325167)) (node (lf 1925351) (lf 8265096202707324796972) (lf 1925351) (lf 1925351)) (node (lf 140204310388959) (lf 1062934733740933134) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8707655931444491223180) (lf 819749701120606252) (lf 9076861015148939018260) (lf 8707655931444491223180)) (node (lf 59928820162629) (lf 1135024762163740696) (lf 8707800060372300988486) (lf 59928820162629)) (node (lf 1925227) (lf 7527136372163099492404) (lf 1925227) (lf 1925227)) (node (lf 3522845) (lf 1130511269750145062) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1171471) (lf 3473749) (lf 1130533262130511942) (lf 1171471)) (node (lf 6936804533563976614036) (lf 1008911880586788928) (lf 882795692824231972) (lf 6936804533563976614036)) (node (lf 135804653068439) (lf 7822194193255813709854) (lf 135804653068439) (lf 135804653068439)) (node (lf 141303419363565) (lf 9371954901322555981888) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 48932092846101) (lf 3408255) (lf 7674638245168773726220) (lf 48932092846101)) (node (lf 1466539) (lf 1144046255204073539) (lf 7305739412282139934768) (lf 1466539)) (node (lf 16980353229) (lf 9372080983420424912926) (lf 16980353229) (lf 16980353229)) (node (lf 140204310192311) (lf 138004279394331) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10847144912192639614982) (lf 954848888547205148) (lf 1062927584633487374) (lf 10847144912192639614982)) (node (lf 1153027620231151792) (lf 1080962874132037656) (lf 9076689898154307928120) (lf 1153027620231151792)) (node (lf 7315693637) (lf 7896026214343152943150) (lf 7315693637) (lf 7315693637)) (node (lf 70926889394241) (lf 1130537656821645332) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 131403384971431) (lf 1135001675037114412) (lf 9445480645749396258838) (lf 131403384971431)) (node (lf 130306155323533) (lf 8855148809891132719132) (lf 9445795924111591833670) (lf 130306155323533)) (node (lf 110016382146554406048989228) (lf 8855355988668131672116) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3326247) (lf 828759098861748272) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548871) (lf 3359031) (lf 1098975076504469552) (lf 548871)) (node (lf 106114751783085) (lf 1135002774548742190) (lf 891795195497594902) (lf 106114751783085)) (node (lf 15101206733) (lf 7896017197248293535772) (lf 1108013059601662040) (lf 15101206733)) (node (lf 9298240007368015970476) (lf 954863182198407222) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 114361021612172) (lf 3473761) (lf 127553751547992) (lf 114361021612172)) (node (lf 105015642742935) (lf 13690830915) (lf 1107975676206186532) (lf 105015642742935)) (node (lf 12691792317210304249880) (lf 8855247890182446678046) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16577896691) (lf 116561923440716) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302559) (lf 10939334680) (lf 1062926485121859596) (lf 1302559)) (node (lf 12953559197) (lf 810734797835190296) (lf 8560181059691454447664) (lf 12953559197)) (node (lf 6510338137) (lf 819749695013699628) (lf 6510338137) (lf 6510338137)) (node (lf 1040507) (lf 137998105247756) (lf 1040507) (lf 1040507))) (node (node (lf 7181017131) (lf 819741998096760862) (lf 792714904183635988) (lf 7181017131)) (node (lf 1026937276964839618) (lf 1135012667535654936) (lf 8560181070686570725444) (lf 1026937276964839618)) (node (lf 7449927751) (lf 7896125293534955274286) (lf 7449927751) (lf 7449927751)) (node (lf 17248821441) (lf 792723697592205339) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 1153022670079524920) (lf 4764852231)) (node (lf 16174817457) (lf 1144013272338382900) (lf 9445795897723312766998) (lf 16174817457)) (node (lf 64327135043605) (lf 10469572636) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144046262788374702) (lf 12885491776) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 117110136348821) (lf 3211631) (lf 1153059508886437992) (lf 117110136348821)) (node (lf 1405158271937331224) (lf 15033983072) (lf 7305739406784581795878) (lf 1405158271937331224)) (node (lf 1827027) (lf 10603790366) (lf 1827027) (lf 1827027)) (node (lf 16980549861) (lf 117661971955796) (lf 16980549861) (lf 16980549861))) (node (node (lf 6509797401) (lf 138549404860440) (lf 7305649321597894688782) (lf 6509797401)) (node (lf 8523341879) (lf 94562832187416) (lf 1107982273275953200) (lf 8523341879)) (node (lf 942181) (lf 1135001672419442732) (lf 942181) (lf 942181)) (node (lf 9445872513899808129212) (lf 747682759824424974) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 90673421238059478307651620) (lf 1008913529518686238) (lf 8560181044298291658772) (lf 90673421238059478307651620)) (node (lf 48933703852103) (lf 14362001432) (lf 1107993268392230980) (lf 48933703852103)) (node (lf 1908841) (lf 8855446057362144362542) (lf 1908841) (lf 1908841)) (node (lf 3244301) (lf 1130533259848810532) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9887797112474035109892) (lf 3375433) (lf 1130538759554515012) (lf 9887797112474035109892)) (node (lf 64324987412517) (lf 105564055601216) (lf 8781442902787499622436) (lf 64324987412517)) (node (lf 65426915254343) (lf 8265096193911231774748) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129722695729) (lf 138551351017536) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 100066162565266) (lf 3449251) (lf 6789077436038792790028) (lf 100066162565266)) (node (lf 516123) (lf 1008923977362178134) (lf 1044926379995103270) (lf 516123)) (node (lf 8389369941) (lf 8265096195010743402526) (lf 8389369941) (lf 8389369941)) (node (lf 13798732086115580952630) (lf 9298122900026426048596) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 10773348927598900822020) (lf 819740898585133084) (lf 7305793436785970806798) (lf 10773348927598900822020)) (node (lf 8657575999) (lf 1008901980485435416) (lf 882806687940509752) (lf 8657575999)) (node (lf 1990891) (lf 8855446056262632734764) (lf 1990891) (lf 1990891)) (node (lf 9445881521099733975230) (lf 1152999578522574862) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 61026184060971) (lf 94568939323436) (lf 6125057705276382412822) (lf 61026184060971)) (node (lf 100344827939109294114947140) (lf 1135039055815114776) (lf 9445669823322025230406) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 8265006135112823734324) (lf 15906726059) (lf 15906726059)) (node (lf 3277089) (lf 91265370996763) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1215997190170861574) (lf 3408215) (lf 1130538759688732742) (lf 1215997190170861574)) (node (lf 9002857885867424645268) (lf 1080971125838446656) (lf 891802892078989348) (lf 9002857885867424645268)) (node (lf 1108007568553951382) (lf 9297933719155262193694) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303419363537) (lf 13690830920) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 253979) (lf 3539327) (lf 9445525676248111906828) (lf 253979)) (node (lf 2056363) (lf 774704900767711256) (lf 8707691961886615994416) (lf 2056363)) (node (lf 1826911) (lf 95669054717996) (lf 1826911) (lf 1826911)) (node (lf 16577896681) (lf 666609718919331852) (lf 16577896681) (lf 16577896681))) (node (node (lf 127005875364007) (lf 1008892084880957468) (lf 8781695092272004923406) (lf 127005875364007)) (node (lf 565315) (lf 100060390408216) (lf 8707800052675719594040) (lf 565315)) (node (lf 6778560549) (lf 864786790799114286) (lf 6778560549) (lf 6778560549)) (node (lf 141304359002337) (lf 1130493676490096662) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8781505959783715651750) (lf 1144021519279570988) (lf 8560081966206000955414) (lf 8781505959783715651750)) (node (lf 8707854109071898132676) (lf 7084324429206577840156) (lf 1062963868517204048) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 131953475846196) (lf 139104127639757) (lf 139104127639757)) (node (lf 3457325) (lf 1130511270421233712) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335435) (lf 3506487) (lf 1153059505128341552) (lf 1335435)) (node (lf 1450159) (lf 819754099167117364) (lf 8560226081394077073430) (lf 1450159)) (node (lf 5839167571) (lf 100066027552796) (lf 1108015258624950360) (lf 5839167571)) (node (lf 69826572574767) (lf 1144014369366540342) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013707411) (lf 3162467) (lf 138004682096728) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1008918477656555596) (lf 9076861023945032040484) (lf 9076653869361651925142)) (node (lf 761883) (lf 7822239229252087496734) (lf 761883) (lf 761883)) (node (lf 9224480056519836713138) (lf 138552156323916) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 855771350710796430) (lf 112163272884248) (lf 8781695091172493295628) (lf 855771350710796430)) (node (lf 16980091061) (lf 918821190502694936) (lf 9076689893756261417008) (lf 16980091061)) (node (lf 8657838161) (lf 7527136367765052981292) (lf 8657838161) (lf 8657838161)) (node (lf 2056427) (lf 1130533258238197772) (lf 2056427) (lf 2056427))) (node (node (lf 11745452171) (lf 89620801454110) (lf 7231952420594004721684) (lf 11745452171)) (node (lf 1026937276964839618) (lf 117653516124184) (lf 9445624786226239815748) (lf 1026937276964839618)) (node (lf 6912794663) (lf 117659421818926) (lf 6912794663) (lf 6912794663)) (node (lf 3195139) (lf 1130504672546062372) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9666409167489918418951) (lf 3547567) (lf 936856485035114564) (lf 9666409167489918418951)) (node (lf 3691421747) (lf 100066497462326) (lf 7305658340891777351716) (lf 3691421747)) (node (lf 102762974708232082422267924) (lf 1144000075715379228) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856946281) (lf 1144019866924679232) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 954862087519248530) (lf 3375473) (lf 1130537662727225452) (lf 954862087519248530)) (node (lf 12416639157) (lf 16912769148) (lf 7305793449980110340134) (lf 12416639157)) (node (lf 1728715) (lf 7896125284738862252062) (lf 1728715) (lf 1728715)) (node (lf 16443547829) (lf 123159664394326) (lf 16443547829) (lf 16443547829))) (node (node (lf 1297089473536032792) (lf 139646432993304) (lf 9445471634152094990350) (lf 1297089473536032792)) (node (lf 12953575607) (lf 963864884028997656) (lf 9076843016143592292400) (lf 12953575607)) (node (lf 942183) (lf 8265060173910305767468) (lf 942183) (lf 942183)) (node (lf 115457138711704186634747998) (lf 1130504671069667342) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 130304007577771) (lf 1134996726899245086) (lf 8707800032884510294036) (lf 130304007577771)) (node (lf 57729796874309) (lf 17046683672) (lf 9445777908613570691140) (lf 57729796874309)) (node (lf 1621353597059760200) (lf 9372026949020989390894) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3244303) (lf 1130538757407031332) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13758472331) (lf 3457357) (lf 936857584546742342) (lf 13758472331)) (node (lf 64324987297813) (lf 918839882200670272) (lf 7674674287159932289060) (lf 64324987297813)) (node (lf 103367511432038939215151174) (lf 9371954881531346681884) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 70926084153425) (lf 8855392024062220468288) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1677910037) (lf 3391869) (lf 7674584201973245181964) (lf 1677910037)) (node (lf 1548467) (lf 1080987068958376032) (lf 1107976775717814310) (lf 1548467)) (node (lf 8389369885) (lf 8265105202209998159902) (lf 8389369885) (lf 8389369885)) (node (lf 17114783975) (lf 9371954913417183887446) (lf 17114783975) (lf 17114783975))) (node (node (lf 125906229502117) (lf 89620667236380) (lf 9445615749340171108366) (lf 125906229502117)) (node (lf 8657575993) (lf 819754091852234776) (lf 9002893914660080746552) (lf 8657575993)) (node (lf 1990819) (lf 98967723868206) (lf 1990819) (lf 1990819)) (node (lf 70927023841393) (lf 792718756500865044) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 61026184060943) (lf 11544059948) (lf 7674584207470803320854) (lf 61026184060943)) (node (lf 100344827939107644646129676) (lf 6420178592157042720796) (lf 1098987168514900038) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 12080185396) (lf 1941613) (lf 1941613)) (node (lf 3260709) (lf 1062940781927301158) (lf 3260709) (lf 3260709)))) (node (node (node (lf 96217938911371) (lf 3178841) (lf 138002668650576) (lf 96217938911371)) (node (lf 65424767508519) (lf 1144019869408149568) (lf 9445624768634053771300) (lf 65424767508519)) (node (lf 48934106603593) (lf 7527055295275178770462) (lf 48934106603593) (lf 48934106603593)) (node (lf 132507057856721) (lf 15033172040) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302683) (lf 107212852920344) (lf 8707691942095406694412) (lf 1302683)) (node (lf 4362575925) (lf 864776894657298456) (lf 9445561724836340236336) (lf 4362575925)) (node (lf 8523604055) (lf 9371729710346070769708) (lf 8523604055) (lf 8523604055)) (node (lf 16577798329) (lf 1130494775330652172) (lf 16577798329) (lf 16577798329))) (node (node (lf 1450151) (lf 1134996726765027356) (lf 6493929535256949604372) (lf 1450151)) (node (lf 1614019) (lf 963870381587218456) (lf 1071957873766629432) (lf 1614019)) (node (lf 16443613413) (lf 7896071250339426730030) (lf 16443613413) (lf 16443613413)) (node (lf 17249067201) (lf 1130504671606538262) (lf 17249067201) (lf 17249067201))) (node (node (lf 8781505959233624260750) (lf 864786790463569966) (lf 9445525681745670045718) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 8264916049926136627228) (lf 1153035862406791248) (lf 8707854107422429315212)) (node (lf 132507057823949) (lf 8265105214304626065460) (lf 132507057823949) (lf 132507057823949)) (node (lf 3506479) (lf 1130517867491098672) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1409392645) (lf 3277113) (lf 1130517868027969592) (lf 1409392645)) (node (lf 16174686383) (lf 12080930868) (lf 1044917583902081046) (lf 16174686383)) (node (lf 16309215443) (lf 105563585773596) (lf 1153055653616320600) (lf 16309215443)) (node (lf 140203907735783) (lf 123157516910646) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7748434236364146507923) (lf 3178857) (lf 140747891277912) (lf 7748434236364146507923)) (node (lf 1515577) (lf 1135019267223158860) (lf 7305703377987562766374) (lf 1515577)) (node (lf 679963) (lf 864777994706092062) (lf 679963) (lf 679963)) (node (lf 68727329169461) (lf 8855392030659290234956) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8191210140077751713934) (lf 116559171977240) (lf 9445831921022773657612) (lf 8191210140077751713934)) (node (lf 9298023808193998979228) (lf 1008893184392282136) (lf 8707800048277673082928) (lf 9298023808193998979228)) (node (lf 1153045214564942032) (lf 8265006130714777223212) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 114852675792889672658419772) (lf 1130537656284774412) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 26941055131685) (lf 918841536971112478) (lf 8781478922788425629716) (lf 26941055131685)) (node (lf 98531217821732469624815622) (lf 139646433034264) (lf 8781587035567761784900) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 139649654702126) (lf 15638257831) (lf 15638257831)) (node (lf 3350935) (lf 1130512369127571492) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11476770955) (lf 3293509) (lf 138001863344196) (lf 11476770955)) (node (lf 12282388627) (lf 963870386754863158) (lf 9445480653445977653284) (lf 12282388627)) (node (lf 134704470204565) (lf 9298077833243826683932) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926084202601) (lf 8265060184905422045248) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 47830836387863) (lf 3195253) (lf 1130538762373087342) (lf 47830836387863)) (node (lf 12953526453) (lf 963886874261880899) (lf 9445615762534310641702) (lf 12953526453)) (node (lf 1663131) (lf 9371864810638310735902) (lf 1663131) (lf 1663131)) (node (lf 139104664330421) (lf 131956428636256) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1351843) (lf 774708756574732316) (lf 792711605648752654) (lf 1351843)) (node (lf 12819292335) (lf 1144008871808172056) (lf 9076861030542101807152) (lf 12819292335)) (node (lf 1925349) (lf 131952938975276) (lf 1925349) (lf 1925349)) (node (lf 115457101795695841518534718) (lf 137998239465486) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 130304007577741) (lf 783720904101576748) (lf 1071938082557329428) (lf 130304007577741)) (node (lf 15772262603) (lf 1135023662652096536) (lf 9445804930211334963268) (lf 15772262603)) (node (lf 1908967) (lf 7896026217641687826484) (lf 1908967) (lf 1908967)) (node (lf 3375385) (lf 792724804284579878) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13758603405) (lf 3293521) (lf 138001997561926) (lf 13758603405)) (node (lf 93091568025198314593222676) (lf 954868685058244672) (lf 8781478931584518651940) (lf 93091568025198314593222676)) (node (lf 103367511432038389123694614) (lf 6641602572536254922782) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 111225898279995991998988336) (lf 9298122889031309770816) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5972893719) (lf 3506557) (lf 9445480640251838119948) (lf 5972893719)) (node (lf 1564851) (lf 1144037459110920259) (lf 9076861025044543668262) (lf 1564851)) (node (lf 15101304989) (lf 9298167906335885885470) (lf 15101304989) (lf 15101304989)) (node (lf 16577781943) (lf 9372026976508780085344) (lf 16577781943) (lf 16577781943))) (node (node (lf 56628540203047) (lf 10940022812) (lf 9445624756539425865742) (lf 56628540203047)) (node (lf 141300197695665) (lf 12080021528) (lf 8560181064089500958776) (lf 141300197695665)) (node (lf 7852597349) (lf 9371756733043346669614) (lf 7852597349) (lf 7852597349)) (node (lf 70927023743041) (lf 1130512368053829652) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 91277957943850287122169870) (lf 1008900885470511148) (lf 9445471638550141501462) (lf 91277957943850287122169870)) (node (lf 130305886871693) (lf 7526983236581629083676) (lf 8781695123058330501190) (lf 130305886871693)) (node (lf 68727060930605) (lf 1080962874132201524) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211559) (lf 1130537658029604902) (lf 3211559) (lf 3211559)))) (node (node (node (lf 14026924173) (lf 3391835) (lf 1130533262801600592) (lf 14026924173)) (node (lf 93694038668630720082395158) (lf 1335368) (lf 8781587017975575740452) (lf 93694038668630720082395158)) (node (lf 48934106505241) (lf 8855220868584682405918) (lf 48934106505241) (lf 48934106505241)) (node (lf 141303419117745) (lf 1080980466318344264) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1946329101) (lf 94568939094040) (lf 8560172032700990390284) (lf 1946329101)) (node (lf 4094074925) (lf 954848888546885656) (lf 8560172052492199690288) (lf 4094074925)) (node (lf 17114603743) (lf 7527082324569524437036) (lf 17114603743) (lf 17114603743)) (node (lf 17248886969) (lf 1130504670935449612) (lf 17248886969) (lf 17248886969))) (node (node (lf 1515685) (lf 774708756708950046) (lf 6789140490831622602772) (lf 1515685)) (node (lf 1613893) (lf 1144014369366392856) (lf 8781695115361749106744) (lf 1613893)) (node (lf 16443547813) (lf 11677532206) (lf 16443547813) (lf 16443547813)) (node (lf 17249050865) (lf 1130531059885998102) (lf 17249050865) (lf 17249050865))) (node (node (lf 62126769446959) (lf 918829992434565166) (lf 8781478923887937257494) (lf 62126769446959)) (node (lf 62127843418185) (lf 7895990175650529263644) (lf 9445777915210640457808) (lf 62127843418185)) (node (lf 132507057627309) (lf 9298239976024551850036) (lf 132507057627309) (lf 132507057627309)) (node (lf 3260721) (lf 1044931880975925296) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 90117) (lf 3473717) (lf 1071953478740197424) (lf 90117)) (node (lf 1369155863667154990) (lf 1008901984982138926) (lf 8560172038198548529174) (lf 1369155863667154990)) (node (lf 1513271053890756680) (lf 810733699665920028) (lf 9445831958406169002064) (lf 1513271053890756680)) (node (lf 9298240007368016167116) (lf 8265006136212335362102) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1712269) (lf 3375457) (lf 1153035864219058256) (lf 1712269)) (node (lf 135802505339063) (lf 123156241842248) (lf 1062939679261392932) (lf 135802505339063)) (node (lf 12691792317210438565912) (lf 98966650126366) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 9445818463007429755056) (lf 1144037459110920264) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 990895282651873428) (lf 100066497314840) (lf 936825694213242892) (lf 990895282651873428)) (node (lf 8389107741) (lf 1144000075715018776) (lf 9445615768031868780592) (lf 8389107741)) (node (lf 1144037465621446814) (lf 9297969755648862617644) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 140753864818872) (lf 936833944040112140) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1044936280432230564) (lf 810737553727979550) (lf 6789194534027151147028) (lf 1044936280432230564)) (node (lf 97926681115941660810297348) (lf 963875879145439256) (lf 9445831945212029468728) (lf 97926681115941660810297348)) (node (lf 7986815079) (lf 1144009971320029230) (lf 7986815079) (lf 7986815079)) (node (lf 141304224555201) (lf 1153059503383511062) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 1130534360702631992) (lf 4630814725)) (node (lf 132504104607917) (lf 1080971125033140276) (lf 8707908120375079010326) (lf 132504104607917)) (node (lf 64327403610181) (lf 9298023790048298139676) (lf 9076870070726705397868) (lf 64327403610181)) (node (lf 1144046262788374758) (lf 8265105215404137693238) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 46732801187861) (lf 3342697) (lf 1130534363923857512) (lf 46732801187861)) (node (lf 11511056563710617616408) (lf 14362001475) (lf 9076590809066900946982) (lf 11511056563710617616408)) (node (lf 1810635) (lf 8265006123018195828766) (lf 1810635) (lf 1810635)) (node (lf 16443662517) (lf 9371954907919625748556) (lf 16443662517) (lf 16443662517))) (node (node (lf 6509813785) (lf 123158389325848) (lf 6125057700878335901710) (lf 6509813785)) (node (lf 8523358271) (lf 810742494416699416) (lf 1062946276331159600) (lf 8523358271)) (node (lf 140752589652176) (lf 963864884029227052) (lf 140752589652176) (lf 140752589652176)) (node (lf 9445872513900345131228) (lf 1153059502712422412) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 59926672416805) (lf 963857187447791646) (lf 8560172037099036901396) (lf 59926672416805)) (node (lf 44535120453701) (lf 1135019264605519896) (lf 1062957271447437380) (lf 44535120453701)) (node (lf 16577781927) (lf 8265105211006091182126) (lf 16577781927) (lf 16577781927)) (node (lf 3424519) (lf 1044925283906158628) (lf 3424519) (lf 3424519)))) (node (node (node (lf 1155085) (lf 3260743) (lf 1071964473856475204) (lf 1155085)) (node (lf 31339638579237) (lf 1135007172595253302) (lf 792723700276658212) (lf 31339638579237)) (node (lf 9003002017000365523092) (lf 138548935098396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856716849) (lf 117660629778496) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615985488019) (lf 3277175) (lf 639588118806249484) (lf 100615985488019)) (node (lf 499755) (lf 1144030862041055299) (lf 936839987864404006) (lf 499755)) (node (lf 8389402717) (lf 138549069316126) (lf 8389402717) (lf 8389402717)) (node (lf 13798732086116386390070) (lf 139654889193596) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 29140078338053) (lf 810737553593761820) (lf 828740402667782158) (lf 29140078338053)) (node (lf 17114325151) (lf 11677319192) (lf 9445831940813982957616) (lf 17114325151)) (node (lf 1990887) (lf 8265105209906579554348) (lf 1990887) (lf 1990887)) (node (lf 140204310388927) (lf 1071941932995690510) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8707709976289488486540) (lf 864785697394393132) (lf 9445795896623801139220) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 1144031961552699416) (lf 8781587036667273412678) (lf 44535388872717)) (node (lf 7449976939) (lf 105565196386356) (lf 7449976939) (lf 7449976939)) (node (lf 3490079) (lf 891803996086911014) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9961448981879698046982) (lf 3490133) (lf 1071965573368102982) (lf 9961448981879698046982)) (node (lf 9002857885867424759972) (lf 1008911876090257472) (lf 8560172045895129923620) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 7895981169550786134046) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507192107217) (lf 9298239982621621616704) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5973155865) (lf 3441023) (lf 792710506137124876) (lf 5973155865)) (node (lf 1466523) (lf 1144052854756982908) (lf 7674674293757002055728) (lf 1466523)) (node (lf 14832738461) (lf 7084333445201925619756) (lf 14832738461) (lf 14832738461)) (node (lf 135805189939383) (lf 639588114712608780) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12282355879) (lf 963859940924637212) (lf 1071934784022446094) (lf 12282355879)) (node (lf 1153027620231119024) (lf 1135006070465789976) (lf 9445624779629170049080) (lf 1153027620231119024)) (node (lf 7315693605) (lf 8264961095818015064110) (lf 7315693605) (lf 7315693605)) (node (lf 70926084087873) (lf 1130538756333289492) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 131403384971407) (lf 1135014320024813612) (lf 6789194535126662774806) (lf 131403384971407)) (node (lf 130306960629957) (lf 9297870667660967264284) (lf 9445804931310846591046) (lf 130306960629957)) (node (lf 139104396091627) (lf 9298077846437966217268) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375405) (lf 828759096714264624) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 155659) (lf 3408183) (lf 1130537658700693552) (lf 155659)) (node (lf 11879702701) (lf 1135014320159031342) (lf 8781541974282720559126) (lf 11879702701)) (node (lf 16174948557) (lf 8264952078723155656732) (lf 1153049056546455640) (lf 16174948557)) (node (lf 9298226494919463764140) (lf 963870381587365942) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1204243) (lf 3490145) (lf 138004279394392) (lf 1204243)) (node (lf 135801968320663) (lf 13691805772) (lf 1153011673150980132) (lf 135801968320663)) (node (lf 778333) (lf 9371756724247253647390) (lf 778333) (lf 778333)) (node (lf 16443662515) (lf 117661435084876) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080563215) (lf 4832387096) (lf 1071933684510818316) (lf 2080563215)) (node (lf 16980123837) (lf 819741997224149016) (lf 8707755012281399296048) (lf 16980123837)) (node (lf 53332555800657) (lf 100067101294636) (lf 53332555800657) (lf 53332555800657)) (node (lf 2072827) (lf 1044920335097200652) (lf 2072827) (lf 2072827))) (node (node (lf 11745468587) (lf 864780749256523806) (lf 8560081965106489327636) (lf 11745468587)) (node (lf 116561924366530) (lf 1144019866924613656) (lf 8707755023276515573828) (lf 116561924366530)) (node (lf 7449927719) (lf 8265060175009817395246) (lf 7449927719) (lf 7449927719)) (node (lf 141303419248833) (lf 792723704772952100) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 2617434119) (lf 3408193) (lf 1153059505665212472) (lf 2617434119)) (node (lf 1974449) (lf 1144013269854871604) (lf 9445831926520331796502) (lf 1974449)) (node (lf 102762974726248130400632900) (lf 954848888547246108) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144046262788341934) (lf 1008911876090298432) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 98966516703378) (lf 3244399) (lf 1071986461069115419) (lf 98966516703378)) (node (lf 1405158271937314840) (lf 16107462768) (lf 828753596807315494) (lf 1405158271937314840)) (node (lf 1827019) (lf 963857187447832606) (lf 1827019) (lf 1827019)) (node (lf 16980549845) (lf 123159530176596) (lf 16980549845) (lf 16980549845))) (node (node (lf 6510092317) (lf 138546787147800) (lf 7674584203072756809742) (lf 6510092317)) (node (lf 4228243487) (lf 918828887084204056) (lf 1153018270220746800) (lf 4228243487)) (node (lf 827459) (lf 1144008871808401452) (lf 827459) (lf 827459)) (node (lf 9335178535360133824700) (lf 1130494775464869902) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 90673421238059478307651596) (lf 1080953531370700830) (lf 9445624759837960749076) (lf 90673421238059478307651596)) (node (lf 57729796874311) (lf 15033171992) (lf 1153029265337024580) (lf 57729796874311)) (node (lf 13282160193960349040712) (lf 9298167915131978907694) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3293453) (lf 1071946881670430756) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9887797121270128132100) (lf 3375437) (lf 1153029265336860699) (lf 9887797121270128132100)) (node (lf 31339638464533) (lf 105557948653632) (lf 9445525689442251440164) (lf 31339638464533)) (node (lf 48934106488855) (lf 8855392004271011168284) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926084186193) (lf 139650862661696) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 117658348609682) (lf 3187075) (lf 675616915825278988) (lf 117658348609682)) (node (lf 417835) (lf 1080981565829988419) (lf 1062940778773020710) (lf 417835)) (node (lf 6241820701) (lf 8855392005370522796062) (lf 6241820701) (lf 6241820701)) (node (lf 17114783987) (lf 9371909876321398472788) (lf 17114783987) (lf 17114783987))) (node (node (lf 12148121765) (lf 864780749122306076) (lf 7674728318260832927758) (lf 12148121765)) (node (lf 35738222010417) (lf 1080959575597105176) (lf 8560172056890246201400) (lf 35738222010417)) (node (lf 1925315) (lf 9298167914032467279916) (lf 1925315) (lf 1925315)) (node (lf 9445881521099197104318) (lf 1153059502846640142) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 34637904994343) (lf 107213927022636) (lf 6493992586751244533782) (lf 34637904994343)) (node (lf 100344237589254090412032012) (lf 1144046255204073496) (lf 1044943972181147718) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 8855301945472603127860) (lf 16040943819) (lf 16040943819)) (node (lf 3178789) (lf 137999850078246) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10671480971) (lf 3424599) (lf 1153030366660919366) (lf 10671480971)) (node (lf 1499191) (lf 1135012670153392192) (lf 8560181053094384680996) (lf 1499191)) (node (lf 1108003719927611542) (lf 9371720695450234617886) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303419363505) (lf 954875276826345544) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 221203) (lf 10939293720) (lf 7231952416195958210572) (lf 221203)) (node (lf 2056347) (lf 783712100156669976) (lf 8781478938181588418608) (lf 2056347)) (node (lf 6510338135) (lf 7895990184446622285868) (lf 6510338135) (lf 6510338135)) (node (lf 16577896633) (lf 738675560435449868) (lf 16577896633) (lf 16577896633))) (node (node (lf 1035927981531652258) (lf 1008913529384468508) (lf 9445777878926756741134) (lf 1035927981531652258)) (node (lf 581699) (lf 918834384642424856) (lf 9445669815625443835960) (lf 581699)) (node (lf 15906709733) (lf 7527136368864564609070) (lf 15906709733) (lf 15906709733)) (node (lf 141304359002305) (lf 1130494776001740822) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8781442908838841073806) (lf 810743601377476654) (lf 8707655918795945803798) (lf 8781442908838841073806)) (node (lf 8117504253868195217548) (lf 7527046286976412385308) (lf 1071971067906162768) (lf 8117504253868195217548)) (node (lf 139104127639725) (lf 139650057355316) (lf 139104127639725) (lf 139104127639725)) (node (lf 3506477) (lf 891809493645049904) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335443) (lf 3522871) (lf 882806692436803640) (lf 1335443)) (node (lf 16174686383) (lf 864790095440904244) (lf 8781587010278994346006) (lf 16174686383)) (node (lf 14430150867) (lf 8264961085922410414108) (lf 1153051255569743960) (lf 14430150867)) (node (lf 13503521126143666995246) (lf 112162400469046) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14161191059) (lf 3195235) (lf 138005084799064) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 1008918473160097859) (lf 9445795905419894161444) (lf 9076626847213796245654)) (node (lf 778323) (lf 8264961087021922041886) (lf 778323) (lf 778323)) (node (lf 2007157) (lf 139651667968076) (lf 2007157) (lf 2007157))) (node (node (lf 999886538786652302) (lf 1335320) (lf 9445777877827245113356) (lf 999886538786652302)) (node (lf 12684992669) (lf 10603446296) (lf 9445624775231123537968) (lf 12684992669)) (node (lf 106390194929471084095537232) (lf 105564659515436) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2072701) (lf 1071941932861472780) (lf 2072701) (lf 2072701))) (node (node (lf 15772016811) (lf 86866250981406) (lf 7305739396888977145876) (lf 15772016811)) (node (lf 1630279) (lf 123151745351704) (lf 936856480538820676) (lf 1630279)) (node (lf 16040927463) (lf 123156980039726) (lf 16040927463) (lf 16040927463)) (node (lf 3219847) (lf 882795697320525860) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1138699) (lf 3178821) (lf 1130517868833275972) (lf 1138699)) (node (lf 12282405043) (lf 918834390481076278) (lf 7674593222366639472676) (lf 12282405043)) (node (lf 102762974726248130400518164) (lf 112160655638556) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 70926084202605) (lf 112163071557696) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 116560313417877) (lf 3408241) (lf 1153051255569743899) (lf 116560313417877)) (node (lf 12953526455) (lf 16912449603) (lf 7674728331454972461094) (lf 12953526455)) (node (lf 2056403) (lf 8265060166213724373022) (lf 2056403) (lf 2056403)) (node (lf 16443416757) (lf 131955757547606) (lf 16443416757) (lf 16443416757))) (node (node (lf 1335331) (lf 734173611149213724) (lf 747675609374965774) (lf 1335331)) (node (lf 12953575599) (lf 1008900880973791256) (lf 9445777897618454413360) (lf 12953575599)) (node (lf 942187) (lf 8855355984270085161004) (lf 942187) (lf 942187)) (node (lf 115457138711704186634747966) (lf 882790748645785614) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 130303739125925) (lf 1134993975838007326) (lf 9445669795834234535956) (lf 130303739125925)) (node (lf 57730333745221) (lf 963886874261880856) (lf 8781713136357328388164) (lf 57730333745221)) (node (lf 1621357445551800392) (lf 9372080992216517935150) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3293455) (lf 1153011674963247140) (lf 3293455) (lf 3293455)))) (node (node (node (lf 95118293049483) (lf 3490125) (lf 1130517868967493702) (lf 95118293049483)) (node (lf 93091568025198314593337380) (lf 12886237248) (lf 828752497295687716) (lf 93091568025198314593337380)) (node (lf 103366625961301253300994070) (lf 9298239962830412316700) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 70926084153393) (lf 9371900858127027437632) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 31337759301653) (lf 3416479) (lf 738667310608580620) (lf 31337759301653)) (node (lf 1548459) (lf 1135030262339436640) (lf 1153012772662607910) (lf 1548459)) (node (lf 15101305045) (lf 8855401012569777553438) (lf 15101305045) (lf 15101305045)) (node (lf 17114783959) (lf 9372026971011221946454) (lf 17114783959) (lf 17114783959))) (node (node (lf 1026919682631049378) (lf 85766739353628) (lf 7674737325460087685134) (lf 1026919682631049378)) (node (lf 8657575985) (lf 864790088797028376) (lf 9445615772429915291704) (lf 8657575985)) (node (lf 8929278100447367282850) (lf 7896017207143898185774) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 70927023841377) (lf 1130500273425743892) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 25841409253391) (lf 11543273516) (lf 738672808166719510) (lf 25841409253391)) (node (lf 100344827939109294114897932) (lf 6641539521041959993372) (lf 1107994367903858758) (lf 100344827939109294114897932)) (node (lf 68727060930667) (lf 954862082686779444) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309861) (lf 1130533259983028262) (lf 3309861) (lf 3309861)))) (node (node (node (lf 95668115988618) (lf 3277145) (lf 1044949473161969744) (lf 95668115988618)) (node (lf 65424767508503) (lf 1144019866924638272) (lf 936838888352776228) (lf 65424767508503)) (node (lf 48934106603545) (lf 95668115193886) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303419347153) (lf 16107044936) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1269907) (lf 89620801110040) (lf 9445561705045130936332) (lf 1269907)) (node (lf 4362575917) (lf 85766739034136) (lf 7305793455477668479024) (lf 4362575917)) (node (lf 6376054815) (lf 6715425585324827770924) (lf 6376054815) (lf 6376054815)) (node (lf 17248985321) (lf 792718755963994124) (lf 17248985321) (lf 17248985321))) (node (node (lf 1515687) (lf 1134992876326379548) (lf 6789077440436839301140) (lf 1515687)) (node (lf 1630403) (lf 1008906378532012056) (lf 1107986671322464312) (lf 1630403)) (node (lf 15906676933) (lf 8265006131814288850990) (lf 15906676933) (lf 15906676933)) (node (lf 141304358904033) (lf 1130511268676403222) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1450033) (lf 878307492130979886) (lf 7305739397988488773654) (lf 1450033)) (node (lf 8707854109071898083468) (lf 8855211860285916020764) (lf 8707908152260916215888) (lf 8707854109071898083468)) (node (lf 132507057823917) (lf 8855401024664405458996) (lf 132507057823917) (lf 132507057823917)) (node (lf 3178801) (lf 96762929217563) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 2483134469) (lf 3359035) (lf 101160975794203) (lf 2483134469)) (node (lf 12953460909) (lf 12080144436) (lf 1062931982679998486) (lf 12953460909)) (node (lf 14430134419) (lf 7822284264148849655836) (lf 8781713156148537688168) (lf 14430134419)) (node (lf 132507192058031) (lf 131953610063926) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1220629) (lf 3211625) (lf 140754333728856) (lf 1220629)) (node (lf 35737953558581) (lf 1135019264605519939) (lf 792724799788285990) (lf 35737953558581)) (node (lf 614427) (lf 7527136360068471586846) (lf 614427) (lf 614427)) (node (lf 13724936101522781798452) (lf 8265105227498765598796) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 2080612377) (lf 116553870237720) (lf 6051207674188580175886) (lf 2080612377)) (node (lf 1564735) (lf 1080950779503951896) (lf 8781587024572645507120) (lf 1564735)) (node (lf 123709958095056) (lf 8855301941074556616748) (lf 123709958095056) (lf 123709958095056)) (node (lf 114852675792889672658288700) (lf 1107970729880502284) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 24741897609229) (lf 10940039198) (lf 9445561709443177447444) (lf 24741897609229)) (node (lf 12027736550504384708614) (lf 13690830872) (lf 9002947964452679057476) (lf 12027736550504384708614)) (node (lf 16577847527) (lf 7896161322331974303790) (lf 16577847527) (lf 16577847527)) (node (lf 3449251) (lf 936838892849070116) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13624254603) (lf 3342661) (lf 1044942876092203076) (lf 13624254603)) (node (lf 16308953267) (lf 963877534855512118) (lf 6789194542823244169252) (lf 16308953267)) (node (lf 1098999269653364932) (lf 9371864809538799108124) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 62129856913489) (lf 8855355995265201438784) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47832447000599) (lf 3277173) (lf 1153059509289091182) (lf 47832447000599)) (node (lf 12953526453) (lf 1008922875703066708) (lf 7674737338654227218470) (lf 12953526453)) (node (lf 9224371956932425629850) (lf 116558836432926) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9298262528114529304756) (lf 138553498501216) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1368227) (lf 774704902311346204) (lf 8560081961807954444302) (lf 1368227)) (node (lf 12819292319) (lf 819750793317302296) (lf 9445795912016963928112) (lf 12819292319)) (node (lf 1990885) (lf 138550008840236) (lf 1990885) (lf 1990885)) (node (lf 141304358953199) (lf 1044920335231418382) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 130304812884133) (lf 783720897659125804) (lf 8707908119275567382548) (lf 130304812884133)) (node (lf 13758980235) (lf 1144030862041055256) (lf 9445831951809099235396) (lf 13758980235)) (node (lf 16175145189) (lf 8264961099116549947444) (lf 16175145189) (lf 16175145189)) (node (lf 3375389) (lf 1130500274633703462) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13758734477) (lf 3375445) (lf 1044943975603830854) (lf 13758734477)) (node (lf 134702322573461) (lf 954868679756505152) (lf 9445561718239270469668) (lf 134702322573461)) (node (lf 118211661586583) (lf 7084324430306089467934) (lf 118211661586583) (lf 118211661586583)) (node (lf 111225898279995991730552880) (lf 9371909865326282195008) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 48932092846103) (lf 3539325) (lf 6789194529629104635916) (lf 48932092846103)) (node (lf 1564843) (lf 1135039058432458864) (lf 9445795906519405789222) (lf 1564843)) (node (lf 14832804045) (lf 9371954882630858309662) (lf 14832804045) (lf 14832804045)) (node (lf 16577650871) (lf 9372081019704308629600) (lf 16577650871) (lf 16577650871))) (node (node (lf 10846928735012479320070) (lf 10469531676) (lf 936826793724870670) (lf 10846928735012479320070)) (node (lf 869299194305118384) (lf 954862082686615576) (lf 8707755016679445807160) (lf 869299194305118384)) (node (lf 7047258181) (lf 7084369475098456277038) (lf 7047258181) (lf 7047258181)) (node (lf 70927023611969) (lf 137998642118676) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 97318524510351) (lf 1008913530458210348) (lf 6494001593950499291158) (lf 97318524510351)) (node (lf 130306155323589) (lf 86871887822876) (lf 9445777909713082318918) (lf 130306155323589)) (node (lf 62129722466349) (lf 1135006070465953844) (lf 62129722466349) (lf 62129722466349)) (node (lf 3227943) (lf 1130538757541249062) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1450127) (lf 3440987) (lf 1071971070926241872) (lf 1450127)) (node (lf 93696104730989123407855638) (lf 589891) (lf 9002947946860493013028) (lf 93696104730989123407855638)) (node (lf 53332287332425) (lf 9371729702649489375262) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445818464107210014896) (lf 1135023662652096584) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 85837127663780156267462668) (lf 107213926793240) (lf 891789697939456012) (lf 85837127663780156267462668)) (node (lf 4094074909) (lf 963856087935844376) (lf 8707746005082144538672) (lf 4094074909)) (node (lf 15101321375) (lf 7822230229749414133804) (lf 15101321375) (lf 15101321375)) (node (lf 140753999134952) (lf 882790748511567884) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1908901) (lf 774706001822973982) (lf 7674584206371291693076) (lf 1908901)) (node (lf 46734412161093) (lf 105557948629016) (lf 9003074058645175894072) (lf 46734412161093)) (node (lf 15369543845) (lf 954858784151896110) (lf 15369543845) (lf 15369543845)) (node (lf 17249050849) (lf 1130533258909286422) (lf 17249050849) (lf 17249050849))) (node (node (lf 62126769446957) (lf 918841538044854318) (lf 9076626829067826954262) (lf 62126769446957)) (node (lf 62128917192781) (lf 8264925057125391384604) (lf 8781713142954398154832) (lf 62128917192781)) (node (lf 139104127590605) (lf 864791188845625398) (lf 139104127590605) (lf 139104127590605)) (node (lf 3309873) (lf 1130531061630828592) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155653) (lf 3506485) (lf 1130534360165761072) (lf 155653)) (node (lf 1369155863667154988) (lf 1008913530592428078) (lf 9445615753738217619478) (lf 1369155863667154988)) (node (lf 12396716473473078755400) (lf 7527082315773431414812) (lf 1062977062656868440) (lf 12396716473473078755400)) (node (lf 9298240007368016167084) (lf 8855301946572114755638) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14027202701) (lf 3408225) (lf 1153059507275825232) (lf 14027202701)) (node (lf 135802102669463) (lf 139646433034307) (lf 1071946878650351652) (lf 135802102669463)) (node (lf 12691760790363645214744) (lf 7896017198347805163550) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 7986913395) (lf 1135039055815114824) (lf 7986913395) (lf 7986913395))) (node (node (lf 990895282651873420) (lf 105564055535640) (lf 8707800028486463782924) (lf 990895282651873420)) (node (lf 12953559221) (lf 774706000279355416) (lf 7674737344151785357360) (lf 12953559221)) (node (lf 1843297) (lf 9371756731943835041836) (lf 1843297) (lf 1843297)) (node (lf 2056315) (lf 1130517865075179532) (lf 2056315) (lf 2056315))) (node (node (lf 1400875) (lf 810734798842003486) (lf 7305703368091958116372) (lf 1400875)) (node (lf 97926681115943859833552900) (lf 1008911876090232856) (lf 7674737355146901635140) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 112161863598126) (lf 7047274567) (lf 7047274567)) (node (lf 17248952545) (lf 747687708499165220) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1543626759) (lf 3522875) (lf 1130537659237564472) (lf 1543626759)) (node (lf 16174686381) (lf 1135006073083625524) (lf 8781695096670051434518) (lf 16174686381)) (node (lf 48933972254741) (lf 9371810766343270563868) (lf 9445804952201567518828) (lf 48933972254741)) (node (lf 9372026984762366017710) (lf 9298167919530025418806) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516339626131) (lf 3195245) (lf 1130537662458789992) (lf 99516339626131)) (node (lf 1405158271937331252) (lf 15033720928) (lf 9445525690541763067942) (lf 1405158271937331252)) (node (lf 2056413) (lf 8855301933377975222302) (lf 2056413) (lf 2056413)) (node (lf 139104664576213) (lf 9298239989218691383372) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6510092319) (lf 131952334995480) (lf 6493992582353198022670) (lf 6510092319)) (node (lf 4228309039) (lf 819749693805658136) (lf 1071953475720118320) (lf 4228309039)) (node (lf 843877) (lf 1008900880974020652) (lf 843877) (lf 843877)) (node (lf 9445872513900345131196) (lf 738675560569667598) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 59926672416781) (lf 963877533244899358) (lf 7674737328758622568468) (lf 59926672416781)) (node (lf 48933166964805) (lf 1144026463994478616) (lf 1071964470836396100) (lf 48933166964805)) (node (lf 15503777959) (lf 9298122879135705120814) (lf 15503777959) (lf 15503777959)) (node (lf 3178765) (lf 1130531060825522212) (lf 3178765) (lf 3178765)))) (node (node (node (lf 42334217805837) (lf 3293511) (lf 1130534361507938372) (lf 42334217805837)) (node (lf 64325255864371) (lf 1135007169977540662) (lf 8560081973902582349860) (lf 64325255864371)) (node (lf 1098999269653250196) (lf 139648446742556) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 70926084186217) (lf 123158187999296) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 118208171532435) (lf 3309943) (lf 9445372553860781031436) (lf 118208171532435)) (node (lf 516147) (lf 1008923975214694486) (lf 8560226090190170095654) (lf 516147)) (node (lf 6510321693) (lf 139648580960286) (lf 6510321693) (lf 6510321693)) (node (lf 13798732086116386258998) (lf 8265105231896812109908) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 10773348927599370608674) (lf 810733699330375708) (lf 8707691943194918322190) (lf 10773348927599370608674)) (node (lf 9371810785588483047582) (lf 954858784151683096) (lf 7305793459875714990136) (lf 9371810785588483047582)) (node (lf 1892547) (lf 8855401020266358947884) (lf 1892547) (lf 1892547)) (node (lf 9445881521099734106334) (lf 1130534357884059662) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8707709976289488437388) (lf 864785690951942188) (lf 9445804903823055896596) (lf 8707709976289488437388)) (node (lf 59928820162573) (lf 1135030259721961496) (lf 9002947965552190685254) (lf 59928820162573)) (node (lf 16040960235) (lf 7822284277342989189172) (lf 16040960235) (lf 16040960235)) (node (lf 3178785) (lf 1130512369261789222) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1215988393071165446) (lf 3539285) (lf 1130534361642156102) (lf 1215988393071165446)) (node (lf 9002857885867424759956) (lf 1080969474624847936) (lf 9445615761434799013924) (lf 9002857885867424759956)) (node (lf 1108007568553951430) (lf 8264916051025648255006) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303419363561) (lf 9372026958916594040896) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10330573028832560988180) (lf 3473791) (lf 8560081960708442816524) (lf 10330573028832560988180)) (node (lf 2056371) (lf 1144052852273938499) (lf 828759094365454384) (lf 2056371)) (node (lf 16980353181) (lf 783720897994670124) (lf 16980353181) (lf 16980353181)) (node (lf 9372058511608756486326) (lf 698136016963354636) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 15503581351) (lf 963856087936163868) (lf 1152999578523074574) (lf 15503581351)) (node (lf 1153027620096901296) (lf 1144013269854748696) (lf 936849883469054008) (lf 1153027620096901296)) (node (lf 7852564549) (lf 8855256906177794457646) (lf 7852564549) (lf 7852564549)) (node (lf 17249067261) (lf 1153002877058244628) (lf 17249067261) (lf 17249067261))) (node (node (lf 131403384938639) (lf 1144008874291871788) (lf 7305703369191469744150) (lf 131403384938639)) (node (lf 130305886822541) (lf 9371657643955939688476) (lf 9445831952908610863174) (lf 130305886822541)) (node (lf 132507057873101) (lf 117659824472116) (lf 132507057873101) (lf 132507057873101)) (node (lf 3391789) (lf 1130504673351368752) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 1107982275759226928) (lf 77978150488493595035746308)) (node (lf 132503030849709) (lf 1144009973803499566) (lf 9445624760937472376854) (lf 132503030849709)) (node (lf 16175079633) (lf 819740898920677404) (lf 1071986461069115480) (lf 16175079633)) (node (lf 9298240007367613317292) (lf 1008906378532159542) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1543675923) (lf 3514795) (lf 129752774836312) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 954875276826345539) (lf 8707908128071660404772) (lf 7010591510958326464662)) (node (lf 761939) (lf 819741998432305182) (lf 761939) (lf 761939)) (node (lf 16577880275) (lf 123158993305676) (lf 16577880275) (lf 16577880275))) (node (node (lf 86441664369572064459407374) (lf 112161125400600) (lf 1107962482066653196) (lf 86441664369572064459407374)) (node (lf 12685058221) (lf 864777994168942616) (lf 8781541988576371720240) (lf 12685058221)) (node (lf 6510288977) (lf 8264961094718503436332) (lf 6510288977) (lf 6510288977)) (node (lf 2089211) (lf 1130531059214909452) (lf 2089211) (lf 2089211))) (node (node (lf 11611234443) (lf 864777994370547742) (lf 8707655917696434176020) (lf 11611234443)) (node (lf 125358017388738) (lf 589848) (lf 8781541999571487998020) (lf 125358017388738)) (node (lf 7986798663) (lf 9371864819434403758126) (lf 7986798663) (lf 7986798663)) (node (lf 9482770506746634698944) (lf 1130500274499485732) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 4764917767) (lf 3473729) (lf 891820488761327684) (lf 4764917767)) (node (lf 16174817457) (lf 864791194952532022) (lf 6494001601647080685604) (lf 16174817457)) (node (lf 102762089264516544363790356) (lf 1008892084880998428) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144045712696983726) (lf 1080969471201968192) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 116558702747794) (lf 3285391) (lf 1071986464089030764) (lf 116558702747794)) (node (lf 106115288719541) (lf 16107044931) (lf 8707691956389057855526) (lf 106115288719541)) (node (lf 2056415) (lf 112160789856286) (lf 2056415) (lf 2056415)) (node (lf 16980549813) (lf 131955623329876) (lf 16980549813) (lf 16980549813))) (node (node (lf 6510092313) (lf 138551552344088) (lf 738668410120208398) (lf 6510092313)) (node (lf 8523341871) (lf 11543085080) (lf 8707908134668730171440) (lf 8523341871)) (node (lf 827427) (lf 112161729380396) (lf 827427) (lf 827427)) (node (lf 2089087) (lf 792718756098211854) (lf 2089087) (lf 2089087))) (node (node (lf 90673421238057828838834188) (lf 1080950779504255006) (lf 936830092259754004) (lf 90673421238057828838834188)) (node (lf 57730333745223) (lf 16107044888) (lf 8707908145663846449220) (lf 57730333745223)) (node (lf 1621357445551800420) (lf 9371954891426951331886) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3162383) (lf 1130534359360454692) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10537246859) (lf 3391821) (lf 1153029267149291588) (lf 10537246859)) (node (lf 64325255864357) (lf 107215269199936) (lf 7231952429390097743908) (lf 64325255864357)) (node (lf 65426915254295) (lf 8265105201110486532124) (lf 65426915254295) (lf 65426915254295)) (node (lf 70926084186161) (lf 7896161332227578953792) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 117659959222418) (lf 3219847) (lf 6789140486433576091660) (lf 117659959222418)) (node (lf 94905178124558540946620442) (lf 1080981571400237142) (lf 1071947978161979430) (lf 94905178124558540946620442)) (node (lf 8389369933) (lf 9298113863140357341214) (lf 8389369933) (lf 8389369933)) (node (lf 16577880279) (lf 9298167936022699835476) (lf 16577880279) (lf 16577880279))) (node (node (lf 15369347237) (lf 864776894858919964) (lf 882783598196326414) (lf 15369347237)) (node (lf 4362543153) (lf 1135002771930857496) (lf 8707746009480191049784) (lf 4362543153)) (node (lf 1925283) (lf 9371954890327439704108) (lf 1925283) (lf 1925283)) (node (lf 9408965512754617893054) (lf 1130493676355878932) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 26941189316623) (lf 918828892922937388) (lf 6789140491931134230550) (lf 26941189316623)) (node (lf 100344827885064449117683724) (lf 1144052852273938456) (lf 1062958370959065158) (lf 100344827885064449117683724)) (node (lf 16040943787) (lf 9371810779537410097204) (lf 16040943787) (lf 16040943787)) (node (lf 3195173) (lf 1044926383417786406) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11745222795) (lf 3490135) (lf 1153059506604736582) (lf 11745222795)) (node (lf 65424767508531) (lf 1135012667535679552) (lf 8707755005684329529380) (lf 65424767508531)) (node (lf 1108007568553853078) (lf 6641611579735509680158) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 132507191877809) (lf 1144026463994478664) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 221195) (lf 123156241842243) (lf 7305739392490930634764) (lf 221195)) (node (lf 9224227824150015983770) (lf 810733698323546136) (lf 9002839867066505691184) (lf 9224227824150015983770)) (node (lf 8523620447) (lf 8264925065921484406828) (lf 8523620447) (lf 8523620447)) (node (lf 17249001705) (lf 1130493675819008012) (lf 17249001705) (lf 17249001705))) (node (node (lf 12416508069) (lf 1080953531236483100) (lf 9076861011850404134926) (lf 12416508069)) (node (lf 614467) (lf 12214255640) (lf 1044936275599753272) (lf 614467)) (node (lf 16443580645) (lf 105564793733166) (lf 16443580645) (lf 16443580645)) (node (lf 17249067249) (lf 792716006044074006) (lf 17249067249) (lf 17249067249))) (node (node (lf 8781505959783715651726) (lf 819750800632234030) (lf 8781442895090918227990) (lf 8781505959783715651726)) (node (lf 8707800064226900869260) (lf 94568469331996) (lf 1098992666073038928) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 7896161325630509187124) (lf 130307900154029) (lf 130307900154029)) (node (lf 3359023) (lf 1130512369932877872) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597587) (lf 3178809) (lf 1130511270958104632) (lf 1597587)) (node (lf 12953460911) (lf 864790088998453300) (lf 9076734915458884042774) (lf 12953460911)) (node (lf 16309199059) (lf 864776895194464284) (lf 1108016358136594520) (lf 16309199059)) (node (lf 140203907735787) (lf 8265060179407863906358) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013723795) (lf 3309923) (lf 138005219033176) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 1008918479804039244) (lf 6789194543922755797030) (lf 9076653869361651826838)) (node (lf 778315) (lf 9297978755151535980574) (lf 778315) (lf 778315)) (node (lf 68727329415221) (lf 7896161338824648720460) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 999903581552459926) (lf 548888) (lf 9076861010750892507148) (lf 999903581552459926)) (node (lf 16980091053) (lf 954849988058529816) (lf 936845485422542896) (lf 16980091053)) (node (lf 141302345490641) (lf 7822284272944942678060) (lf 141302345490641) (lf 141302345490641)) (node (lf 70926889558125) (lf 1130534357749841932) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8633859947400709554314) (lf 918823944785068062) (lf 8560117993903508357140) (lf 8633859947400709554314)) (node (lf 12027736550504451858498) (lf 131948912115736) (lf 8560226106682844512324) (lf 12027736550504451858498)) (node (lf 16577798375) (lf 131953073193006) (lf 16577798375) (lf 16577798375)) (node (lf 3285391) (lf 1130511269615927332) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1006739467) (lf 3195205) (lf 107758045659163) (lf 1006739467)) (node (lf 12148170899) (lf 12214362166) (lf 747687704002871332) (lf 12148170899)) (node (lf 117112149942421) (lf 8265060165114212745244) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856946257) (lf 7822338327135587500096) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1237015) (lf 3457393) (lf 1153059509154873452) (lf 1237015)) (node (lf 12953526455) (lf 17046986878) (lf 882796792335859750) (lf 12953526455)) (node (lf 1728667) (lf 8855355976573503766558) (lf 1728667) (lf 1728667)) (node (lf 139104664461525) (lf 138552827412566) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 303139) (lf 711654507528044572) (lf 9445480641351349747726) (lf 303139)) (node (lf 12953575583) (lf 1080958476085461016) (lf 8781713125362212110384) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 117659287601196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 115457138711704186634616894) (lf 1130511268139532302) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 130303739125901) (lf 1144003926154002462) (lf 1044916484390453268) (lf 130303739125901)) (node (lf 57730333810761) (lf 1008922871206674456) (lf 9076861041537218084932) (lf 57730333810761)) (node (lf 1621357445551784008) (lf 7084369478396991160372) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3162391) (lf 1153059504323035172) (lf 3162391) (lf 3162391)))) (node (node (node (lf 112710479093899) (lf 3178833) (lf 108857557303323) (lf 112710479093899)) (node (lf 93091568025198314593337364) (lf 12885450816) (lf 8560118002699601379364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151126) (lf 9372080982320913285148) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129454063665) (lf 8265105220901695832128) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 48929945346069) (lf 3441021) (lf 9445471633052583362572) (lf 48929945346069)) (node (lf 1548443) (lf 1135030259721961539) (lf 8707908129171172032550) (lf 1548443)) (node (lf 15101305037) (lf 9298122870339612098590) (lf 15101305037) (lf 15101305037)) (node (lf 17114783927) (lf 9372081014206750490710) (lf 17114783927) (lf 17114783927))) (node (node (lf 1368103) (lf 918820090991370268) (lf 891790797451083790) (lf 1368103)) (node (lf 96718788228421268288241712) (lf 98960878764056) (lf 7674737348549831868472) (lf 96718788228421268288241712)) (node (lf 1876069) (lf 8264952088618760306734) (lf 1876069) (lf 1876069)) (node (lf 70927023841345) (lf 1130504671472320532) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 61026049777679) (lf 13087637548) (lf 8560027923010472411158) (lf 61026049777679)) (node (lf 130305886871749) (lf 7084261378811794538524) (lf 1153030364848652358) (lf 130305886871749)) (node (lf 68726792478765) (lf 963869282075738164) (lf 68726792478765) (lf 68726792478765)) (node (lf 3326245) (lf 1071947981182058534) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1171597) (lf 3342681) (lf 1130531063778312272) (lf 1171597)) (node (lf 65424633258023) (lf 112161125400648) (lf 8560226089090658467876) (lf 65424633258023)) (node (lf 53332287348809) (lf 7895990176750040891422) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303419347121) (lf 16912449608) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1269899) (lf 86865915133976) (lf 7305793435686459179020) (lf 1269899)) (node (lf 4362575901) (lf 918820090991050776) (lf 7674728336952530599984) (lf 4362575901)) (node (lf 8523603999) (lf 7084360466799689891884) (lf 8523603999) (lf 8523603999)) (node (lf 17248985273) (lf 1130500272888872972) (lf 17248985273) (lf 17248985273))) (node (node (lf 1908903) (lf 1144003926019784732) (lf 675621313871790100) (lf 1908903)) (node (lf 1663171) (lf 1080963973643681816) (lf 1153022668267257912) (lf 1663171)) (node (lf 15906676901) (lf 8855301942174068244526) (lf 15906676901) (lf 15906676901)) (node (lf 141304358904001) (lf 1130512368188047382) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 35737416622125) (lf 95668450951214) (lf 828744800714293270) (lf 35737416622125)) (node (lf 1712209) (lf 783712101901647900) (lf 8781695128555888640080) (lf 1712209)) (node (lf 139104396091597) (lf 9298167918430513791028) (lf 139104396091597) (lf 139104396091597)) (node (lf 3211569) (lf 96767425839152) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 4630618117) (lf 3391803) (lf 138001058037816) (lf 4630618117)) (node (lf 1450157) (lf 954862087988478004) (lf 1071939182068957206) (lf 1450157)) (node (lf 16309182611) (lf 7896071240443822080028) (lf 9076861061328427384936) (lf 16309182611)) (node (lf 140203907735727) (lf 138550679928886) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 29139004497941) (lf 3228009) (lf 1062977065811017832) (lf 29139004497941)) (node (lf 31339772813337) (lf 1144026466477916236) (lf 8560081975002093977638) (lf 31339772813337)) (node (lf 104576584825608356753915930) (lf 105563719991326) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13724904574675183108148) (lf 8855401037858544992332) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 4362330141) (lf 117653516083224) (lf 6124994650483552600078) (lf 4362330141)) (node (lf 4362592311) (lf 1134993975837704216) (lf 9076734929752535203888) (lf 4362592311)) (node (lf 140752589668572) (lf 9371810775139363586092) (lf 140752589668572) (lf 140752589668572)) (node (lf 114852675792889672121417788) (lf 1130538755796418572) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 59926403964965) (lf 10603749406) (lf 7305793440084505690132) (lf 59926403964965)) (node (lf 14362927298) (lf 954875276826345496) (lf 9076734940747651481668) (lf 14362927298)) (node (lf 16040911047) (lf 8265096203806836424750) (lf 16040911047) (lf 16040911047)) (node (lf 3482023) (lf 1130517866685792292) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11476787339) (lf 3162439) (lf 1130531062973005892) (lf 11476787339)) (node (lf 16308920467) (lf 1008906383028650038) (lf 7231916400593078714404) (lf 16308920467)) (node (lf 990909030104334484) (lf 117658213859356) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 62129856913457) (lf 9298077853035035983936) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 47832447049751) (lf 3342709) (lf 1130538762775740532) (lf 47832447049751)) (node (lf 1515701) (lf 1008922871206674499) (lf 891803991590617126) (lf 1515701)) (node (lf 1810525) (lf 117658348077086) (lf 1810525) (lf 1810525)) (node (lf 2023543) (lf 139653010145376) (lf 2023543) (lf 2023543))) (node (node (lf 1400995) (lf 878296495806578716) (lf 9445525677347623534606) (lf 1400995)) (node (lf 17114325175) (lf 864786790262095896) (lf 9003083061446384140336) (lf 17114325175)) (node (lf 1876163) (lf 139649520484396) (lf 1876163) (lf 1876163)) (node (lf 141304358887647) (lf 1130531059349127182) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6936768500368374268044) (lf 878297596391964716) (lf 8781695095570539806740) (lf 6936768500368374268044)) (node (lf 1053954476615417994) (lf 1008923970718318616) (lf 936857580050448454) (lf 1053954476615417994)) (node (lf 1908965) (lf 9371765743541136310324) (lf 1908965) (lf 1908965)) (node (lf 3473693) (lf 1130504672680280102) (lf 3473693) (lf 3473693)))) (node (node (node (lf 112711552966797) (lf 3391829) (lf 1130531063107223622) (lf 112711552966797)) (node (lf 134702591025301) (lf 963875884313002048) (lf 7305793448880598712356) (lf 134702591025301)) (node (lf 135804116164759) (lf 7527046288075924013086) (lf 135804116164759) (lf 135804116164759)) (node (lf 111225898279994892218925104) (lf 8855446067257749012544) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 3825410069) (lf 3359103) (lf 7231916387398939181068) (lf 3825410069)) (node (lf 1564827) (lf 1135039060579942512) (lf 9445831935316424818726) (lf 1564827)) (node (lf 16980353237) (lf 9298239963929923944478) (lf 16980353237) (lf 16980353237)) (node (lf 140204310421687) (lf 9372081028500401651824) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10847144912193109418018) (lf 13087506460) (lf 8560226076996030562318) (lf 10847144912193109418018)) (node (lf 9445602264933595545776) (lf 963869282075574296) (lf 8781541992974418231352) (lf 9445602264933595545776)) (node (lf 7047258149) (lf 819750794525327406) (lf 7047258149) (lf 7047258149)) (node (lf 70926889525345) (lf 1130531059751780372) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 97318524477583) (lf 1080958479508570156) (lf 747680007421476886) (lf 97318524477583)) (node (lf 114912724033677) (lf 7895918118056491204636) (lf 8781713137456840015942) (lf 114912724033677)) (node (lf 68726792233005) (lf 1144013269854912564) (lf 68726792233005) (lf 68726792233005)) (node (lf 3260711) (lf 1153059504457252902) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1712271) (lf 3473755) (lf 1130534362313244752) (lf 1712271)) (node (lf 93696104730988573316399126) (lf 1597512) (lf 9076734923155465437220) (lf 93696104730988573316399126)) (node (lf 53332287332377) (lf 6715425577628246376478) (lf 53332287332377) (lf 53332287332377)) (node (lf 8892402629997261095088) (lf 1144030862041055304) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 103914386137229) (lf 95668450738200) (lf 8560181039900245147660) (lf 103914386137229)) (node (lf 8389107765) (lf 1008892084880637976) (lf 8781532981377116962864) (lf 8389107765)) (node (lf 17114587351) (lf 7896017206044386557996) (lf 17114587351) (lf 17114587351)) (node (lf 1153056760913526968) (lf 1130511268005314572) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1515697) (lf 878296495940796446) (lf 8560027921910960783380) (lf 1515697)) (node (lf 42336097181701) (lf 918839882200645656) (lf 9076861034940148318264) (lf 42336097181701)) (node (lf 9003074085041038983332) (lf 1008901980485648430) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17249050817) (lf 1130534358420930582) (lf 17249050817) (lf 17249050817))) (node (node (lf 1369129474381430828) (lf 11678277678) (lf 9445561710542689075222) (lf 1369129474381430828)) (node (lf 62128917192777) (lf 8855220867485170778140) (lf 9076861048134287851600) (lf 62128917192777)) (node (lf 139104127590573) (lf 7527136373262611120182) (lf 139104127590573) (lf 139104127590573)) (node (lf 3375413) (lf 1062946276330831899) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 90119) (lf 3522869) (lf 1098975073886666779) (lf 90119)) (node (lf 11879702701) (lf 1080959579020197934) (lf 7674737329858134196246) (lf 11879702701)) (node (lf 132506252353741) (lf 98966515908636) (lf 1071984262045827160) (lf 132506252353741)) (node (lf 8855504637150434525356) (lf 12214403126) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1712305) (lf 3440993) (lf 127550328864795) (lf 1712305)) (node (lf 135801968418967) (lf 13691543628) (lf 1098968476817227812) (lf 135801968418967)) (node (lf 12691792317210438467608) (lf 8264952079822667284510) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7852679219) (lf 1144052852273938504) (lf 7852679219) (lf 7852679219))) (node (node (lf 8117414155484147122316) (lf 107215269134360) (lf 1044912086343942156) (lf 8117414155484147122316)) (node (lf 12953559213) (lf 783713199668314136) (lf 891809489148756016) (lf 12953559213)) (node (lf 53332690018385) (lf 7084369473998944649260) (lf 53332690018385) (lf 53332690018385)) (node (lf 1024123) (lf 85221547114508) (lf 1024123) (lf 1024123))) (node (node (lf 3154485291) (lf 819744752982736926) (lf 7674638249566820237332) (lf 3154485291)) (node (lf 125908377247941) (lf 1080969471201902616) (lf 891820484265033796) (lf 125908377247941)) (node (lf 7047274535) (lf 7822338317239982850094) (lf 7047274535) (lf 7047274535)) (node (lf 17248952513) (lf 1130494776941264932) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 1130538758749208632) (lf 2617368583)) (node (lf 1581233) (lf 1135006070465912884) (lf 9076861016248450646038) (lf 1581233)) (node (lf 64327403610133) (lf 918820090991411228) (lf 9445831973799331790956) (lf 64327403610133)) (node (lf 1080995317913796782) (lf 9371954895824997842998) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117108525670547) (lf 3244397) (lf 1130538761970434152) (lf 117108525670547)) (node (lf 1405154423445291032) (lf 15033172035) (lf 7231952430489609371686) (lf 1405154423445291032)) (node (lf 1810587) (lf 9298023791147809767454) (lf 1810587) (lf 1810587)) (node (lf 139104664576181) (lf 9372081008709192351820) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 4362313753) (lf 131954482479128) (lf 6789140487533087719438) (lf 4362313753)) (node (lf 4228309023) (lf 864785690750451736) (lf 1098975073886994480) (lf 4228309023)) (node (lf 876645) (lf 1080958476085690412) (lf 876645) (lf 876645)) (node (lf 9445872513900345000124) (lf 1130493675953225742) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 59926403915789) (lf 1008895937332641822) (lf 891794095985967124) (lf 59926403915789)) (node (lf 57729259987013) (lf 14227767320) (lf 1098986069003272260) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 9371909855430677545006) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195149) (lf 1062939682415673380) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9887652997285959254020) (lf 3342663) (lf 1130537660042870852) (lf 9887652997285959254020)) (node (lf 29140480991253) (lf 1144014371850010678) (lf 8707655926492527198244) (lf 29140480991253)) (node (lf 1761367) (lf 7896161312436369653788) (lf 1761367) (lf 1761367)) (node (lf 62129722695761) (lf 131954281152576) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782210711) (lf 3342711) (lf 6493920523659648335884) (lf 118209782210711)) (node (lf 516139) (lf 1008923970718318659) (lf 9445669805729839185958) (lf 516139)) (node (lf 6241820749) (lf 7896161313535881281566) (lf 6241820749) (lf 6241820749)) (node (lf 13798700558169410289718) (lf 8855401042256591503444) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10773348923200854310916) (lf 819744752848519196) (lf 9445561706144642564110) (lf 10773348923200854310916)) (node (lf 1581121) (lf 963865983540641816) (lf 7674728341350577111096) (lf 1581121)) (node (lf 1892515) (lf 9298122878036193493036) (lf 1892515) (lf 1892515)) (node (lf 9445881521099734106302) (lf 1130538755930636302) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1433647) (lf 878307491996762156) (lf 9076897043945958047764) (lf 1433647)) (node (lf 59928551661581) (lf 1144037459110920216) (lf 9076734941847163109446) (lf 59928551661581)) (node (lf 15906726091) (lf 7896071253637961613364) (lf 15906726091) (lf 15906726091)) (node (lf 3211553) (lf 1130517866820010022) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1215997189164187654) (lf 3359063) (lf 1130537660177088582) (lf 1215997189164187654)) (node (lf 9002839869819446395028) (lf 1080969471201927232) (lf 7674737337554715590692) (lf 9002839869819446395028)) (node (lf 999917328870719638) (lf 8855211861385427648542) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 132507192074449) (lf 9372081002112122585152) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 237595) (lf 3506559) (lf 9076590794773249785868) (lf 237595)) (node (lf 1400987) (lf 711654505045000216) (lf 8560118009296671146032) (lf 1400987)) (node (lf 9298167940976408625308) (lf 7527055302971760164908) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17249001717) (lf 698139315498287116) (lf 17249001717) (lf 17249001717))) (node (node (lf 15503646887) (lf 1008895937198424092) (lf 8707908115977032499214) (lf 15503646887)) (node (lf 1597507) (lf 864791188308672536) (lf 8560226100085774745656) (lf 1597507)) (node (lf 7852564517) (lf 9371765740242601426990) (lf 7852564517) (lf 7852564517)) (node (lf 141304359002353) (lf 1153059503249293332) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 7010555477762724118670) (lf 1144008871808360492) (lf 792716003695263766) (lf 7010555477762724118670)) (node (lf 130306960629901) (lf 6420241642551826022428) (lf 1044949469739286608) (lf 130306960629901)) (node (lf 132507057873069) (lf 123157382692916) (lf 132507057873069) (lf 132507057873069)) (node (lf 3440941) (lf 882802294390292528) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204363) (lf 3473719) (lf 1130538758212337712) (lf 1204363)) (node (lf 12953460911) (lf 1144009971319988270) (lf 936831191771381782) (lf 12953460911)) (node (lf 131956429430988) (lf 7527091322972686172188) (lf 1099008059235991640) (lf 131956429430988)) (node (lf 1957999) (lf 1135007169977581622) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 3539297) (lf 138004547862616) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 963882476215304259) (lf 9003074047650059616292) (lf 9076653869361651925158)) (node (lf 761931) (lf 7527091324072197799966) (lf 761931) (lf 761931)) (node (lf 16577880243) (lf 131955086458956) (lf 16577880243) (lf 16577880243))) (node (node (lf 122606218043535) (lf 112155286855704) (lf 1152998479011446796) (lf 122606218043535)) (node (lf 12685058205) (lf 86866250678296) (lf 9002902917461288992816) (lf 12685058205)) (node (lf 8657838169) (lf 864785691287486508) (lf 8657838169) (lf 8657838169)) (node (lf 2056435) (lf 1062934733606715404) (lf 2056435) (lf 2056435))) (node (node (lf 15772000427) (lf 878307491057238046) (lf 9076590799171296296980) (lf 15772000427)) (node (lf 125358554259650) (lf 116553870278680) (lf 9002902928456405270596) (lf 125358554259650)) (node (lf 7986798631) (lf 116559910174766) (lf 7986798631) (lf 7986798631)) (node (lf 3187075) (lf 828752501791981604) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 1130512371275055172) (lf 4765048839)) (node (lf 1466419) (lf 864791188510081078) (lf 6789149506826970382372) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 1134992876326420508) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974385) (lf 1135012667535720512) (lf 1974385) (lf 1974385))) (node (node (lf 116560313360530) (lf 3342703) (lf 1130534364192292972) (lf 116560313360530)) (node (lf 12416639157) (lf 16107724912) (lf 9445561719338782097446) (lf 12416639157)) (node (lf 1826971) (lf 7822338308443889827870) (lf 1826971) (lf 1826971)) (node (lf 16443547861) (lf 139652204838996) (lf 16443547861) (lf 16443547861))) (node (node (lf 1297089473536049176) (lf 139648916504600) (lf 8560027918612425900046) (lf 1297089473536049176)) (node (lf 8523341855) (lf 954857684640038936) (lf 8781695110963702595632) (lf 8523341855)) (node (lf 876647) (lf 7896125292435443646508) (lf 876647) (lf 876647)) (node (lf 70927023792239) (lf 1130500273023090702) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 97318390292621) (lf 1080971123556745246) (lf 8560226080294565445652) (lf 97318390292621)) (node (lf 48933703852101) (lf 16912449560) (lf 8781695121958818873412) (lf 48933703852101)) (node (lf 13282160193960349040712) (lf 9298239972726016966702) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3211535) (lf 1130537657895387172) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11610988683) (lf 3440973) (lf 1153059506470518852) (lf 11610988683)) (node (lf 64325255864341) (lf 918839888039215168) (lf 7305739405685070168100) (lf 64325255864341)) (node (lf 65426780905495) (lf 9298167905236374257692) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129722499121) (lf 8265096213702441074752) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117659959279767) (lf 3375485) (lf 7305649320498383061004) (lf 117659959279767)) (node (lf 1564861) (lf 1080987066810892384) (lf 1098969576328855590) (lf 1564861)) (node (lf 6241755165) (lf 9371900839435329765406) (lf 6241755165) (lf 6241755165)) (node (lf 16577880247) (lf 9371954912317672259668) (lf 16577880247) (lf 16577880247))) (node (node (lf 15369412773) (lf 878307490923020316) (lf 8560172033800502018062) (lf 15369412773)) (node (lf 70922862534705) (lf 1144009971319816216) (lf 8781532985775163473976) (lf 70922862534705)) (node (lf 1990851) (lf 9298239971626505338924) (lf 1990851) (lf 1990851)) (node (lf 2105473) (lf 1130494775867523092) (lf 2105473) (lf 2105473))) (node (node (lf 61026184060967) (lf 918841537910636588) (lf 7305649325995941199894) (lf 61026184060967)) (node (lf 100344827939109294114947084) (lf 6346391615862070296604) (lf 1071965570348023878) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 918833285130944564) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227941) (lf 1130531060959739942) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11745353871) (lf 3539287) (lf 114359611883600) (lf 11745353871)) (node (lf 31339772698647) (lf 1135014321366990912) (lf 9076689887159191650340) (lf 31339772698647)) (node (lf 53332287348821) (lf 6715398556030482104350) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303419347177) (lf 14362001480) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1286299) (lf 89620666875928) (lf 828739303156154380) (lf 1286299)) (node (lf 1548349) (lf 819740897712504856) (lf 9076626843361478115376) (lf 1548349)) (node (lf 6510338079) (lf 8855220876281263800364) (lf 6510338079) (lf 6510338079)) (node (lf 17249001657) (lf 747682759690207244) (lf 17249001657) (lf 17249001657))) (node (node (lf 1368229) (lf 1080949679992627228) (lf 9445831922122285285390) (lf 1368229)) (node (lf 680003) (lf 954863182198259736) (lf 1062950674377670712) (lf 680003)) (node (lf 15638241477) (lf 7822284274044454305838) (lf 15638241477) (lf 15638241477)) (node (lf 17249067233) (lf 1130500273559961622) (lf 17249067233) (lf 17249067233))) (node (node (lf 8781505959783715618958) (lf 864786796906020910) (lf 9076590800270807924758) (lf 8781505959783715618958)) (node (lf 8707854109071898132620) (lf 7822194192156302082076) (lf 1107999865461997648) (lf 8707854109071898132620)) (node (lf 139104396091621) (lf 8265096207105371308084) (lf 139104396091621) (lf 139104396091621)) (node (lf 3457327) (lf 936845489918836784) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 106663500726410) (lf 3211577) (lf 1130512370469748792) (lf 106663500726410)) (node (lf 132504104607919) (lf 878307492533633076) (lf 9445669796933746163734) (lf 132504104607919)) (node (lf 14295916691) (lf 7527136358968959959068) (lf 1153052355081388120) (lf 14295916691)) (node (lf 132507192090799) (lf 8855355989767643299894) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161207443) (lf 3342691) (lf 140746079010843) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 1080976071694614604) (lf 7231916401692590342182) (lf 9076653868811560468630)) (node (lf 778267) (lf 9371765731446508404766) (lf 778267) (lf 778267)) (node (lf 68727329300533) (lf 8265096220299510841420) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 999903581552459918) (lf 1597464) (lf 9445795892225754628108) (lf 999903581552459918)) (node (lf 16980091037) (lf 963857187447488536) (lf 8560226095687728234544) (lf 16980091037)) (node (lf 141302345474257) (lf 7896071249239915102252) (lf 141302345474257) (lf 141302345474257)) (node (lf 114852675792889672658419804) (lf 1098963530625744908) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1417261) (lf 918821190502998046) (lf 8707691946493453205524) (lf 1417261)) (node (lf 12027736542807803314182) (lf 138546787188760) (lf 8707800059272789360708) (lf 12027736542807803314182)) (node (lf 15638257863) (lf 138550143057966) (lf 15638257863) (lf 15638257863)) (node (lf 3293443) (lf 891802896575283236) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597722763) (lf 3227973) (lf 107762542116932) (lf 9597722763)) (node (lf 16308936883) (lf 954863182198366262) (lf 8560036937906308562980) (lf 16308936883)) (node (lf 121510330671253) (lf 8855355975473992138780) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856946225) (lf 7896125303430559924288) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 30238650343447) (lf 3482023) (lf 1130537662861443182) (lf 30238650343447)) (node (lf 1515703) (lf 17046683715) (lf 8560172046994641551398) (lf 1515703)) (node (lf 2056395) (lf 9298077834343338311710) (lf 2056395) (lf 2056395)) (node (lf 139104664461493) (lf 139652339056726) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 319523) (lf 878288799225069596) (lf 7231916388498450808846) (lf 319523)) (node (lf 17114341567) (lf 1135001672419213336) (lf 9003074054247129382960) (lf 17114341567)) (node (lf 1892581) (lf 123156845821996) (lf 1892581) (lf 1892581)) (node (lf 115457138711704186097745982) (lf 891797947900542990) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 103915728511117) (lf 1144001175226966046) (lf 1062930883168370708) (lf 103915728511117)) (node (lf 12101460473106039095364) (lf 1080980466318344216) (lf 9445795923012080205892) (lf 12101460473106039095364)) (node (lf 16175145191) (lf 819754093060210740) (lf 16175145191) (lf 16175145191)) (node (lf 3277079) (lf 792724797103849499) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11611119757) (lf 3244369) (lf 108862053744710) (lf 11611119757)) (node (lf 93091568025196665124454420) (lf 13087801408) (lf 8707691955289546227748) (lf 93091568025196665124454420)) (node (lf 103367511405016791359471638) (lf 6420241643651337650206) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 70926083956785) (lf 8855401031261475225664) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 3825410071) (lf 3473789) (lf 747674509863337996) (lf 3825410071)) (node (lf 2056381) (lf 1144037461594194016) (lf 8781695105466144456742) (lf 2056381)) (node (lf 16980386013) (lf 9371909846634584522782) (lf 16980386013) (lf 16980386013)) (node (lf 16577781975) (lf 9298240000213807661152) (lf 16577781975) (lf 16577781975))) (node (node (lf 30239724199943) (lf 918841536836894748) (lf 8560181040999756775438) (lf 30239724199943)) (node (lf 141300197744825) (lf 918833285130780696) (lf 891813887195267128) (lf 141300197744825)) (node (lf 7315726437) (lf 8855247898978539700270) (lf 7315726437) (lf 7315726437)) (node (lf 70927023743073) (lf 1130511268542185492) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 91277957943850287122169894) (lf 954870334929666092) (lf 9076536757075279380502) (lf 91277957943850287122169894)) (node (lf 112713566560397) (lf 711654507863588892) (lf 8707908146763358076998) (lf 112713566560397)) (node (lf 68727060930637) (lf 1008905279020531764) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162407) (lf 1130534359494672422) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11879440525) (lf 3359067) (lf 1062963871671484496) (lf 11879440525)) (node (lf 65424633159703) (lf 112163272884296) (lf 8707800041680603316260) (lf 65424633159703)) (node (lf 53332287348761) (lf 8264925058224903012382) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303419314385) (lf 17046683720) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1286173) (lf 107212987154456) (lf 882782498684698636) (lf 1286173)) (node (lf 8389140541) (lf 10469212184) (lf 882802289893998640) (lf 8389140541)) (node (lf 15101321431) (lf 810742495758942252) (lf 15101321431) (lf 15101321431)) (node (lf 16443580601) (lf 828747552983023628) (lf 16443580601) (lf 16443580601))) (node (node (lf 1450149) (lf 1144000075715338268) (lf 6493992585651732906004) (lf 1450149)) (node (lf 1728707) (lf 1135007169977434136) (lf 8707908139066776682552) (lf 1728707)) (node (lf 16443547845) (lf 9371810776238875213870) (lf 16443547845) (lf 16443547845)) (node (lf 141304358772929) (lf 137998776336406) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 62125695688749) (lf 107214061240366) (lf 8707691947592964833302) (lf 62125695688749)) (node (lf 53331750395977) (lf 95667980976156) (lf 9076843033735778336848) (lf 53331750395977)) (node (lf 139104396091565) (lf 9371954894725486215220) (lf 139104396091565) (lf 139104396091565)) (node (lf 3244337) (lf 138000521166896) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 2483200005) (lf 3440955) (lf 1130531062167699512) (lf 2483200005)) (node (lf 16174686381) (lf 1008905283517022260) (lf 1107967979624792086) (lf 16174686381)) (node (lf 8929188018558074372242) (lf 8265006121918684200988) (lf 9445795942803289505896) (lf 8929188018558074372242)) (node (lf 140203773485231) (lf 139650191573046) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46731190542357) (lf 3260777) (lf 1130533264412213352) (lf 46731190542357)) (node (lf 35737953558553) (lf 1144026463994478659) (lf 8707655927592038826022) (lf 35737953558553)) (node (lf 1827037) (lf 7822284265248361283614) (lf 1827037) (lf 1827037)) (node (lf 16980549875) (lf 8855446073854818779212) (lf 16980549875) (lf 16980549875))) (node (node (lf 6509813789) (lf 117660831105048) (lf 6493929531958414721038) (lf 6509813789)) (node (lf 4362592303) (lf 1144001175226662936) (lf 9445669811227397324848) (lf 4362592303)) (node (lf 1153045214564942032) (lf 918828887084433452) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 114852565098911132447113276) (lf 1153006726154289164) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 33538393350181) (lf 954852741804097566) (lf 7674728321559367811092) (lf 33538393350181)) (node (lf 15436669122) (lf 963882476215304216) (lf 9445669822222513602628) (lf 15436669122)) (node (lf 16040911015) (lf 8855392014166615818286) (lf 16040911015) (lf 16040911015)) (node (lf 3514795) (lf 90165859352603) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13624270987) (lf 3211591) (lf 1062957274601717828) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 1080963977066709046) (lf 7305703376888051138596) (lf 8929043885775664726162)) (node (lf 1098999269653364884) (lf 123155772080156) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 70926084202577) (lf 9371864829330008408128) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 84023517546404981246148614) (lf 3162487) (lf 1153059509691744372) (lf 84023517546404981246148614)) (node (lf 1581241) (lf 1135023662652096579) (lf 8560181054193896308774) (lf 1581241)) (node (lf 6510321749) (lf 123155906297886) (lf 6510321749) (lf 6510321749)) (node (lf 69826975031351) (lf 138554572243056) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1466531) (lf 783715955829489692) (lf 7231952417295469838350) (lf 1466531)) (node (lf 12819226783) (lf 95662343831576) (lf 9076870037741356564528) (lf 12819226783)) (node (lf 1876131) (lf 7896161321232462676012) (lf 1876131) (lf 1876131)) (node (lf 141304358887615) (lf 1062927584632987662) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8707709976289488486564) (lf 810742501865848876) (lf 9003074038853966594068) (lf 8707709976289488486564)) (node (lf 1679437) (lf 1080981565829988376) (lf 8560226107782356140102) (lf 1679437)) (node (lf 1974505) (lf 864790089333997620) (lf 1974505) (lf 1974505)) (node (lf 3490077) (lf 882796796832153638) (lf 3490077) (lf 3490077)))) (node (node (node (lf 918828892453707914) (lf 3424597) (lf 1062958374113345606) (lf 918828892453707914)) (node (lf 134702322458773) (lf 963875879145463872) (lf 7674728330355460833316) (lf 134702322458773)) (node (lf 122609976533143) (lf 94568603549726) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507192107241) (lf 9298167925027583557696) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5972893717) (lf 3383707) (lf 7305703363693911605260) (lf 5972893717)) (node (lf 2056383) (lf 1144046257687216240) (lf 7231952435987167510576) (lf 2056383)) (node (lf 14832803997) (lf 9372026940224896368670) (lf 14832803997) (lf 14832803997)) (node (lf 140204310323383) (lf 137999849668635) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10847144907794593103878) (lf 954852741669879836) (lf 1044913185855569934) (lf 10847144907794593103878)) (node (lf 1153027620231151800) (lf 1008905279020367896) (lf 9002902921859335503928) (lf 1153027620231151800)) (node (lf 7852630117) (lf 100067235512366) (lf 7852630117) (lf 7852630117)) (node (lf 70926889525313) (lf 1130533258775068692) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 131403519221927) (lf 1080971124496269356) (lf 8781397859094644441110) (lf 131403519221927)) (node (lf 130306960662733) (lf 8264852999531353325596) (lf 9076861042636729712710) (lf 130306960662733)) (node (lf 110016824881924623630630956) (lf 8265060178308352278580) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3309863) (lf 828759092217905179) (lf 3309863) (lf 3309863)))) (node (node (node (lf 14027202703) (lf 3490139) (lf 1130537660848177232) (lf 14027202703)) (node (lf 101717107957911) (lf 116553870278723) (lf 9445669804630327558180) (lf 101717107957911)) (node (lf 48933972287513) (lf 7084360459103108497438) (lf 48933972287513) (lf 48933972287513)) (node (lf 9445818464107209818288) (lf 1080987063388209224) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 846763051944411276) (lf 107214061027352) (lf 8707754992490189996044) (lf 846763051944411276)) (node (lf 4094009373) (lf 1080949679992307736) (lf 9002893910262034235440) (lf 4094009373)) (node (lf 14967038111) (lf 8264952087519248678956) (lf 14967038111) (lf 14967038111)) (node (lf 135256306679992) (lf 891797947766325260) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1908913) (lf 783715955963707422) (lf 8707601874500905631764) (lf 1908913)) (node (lf 97926681115943860034904130) (lf 12885426200) (lf 9445795916415010439224) (lf 97926681115943860034904130)) (node (lf 1892455) (lf 1080959575597318190) (lf 1892455) (lf 1892455)) (node (lf 141304224686305) (lf 1130537656955863062) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 11216124835161333678124) (lf 11677491246) (lf 7674728322658879438870) (lf 11216124835161333678124)) (node (lf 1513271052884082760) (lf 9371729701549977747484) (lf 9445795929609149972560) (lf 1513271052884082760)) (node (lf 130307497500845) (lf 105565330604086) (lf 130307497500845) (lf 130307497500845)) (node (lf 3391797) (lf 1062946279485440048) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p37297 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5676047917aab3707340af5599838e01caacbc8452b1a057aacac36b0b1a11241cc5593875a49caac8c3432b1f140408a55758dde49f20dbd5750fc106be0db81af05d9563644087deab17155c2d855898b361b94ac3c5490c5956162d894f11131560e142927cab03073c0af557f86d21594211838288db0dcc1c7446b88d612a4236557d882611a2abdc6890aee154aabcc425070551061b89440aaef09dcab95575904e228c2d642958b1a113c1cc429385260b6414a54e7826a539aab9c13704d155c609b827102c2542c2d9556f8c4e18b43b68748aadb04dc0e6815f00c655ae3ed87b191821ec2134c58700560582046c137011a034c1378161017e1f7445687b684cf09a41688266aad3134cab3c4f70a35559617b82f105e6340aab1c6d52995558604780aa8c1b134c28d46098c1a14e4304555f8efe147aaaec1ab2ab7235c3f4c8b70fd155662c285b0aaaf1b9c93f55558dce10faaa9c18703b155462bd8152aa9f10d425d428385aa0b3c27d811685030a0c14082ecaa9b2c34584829b1615552e19c828caa93154400b5547811e032aaa2c57307ca18321cbc36b072d54f63868628a87b0764384943c8fcb54f43f255438ae651da1cbc3970b69051e09a801b034e051aaa0c08f015d54fe98c931b0c624c5aa7dc2cd29f6233aa9ec8d311c151660789459097554ae053952aaa7704eca9cc5a302d554de3c4852087a70ccc1e95535857e0d8aa99c2d305b6148e10d83608a43148c24f8520aa6323a4412c2cd10622092a97c27b2a5b238c406c8c9101954ae26f8102872f2264a788396820b03bc0825529857e0d6a39fc73f06661892a93c4fb0a3554960bc86fe882b105434848b9919a22e2a91c73b0c45548609e818d002d547e1388160aa3b0ccc1ad551b838e189aa8cc5912a2f0dac1cb551586d600bc1cc55138fa222ee45688baaa2304ec2cf8552aa1f05e40de47f791821fdaa86c5af02be542e315889890b3220442c550991961fcaa83d4f110a954160c581e6aa0740941258f60aa0310aca7fc8d510bf232442f54fd8aa61c3c34684baa9f7237c40d54f9863e0d52a7bc2f70e3153d6261871687030da41c054f386d60e52a78c8cb107953be25384b907d553b609a814697af30545eb812115e51c6638387188e2f1c1c38b54eb8e0e0bf438c54e986d2156c1d88380a9cf092c2ae801f029153962ad83b30b61538e15394e18fae232c40a54df811e02b235ac50106861d2a352c6b50d4a154aa6dc3010bba1c7208ac0f102291ca6386833709f21ddc3a4859b0616135c39485c506c9123e27c94da87a7062c10481ec879b0f3424783d2a9bb1c2c26e86ab0e5550d626685d72869536e38687771db30cdc3a54e5d9db2398472e87511cbd3b66a6d8ed90eaa3b5aa6dc7590ebe3b6a3c9c4e10e510d9638587270e521a242b8855286c70d9416783628f2300343c98790a9b3172c1de54d78e1a1b2c3a484a90d215356a178882a8d30824a3454d386e6118c1d0c5a1074153461a0874ca99f18f42c085b2a99b15740a354cb867a1d1aa64c5810c7216caa57c6c70a5216c2004c009000252baa63c23b05d9531635986fea98708cc14754c18f9a205aa5fc8cb11311e563ca8873090952f604780cc8e9b1c343a64819915a2062a5dc371297304e400b54b7882612ea7a2c57307c60e427a1cf451e8612eaa5ac7cd113552ce2bd838c9073220441c47cd919a1f32a58c59729511f5604882ec84bf023c12f80ae8f331e643ea404181ea0102a57c55b0b6251ec1c154ad915a21caa55c373073952a61b9839ea94f16940f4549d86e65272a52c5750c0d528e00780c8a9431714311549f8e1a05ac2cf85a30e9952762d2839ea93704ec0b55499811e0322a4bc631261952560538016a927062c0f6549186e60e82a47c30704360d6aa46c3730b4a0e82a40c0ef2901522e09d85a502d5522618483608f5323043d4547f86160d82453c0ef28fd201e46088a68f431e8440354878e161ca241ac8cd1069219e46f8866a90b234c3f2486d91a22212435c88d10d91e6e3cd886aa90721b44468810a8f303bca3c548189c651fe1848104a8fb20e444087d280bb138c02e547989ca51e23a3c70d0e8d51ee41a88cd113551e618b8104a8ef171430248dd91ba1962a3ac80111922352a39c59b0c4551c60c581e8a8df150c2a48622a8db14dc29c862291bb237446f88b0916b51442ec88d70cb21e763ce88b4a8a30bfca28546ba85e233aa34c30706b50b06160827aa8cf04f409f82eca8cb062c0e15463877612eaa30c70b062a18043955443863a510aa2fd44906a951760a5830d0379516e17b82f31a51516604b81148fff234c3ff545786ea0ddc25d54338822115232ed4330cb951561b9859d073d514e2ec81aaa8a313442ec871ca89f08cca25544d85ee0bd4617544b83160c34176544991a220aaa23c10502020c3c057544583b20b2c13d5443846209eaa20c577071d50fe3e5862b91961f5a314c6290a8218aa448c8e906aa20be3d0882e8f1f1e3c4488534a87b1cdc47287ef916e1fba3f6c8df0fd950ee0478016a87303c408b5437882610faa1ac6590e3a50ce45988d191a62342a18c8e70f8722343e1542f91be2372a16c2b928570c141ad5429861a06fa02ec0ef00ba0c4c082479f8f3e1efa081c0ef0205) (ReplayFast.packedGroup 6 0x20f601094c8872317143014117822e49ccac1883d23a20e3c7cd808f10e215542ac85570ab649ec93b925f08720dc405683911e8a0f94a234871907a4744047838f24ce49cc1d688710913161424494bf2ab120f61c7926724e60eb4438811701b620f4ad995f724a114ae2b9852a907b04dc2c2836b2ab2226446587d7107a577c0b0544f8672513a3dfc7bf059a21ce446882290e348cc0b981170e87572c92841db848202ba0dcc8270fc1045e0ed838f24ce49cc1d6858506d606e408b91d108960e6442288810fbe2284439838f2bea55dcaba927e822f06e41c7926724e60eb408b858506d6023c3a18399107a232c438848508420af40575545894211920dcc1db071e499c93983ad0b0a0dac92881b923a2112cae488c48373499c939838f075a076c08b85851f36023caa292410912232c44c94e52ab257b4ac585b324be155493d92770c5e0dc40dc84391e8a511ca6f4489826e0dac3eb883d09120582aa2c38f03b605542d481f3030512261cc829584d6111c06641dba46605cc9339273022e494424491d103b60e3c2c2836b075a112c1cc88451102228409d9545299e5394aac801524f2497c14a859f2bfa49f2244d27324ce023c2448845110222840ed9545871e0eb42c294e52ab257b4ac594cf24be155493d927724f20dc421c85c5015e1a8ca884489871e0eb42c2836b07325654223927d05160332213c08f29be005c02c84e307760fba0edc1712481045e9339273022e45ec0ed927d0dde1bac93f927b084e1224439c17d248112261c783ad0b0a57d444f88ad10e6143c24441db871e0eb42249595107a232c4388485084e49ec37a81db24fd543609b81cf0c7a5432a68d50b0b5d121e27e94d0822f499c939925122f60e3c2c295452466045c8e8844b0119045e939838f0b0a45ec1d692512a8a48ccabc925f2b7a49f42d48183022e232c43888990b6257b42aa927b2b9a1084244850f2aad045e09b838f0b0a0dac3eb883d02c2057c1cc826b038e111c067811700f644aa08bc38f0b0a3e6c030848724f2045cac45545871e0eb48bd858506d6551493e85a32b5e47442258399108a220445081712bd64902ad7d17b2a8a49f42d1813b071e0eb42c2836b2a720a2c0b892412af2497caf58899119620f41cc84472b5e57441b886892af6187c372557980425394a3d94c8aa8b0e3c1d684492b2a20f44658871090a1084213842524f6510492f483faa1616c23c8c791107d2176469885ca9930da42ad957883730e3c0dc83e52a8a181c39085c524fe532493c55f78ab249f4375927aaa9f0dacafb55458372551221bc4372a9d57f61c785b12b16156493b927b2af6171493c94c92aad57ee09b81d502bd0e0e1b48382abf304dc0b048c5826e161c46241b18b9206c2acbc5852a2d121e09b848703aa565aa9cc13b051654e2a57c587026e05843f088271146231ca5755eb871e57ac2d955f788960e62afac6530b65560609b9580abe7161cacd55f1807612eaaf7c55b0b0218f42d755ed8ab25562af5c38f0c5e1924329863d24ee49fc93c95238b8a548aaf3c5c70975573e32485aeab471f8429a8827112d49d6015808c9a9f136c21f438f871e52c493a48a5ab9e4342222c8cd11490e3e93a818124ce49d40bf92750b7249042229273074a497c1b892750ade0e3c9288175246600bc2c88d4f24fa1124138951f0fc21f5c41388cb118e2054363868524f61bcc21c927f22f60d3c07082a89a9f494493a844524e60e9492f856f06e20e341c7924102ea48ccad191d109b61bb437495e7086a16fc1d2925f011e490493f834f24f60dc47ce8f9b2bd609ac06684610da612ec1dd83d707720f5400b862321a249dc391813d24f2069431b87150382353aaf5c02f2b3e1f5c46588152bd3038c15455e7a482494493f834f24f649cc8bd843f04ce093c254851906c6143c6e447ad91961eb2455c8c111555796a848200ab7f04dcadf55a3805e09bc06d95d50fae232c40a95a2915f184c3f08827115d578e3b984f90a3d206e46f881b0599578619b877506c1577658795dd167d566e09b959aabbf02ec1cc55dd867e0442aebc44b2bad576e2b585c50cbe181aaecc5490c4d575e1b585912b925756137959e888b49d4a58927503025752220c44109421112aead26702ea48cc928927302fe56f493e86ed01c64904928927f069e0d8c5bd55bd805e56f2ae9c307037957468bd925124f6099c1278b54ab07037c8bd4743888e1124ac180cc822f1d0c3a08116ab9f069493b55cd86e20e3aae5c0e324e55726ac68398ab8f137c08055c58a72189aae1c4b109561192ae0d25124820d345bd835b285a0c24579956101f245eaadfc15f04065426a8487d6ab630b4c0f347b591961ed2296c52d0a4a231613781608a570dc4ad842958a5614a4292844f052a09cc42288c50d8d56f6aca958d2a3f04dca8f46c984e209bc364927cab77170c2f055b98a8a56de2a38016ab6b09fc17655b386d609dc14a959f2b1b563442255b187ca0e32ad7d279090f1624a8b41db8a1e121a0d8c1db036200f40ca55ad8d96154a449c8cd112614d2462c881118922fe46588beab57001405f551f8b1e547aad4c5c50c0d569e2e28626ab4b197c2c98626ab470d3415455a18cbe189a364c46323a11b1636485310d89567e09b859102c1)) (q (ReplayFast.packedGroup 6 0x494632a864f251945f619c828e918301243d387ae8f9300143e4817102ea2304044927924a20a645c680dd22ee45f41a686551c52497c739527985322e34738927902520fec61480591cd149ee5ca927716f549e69398e7324ef1e1c1b14f9b809a005a460c7c902ea3d123e4cf9b0f922302939cb8d1c5204b473848c1800a23040718b8c8f933e6c00280890f92499e1d488c0a4bf1e2c1b148c1853223023e4d4ab247e48c489481cd004e1f22928c08f2a8e0334920c33b246713eca1c51d18f120d8a3fcc59329411f261a688df24d214ac28680e324da193c10187f30ff218ac3e4815b119204ba460d243225a0d344604f9b9f3645ee040822722572e347148127025a0a846148e711ba2449626c830f020943463b785209f3b13640804f9b82fe3d16a5588b500093b66033956b02bd22d645a926907564a02423c7430b2207340dcc8470372057a46fc8df24d20e8c93048df875e0ea492e48d3aa2e53c444c85b2919b449492280290c8e1614a8b924729e214ac44c923d0ab65562465d23f0caa49aa464c10904d6033a463cb851632047457e48c395fe04ac5c348c1a486060c91a88ad039a009c93485912b7e057c32787db0fbe4a0c3d8884500ce545c01a83a321a614ac93048b78de60d8a45ac3b5075249aa456c59729212296013956c9147161cab848978e0e50d244ac0ef288d223638388b49117161ca8648818aae573a43fc02f2bad21f609d949e90f70c04a29416b86e205aa296c02b0a5921e61b8957a90ef00bcaea4875826a5332439c70729b51ca6394848e8e3f1c1c38f4145826a05120a4c135029103ee07380fa86ff0da41bf438586d20e12438c29b28850436074810c82b704dc0ad439986d60e620afc13702bd057609b815c8e671c2439947398e121ce239ac7090e691cc63848730907b1c1ca28471b8e0e1c6a1cdc36b07351c76383871c8e6f1c2439b4831876620f2409c83110251f0641887c090c722344454857911a218a429c88d10a50036440800c908b220442247b391021eca3d5c8810f55214645b88508063232401848019192200240ec8d310391e5e4698796909b234c426481f91be207a404c8df101120fe45688c28f9322b43e448279182215a3d3c8cd0f4d14d644b85349047225429a449d90f61272410c87d0939207e43b849c903b21e424e42cd90460b323f0c81f05991e8e41082cc8f2f207416640318f4600c2006c79700191f5e2a486048f6f03bcae347938b3a52423a5c4d92a4d1d26017959e8e8b04e4aa844158e1e10520a3c563028d1d0e01795188e570dd4a6c47278e161e4a392c33328d11c8e3868ed8813303cc04c46918e1e1a420cac13d03291b2638687448d8b1c343a446b58e1a1d2a1dec375077903fe07780fe820303bc080410781de041a0a9c13902a50e2e1b8838a8b9f1c442e744838e161c9a22fc70b0e49107e3858722847f04fc11f43dd86ee107a089c0f1022504660788118822303c408843a18e161caa1c6c37107190e261b88388836304f40d8439f8e1a1ad21c7c37129650a262709460838b00a4017912282d70f741c6411785c20b6c1474005838a499c08b802f246604ec014912b000a01d41c78289073e023ca4c806b00de005c2a2816a873f43440e29267022e00bc919817324a205c40028f9b22f6037407c95c115e60b3c07f4289838a499c08b802f246605cc1c7817124a200a4895807521a2001414495cb2b810e3e0e292672b260e3a1cac58506d656141ca439d882611920e2c1c5073a05cc3a1439da46607141b98005073a0e7c22d845f0a8e14dc2ce927324f2038c928838f0b0e0dcc00283a122561b140e28373000a3e6c7ce838d08da136c25d83bb01be567400b41c5a93a0dcc002838f2466161c1ce839f08b6117c2a385370b3a49cc93c81c524a20e8489584830d8b497c1d99579056e45ec04794990a5301ac00b4483a4f20dcc1c785a91f363e74236838d02fa136c9208075097618f486883d524ee19f400581a516690e861c78587026e0dcc7cd8f9d004e07540af87e10fae209c46588a30fe6539492f846d071a136c0be84bb24820f5c1ea863d114a08020e2c38f246616a414c81c5004e0e8489541c5a4660dcc002839d0d920e3c1cf859d24f249cc29b844729a649f42c3951f295e1f843eb83b3104e232c92f88751146231c40a846d0d8e1b1415484210a521a14396872f068e120c2d6927b24fe141431781c48a4f0eccabc43a180f6060a134c5ad0a4e184a0e2c6ab0f19070634486e482c3161c09b883f02c1001600291d1038200b4a4e9266838321c4002400b83820b4c0e24005a3a248cc0058004818318c42d540bf893a0b34439887e801700ac08b800b04ee49f4046c5a12951002e015811724e60e841c7858702fa55cc92087e1104e228c46394a9071e16842ce927d24f218f436385290b5900168e892330056045c1b9838f0b0e4944134826f2ae61f643f087d70fba233441388cb115a1e9c43a88150f6e49cc06d83b305520a9c92f82410742023406080bf22f6022c002800b024a04742418421071611b405883bf0a7e012400b805521a10e861b983a084d349cc8e8811706e60e3c92880db10e248cc09b858704de09a43f0882710ea228ca7285b124be15542368421090a0e86223844d074249f2438d49d022d) (q (ReplayFast.packedGroup 6 0x6c045941100523d14a0e88df077e012c3d287ab0c561f4ca7685252b36527a7a2c55d10ea0eb43e3c7cd113655620e2d16d28221434a08816126720714a0e94b127be0ea493e949e838b50440b09339076a19540e242a382e64df2098c0b528224f7c235844b0752348a097d3fd28a62ca2045c08b244e504409893fd01b204ba098c08b244e4ed40a0941102c24ce404191150016068406c9443165104be9da9411075e022c9138161025e01d48b6810b0a1a3d12097c3f5276a050499c911500160fb40d083c31655022e9da941102c24ce4a5f911500ea020c8b693fd075e1434045937d069a038ca6487c7102e04c409780f70212109415191c0884b008c2b48425049620ec3cc814885475584a4c824104d60a8aa64c0230ad220d43e68425070605248e0842104825502045d3b528224ff41d7808b02e64b62045c1612672022c0c0941c82630d340718130a97f058499c80230ad250440d094ed0f9e1f4c3d48839288610941c18381238210841e194df27fa03dc03e8047006a45b2a21d443282110962128382a967092ca7394c1055552be01381cd0b0e56faa30c63d28c1527e0ba92d8a8f715a4a76947d0705510e1d983a5288551a6183835b10870b6c0e14795a4fe112c3ca8842a8c35154a115453876a0ea4a21d45328390586a08807b22da021c04093fd222a05fc0b8817d02ee089ca0e92d926fa4a441da80270b0e038c2ae801b28862dec0b0889b05361f340a45453a9624f7aa28c4e30205510e0bb92910aba16c2405c0230706052421081da8117161c04543f3901609ea1f6c3ed09460fca0dcc591005e073c0dc54418bf219f20f2c1e5251b167ca4d4529811e14a4aa344018802232276cced929e549fe016954ea4cf1a7c2a941b5836a00e62e48038a48b08cc130523784761052918c1930aa516ae44d85aaa45f10e41c4522d8a82180a8eac5cd007300e40ca51cfa8f616aa42cc8590f21473619a8360a2f71acc21d512fa48a2322894c4a90879448e21d80aea2370f04a744ed9a95a210a655d46f0dc93236169810484ff09fc06648c580562312045d1790caa022a5c8c0db04e611345b84859913253c43a1485586861404a1c48418ab616c23e2c5570c8e16ba201c835113653920e2c40310b216ca00cc019038900961a6927a803300940ba800500321f14012884110a9234e2ac85b09193007493f4855a91a473c014817111a5019632a85b2804b00640128064908f15941c1402580321f1401288c903022e4442a8847030248bc06b8b8c908f00a4423945324752e460c088ad246248fc92781cd1f2e473c08580d72bb923260bf802490832e3473780bb0172381ca308ca8804b00940e2c01900cb446c3e294ab2252019406c912c80cb446c5c8844b22590096a5587c50032019400288c9004a022408581c5171a210408891d7066a49ca420c183195602ec9468c8d246e48b415985850caa3264a8b812d28850196a5587c5003205f476c8841010201927a2cb9323ae2c3a032c06502220cec5c68e6f0176381a032cb0f195602ec03280d7245d01969468065006a433a76cc17d22f6473246fc56f071922d60e68ed88f8b001445a87c5224522d6a46817511691f163e28005295651023e2c005003252ac7a288df23aa5144933834d0216035c012912f246204bc13781cd0f8a18ac0ad51d5800a05fc45a51cb8612040a8e4c3350221215601488552391234e8ea88d3239523268e48027239e215642391ca9083210442a826f1191518619d81109193232442a8587004e57e43ef88450e86042c8e7545384de4a32a1ac2350131448e89188ad2869514692183a9247d511e11c8098a883060445a526f89aa0fac92cc4ab0a354956225844d24dd491641388368b6b0e341c58577087d16ce2da85250b65475e27d8112a25f1434934512788725102891d129075244b27a2d24f0752494a46fd1d30752473a466c3bb0081232e7cb8f990975232608591d490ab042c8e44841821647323e4c26f04e2475a3d8c8df00091006a3d87908117542c3c84065804e01943d887db2bf21d242c3926a803300143e494ab003205fc0ba8181247648bc893924f0b22009c0e6815f108e01a43ed83a30f62209c92680670ade00d41c690cd077e0f9492b864f080256fa00cc0050f923d1400c808b011107169359129246248fc465858722f218ac44c85af0f22155c92e852b24d9022ea558019011605cc8939255249e48ec01486550b0a545c42094f1104e22641ff85af0f220efc2aa838d2499022ea558183011621540e28505057e49ca42ad245245a16143a194f1113223342d9408ba4d644a4918923f1196161c01381cd038a01a409295be803352ac0be8171249e48bc946826b019a022c04780188803049420041c5838a44bc89491230caa510c3a141c59192100c42a862b29e207149358743246d07168bc9231038a565a8bcc0272be523264658655246e164403488c92519216642c88a08f23156c2d7401982fa05c4040822b0422449c92a9179245e433409b8027006a0064a2392590f26493c1b587910e85511e31d81d51afd510ea838402a86b44b41da912e80d3009c0e6815f2ad601a2946c7432b1a1d2293fc3c329d11a2638186890e0149f60148846837306e43a152798ab216d292fc5730719234e2c2865511a5) (ReplayFast.packedGroup 6 0x17cc2f38552ac7f0c8c39a55af8f0e56bab1ec2fd0d321c6a587cb0f19511156ac08454ac77184444b56398efa0d8ab1bc2232bc11dfe18a877eac6b102426a851aac67052c13056318c221cda027c04f002d58be25583eeac5b15ccae6562ba8be1c6a3d0c7a110c958a62eb962786aa512438e5625a90609eab11d57b0791588613d961faa5a1cd2b09c7852c251dce3b99612ac3b13e43b4851cac3708c4b0cc2fd28ea1c6a3bfc4d70efd58461899610ac2f13e428d4099882e02623bfc77f2bfd58563bf9613881a1482b08c4d92ae5583e19b84f906be1bac362465d8cba1c5ab06c14b04c5582e02b9478ac13015c07f56078a420b3620682ccac0b086c1b1560389ae567292cd25907dd580630888dc901f1fbc4074b0f961e2e32affc5f7290d57f63c38360abd72364ac6c8630a252c3e0908123161e39c4110958c97af1d3ca9a4b0f961e2f5c26c8e2aabbf0cdc3b8836091bb237439b4cab8b3632aa64cc331056a0d6a5ebcbd72ae62c3a5ebc30706262c3e5eb8c99024e04745874c9996f6046c64c55d9aab606a2ae3c7090d7e08c4ae355d786620ad41af55bf8616567aab5c33f2b7d0b36ab58e1b2bae3ab416683072bb2577c3c495c91d7d575e1668307044257ac76095d92bae1e0c75f55d7859a577caec822108120d8c1838e731d7e120ca4385fd08420e24747837b2b3a1bac75995d70d7e4ea2aefd5d909ae3afaaecc2cd060e0884ab595d9097a145c26984d906c60d8416d95df1c360a641838de90462310475682fd0d32028c12a880510021e7c46a80fb0e3e010c2e881c2abb31e2416683072ae657645d695f79982046c6205475a8ea0952afac2e1037d57ce1ad95ed85b606faaf5c3370eee0d82aefc2cd04421e24ad742cd8f120b32aeec0a90205576619a836100fe48caaebce731d5a11fc5d655d58bba314aad7c2bb06c50b3616682bb2b5d57462ee8d38ab9751ac38d47298d5a120a166d56b1c36102416684d70f060c2c24194870ae2181c2a5854d0e523b04166878306161024ab584d70906521c2b886070a92152c2a687291d1e1504ae583892b3a1b9475986bf1ce63ab4ae7c37b08e24ea2ae5c2cd06161e0c26b95c98d56120aae3d5310e71567e10a833306c1560e19981ec859b10241668e8eaa3313648e547c38d7e1cd23d1c7892b650de6118881a859b34e420483f51ce637a475f82f9099a17741668ead06f61a6438f88d710a20f34021954f2a310b36ab58e1b2b063b041948d391d7e17743838de905f208c4204860907ea134c1bc8309020a010c0428bad053a1e241b08333066a3654660818701d213d405b87e1059a1e8c40687c30fd209e408681cd03550de66f482f91c3608c462095190f12134c1bc959d89ee14721bcc0e709a6386c76083290bba13343838eb30d7e0094ad984a906f21a4c375871f06c6233c10a881b030e36521bcc43b087e0de404d959d0799560e69c840907ea13e43bb959f1ce63a3c62095191bd23afc2ee95832b663ab2ac1c37b2b82560c1e6482190420f22ae0c2f9098e011405180faab7f01bc91955b389a61472ad7c22706c5567e3bb833709b20c24082808506c15676ac180faab27089cac6c7892a69561603781ecab0721443de558190d6239aabdc85311b155e68af810b243155d61de84baaae7015c0825571837a55b60c78602a8570cc4156942aaad7089caabc2b523a155460b181e6aa9f136445355199a723a3c0228c40aa1b136408255078ad21f1a8b6d227049a45b2a79c023244e51f4abf54e98b22057aa6dc091047d53669ef82eca99b13fc08a54c98b0e157432a85ae908f13e436244298852211aa5fc5870b61527e2c394e4a8c3206c3f181aaa8a7150caec54438af65732405c5691015508e27f94388d171a2c11f541d90d21142a08c55d0f8d4ff601d872a832b065417653df8b9a06529dac55d0b0218f409787c6872f160431d8396a6fb15bc0b5482190a2208299cc5670f8d4b662239490a523162cac05227849a489a93dc5690701489e2b38148a39f0ee42e751c184660a428b6d4c1054d44561d5927c9e8b19541d585ae9393473c1c0449d804e12723e3c01b034253b23d2c021049605221cdc447073516ae015826f2bf1127601a88b4884f217c24e42ab869e0a920b0c34d055504c601183a70f8e0522045c49f08d10096012808b252250440b0933902de05e40bd92d926fa5074a308131076a4ff403e916d038b0d34a57413182c24ce4012808b252205eca0e9461282205e49be816f25b216cc44c862b22f245b403e94550cfa038c5ca402581164a44a08816126724f7c0988197038a50742c283ad02de05e496c937d084e45b403e93fd0caa038c0124427805e058499c959b039a1f6c151c7f7069a07f20e2c08b02f64a42098d3df01164a44a088161267205e40bd937d283a038c1a683ad16522dec93d86ff03ee15e459f8153066650b2097c7cd0b55022ea0881c500fa4ff4045807502c205040059339222a068415193df075214341b8813113923494913812f01be47042949569084e0e2a151c16128aa52c499c93fd2846190ca0e867d076a349a0e2c161267245b40e293fd0106445400d81a10f4a4f7ca58941d28c221d43e587cf0c561fdc8bc820525b20d3415147a5a2da07149fe8083222a00d40b093390342)))) (q (q (ReplayFast.packedGroup 6 0x228616a82e7038612e407984a701ea22844e58139028252ec826801707e25b3c4f181a52d925b1c0bd8f0a93c7129c25c83f105ce03bc16e8f0f215a05bc0f48fd1039e27ec02289409397228416a82e7038603cc25782dd094e03d47798a0b1e8656647ea81e90276005c1b889cb213a3e9c789863713be5b0478586771e3e1ad4a4389e913c61cbc38a8f1b0dd23c5a7d3c0ef127a03c44be83c71f4e103408f89da93973d0c4e54fd59e865b1407a80f100e603cc07a8f29027627527d3c37113be18dc8214f439e865b0c7874a0b9de6228416a82e7038612e407982dd094e03d41f88371002e04ec0f48f2d1e525b147a18a0b1e1d3d0e0d081a51f4d3ca679481d1039a3f52794c4b9095e129c25a8f291e83073c7a14f2d81ea03c40394ef391420b5417381c3097203cc16e84a701ea03c47ff8ef320063e2cb6981a707e20dc400b813b03d23ee4b6281d500e63cb2450c2d505ce070c25c80f3094e03d44508fff1de641347c581a72da63d041f856d39f16069c07980f52b320f1c7f38371002e14fc1c6504d9de63ffc25c80f3094e03d409c94bb002e0fc47f38373078e3fac53b83a702f63fe2545cfbf039a3cca505ceef1dca3bac0e681a32d89228645082d505ce070c82684b901e6129c07a96cf0346069477581392976005c1f88a0b213a2a2a505c1a501ea03cc0d18eeb2976129c25c83f11dde0b9c16e807d03ce3b9450581cd0bba27ea505c54b0a8a3bbc17382d505ba129c0f38ee50c4e0734334948714155b3e16a82e7038640faaccc0f301ea27344e78016a13b42741e283c11df5427678183c7206140fe07980f513a227564ea80169e830dc44e8801691430b5417381c301e603d478788a1002e04e47d381a113a1228616a82e7038641347e88f0f01ea03c41b88373207e417c00e8591005e22847d381a10ad253b47a087ca914322840bd909c9e8318acacd815f2b323d02450cfd106e6417c017859106e240fc1d3855b11422114a8b48a18b221f7c45091791e8a3d0403e9076a09b03cc07a813b002e413478796cf02de3e9ab67c1a11397272c0ba909c93970dcc82f8371139640fa826c4a709720dc41f883732d92068c2b189cf209a3bec77f80232d9e3c2c3248585074e5b460978874ad9f129c25c837107e2068c4e7904d1df60f0478182d50cce277c32685d72da23c7a826c1a306e20b54253801b078e0f1481896cf2076199c4ef864d0bae4134b68c9e30de60e82b67c1a306e60dc481685630c921614b66c8752d971f3444d85acad930dc4b6481a5139e0f1c0b78f92ad9305bc77556c185aa0b9c0e18f0f1de65b04b63cf131e1e155c16a82e703863bcc07982dd01ea3bbc0f481cf2d8a068c77581392976005c77d83731dfe00bc1d3888aad8b03cc07a89bd1372005ab60c0f301ea04ec00b83711df605bcb6096c383463baab60c3731dfe272e1d389ca8bcb17942f88552ad7f15cc2b8843aad7b1de418b84e52d5a521c34f86b6ad77137c01f803709760b5c08256b9818a005ab5bc19103d91ade2f785e30aa51a9e35386b70aa5031e19d84ff018e0452b5ac4eb09da396aad4c6632b515ace26f877b0d565ab2654c30f00865432587cca9161e04845c656b189921a6438f94ff2d555abe2e383bcad5b0c5c24156ab882211cc21756a983ee5a9e3089334961f2c3c714564d89ca5932b46c4e52d195a6e17981f52d355a9627283170ef2120ab51c4e5062e1de4a4356a18af2054ab4fc5bf0e015a761a081ef8da613f436241eb83de0b6c0f54873898257ac439569b830e06aab4cc16305255a5e30e9690ad2b0ce41088163022e07a2b49c4f90ede5a461a086b4ad1f0164a3c568d862e040ab45c31728f20f84393568980b20402b43c7552c4d5a1613c88090ff950c626b9430ad0708a493b560f8eee0c2c26b960f09055a061859486821b13d419786bf021959fe0fb81870bb601140d5482390462352b3ec6112cf70cbc27a8736acf313e428e5677866e1dac1af5675866608541ad56018bae54b61fd88dc8f830bfcae086990f82236cb2754318f06521a741c33106b539fe266871c9a4b061ca304c2d83ee58025cac68f29b52e4ea968738821b02f439c943102192c3e6548b0f2cda30b4b38874f0efa1e243b88b931cfe048c5ca4b9790361f8c0d44b93861234945948b9717262e6418084c30bb213bc19782bf0e3a233c113942f06b61cdc1998611167d349618481231a4a3a0474183010bb20cbc27a82bf044e0d6c1998d7d0c221cdc470948511a2594438e8043097a0412b39c2bb06bd30b66549593185959c61139534985b30b4579811f172530b608d8123185959be36a86c4acdb1e1cb35c22d2a6959a618495d6accf1e1caeb4247848e03eab32c4d32b39598e1e784950a25598604d80feacbf058c0f4565d85a60b3c168816303d21cec147565b8fd61e7c07d56598f02595e1148362acab15e42ba83a0a9030164a4042178666085c1b0449984aa1ff4402881b10ae1264217565387f6144ab28c18703ee06aab27c5dd099a1c7ab26c317290d591627c876f0a391f9e2668872858f0bccb22882b06aa0b1c16281ab04aa20043f35645a90a1ffcb22564b8d325862b24c5790dfd591e04d842cac8b06ac1658254ac871dec39456418ae256a2411c85f085d003600688228bcf) (ReplayFast.packedGroup 6 0x52a401a8911074e00a47d181751f0a164445a44b5943a0efc450812f1e363e4c49e807d00360b9c16e8f3313d21eac3e99411207605d40f38fbf039a5b121c0c0230ad20e04a834073825e03c4587807300fa3b9425788a11e36287416a82dd08163c5cad394a91e2612d40e881811dee0d6c1a68d6c80e722840978f1b05ce0b743c881ed03d201cc25c4791914204bc78d82e705ba01f4a2a81e7097305d425acefb1e160e9c77f4401896a10041d383b320ad12d6816903b075a40da200c40120b512be07980f5095e14f429f8016895f228409782e701e60b5407a84af002e152c25a867102f640a225ac4b501ea03cc25780170a960dcc450812f1e36287416a82dd097256a430386730f2205cc0b7835d119224f448881a11f463e3c7d983a7069e2932464cfe7138d1e4617380ef05ba07a403e8f2912825b1402289fa897303d407984af002e3c5c450812f1e36287417382d505ba065c0de816f097223247df879103d2255c82144b985ce0b7425c8fcd05ce0b740f490a112af073c50048c986e60b9c16e88c903d201f479489f7074e3f0c79b9063129f45e431e95091395232678b879185ce0b7425cc66300fa079cad344b581ea03cc25780170a960dcc450812f1e360b9c16a80f11df63bfc25c81bd02f612d225ccf1b1df603c43038671096b402478544af914204bc78d8a1d05ce0b5407782dd027204ec2a681bd0c0e56a433881e900fa3ca4b6289f5127e27e449e80451e160ecc7834401874a4222171c77d06c104be171812f080205d4839440185c604ec4d4812f2062156c78188a1129e171425c84a707d6287417380f305aa03d40b781bd000a1f1c3e6889b002e0dcc29e90510c0e0e9c2c2862f0f2104be171813b1352287407980f512ae05d40b7812f06e6005a097c12f20763e8c82d83c3003a06842b494ed07460e06a3e8380825f12e425784a7096a19544be812f1192100441d85850f325044465412fa05a3e4c2c294110aba04ba4bec3ab076240b24abc2e3027626a477d8a1d02ea05cc0b78f0b1dee3bac011855b076203cc07780f5002e0dcc77f858512fa3d124a7c2e3027626a450e80f301de253c0b9816f1332255c7758f0b1e263bec77b80230aba0ec4af7897d913620d43e683830292539c210824101623b9a4abca1d05c604ec4d4894f02de266416a82e7037a12e425383eb13aa25f449e83b112ad25f6171813b05aa0b9c0b781bd12f927567d1903b03420f0c69649999e0640c483d9073000a541c2c0863d0ab65b2a4bec0f301ea27524abc1a107863e8c7d5912f07fd253e0ba82e2927b25f477d483981425ac2171c83912ae28744a782d505ce06f4171903f28aa244625c84af094e12d477f81a1119520e617182e7129e24f450e88a105ba079c4cc89111e5229dc53c801b03423bbca0887cf0fa61ea441c8f2d11922a2a796c573071a0efc4f488591e6d3bbe79d81cd1f9929e67c281cd1e4929de2e295a4922328744cc82dd05ce079c17182d5129e06f4488854713720684a548f96922324f417184b901e6129c07a89a907d6244400b49a981e603d41b8801693330b8c42c8efe931f1d9424148599e2e52a2171c2e310b224f450e88a105ba0b9c0f3898f01e603d453c8016931f03cc07a8f17002e15344c795a11e5227f2171c93d12ae0b8c505898f87560ea484442e39142171416a82e7129e06f407980ef094e0b8c25a856b2bb6197ca7786052c5a0604355843f04c602aa4abc2e705ba3cb242cc2d505ce253c0de893d143a228425c84a706e214f42a583eb0c0e18bc4ab8efb1dde0e8c2c881b91e26576c42c8f0a92af0b54173894f037a12e4253837107d624f450e903f12ae25f60d08f92929f24f407a80f3297612e425383eb0272005c4888a1d01e2253c77d83a3161d25ae491896b023626a24a7c0f501e604e400b94bb12ae05e416a80ef05ba03c41ad9013069a263c4a7811b1f15255e1e183a314ed24461b980ef01e23bfc81683c312ae266408d8910927b03cc07a897d20a20dcca5c893c92fb03cc07a893d297640c4078900c927b3c0c50e82e701e60b5407780f501e206f400281a1209a005c4be893d023623ea826c0ef01e225e449c811b11f140a60de8606a01b05ec8399009874e2c3a801c7a700950ffe32183fe9fff1a7c2414ff58d3e1a427f7c1bd0c113fae0d08ce49e5b07a47964fe7869a0d4c8144fe1804e22d27ead43f25213f46a1f815e80e70b9c16e80f501e201cca5394a89f7319842cd95229f4f1714a884f51827204ec0c14a1d943a3fe47fa88a11ea2282a7c5c0ef01e223c447b811d120d3d461d983b51fce3fbc78dc5731e353d0e2c185b09e3f03cc07a854f2a913c6e1ed838c943b03d40798a1d002e0dc47f383731fd63fd41d28a0a943b3fd4450813b1f7204e47c582d505ce06f42a6856b01e603bc16e84a705c63c6c33886070c0a0f6c50e84830dee1ba435586ad1fc20a3c80680b104e23d441258a10943b3f9c09c8f8b05aa129c17184b50de61be4804843b1fc2098c211824d14393c6e09d8fb902723e2c16a82e7037a15342b582dd094e0b8c2df86070c0a53bcae686ab2012120c37c86ed1fc20a3c131900d049a09c45084f1781e603d4adc4f0f8a82182a779c6310b59282e0788b0e93d300d402549e38f9a1fd24e5c1d10401)) (q (ReplayFast.packedGroup 6 0x5c46b888eeeae271dc4362571185c23c5a93bc229056649da0f1c76d2be900f60f1803cae1f0c9430884f12b8d5c36147815503ad5c2e0a0953b0df95c2619486bf2a5e1f0ab83c20f06c55c1641288db0e315c0e11c82ec882b1a8420a570189a2028cb2556ff8d5e154ab7ec6cf06ee0dc421d472986221ca2b7dc31104ba0d7aabdc2f3035140fe30f903e8d730c4435c84dd07410f361e6957b0fcd5be6109878cadef0c14b3a4e9f8bba3a7a3d7c7cd0f5d01560c8805511995bd60ce8718ade71d546a656f1817602dc66856ef8ae2181239dca610eaa2b5a0f0c73b03c15bb609e813b03d15baeaad8718add34ba491d81a721b55b9eaad81ac82cb05940f547398d7e1ce20f0c1e1051d5b962a08604a96f030c00b505f8e1e417a4c7c3110d5a263a9efc4db296d097612e8f2c807b00f49ef555189ca03bcb2695510b8a0e7ab71c6ad0eca3cb2b70c4e10e4e17a4aa856df827204fc1314a9595222a5400b56dd8d66137cb6e566f867a59ba816c23320595b760549436adb713342eb871eadab16fc0c15461a936060a01cc03905d90f3e0d594610fd6126c42983ce9e075b5438e4159865a1fb4781400d82b2055c00656d98ee257d20ecc32d0c220762b6bc33528715b562458736ada70cdc3ba835cad9f16fc34156c981ce1efab63c6190e8d5b1620d846684bb0974b4642078316081aaa8c70b1dd60e7c280859b2aa15b0eaf6835cad830cd41af56bb8b3e1892b58c69304c55ab60c1866f06c508de20c86cd0d4608dab3bc2330519593e467963da85e1f0ab18c2e1037958be11986d5051d05460a88a4cac3b086ca16560da64a4c843189322aa7754ec0c155f58daa3baaaeec42326a5513e2788fcca01317cc804543388e650ca821c4df208505a611994e9289e1c3c0b455dbaa261a7243ec501068621f2a22c501073e3bac08a94390c1e1af405a80612889571617b871a8dc31b843a655b98d5a5a92ad6c16f03cd569618887792a9556862fb87791dcd05a6119944f06721c440b4559b8ba206aaaccc6b1029e099aab9c5f9001527ee1cf861513f55546a2b8364aa9717d43935549894212c41f85523827e08d2a8dc61d073d53be24f962ea9d71c440c782eca9d30c340a886b104c5534642983cc9e073c0c0eb54bb8bb2061c0d454b98b7e087ca53c14b030551f6468871c8233033408c547b89ce12eaa18c31f064231da93dd6b9022948c629b95c4a45f0b8416982e720e544be17082d304c542b60388016a13b0454a2c80cca11b2dcc71180b9192508de11b8690a113058c1474ad1959e2b442a9507b8bb234c2818c4cd09a230d2243c6d3090d081e10381be846b08d400b46df8dbe40c283bc0a5002d41cea33923105d941be190831d1925418e18f831d1ac5417e11b82ec900f201c3e7505b801e033282bceeb11420e7a828c50106861d32826c4c90bb21c72821c0a9020d40fe3108552a0771d7c75c50318dba154a792c4df1e4940b619d82eca053059c0c150138fd25a6a7c7c30f1f1d39fe2eb8e7e82d3154c3678169051d1b3e36786d90aa540361878102a0130c341068151031606fa30bc6170c36154a616c32d185923763ac88dc872f0eac1cb4fe781de5aea098c56902613d162c28f449f9b0cb4b184523866a148a77bc4eb1ded03062c080c093ef159c4fb483985fa20e27e1c02328f509fe04a827e9f7f009cacd4f1f89ea3c7a3e1c3290f853b9e1888ee69f67008c93d4fab805e53a27d1c4c92c7910a61859676804300842144f978602593a7c9c3132ae53e3e26f95dc9f17135cb0e4f85866a48ca79dd45f29d51a2e31b858903a2170c309425b84b61a2a79bc577245d3cce18594309e5b1394b564f2989f61472792c103020a00dca4a4f1f865e1cd278bc1632a951f0e27887c29e2713e419e86c487c708941f14f0b8eda0e7a783cf091e0e12ea781d42f0e6e1ccc24b827584ea206a77fc2db059e08740df4efb8f0251fa77bc46f28653bbe19c955091bb0c8c30881f911b93bae28083430d893b9e356845e9dcb50e45874a8b83da00dc00b4a4d861a293253cc30d057a052c526d5f52c19287627181048c0318043934a0b868218743a34a058da256b24fdc3430a020e7c36286192b590f8e02b831302960af4a2e82e104c20294a9043d587aa0f8c25d49f98ae23e9a345c0910d15202e41a87cd101503062ab80c093ef09440a44397805e0e5a4ead4d102bd216642c89cb941601cc78b80830a5652a44e5905720a20ebc81649cb939640dc1d4903093970e941d1906e938f016c30149a98b2200bc315951b02bd2666011856929d92606095812515cd25f608f8af08f4b15a43d24957838e057a4a0c123023630fa49ec11b17ed22862cd862690b324f44508859010e41da49ec859010641da42cc0f1161e216482f83a9211924464888c9d02362dfa488c127023a2c4a464c4d106061c7245ac9050236262a3c8c7e9105912e6a0889e3040112d60e795e5252112be13b8d60825f1b4c2324073914204bc50e82e705aa03bc16e80f1095e01cc0de814d0bf217b409c816f1e2e3c7c2a9807d096901ce25788a1025e287407980f500e604e40b780171e2e0b9c07782dd01e201f420584b58812079cad38f29140a250408f898080e712bc0978a1d01e201cc58784b5207e068403e8f251e2e) (q (ReplayFast.packedGroup 6 0x18ac3a447958dda1bc48ec94b126c616f49ba938102ea4abc2c880d90f294e0621095cca3b31bb437891d902fe4bc29a9c5912a29476637686f12fa21ba49c1935326ea1654aee937f02f6496c011957f106620ec31587990b7e05d495797e7270206e494893630056534c8ec57e78b8a26a4a2a9362abbb1bb437897e70dda1ba437893752bba4d4cbe88fc303465f9e0bd925aafa31bc4376935326ea1654be857e5a6c60e949a957e3a6aa0e949a357e1a73e0e949e457df849a068c0a2522ba6a64eec93292052fbe4ae28ecd22b23fa5f5c8ec57df81b609bc12682a6afbb1a7429885aaafb7192c327932aaf9b5f3498a57d9a5064dbca0797d78046489aa89d51302915f5612693a6afa70d0c08a55ddabba4e0abe8c3a529524d8a927d35126a61c549a6524da49a0e9492757cfa5820e9495c57cd8c9a4fc2be5c3092ee55f2625884a308755f1e2548518af8b0c14bcd835caf870014a01824d26d55f060438362af7f4a1c38a928aaf7b4b4c38a92cead870c1cb6157bb89a610ec254851caf7349c41d29264af6f0c2c22f527b866a49ea79dc2f103f6176479d57b58ef63cb2bd9c7830905579eb5f86030e22579ab95c2312e555ec6185878306c15a063be9680af3b1ab4bce575b83f60d52b9ec5f5239d5bb63be975aac5f0d043a351cf8ef25c722f4c5e9239d54c638481872a623f32411cfa30d32208aa5cc2b12c5d40c615e94b88bfb0c542fe49f7898640c2291c01f13ed10761838522847b08f420e42d585ce21642e882d503851226017848895175bb454555c78652571a134c58104d124de079973c91ef5ec449b812911ed5ec608f812311e15ebe5f28129163d05462b68150af5b1b6c23257ab86460c7c18e8d66af53449c1305787a59a44cc8b181cf22714b36966978725355e9e180871aaf4b04b44795785824a5e12a3ec2f728f95e8e27684ef09d6335abd0c5a50aa50f961f2978caf3f20ac1aa54918a6e5242bcec31107415e6e16c82cf04c55e5e09c9796af3313941d0551d860a5472821c30f208540b6078902c900f41dc08145df900e177abcbc13d037d5e5626084bf1c69587ea2183eca20b068c0d0910484fb0ca4b0f827c9d933b245c084771c993b2623e846f17052ee6bca8bb908ee3b22bcac47d08de2f02bc9d1f526e609dc9555791861e548c1328263027241dabc7c53f0a9a182a787c5371e1d2f56b5f860a93030b3c3a6497d930225f44c08b0d02522f524c0c12d130125f6091897caf1b15cc1c4578b8986130471e5789861e03bc11ad467046a0bb2966c1d1039a4b32bc3c1d52649287602c8a1caf0b048c4825783a1c6069c9215781a5ca4aac0e79370adff137c7c946a18d425bfab70c3432dc11f96b2887e51f995c7626e971caaf70c7c27a87590e1207ec17881871f9a238447494852eaa20bcabd824306a9590679696412c995dfe632811b16655df626e86a5090506be0d791ccaef73f34a358e7e99b7336c08d8c50aef351ac38e577784625d52b8fc56b0ae21bf2b78c3092e3d4236b78908caeeb15aca3b577389be0412bb8c2b702c6045c777576f8aea054abb6c3092bbd5dae3a281530aea0fa2b60c28705d93b5e18483371dad5366007823929b1566615e9598aaa30d0c077870d062e519caa8468f868657d40f780cc850f0a1c34741af9dd60c24b6083430a0204541428855073e03bc386868f05da00f40d780ff03de52f2b93c3372e4d17f62fe97698d52117ab70c0f10e1a519cb70468f812a1a3c11f576781ce03a45ef576589ba10eabb1c5710d75224644887c2aec30bdc14d8fa32ebf5124a7c5737ac9e20f293dc4ff24f51ce61948738ae0b0274b9b419b85f2066c12682432e095d760219478ae670c2c1989732aeb70c2cae4575985e20952ba8c2392ea1568e09b95a302b951d617b871c8e3f51d438f45e78d9a1b5c2f354fd8b4253f2babc0a12d555d560c382f90f2d473618491cc8e3f0bf438f57538a6e15d4a3055878a86561aba8c2b71e2d5d3e00780ae8a07140c25d425b815e5a3201cd64d1e5a0c5c38580ef066a5b04a3c968d06c20acc12d820f043600e2ba6c1750e015d2e46887192e9352143cb824903515cbe248871ca0f751dc2e2972e9daf0afc1af4e9f9d3e3a846a585db1dad3a7e74f85d720f53a7e74f8d488c030c5430056f1ade22eaa7ffc3151ffd05360a681bcae8f0c541765745829a002aba1c6d50e9909ee14e827aae830c1c10d95de86f30c941bc42538462094a20ec41d0d2154be19487390d7e02eca974b9386522e4c13e41c18e02070438146af887a10fc357838cae7f0cfc2a3854d0c465bb2ae7c6bf2b9d5cf6387823d05d95cee2a3854d0c455ce634c84c901425862b1cc2bf2c711ce627887389d070adc183821b1d055cde0508c48ae6b0bf473f473b8e762b4ab99c77d2e3d572626e95c8ae1b0b2c117970cae633af46c986111d715cbe29b8624ae5b0c1ca94572b81765c22b94c23905215c9e1838360ae4b1f2c3158faaae470c741918e26ad430adc14745fb89c217eaaf0d6a10305499e11495e08bf717ec354841e8dc30cf4370472789c21c9c24185e90bf6499ab90c3312e3f0acc1ae571d8d56107ab8dc7652be95c661148efaae2f20043f05715857e1df418596c083c3058c77781eb05c207825ebc22917ad) (ReplayFast.packedGroup 6 0x357489ac1c70c5935767e782710b1e05743ee883f25b21b1a440c1cf0b86568a3cacfcf04e20ba416f859d0f2921061b98fcf203e1c4417484b70e1e0bac25682df094a0b9409c857b29fa154c853828f0b3a09c43cac1e92146073c6ae40658e221c3c09c806506e61e542bd85530afe167444085b3299e19548578f1b20f91e561b987110e1e04e43ca85530afe167442094cf20891e562ba85790f2a161c7e98fd90c9249e23cac88111a642c2032c065226a45948a38795205e527c82c47958f2a16cc388870d0c5e188c2cd90492b7a40e28b2d0170f2a40528a8c5850b0e3f128a3cfc50f2a3f0289ac7110e1e04e41b8857b0aa615fc2cd913511023f4c2d98f1b0caa3f1a89ad147226a22042d9865522a256f48acd0611e36414a8a8c0251e36420289ad0271e86155c2d986552269451e82c802f203a220489890950caa228a032c065299e4192032c585299e22048578795208a3c6c032907ca26b408478d9018a263423c78d90709e733f2c7fb91791e7144662c88fbf287e2662887c30b2f65440640b8998a1e700bc29850d58aae06da869c1a329d9431686283a7075a43da862d0f5076643ea84cc1b722f1420e01381cd0a6141ae014959693ab068c869481793c608123dac75b2c7d1e562ad83a72ab11bc618480fe8acb108c2b2869c8a63161c4ea452d860e088c1b04461822a2c3a21ac31109ae590a1ebc3372e250f5627d833502290586186944b29d6189a087c2950dd21bb408783d502f605fc0ba92b925ba4b4c91c92a52f9e008c126922729a61f448f0881901b605821eac6ed0dd21bc414a810f07aa0f5c21a817f07aa4e7c981807d22a2073407193bb02f64994126846129624e42230cfab22621f7221ac6ed0dd20a5408786f107aa0f5c1d2843529a6496c9f2817b02fe159421191d9255e008c12692270f961f4431588bb0d3a14c47df807d22b110d6230817b0869118637686e9052a043c37883d507ae0e94a5893e4886b1bb43748295021e1bc41ea83d7074a108c21a91d9241a093429644358b2a52a21ebd3ab28324fc40bd817f25164cac01192270f9618ac1eb94d327aa16447df913c87af489c3e5862b244221dca5893d487ab0fd492d817b02fe05d445694d3088e0f541eb93ab28324a2c9959221004600ac91387cb0c564a44a2a941687af0ebc9dd92652456481440a826f0056036c3da95ab22d90f5695c83af25a5043e37690c5021e0f540ba92d287ab0f541d494b102ea4b021eac175258d043e86a90c506e216fc14a85bd0de21ba42ca86ed296205ec0bf88df2b9a108440b810f27e2500c00297c327924c7c3ca84350a5a485c83586cd0da6118421b83d507ae0ee49ff800b0aa6188c0d189dd0c6e5002296c0db0a5941aea5e826b01c64d8a3cad40327e246cc07093810a45043e37690c52962205c46f85bd2b9a136c0bf817b21aa0a54374810f28324f54945932b049a159c83587cb0c561d2443b826b24421e5421f9437082e03323cac795297941ae0a287c70346443c29594128f2b1bb4374941902f64a2c14a824d02fe10842df85bd0b2a1b343ca84612442035c2964795886a237c1b8843707aa0f5c1dc9413221e002c2a997db0f2a2772087d0c50dda52c446f85bd2b9a136c210817f02f643542df82950dd20ea49f2914724e209342b390830f961f4431588bb0d3a14c42d5920d021e11848359436821f0ea493893e5049a159c84187d11032043c8d580e102c1043e938824d0ace420cae68421021e41aa841c1450f8e068c880852b27c1043e3e587d10c5622ec34e85310b563efc9069159021e551a835d5cd086a49c440b843707aa0f5c9f0800b0c9e22e60d18d38902f420c83583a9213114b613782a7102a205c315852c902f205c40a88b90c565f7286ad0c506e20a542de86f10dd2165437682d70e1e1c4484d90bf210a154c1d4813902765b7c8368fb51fba22b4a69824d0db63e0c1378a10a18b52c49be82950dd21bb40ba817b02fe3c6c879911922024354874911721b209342b38591034605143e5862b1f7e01f486250f391be0efc78d817b02fe1bb40ba90f3254a48e496d801b0342051c3e787a913d201f489a50f391be0efc78d817b02fe0a5437690f322ca038c995516581c64f54a09928b0b22069c00d936b227b01f48b250f3a6fa3c6c0bd817f00160a5437886ed21e6006c949924b034a0d8c1a68b26a1e7237c1df8f1b02fe1bb4374829521e644f49f29427268616440d3936b00fa45ba89ed2270f9e1ea49c1933b034e01f4025803522794e0e126922727031f44898c81902c143ce46f83bf1e3605ec0bf86ed21e64a4c9258591034a4dac03e9130a6d73efc4f487a90fb54d8ea718748a4b7496c9e49391075e4f52957d32b26260e94981527d805e073c948950903fd496e92d93ab07464fc292dc39307525f828ecd7b92515466e02c83eca28f52c498950f3a96249c23cac1a702f64a2a14ac29523b21bc43769375296205ec0bf817526c6496c97892af075216449b58f1b26fa4dfc87981470f9618ac7df807d228d0a568ec86f10dd21bb49c185bd11be52c4ae693630f2a47f40bd817f02ea496c97892af0ace466c047927d21e61f1c3e5862b29e21d2414a9352a4fb52c49b1807524fa451a8cdc4db2706466c6a794370a46105c06687cb04d6))))) (q (q (q (ReplayFast.packedGroup 6 0xe941d4903d20ea097ea218f1b02d610fc0e186b30e89055e0ab901e82b7157c81e83a52115055e7e7905d0e921f7440c8ffb069a0aa4071908a806305ec0b78fcf005a41740bb8179203e3de443b826f0fba20647fd901f069a035c154402d82ee05ec7fd816f1f9e05e40168031039e515485140319f9e407c7bc826f05ca0b7c14682e928aa07a47fd901f05ae0b7c0ab402d805a05ec0b78fcf02f2407ca6990a704e20b9416f828f02ee3fec17482d7006207a40abc35b00cb0d346ad402d82ee05ec7fd816f1f9e073c01890a2804305ec010802d00ca4172016c02102f616cc3158179203e05bc7e781771ff600b47bc94f10e1a00bc7d5874926a64a440e3826b04be111cac490a280cb00840bd85b30c5605e480f816f1f9e05dc7fd802d1ef21c3c38680651e7a07340138fbf02b6547c2bf826b08c6429a032c17b02de05dc0bc80211ff621041b985b30c56407c7e7802d1ef21c4417484b705d612b416f84a5027200c40f490a300fa162c0e7815d00ca09c4a7e90a680cb428c81e908b1ff6129425985750af2427c852843b084618dc33e8d9e8063534c540402d8e221c3401585ab04de4a442bf815b226a428a010c5b30c5605e40bb816f0e220b7c38682e50f2a0084146802d0b0e00c438784ad0e1a12cc7b880651f0202347ba8467005e1b94948859b1ef901967bb84ad09661af413895bd08d205747ba81cf0f263df2018c02b0b5655dc0af92912046409c0e38880805b05bc01085b329e23dac01891511f8a00b4a8b4031804205bc7b581791f7a0b9416f828d02ee16cc3ca8065113e52b445f84ad096600c42d08fdb1f9611a45c8403182ae0dcc388870f0272157c2a98fc10af23f640188fdb04e61a14363844d1f9500c6387870d00621b920abc3730e221c3c38681390afe160c2af85531fb63f042bc86e51fb200c62238fcb0846036c242402182de05dc0bc85b30f2a019444d8835006215fc2c3802122a100c60b7817702f216cc3ca862b0e1e1c3401881572bf209ac12f850b0b42118e23186e48a1753c431592912bf209ac0af81c70e1e1c3428586e50b361d0c832450b8e221c3422383990a15097e13585b30c564a44a78817904be409c8118a81202e565480e434b824e30c212fc5b30c564a44a78817902ee0b5c16f951f21722a041ad9069069a4d4c22394bd1ec603745bd4157806205bc2d994f102ae545c7e2415782de05e47de803102ee16cc3ca8065113e52b444d88350f5a0b7c172813929a60a3c010853702ae3d3c12f8fc108da1084a5584471f960384242425f8a4e3f2a0abc59d1fae0dcca5e94992d720424019806b1e560744031402182de0dcc388870f094a12cc09c855f0aa63f042bc814f1fb200846bd8f4e806300c4a698031000205bc0bb81790b661e54032889b106a1c44386834b005e097c0ab81cf0a172204832415782ae0b5c16f835b0a0f0d346b4425f85d20b7c0f4859b0abe40bc2ad838320b21084418957f1eb2097c833434b82de05e40bb85b30f2a055c16b82df06b60d34283403182de05dc0bc85b30f2a019444f88190062055c16f82d706b60d341a5850796f6038c7e5434b805e41a413882a901c641620abd017005e3ef2018c2df02de05e405a817b02ee16cc3ca82d70e0a12b42528393102a234c0308a8100fa141c0ab83251f7a3b7c7ed80311f963f5c7e3826d11aa18f40e487e106960d6c28d870b0e1a38bc7188e2b1c5a1bfc397850b0cfa1c5e34985d10e2d141e16f82e903d201f40308393016a0b5c385870d0a0e3f1c7ed80311f963f5c32a88d51b0636046bf87012bfa1e1437f872f1ad235f4349850b2b892a060bc837302f61c4438781390b3a59242a9450780fa141c80c901d0caa35fc38087850a1a35f2283c27121021954840909505ae0b7c385870d28aa360c6c08d7f0cfa1c04afe87850dfe17443a78d691afa1a4c28394f528d61ed2469c4ad05be3b92419c59d0c5920560b7817905ca0b7c1478e068f2b0b7c1728fbb1fca1e54147900f04e2381a3cac62b1fca23147b794f10e86534c7f645b382f205dc0b7817b027222643ca8ffb1f763f9440a900f1fee161c469900b0e22527c7f485b32b1621e4800859b1e36401431d8ff0902b161c2d985b12b16156c8008fe90abe3c6c7fb8ff12b7a18ec7f6859d20091e5644c883302f205bc0bd8065203e3f3c3ca905d102a56f4845481582f605bc0bc889900ca3f3c419879520ba16440178139214e35740af87df108a4d4c2238a810b36157c81e912310292a067e781b92145205640a87110e1e129438686e50aa609ac84591470dce5bf485284231501451e80f90a9069e57a2891c17b02de05e444c8065207a3f3c419879520ba16440178d5d02be1f7c4229353088e429c38782df094a1c3417284b30a6e15e40a786e5214a0a340108f5d1af7023c8914d5d82f6429c0b78fcf0e221c340e381cf214622062cd862c8abf1c44387813906e215ec2a9437f8abe108c1e0837e8f2b05ec0b78fcf02f205dc38882e9096e0bac25682df094a12cc09c8373108240f43ca90a729fa15e4845843b214a108cabf801d1e1a01d40f38f3d039a35ea3cac17b02de05dc0bc8841207a0da41b98fcf203e1c4438782df0e1a0b9409c86bd0b1e09c414787950aa615542ba8579213e429434288812146) (ReplayFast.packedGroup 6 0x4ef403e808322aa43ec0f0c1e11f7d1f1e14c87c7038a055411596d48f8f0dcc1b89387038a49a401187c7277a0ec49e5817f03024c1c9ab834d1ed6195c9ea810f0de64f4c9e88271049a489ca6082a49ed70dcc9ab9307069a249c06e8a69234e59c43798f6b2f3650b240ad411010643ea3e3c37306e24e1c0e292690ad220549e5817f03024c1c9ab807d0106455487d834d039a06843e389e393c607f2824c27122d920561b98815010e4c1a40ac373038a49a403e808322aa43ec8bc81e1a87e50420e2c37306e24e1c2a58545002a05e40bd817726ae4f2c98383b10b0e4ef4824807d010607148aa90fb0c7a194c01a93cf27aa229408488150c46189c064833d03c141261b98371270e05ec9e583b1277a05dc983817926ae18bc0e2c07d038a455281bcf77010e4c84811c3a725ed406698a83a325ed1ec61b983710f613f1618396369f730dcc1b88f81074e43140d293a29f034a040d194049efb06848844f779eee4e4c1d393e69eef0eac1d193a09ed700541b883771ed602ba2a7c54b0a8a14f42a78ad10902249a2efc5610046068c2ef90d29eeb1aac7954f6b8876137c0554f4f860a5b4a795c37106ee5d92784c30b044e0cdc171412f89fa04ba779c6e708c93b7e19f94389c5f0dd41bb85150a2e12ea6b4c3711ad138b6a1f9226915f00bc0e788af252138ae1b98371270a0ecc9df925b0de6043c9e293c7049a159634285649b5308cc18696329b071db43474d8189a2588c4644d7d842a50aa6bdc21d0296002a097c37306ee04ba6b4d039206e515a6b0c851079135760ea8a009ab74ca422791e699c7440c00281a126292e46091811f15fd2a0663c8da9024a047c6ba948117f9231e2e285c903d9178629b85410c0d14be7df852f0bc1228e13881cf02b915962b380232a2615921f6c16f02ee4ad497b83ed21ee01d4041914d222a4e4a1f6c17725ee05e49a4816f256a0fb41d5939300fa45341a681cd22f252bc3ed87dd0c7a194c32487f710324e949d593a303fa15d47dc81972752054c138824105490fb6021816f256a00bc0bb92f702f24d245409393037219549d288a327522e447dc93a307da06942ab83c5118e347a5c8d34925ee0d349c993ab06c614842888e2a95031614041808700fa43dc97b914d006a05bc95a8b0f02122292463c21d25ee065c9c98f450caa22743fb8205069a05e49a448bf8aba16ba10bc309042d227e1f28f37020d210618085d909861c723d3c3091e490a9e07082a68057068400d87f50fe61e9c3e6862b0f8e14940af815d000e00ac1358047240603e4a4c91a287030f0c1c048338f5220dc1c248318ac6434a40ad209021645523a0c7410c450e0e01183828fc3135c88747c58b461bfa3cad27f1ee11e4e28d878c8e873fb480784491fed0306060906486ff1d0c1bf4269838e09a23a1c83511361f12201c4032afd1b6638882e905be1c3431186290b3e079a2d9c66d03bf1c4438681df2d7516ae73b86111ce515ee82c908b075644c22afc7110e1e0dccbd0450b8caa18ec80244638e1e1c342d1828b0dc9101e31e85ac84d31c44386883284bf167482e40658c6e12d2016c5571de500860b7817702f20084016806504be023413441b7836e40e41d8907084d30b9416f828d05d21c3c256870d09664544233815b0dca15ec1c6859b03d20aa41348fed1f8a3dd4832905904de18f40e783b51aca3584829840708ea358a134c3ad07563f2c7fb9091226209a431e90d4855340741d6901684d300bc43b8f6f25223df212fc065005a00840bc817702de05ec134915102b6097c82c9443202e3f147ba9069089a49d47ac84390dfd09a603284ad096611a4a5541b787660ed4819416b92fa231c0abc1570242046c60f41579946049c5ef406582d600840ab94d306e600b40bc817702de05ec388870f02721bfc2bc85530afe1674032826907663fdc848863d036d09a617482df03d20b9414790491f8240547f4904504e218f40e78d6480cb0ba416f81e905ca0a3c16b862f2bfa06dc1d990491f8240547f4904504e2073c03241b79f963fdc80e9095212240e413881cf0ab606dc0ae416b82de05e40ab94d3005a05dc2af857f0b3a05ac7e58ff7203a425484882710c7a073c0ae87db0c5622ac44c826882d70ba40bb816f02ae157c2ce80210af60e34236817929a600b40bd82d7076a118c78d816b03860aa2231c2e905be07a4172828f21023fc47e3901920fa09c431e81cf1aca5104154d4c502a5055e0bb816f02f20084016815702b6157c25684b30dae11920abc15705510e6e1cd83ab076240ba1cdd053074e40ca175c4ad05be01f4a1c42a985ca0b7c147915105d20b5c0ad857b04be405c7f68fc520d2416413883b520a63c6c0b5835b20c2070c780834d034a341a12fc3ad07563f2c7fb901d212a44c4017951f0aae19240db415782b6157c0ab8fed075a3fda0adc15b074e0eb481c415ba0b20ecc817415785d20b5c25284b30a6e166c0ab905907660ed436c902f20a652f412f415785d20b7c0f482d7074e0eb41d58fcb203a41c48489039039e3c6c0b5913106b6070c784834d034a338a018cf1b216100b6010817902ee05bc0bd901f1f9e3fec016905d005e1644018815704d609c4853815b0a6e166c85192910fbe21141cd94bd05d20b5c25284b32116)) (q (ReplayFast.packedGroup 6 0x1f34a83808322110f7e1018177021605d403392cb25a619341a7818102fe0dde1b185bf14d10d9e1018177021606040ba817b00ce0dc41b392b5255648d496592cf25a65ef42b0824d07be19343e885df117614cc34d4367840605dc085818102ea05fc03381c5005e164420087d925220d9c1bb8667282a547c9b84401830205ec1b887cd07be4a2c2df852487bf0f7c200856703460df40a2824d2691149694192532f7e19341a78add2f6e29a2200d3a32fae4dba1b3c1c50b22080c7df810b030216fc087836707db01f48a14367838a16441018fbf02ee042c0c08067069e0d9a1efd3a706fa503a1b3c07d2f8245843268a68840705dc085818102ea05ec0bf8067038a4b94921929b26564c8c01782030f9618aca8f932906c60d4437493270e2a09345378ee7142d080e085817f02f6490c0339323028e020c8714177821606040ba817b02fe07141b886f30dda05dc97b92e524864a6c9939329004600bc1514177821619dc37686f3030205d40bd817f00ce07141b881770b2200bc1b383770fb21f34101926126924e9c2b197de8407042c0bf8175030219dc37681c500ce05ec37981770b22080c01783770fb21f341b8836706fa01f4896437d834626621bbc54b0a8a4a440af81c706ee547c313978086ef152c2a2862728290d9e9d19283004a4dbca078023054738b4a8f4203838a019c085817f02f605d40c086770de61bb40bb859106e23efc3ec87cd04065f649d14203838a019c085817f02f605d40c086770de61bb40bb85911f7e1f6c45587d90f9a0dc434582030ac6068c0a281ff2faa4d22101c1c500ce042c0bf817b02ea060433b85450de61bb40bb85911f7e1f7441f854b24a64a1c9448271250a1a14361872d0c4507fe0d1911882ef0d9c1b892b5255648d496592cf25a204d42b480230346434c12686850b1a1f2c3e8878f11761a6c2e989df14f2288a085c067038a0dc403e82a30c5e05dc9d0915f280a15840ff86690cf2501c99085890b860744345810b040622a4964837d0f9a05bc869928083ff019c0bb940500fa457c1b893a1054618bc0e2940b06ee4b240419037220e06942c88fbf0fb61fdc0e6911903fe4a041a7817926d90dde1b893a102e605c40b7936d26424a041a78f81220105de151862f00fa019c0e283710b0a0e9c8a693a302ee0ddc95a817302e24d2497b83df0fee22ac34593a50cd24eac1a7820487bf0dc40e283a70546161403393a30aae18bc44e85ac86ef18bc1b8837725ee0734af28fbe86ef0dc4336821f04264e940ea89bc82ef07141d38371054601f48a68067274605dc93081a325ee05c43368213256a35749d241778aae1614317817702de4bdc84c92b485470dc403381c505460e9c9d18083010e40dc1f686491f72002c4ef42a386e2019c0e294050546501c5578637206d0a8e033940500fa457c1b893a1038a152c2a28627038e020c88382a3206e00740d283c7259216449b542a382e605c40b7936d26424a047c0899905461f3a101d4050b86042c30992c9115205bc2228f812b75042e2c488ae80cf020c101840b00ce0dd410183df06ee1744200873d0f5e12ec0e2854b0a8a005403e810b280e1d0431194090a0213f406592192af2113c4d2410b8406021c03e806706ea0f7c1bb85d108021cf43d784bb077e07142a58545002a0dc40bd817503021fec292810b2216435c8778a770e82188cbb8910d09fa033413887b3147514962a58545002a4b9494d932514ee1d043119771265213f406682711ab628ea085c0350a96151400a83710a4a48d49428591114a188c084810b09fa032c8e94525803606844f487ab0fa653b44cc852526d64ad23fdd14d2272458c861912d226629dca8381c72e49019e39e8203077e07141b8860f00fa021c204806702f605d40f587fb229a44e4861912d2266541c0178fd48ff7183c9668a0080cf07141b891072742457c81b801d005200d40e889171552019c09488c08f67443422790ca8f5f152c29e870b05ae0ba4010908b0c0a05fc0de473d840607141b885a9206e0f7c0e283a71ad2152c2a2801506e2102c3d793a50c46140439e84fd2756032c3299201135e2b3405c89268f5f18f45574203838a0dcc1b8807d102a18bc33886630ce640dc10183a7218a0fb49d2914d24c200a401a81d128221ebc0334203a20e501ca05915f06a600a401a81d100ce080c3d987fa88030dcc1b8840102fe216240ac371038a021c40b88f70a9614f430186072c1601f418a88f1037a44b4930818b074e2054940928b2a6605d41a989f3039a48d2478c1c5002a0dc40bc817b029602ac47883a707d923c69b69107236a03e406e88f091ef490c0bd9036902f152c29e8607010e180c18a8141037a0b6c2a5853d0c06181cb05807d102a54cc20792331222257240ac5d1010e21642a5853d0c061c2c717840e8f8f23dc4b541c58a9614f41b9801506e24e1c0e292bd02e605c40b7817526ae4c1c93493cb00460ec49de8817102a1f3c3d4807d01061f1c8aa90fb0ca6192401a81a113d24f549e68047077e03dc07c8603234e1c8479580ac902b0dcc40a481786e60dc49c381c5257a05d49e583b1277a05bc9348171260e05cc9ab862f0f8f020c87d834d0342205ca0841c586e60dc49c381c524d21f1c9ab817d03024c1c9e583b10b0e) (q (ReplayFast.packedGroup 6 0x71619a9422825f011c52b81c50a7a04bc03181e10ce206042a5834f0c0507161558307025e018c0f0817b030205fc1f081c4855714f4097806303c219c40c0854b06cd07860f08063025e06040bf801506e60dd41b883df02f60ddc039840105563fb498590df07da0df2155c40107be0ddc097817b0556018c0c0801506e611ecbe0877d01c623ec49685d924da068487f447b859a5f0433b854e8803011c155801501c6241a1f6d30b247e069c86f43df825e06040bf83df07ce0c1caf943e7808e295a1efc17b025d0aae097817b06e604bc0c0801506e20aac926437d878e08144e789db07e211ec26d89d686ef020c03142ab80c604bc0c0817f06e64b8415581e1008e05d44cc92a90f9e1fdc03e81fd039a45021b3c605069f1df4be042ab8a9614f41b98197034606849ad90ed0ce20f8430341e180c604bc0c0837306e24d140bf92f3008e005403e8083229243d4071817b02ea497495889070342073447d872511fd04be0318047002a078409742059c5e0d8a097c37306e2020c87a807d010e4bcc9c4854b0a8a04bc92e941103421f3c3fb820503fa18bc31e81c70c4e4e32097c37106e6452497993890a9615140bc816f025e4ac407181cd295e241c47f862f2ce21dc431181ea83c3018c02380150a7a0dcc1d9808700fa020c984915721fa078495f81cd055649ac0bc935901c6241c47f87252a3a054a155c1a113c6541a0f0c37321fa4c240b9816f26b249ac07181a1120e23ec18381c586b605de16d81bc80cf0ccca824063802a0dcc0318067074a0ecc1d793be80c7011c00a8063074a0ebc0bd87b102fe06041b883732fc6038c48383630e9e38aa031c37300c60dc40c09345270a011c00a850d01c6248ca9b890680c700541b9837100c60ea40c097e306e60dc492d80150a42143c071892280c70dc400a83a906e61be4bf180470de605ec0ba86ed27361ec4959939d049a00bc0bb4047838a005403183a9008e0784033837106e61be4bf1817f069a4bd2152c271049a4d8a0f0c01500c60eb402381c506e2021c04181e1054a1bcc1a680e30dda4bfc86e930102f605d491e929700364122152c34d25f10786043808300e601f400a8063075a011c0e2837103c206040b9903d25f2453c87c92b71c5e00d42c888a50242049449141e1810601f4043837306e204bc875913f25be05ec0ba86f3249a4a9c9a885911f7e50fc99c406386e2011c1b9806327120a94155934502fa05e40b992f324ba4ac42c3807d010645240f090f48557011c152837306e2021c1a692f280c7011c1b9837102fe060403192f2854b0dc40238373038a0054033817f25e61be4031c34d2689011e0238015075e0ecc1d2837302fe021c9df4047838a00541d283b3075e0dcc023806301060d34071930921be0074379817b02ea1bb4987923f253241249884063869a4c12023c015075e0ecc1d281c506e6011c9df86f926a9011e0418073008e00541d983a506e64b840c09308808f020c03e801507660e940e28373054a060487e9157003a00d40bc817324d64afc0d09507004e07343e587cf0f5a1ea4031811d008d0a96041807d07660e941b9837126b2405c87691410cee38bc379817b02ea1bb49af854f249a4aa49b0933903f2009c2c78fd082bf0d440af41c5802a0dcc0e2817d03020a9415583a507660d4c98442ab86e60dc415583ad06a64bca155c35325f10a961b882aa838b00541b98371038a0a941a692af02fe0aae15583a5075a4ec2155c37306e24e441d993da854b0dcc1b897e4840713ec0edc4d90a39071600a837306a204bc0bf81c506a64b820e2c12f02fe0dc41d2815f86a64b7a097c371025e0e941d6934a825f0dcc1b8935907664d12085d30907664bca033c37306e2019c9c483b52709019e1d683a9272900561b881c500ce3ddc2df81c506e2019c7bb8175025e4ad401793930302042c0bd87b102fe40641b9815f03b6496c32b8a6904061ba49d4951f29c20052101c371274e5f141268a22802b29a400a837104e20aac520824104960cc48d096f10155076e1b886f30dda4e9c9d4824d02ef547c13894e10549057e1b881c500ce3ddc0c0810b02fe0d3480c412f86e207140338f770302042c0bd87b102fe40640ba83730746008c961802f02ee4fa4101812f069e496c08786f327de0a8c9f6412f82ea4b0c011856902fe152c29e801506ce04bc0cb81f70c0a3eac7ba87d90f9a1e940a481db235904be2c8802f0a96151400a89990f9618ac948815f0e9221dc9f581c704d6483c312812f01990d9e2c8802f0a9615145348367133249f44ef87cb27d65d0431589570c490d9e2a5853d032e0684303860522060f9c3be830b2e66120c52086e904e24fba101c1c500ce0dc42df8f7682ef071403383711eee05d41d192c3005e0604085817b0f6205fc80c81a306fa1f2c3e7862b0fee547c9f7834d02ee18bc10241778ba21bb4be6840082174d241d1936480cf07141b88067021605ec0ba8181040605dc9a492ab26de494c0ff83ec82ef080c0bb810b030205ec0bf806706ce4a0c945864d069e0dda1b3c1c507be080c0bb806706e20d9c9d5941303fe44f21b3c20302ee042c0c0817b02fe019c1a78367034619342df840194d25b0c4ef4367840607141ef802f06ce042c033837127461ba4012951f0fb2) (ReplayFast.packedGroup 6 0x12942598f1908063c1a1cdc0211f5a0e0478a437f8caa00847ca837f03423bf40b98fc100423e542ae81b7210601d479a437f85d207cc16b802106fe06f432a839b208a05cc7e08075129e3cd21cdc6612a7a05cc7e080211f2a15740e39455205e0e6c879437f8caa0dfc1cd9455293a41140108f951f82073c4a784b91e6a01d477e437f83e60ba416f8d270cc205cc8228fc103d2073c672425f8b4200bc010825f06fe1bd42be437fa07a06dc00a903d00423e5482081a30ac640cc32a84a5096e0fa417481f305ae06fc388870f1a3e349c1e2867d1dfa544403a8fc121063cd212fc4a5096e0fa40f985a1005e00842d285610d8e15f43ee825f0c920dfc002874100465b321bfc25f00420ec42d58faf06fe3e8212fc01500420ba40f982d7037e1c443878fa520ea068c1e0864f1a3e34cc4e683a30cfa097c2a947dd802a129425b83e900420ba40f982d7037e1c44387857f0aa61f747d2907503460f044e647dd8276161c0db8fc7078229d2363c6f5005d16ae32485610046068cb6845a5a0f2427c1d886f5002a427c01087110e1e15f485885a50afe161c2a9813b1fa516960108fa90046100c84745a18df200ba2ccc1a51dd915b675b8d910c223aca1aec5ab1af105760108fad034642ba017c15d21520604017415d82ba41b40108fb50aba426c1d6835d2182141e224839486bb0574836909b005e0eb42c280211f6a157437585b1217e226c44c87cd29e2148c93f8f671f06023c24481731fb90bae0e78cee82bb057484d42a780ea3b9214bc1cf0971057604690c1095a0b7c17284b302ba413c1538f8308d21134a468fdd052e09dc70583b3115a42a2153c15d011a430415394b121510a9e0108fb5209e160c1d9852729ca3d9c44d8269811e202a0aec02f05d20b7ca5485370b4a165c2ce8fdd215242ec0ae83b5210a52ac236817d1e360e34b3290110cf607a417581cf0c7a2a020aec08d2952165c0108fb5215215748608f43113218ac44d87cd005e00847da81731fba05f4808917928223d2c03a8f22805f00bc7ee949d002a04ec84d80211f6a40ac462901105ae0b7c1ae871105d21c3c25684b320da057413482a708ca168c145855302ea1c0c2b88577215242d40df904f034604c4684829b1a1d0a9e84d906d02ba09a4231974c84d312b416f846082bb005409d87110e1e0eb41d290a9209e16642b78552805f426c81588c5005e3e0c0ae906d10ee21fc3ec87cd054d057600a8f83205609bc16f82e502aa0a34388870f02ba1684134810f0b7a28c42a9426982aa00840c1415d82aa008425684b308d222b40c1402f82aa40ac462901105ae0b7c1ae82e502ba1f7441f802f29a64304147858f04e21c0400a87110e1e22b42cb84470d8e1a1485f856d0aa60d34516402fa0562314808909b02ba1f7c42287dd10321f643e6815505ae0b7c1ae82e920da09a401790bb03d2073c28382a780423ed41d483ad074a4214854904f26fa3c6c7918147216909a60aa909b205600847da84ad05be0b9425990c1051e119413894bd1ece092c153402f805e1644808826904d60d34af442698b361c3c38686e5088e0e641d6810f21510576388870d02ba41b40178fab2522547c0e390bb110243020aed4d32182163c13888a302ba09a485d48c5810e40ac491817f21521c0446281711fb923160108fb50aba161c2d8889b11321f3431594e7118a3d9c7c1808f29a612248364923a10a05fc85483b52135247e0499459059e040a48bc2e105a6098225cc1a10971241e00a8051002d23fe00a8f9a91f7013405548c19d92230247bc0150aea3e9a478c8f111ee440c1e090f691ef0f141e3939291e34fa488483c3274523067278e5508e62e1245dc8bb179e04a458248bb823e048c57448af8316205a455c85f109d22a6037833f1113062c10581ec902f0cfcac2481587fa01cc7e647fb89fe1a2a3fbc4f90d911c8e28087228fb713b47e647d3866a14b23e8c05703791c8e3b587228f9f1d4c3f347cb841e177a3e3c2bb2ded1ed613f82ec8f670cb4a9847b18bb230b23d7c3370e8d1eb60d381a126311eae2ed8c2c8f4b1e04b35478f8f0e47323a4c0211f423e542118fae8e83008400281a31fe1195e17486568e7b132420880a11045085e3c382168e2b56e412d46c38e9e59c234dc55b00462722345c06f1dbd19c6bbc967a8cdb1daca3f4657804206fa033c20900cd184e3be95d68bbf0c241ad45d380de21522c6c7712ce1162642888888a9f14042a5c68f2fa50dd61a083748a8b0d0c0f742e386160b8a29ec5f52c9914ce1829266850b0cf428081151dd60a141b145258d5a1df47964373943a582c1b9447b80ae0222200c5f72d450f9e2fa96a287bf0c542fb845e86fb0c54aff4377845a56ba1bac61d03d90dce303964c86e30c5c0834205860a08121b3c4e32d110d3e17b962a855b0bf4a2f8fa28557137421e420584660ab413241fd866a59ca0f0c33d297104be27687b480e7535428940639e522c3a023c6bb0e0500ae6ad9306802b29f41b88015008e018c09783a5075a0f9c0f0808700fa020c7c28073055640f497c914f21f208140bc817324c64adc0d081cd005607f2155c06303c2021c1f3818123a1078600a81e10556248c23c8ac8855711d4240891e83c30f9cb3683e700c6103c03e94810f8e)))) (q (q (ReplayFast.packedGroup 6 0x12b416f84a508c2023cab088ff020906e60108fa5049a092c85291271eb905f600b8065806e3b92004c02f095a1294385870d010e08ac1138792800f16840038009037205f403e8ffb20ba00847d282e905ae12b416f84a50e161c3479e802901063c340de8105287206840ae840d0812182484f81731f9e079c0328629214506e60be80090b42001c03e8f3d28aa428ca4e8fcf01063fec2c5849d1e1904de295909e801305cc0dc8007005e002409b807d11a5057645d977f17e104dea2a80210dea1bbc0ae8083054e04dc78e8fdb05d63ec209bd455054e05740f982e905be07a401085830b5a226c09b87cd052e3e1a153c63d0c92424485783b31e36411209bc58305d207cc16b8021037a0574a2a889b11321f34315839704be0a9c09b941129da3c540009290826f04dc0108fad1f5e073c2e186851376224a1cbc2e903e60b5c01081bd0e221c2c339860506b314dca5442a780423ea4a0880831e2100260dc8173000e00bc00486f502ba056c8a883f500423c6c1538f9920c219242d6889b0f9a0d62153d15103e6008425b84ad094a12cc1d68fa1054e19242d6889b11321f3431594111e7201d4783438180423e840d182a7a262056a004c1b902e6001c01786f50dde057400488990c560a9c7ed917900fa3d1a153c0210012226c44c87cd054e3e641acd41101063c02153d4f10c5607cc153807d1e710a9e010844926a63e1c0418297a8223bc20dcc007005e05f40dc81731f7506e614b858703720d642d88899054e53c438894550cd23fb44d493530b361d0a153c1b9052e161c1ac85b111361f340aa82e905be1c3480281e9054e4004339835c86b3161c7fb83ad07663fb47f494551e364014800802d11361f34153c14701063bd214bc02102fa3e320dcc6f502b906260c485d52e5e206a003c2a7052e00bc2d0800702e606e41ac817d00423eec7f88f8d200a3cbc285855d03aa009c298435985be12b4230802100f63eec7f88f8d200a15741cb8fed161e005403594ab29520314adb42a7800e168415342978b42001c14b82a782fa3fea14bc00702fa0a9c7f841b983723fec7f88297054f0ed47fb429783723fec0108f8d0aba3eec2c386f50dde16c4805900f113622643e6862b0a4655dc7a98f6f011e1224a2a8fec837312b4252870b0e1a0d64335879282bb00842ae85591f5d0026a5f85b10b063f6a003c5a1005e1c4438581f3001206640ae85730a56497c30283bf0c5e19840dc8173096e12b425284b3000e3c3478283b51e0d001e010839b000e00141538fa4800f006c0d082971f9e073c25a8201000e400c3fa4297852e0e021cdc02121463eb47eb855d05d750442c396ca83731684004815d0a5600bc38881f303321c2c2b986050cc205cc17582e905be07a4317925f077e06e21bfd499055e55820dcc2d7095a0b7c2528ee5161e041403581b885d70084851907d1f5a3c547eb9411296a53220dcc015161e0b7c2568461004212dc25284b305d63e1c0e781b913ea232cb5c94aa85d70bac7e78f0d039e3faa175c55d0b024ed42d78ef11e0a22740e78827167e2fd4094840482bb00240ae82eb095a0b7ca1c81f3033201d412f8d2085d72c3c0aec02f0b4200240ae82bf002a1294256851b05ae0b7c25986ef056e119417594bd022a05ac50e8105009a0e341c5853f29290bae25284ad0a3612dc16b82df05d6040c1f7816b00ea50e2175c4a5096616d20aec15d03e6066417482df02e60dfc83a909f1f9e068c32794550cfa428c0f482ea86ff05cc1bf83819f8e0ed47e5437f82e607cc0cc82e905be0dfc0f3945503e619f41c08d95096e12b425284b3039a3d021c0c1f307010dfe0f982e905be515433e81e900ea0dfc1c0c50b0c9241e21bfc4b7094a0fbc12f8d3319de073c857907d078a3c520aec1f3033200840028fa502ba0a9e1da8fa082bb12cc25b8021095a12947d2837f11963ea42ab800524a207cc17482df02e63e1c8418f2728aa0a9c33e815d03d2073c6bf437f804200141d58fa90aae3d1444c94f120d63c9c153807504bd0a9e0108fa9000a12dc252807507de3bb41e28d1e84bf008412f85991f51097e0d181a11e21066601082e905ae06f42958656801316840049075207a066417481f305ae00840de84ad05be01d40dbc1b71dc906662d08009207a41d40cc81b7875e422a0cfc66120f506662d08009207a00847d2907504be00bc388870b036e428c32182a70332182c1df8fb3106e209c1ff41998b42422c0108fa50ad2008c7708705094a1c2c38684b30ae217c4b5f90a52afe108c41d8fc31cd639ec73e87990332067c3f38149119e092440d8329056e3822153d08b0e22129438584b30c0a5bbcb5f90a5084639e20dbd07500423e941c08f0d03e61984153400984be07cc01780210e221c2c00480052066008c1bf907d0b0218f41cd81b70d360efc305857120fe100c838439b804200148198023032e21d43e6889b036e57ba1bfc661054e008417484b705ae1294385839a8013097c0f9802f00420ba425b82d7094a1c2c1bf80090cc20a9c1cdc3eb1fdd0a9e03a86d880130ec4004839b095a0b7c1534009878216041d8855b00421bd43a4800902e6222c7c343c18b020ec432a8711095a0b7c38583810d3622fc1df889b0f9a26640cb860b0ae20a9c01184b7095a) (q (ReplayFast.packedGroup 6 0x425984b7004212b425288cb003e04dc018813b0e221c3c7d885a30aa615541ca401f8042111c224844b1f62118c7b44001802a001c09b800900ca00c409d80210e221c3c16b84ad0e1a0b94259855d000215dc893855304c215fc2d185b108ca226c3e6802f1bba37540a48167003e36dc35f8f62805f005409b855d000e0024018870f0e2204ec03280010aee154c89385a3026200bc283901704963d62017c1b9204d000600a8137000e0024032813b0b521c4438780010ae61f142a94001800e04dc2ae8009026200c42d4802f2042418485885852ab2093444d88990f9a53c437f814924fe00047bd8399088e118a017c01500420b9416b800704c604dc2ae8009026200c409d84ad05be00bc14882a70b0a556444d88990f9a53c40a3927f01823be47b8808f02f9030600a813b049a3c647bf808f11f6005a017c01500420b9416b800704c604dc2ae8009006204ec2d487110e1e1bfc2d18553005e051467b87cd0cae087c44d81df2ab20302017c0310e16376c0988065005e17742ec8dcf1bb20e1c3c28dd31bae11f45aa413180ca00c40048137000e008425b84ad094a12cc7d0901d0aba066482c955911361f34a738f5b224e424c1759227028a006c78381710a563fdc0d1908e80cb00c40048137000e00bc0329039293a00847d080230aba1c3c38590590262556412082eb113620d43e683831f66266421086bb0ae2423c0d1911b0bb617747fb82a920e1019600a8031001204ec09b8007005e12b416f8199036e15740ad9015205e1614aac889b11321f34a7894e724fe3d5c7b9808f02e2005c7f4941100ca3bf20adc15b202e16142ae95590a4e226c44c8f5504d253c43ca42a98cf23a120add4f30aba056c83382a911363d0c3739068855310941548f5882b71094a79855d0e1e1c2c09895590482226c41a838308420aa47b086e70d7605c42b8815a855312b416f826908c106de01081b702e23e320dbc0211f220b5c16f81f306b6038c1a68b7a83335274004415b9ebe3d4c7b185830b5500c60048137078200bc0038137001200c434980210ab2056c7d082eb293a16a482c8585075615ec83881990f9a226c2d6802d0c9242442d98ff6833341641d580211f4205141c0839a82b700c4349802105ca0b5c1318559075a0ed4a4e8f99036e414c78d906102b641942c0802d11361f340a281a302e23fb20adc0211f3216cc3348fed0332068c3248d00806304ec018901d055240941d9855f0aee4052018c13b072e0eb41da83b307fe0fa401884030abe45640ad44038aee15c48204031a0fe00c482343ff87660eb409d83ff0abe100c2bb9455216d100ea2a904487ff0054388870f02b6419c83285772a210fa61cb83ad00421604a4e815b20ce3e648938f59005a52d4a734397a1260e5c1e0d49d02b50e6e0b88ff6872f00540108fa10aba04ec2d487110e1e15dc893855f2a22154c7ad857b212215fca7386312d95002609b85a9000e00840048182836f0bac1d68290826f04dc0bf81b685d7407412690928523419c126901684bf097c1488cf90bae3402148c5dd0bb2378212fcde31a06176c6fc41b7826e001c017802105ae0b940db86f304c506de0178007026e097c37982d7094a12cc0db856f11be573421f8a1d2ac106de37686f3036e12cc252843b05220bac1cd83c1072e0d3480e43c1869a40921cdc34d20290e5e2118dd3074a52c41a6901685d700847c68ff72016403c2b28fe8852312cc252843b05be0b5c1ad8dc505be0b5c1ad8dbf0e1a373425682e5096652c42328dc708e2425435f8db502ea5a8212fc70b005e1bcc00381b705be0b5c1ad84ad094a1c3417284b30dda16fc14884690f1a146c1cb843b05d6097c6e68db51b7e371c6e286bf08e2425212fc25f07350bae25984ad08d20b9416f82911fca3dbc7fb82eb201d0e6e6f9802105d20b5c20481fb073606fc67e425f89661bcc252843b00420ba416b870d08120e6c0df83c10106097a1e0ccf319ee341467d95cf19f10e6e388870b0ad6180a1cbc40911bd06de12086f3054e0b5c25284b30dda06dc0479561015e287446f843a836f1c2c37982df05ae0d6c25684a50e1a12cc23488ad0b7e1e3428d8175096612b423482e505be0a441cb82d706b600840db839b1f423da47c39255069a1f2470041b7896612b423482e505be0a447b8807d036d0e6e25984ad08d209348498f7f1fb242f41a6826f089a38021cbc0211fca3e34126900a85d709cc2268db8854f00841538f911f5e093c7a642a7aa0609341288f5484bf008412f8f8d1dea069c80042978cde18120dcc0211f62092c7b141b785d20b7c0f390271e6240747f28fbd089a07342574137800e00240dc81371eba008417282d704c23fec80f82df06b60d3406e8b52826f06e47fd901f069a0b7c16b835b00423e9417484ad094a04dc0db808300fa3c340de8105287206845f48b270236316a0dbd03d1ff6407c1a682df05ae0d6c0108fa505d212dc2529075036e01d478681bd07d606841e18d10836f41d481e84ad05be06da09bcffb203e0d3416f82d706b600847d282e50332449c1318cf5054e068c09b41b980423e9480f8f51030609041258f5d037240f414b908b074a527482e42a79ff60d340108fa505d20b5c2528f0d037a04140d09561164e035c7bc429785ae) (ReplayFast.packedGroup 6 0x276456b89a7147a280c50f8ad301d213d411882fd2ce21d3c3c387b315a102c63ca8693000e0ccc1988337066a0c6c167877d2dda120c79684e10162276456b8a3d1406287c4b3976715762a443848231030e0be43df95c081631a4c3be8f2d0022001c167848309c2017c00996ed01620ccc1988337066a0c6c403880b1452291c4da8a0d153a25d456082f9046203a40c395c1008a028c3dd8ee91035202e4058983023e250a405c70905f2202c4ca899f130e25fc49995c10462061cb64480b823e048c4774807800e0cd44bc811f1271001e15f800705ae0d6a3efc2b91ea117a612789e113ba175c4e644a793c227643ae89dc800f04f409f800706160bb4253853110b1001e15f835b0612001c1b187890bd1001e003835a849f093c56d85db1531093e2ee85d9152d001e12782ef060a0c241b180070bb215342a3853f0aa21a6c4b6878915a204a42f34007944a3d442df897115b6039c3a7813b027e1e243b886ed15a62b8cb5084ed0fba08c43d98a09000e047c4d847dd9486176451f47cb80de079a2f4c93913b204a447c424f90b2519c1828309057e093a14bd25725d20684878424f86c6153429f80130272093c7a882970de602ac9bd925725d2465c2f482510342250c48090f1023604a403a89831f0a287a127cf5106c6153429f82970de6004c05587cb02720374480824b049e4a3a3e5c139236e1f2c07189008f97465c8df824d22fd1f2656985d913b11f1609e813f060e5e5c4e582ec8f4f1e9c096812912951e9e4b3812714c11e56ac9874392261e4c529812109b20f84b228743144a260cb08961305ee1d2c4df879514411d0e26c964505e21e9c3a18ab08f4f584c5554743ac2227443a1879587ea07ec3af8409150e2ad44cd88972ad618444fe47938f26244a2a5c76f0a951e4e4ac812714a51d2647c8929120214fc00985510d7602bc48c83670d322434bc785dd284d152e00984fb0a9519e63a4867915611d265358a650ea229c23a1c74b13351d0626a92588e4f153429f805d0626180cbcb47058c22176499a46df827604fc8be46d992e2176449c46cf8ba6189c1cf46c789a6591235bc31d063e27b2359c76f0a891a9635f827a8d430c8419189b48cf31d543af8ade87c31dec26b8679062e5934290810507c21decb26854d0a7e582cb0986068cf319e4350811b12251a8600980ab0d4219e40848a190ef6135c477895f01421a94ace8963019602e48ba46a18ef6135c355843f0d425f1a352c47f12a11a863bd86a10d491a9e10d81bc8d4b14fc355838d08811a86b8e86ab07b6110234dc5bf1ea119e63bd84d71e52266a337c77b2c0519ae23284670d7a02d4b1046578cae0a7414d89048caf240414f8a1284c3004c09f813904c6098435980ac8c2f03bc385831728cd001e003973e8be328942ec8a208bd326fc47c809d1271179e49285d912511796374828e84f708c413d45d58da21b2c0cc91ce8b9f178c2ea86b5093e12aca4382d30b9d175616782db290e128c2e745c386ca532a2dacbad07f62e6a1afc1ed054e079a172c02105d2195c0de866105c906c619a83d51f0a03c4385830b1e661e0cbd8835f03621ed22d9c707099220722d8c4fb08c516be0c985e88b5b0cfc03781108b571b44310962e8b4b07d4a7c45a18ede06ea2ccc4f70b0b1dec28e458380d600522b2c30909b254342b281028afb0baca1c457b857e1f2a2b4c41b018a11a22b2c3d5096e3e122aec18b0ab9157e0c58889041615760f3946511ee06f22acc4f90eee0cdc3624557aac210fa2aac4fd0d91154e27d8015022914c62e89680896713e426b86c509661ad20ddc4d92cf106ce0d981bb05d914a627c862884e709cc13792a28a4f47bc13891da8a47120c24f84a70d8a519c154450ba872141e16781048973135c27d8317020654349198115096f00dc00a44b5862a3ffc2fe94870bd60302259c59b290e171409844af8daa3c4a24ec5c50b3a0302244d5c9239e0b4416794d70e8e18640cc44858e1a0d0ca2c439d89ee0e72231c4d50812147a01dc5c700760ef200ac0152875118600a87a6884b005493d4423802a201a202c0152f21100e00a9522846b005411a43ff802a5e221f4c0152ef90f8e00a907687830054350439b802a52da1ccc0150bcd0e5e00a8726872b005481f4387802a41ca1c1c015245d0e0600a89fa82d300540b44365802a1b7a175c0151e490b9600a8a8a8553005450242a7802a3e9a148c01513f10a2e00a83e284d3005430b41df802a1b3a0dcc0152d7106de00a96bc8333005435b417d802a17920b8c0150d4d059e00a9494809f0054027415b802a14a20a3c0152a4104de00a86a4826300541b240c1802a154a00bc015002d0196a548541077900c627e86d30d9100be10c81ea80530374a59401f882213244114009943a05aa003c20f2df10006004949d002a04c40328031001204ec09b85a9000e008438884b70e1e12b425284b30002232c2c2801f005e090406085a30aa621e42aa82a72ab22264a78927f07323da401495390516023c79390ad2931030625984b7004212b425288cb003e3e44387870b0dfe15dc89386bb1e9a10840708ed9090900be0048131000212cc25b8021095a1294465801f000e04dc03280310b520b5c172802f0d7a11946ea97a90dfd00be00a80090262))) (q (ReplayFast.packedGroup 6 0x1ab409982730dbe2064064978f069a4dfc9ba91fd049e036447c4133af1e4cac978933b01c6093c47c40eb863a0c7c411881913d9003612f84df07c2001c3a1880b01d604cc0068901025a287a099c929025a2b4a075c54d0a7e3cb418b877907422874303400d8e260034003854d0a7e04e47a885bf0c0a03ac47c89250bce1b6432b40eb8a9a14fc302812d0542276456781fb0f924ba2006c707027604cc09c8299056e050c096812113b223b451e89a7063a08c440c883514060d540c388291056206c46880eb01da401c7db8f8903121a5c34a800c82871c1c09d81330272240c47c88eb12420c741188125098623cc40c88fd03ea061ca7c834f105220ac34b86951036234407580ed1f6e3e240c4800d8286003212fc0070e86004c12d825f05320adc25389291202240c47c892112320c7409282ad11e607d440c88fc894f04b450f8ad3157628f4235c2312e71097e009825b015e0f8400387430a9a14fc0088f510b7e0d9c30295cd04be1d240968a1f15062b4c54a8abb05420dec927425f8a9a14fc7a885bf0c0a001c3a18547002604e4376878d0872149c12f82730ba6032458794a908d6197212fd2e925da460c91d825104bd10e609d813f067a5a821f0c01307c21aac12d43e18d2614fc2a886bb094e3d4437986e907c214fc21c836707190f862a6853f1ea216fc30284df000e04ec09e83e1143a01648cd83f1059e01f4a5884ab03ce3b9413992ae87c3153429f8f510b7e181400387431076020c1f0483b8a9a14fc30284df0e8604ec09f81050f6e0b3c04d96a10a4e4dfc41d8e9e894f001c3a18299056e1bd437b853f107e020c02c838d2f1e1a0c1f0c3e1025a23e42f384a687c35e3c29f838d13b22b3c74f83e0907f14fc2a886bb0d261edc04d8aa5107704b449489011206130cb0d473f81e21cfa41ac9d903ea280a413c0b508a5208e190831d130d206609d813d067e1f2a405c2f105e626fa3efc4ed0e6d1efe38481870c2205623d9c7610eb62b8a39fc70d0686519a382d177218e069c8c6437189ca0dc232ec65d0db2249232ec13b0cba5e4c8fa8987017228e236cc90503f623e232ec48108f22b1232bd337248e093497445278cae149a2f8c9c311f20a7c4e04527942228b41508902894f24941f0c1fb26764bec98c93230ec61d7c1d78e8084e702c44dc89ef03f6281a058c0b1138607e44ee40b183ea07dc5324007827e04e400382cf01620aec13188b70fbd07260e482730a4e478a139c27704e64a520e4d2ef04e647ba058c1c90e26001c1998331066e15342a3853f0162270452389ed0f4a189451f87dd0c0a5aa2058c7a50be20f8407481c90e2602c4003833306620cdc18d87950e7e13d432e86d9137e129c4ec89dd05fa3f3426195ca8db31c140fb8a208cbb001c19986d9140517c61f080e9039202c4003833306620cdc18d854d0a8e1e5415f87a50c4a3d442d4873f0be226e45018a0713ea130c3a9865c8e7f2b5c56f8a2913ca1d7440545f18a9a14fc38986050f2a03a427a873f0e0a28842f896a68e0b08c4382473f9ea22774253861126821bcc99e470585fa1c1c2a685470a7e15440c39755104a238446d87050e7e2b423d2c2bf0d351cfe3a88fcc8e0b130c3a997a687c30724058800706660cdc19a8979136a25fc1f08795057e269c7a884c30ea616a42df89ab132219761fe85d90cb90f860fb966d1355072615f8007066a07244d8833312fe25e405889830662004c06488f307c207dcb2c89aa87c30cd41988987053a04ec15f92951ea2478c97682770dd24bba0e4c007066e07245718007066e0ccc50689e5030e28a417c80b107c20cdc1998a0d13ca07dc56f892f0246585456b43e1866e0cc4523892f053a02dc0098335019208c4074831b1eda206c3fe82550236026cb4689748393001c19981c914120ccc47e812307c2280a0e4c1c90e12001c198831b0f2a1e9407487052eee1cfa3d2c7951032287a0e4c4f500261e540e487a51252248449296ed023e1c5447747a58a9a151c29f855102462b4c3d28ad08e7f1cfc4ec4705904e28f20e4c8e10d863f32058c007066a02c43df81c91362048c49441c98f7e001c19b87050392048c49741c98e0a1efc00381c906661b6609188fc83931efc3a9870509de1b64261800706620cd418d80130f661cd4b3d882301920724413c1231205072617e813b04620724952827723e107260748707027604e40e781c92472478441280b711b623e40d1871c90471c1440c87be8f671c143df87b31033048c48047b391c22344383800706621ecc4e087cf1466240ca408129128d1ece47080e9000e0c6c11897550e7f048c47c4705800e0cd44cd46d98162001c1998337066a15342a3853f0f0e1cfc30286d912f226ac4da897f03ee1c1236cc0070f0e1d3c3df84c301620ccc19b84ef0f6627944df89b913ba0bf47e688e111a21c7473f89cd2902047c36c47b38a9a14fc05887870c0a151c003873f0f7e0ccc19b87b3145227ac2f896a914411ece07487870e9e001c1998331066e0c6c3d9880b86021c1c5238adf141a08c44208807830e53ea3d9c54d0a7e1e1c3028547000e1cfc19983310f6628fc3ee96a913d91ece27780e9000e1e1c3a7833313fa08c418087b315551efe0588795000e0ccc1988337066a15342a3853f0aa2) (q (ReplayFast.packedGroup 6 0x56e00382a88287001c134413d800e077a09dc007037104e600381b6826f001c0cc4133800e05f2098c00702e103ae0038166809f001c02740e5800e056a06ac007026d030600381308163001c0604017800e005a009c49f0229004607c90da801b035407091e2800f02c40088133001a004c0038793027a04e434e881904e614142a3869b05320af415b852702761cec0758a6b120a29c45098a2d09da08c42c0973914ba296427f8413295219aa009c793027a02c409c869d001a04cc00880070026039432b813b90825642072c5050f261cec0758793120a2924240932a80271e4c40c813d02721a74282800702761d3c0a180eb14d6270c4f789050e0e0c040c380130aa21e3434d8a4905320af415b86ef0902284c5168ff324864a6c99393290492094413b881b0f720392009c793103215342a380132b2210143b680cd0c4e06263699050827f0cb4a1e400d82660044058800d09b2001c3c9813f02721e54303830f04c61a6c39f81430452549a006c00700262984006874f0a9e1cea006c793027a04e434e800c826704cc058401181620044099c1c7041100460088793027a02c409c81330d3a15342a3853f049e13640c4860504be10241c685e929524bec9858b0f074a4c8a12fc0b10266093c26c9616849f02c4003825e802302c4099800704be1e4c09e81390d3a1c34003801109b2062441d8272826702c412780070f2604cc12f424f8162001c3c9813f027208241278877061e0af40a18262849f14fc2a6879301621c9c1048605000e19e400980eb1316270c5328a6b0bb24cec139824f067224140648a2d016e48a2114c0830451097e43f8878845314fc2a687930e4e08243028679081254342f482cf049e4cea104c79306e6185a0e3c013037f202c38a40078f26001c11487268267181c34d40b18f2602c412f8007094d02c605882750f2604ec09e8139000e0c1c0df86972d5a1e4c00383070d2e04cc32e83570412071c7e2888b0a9a151c0c080830c5a1a02099c793000e0c1c16f83610e9e0002058c7930162222c19a865d095a01d4b6b40b18f2620641f089ef0266152c3ca81450c0e098434d830d0cf202c443a88448a4f1adc29345518f26226c35088190aa1226e3c98a71065e0cb44c5881913dd224e27d84d7081a557a445c793027a04e4ae9800690ff21fc4d388792f0a04844904881861e28723c9c2270f2520ee1a0883a8bcf0c5c2f3479394a61e4c0098913025a2a943ca84d91f1e020444a41d9830e076243fd7852f4921e64c5978514c121de3ca878c90eb270c4a58045149d21164f789c314d6293c0c383010bba55743f347b386021f9c2ee95d88e771ecc39d426184c21e52420c0131b0520fe26195eb1f4520ee1ff87948f671ecc538875314d50f061e0883589be059ca1b48238d021714341407180e2005c1cd9750879b17741e6480b8d565a923eec3172f31141e0898111093e141a16ac0f3009e0b522eac75b0ea62e222afc33903161c2c18a855f009e03ccb81455f862a1c2c19c818b05aa531c2af44898eca175435584888fb70ce4170823b06bd1eb63d690e08e4f097c39341b3804206ca242c501090915ee199857a83fb0c140fe4581853a5caa016c58100591d0e0fb87428db7089436d47a58eae1f6a114c2290f49173e3b385ce8ad3197cbba44b989fe15a2257c61709710e0e16d838287b31dbc257403b87b200ea3e8c75d10811f261929444834f0be4ba4419b834e066a162c2c52e19056638481588f8b03a4abd47a781e653623b4c4f12b8d108e18784228e9315acba94743860252ea0b4c2b102d11ba67c7838a82a315ac0a846df845257f21c1c2e907050e063b683808db30cc477d45e78eca57222c1c3370ee207ba259d58f0b06215221ec41708790b963b484b284bf179c12f420980261b64acf833305ca082236cc93f11fa04a408d8a0312fe1e2c20e425f862a097c36c45e7862a179a36dc05b2ae51b6609e813f06e61b3e38597468d3b0c4c3e846978a9a14fc09e8139037a271cbcb4607857a1e521b9c69506e6129e253813286e70dcc167854d0a7e1394b058a1d0c0e050c1d042758d2e09d434e4373859e129c1b9869502651a76499812111dd1a5e45a894a826704cc3d389048d2b1df4b38465d8f8a001a32bc54d0a8e1b3a1b9c54d0a7e0dca2f8c29b04625d622f3c5f72f2d0a26356828884130ccc10487c48aa30c8c18f8a0c8a4f28b419289ee894f10d43ca443989ae549a202c6d508710f864ac812712250a56112808884eb049c08e88f284bf272cbcb424f827604f40f982732e7607a20cec4090e81062620695e2828b13ecb1a40eb801a001c07587430265050e37986f51ea104ce3d388ef02562482075c00d057a3d442df81430a9a14fc13083110c0a0bbc16782410276004c09c81330de61bb413394c3015a03ac210818925da4ba41aa8fdf24764a547f192ef0ace20a4342869d117a1e640a287dd033a09d20c4c54d0a7e1814003813b03124c8c012929f01c609c448141338a9a14fc13083110c0a0b3c003813b00264bc499d81892cee530c36d810f0196242409985b10f4d06262f887dd053e179a0a1c54d04c20b3c0038547027604f4139881903d2188c0b5834d0ede13e414a86c4801b001c0098011001a0af41878f51080a28742df86f30dd2) (ReplayFast.packedGroup 6 0x17a4434870710ba2b94219842a876f13cc0d884cb01ce1534210836f06d6583c2ac86bd08a212cc43487070a4e24aa111c1090cf206c2102c1b10446264c1db8204844706c4238899d040b018c55b854d03620dac1ea80b509960da41b785590d7a115c434885d085a027c48a40638a9a06c41b4836f0e12151c278806301ce132c302885b044614b42388773096610b421580b50d7e026c051869307aa262410289848a5b15340d8899307aa02d43b983b788e6242a111c109161e018c2a381b10996039c30288490c2e0da41b58471076d018e4ad806329021532031c7830a8e185c2a681b100c61e54111895504c2265c2af890e84471e0c2a384f10a9a06c41b4836f044603a4296884b109e219c42f854f09b209848e58993013611c4216454f8a9a06c41b7836b12a624d4238882707a914b63c986170a9a0da41b683c90796175c2ee80432a9e25bc49d87d31269088e3c1854709e21c243c986170a9a0da41b686050a9e212c1e483cb0ba21774021954f12de24ec1838223108614b23cac54d06d20db454d89732a9e098402189b3079603a4302884a80c7151c3c986170362135c3ca847100c51e562a687e10d263ccc2e884f103620da41b7836b06da10ac42d886110ce1814428845301d20f2405a83d5132d1e0e0d884c9098e1e4c2a68ab31512256cb4595368d4325ccb348a448c2f15343c483f50a4118161b7836d0e1213c440f41b18c0a185c0d88a730d8e296a302c1b115422adc27c87a289670dbc1b584b2836315340d887890c0a13ec13095b312c118162a381b10c0a1e241b7836b0d42264c4d089351f1e0c244c295d711ea262423c80bb06521a94a4184528d430cbc2a381b10c0a1e241b7836b122a2a844ad8a7b01720c2423c84531f1e575c4378a1b146a204c35245478a8e2a8a302c54709e213d44b28261134506c62a680e70e12151c3c18ab914fe246c35084f1023626841ea81b1016a18142f447838f1256cc27d899d023624523b9c70909e217a22bec4c7079622ac216454f86d20dbc1b684cd0f71153630b8a548a8f13dc2a384d90a3a1e2427b854709b2146c1fa851d0e9e1e5430b8a512c2210344e28a670bb615343bd8a6c8a9b0da41b684cd2c461f9a2a3c61714aa13dc3ca857d0ee615342c18a9f12ee151c3c18ae48a8f039c54283f906d20dbc1b687070bae151c18183c90e9e212c4289665103e235c561854f2db626dc34c81fd14551dce3b996070f161ddc57047738c2e299c3b98a728afb185c2be88192c26299a40cc57d0f12581a2bec4f70f2a153430b87ad14aa18bc39687090f2a13dc1b4836f06da2a2453d83f910320f24425881f09ea15f43c1c4d70f06147240cc5d10bae3ccc55947b98bae20823d6c0e712b5153625e851d0c2e15343c1894d099e29422a6c54d12e6133c54d479589ee135428e87938c2e1e2452a45e986de0dac2f4473f81ca045239dc4092ad1195e03580eb06cd185e48a86570c2d1c9e33f869f0285195e48a86570e9604844ce471589921764a3e88e08caf195c2048a888d6f000425d46a18d4211fc23c8ab88d43246c238891c8b0b135c2c2469b86d20dbc7d186978d32540232bc6572c262ab233cc471161d12ce259941c8cd7564484e905b0e55109e213842c8caf195c09089148c0f0da41b686068caf19ac4ad865728f2010c4ce84af067e0cec1a1961106d219e45428a0f13ce0fe42ed82f32ca253443f546798eb227fc51a89d303f2061c30885db05e659440ac87e28caf2acc1b4836d0bae1d7c26682f71cfe235c4288657079119ae09389148cbb135c28e465787f229ea2a3c36906da151a313c5db2ca1185e093895a8c0f0bdc26685d70ebe181a101c77b0405181eb118e7e8c0b13442658abe8bd312cc43484528b87235c42883d08a3f13ec26c851e8b671e0c26b8f288afb0da41b68ab3156e2a24556899d0ea2175c1308d8112b50d9610583648acb06ec4ad455f89e603a41b7836d08e616cc2af445986de0dac35f84588abf21a4246455389b2146a2a8ca550b062a8a2a7c4f5156d153626884cd12a9152e2eb88c88a8f175c6c0453f94a25a3c4a6452789e6048442e80e906d20dbc2598707157e29b4216811b013654644b9448d86de0dac05c845288671a4c3f044318862123421944b789be03ac22144b58bee1d9cb2644b386da0dbc40e43a189ae0e82253c25f191a010224ed1050f59122627d81c7022905462dc814b28520544526818f0d4602c21edc3db2f191186179975a884b03bc48f84ba884717443a7964c880b113422491f280a7005c05580af00a65dca1f4c31302090f8e118964a87c3582cb4785e12c990f0603781ea87371dbc3fb4399916222cca1788d11e050e5e8f991fb089247d21cac395072e2bcc0518b8e872f02740508c2a872b300c5aa809f1ba50526aed8148800f001c1e04381800e20d2038c00700e10dce003848886cb001c2af42d5800e0b521abc00709650bae00384b685cb001c2e142a9800e127213bc007096909d6003855284e7001c1724269800e15f2130c0070ac9097e00388fe84a3001c4834015800e0052127c00708c1092600384248453001c2114209800e0fa20efc00707c5071e003839a8373001c1cc41b7800e0e5a0ccc007072905f6003838082d3001c0b44171800e0d920b3c00705d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc3c01b41a791a21c1ca3a94f70922069a2b2c31f1b4d15763a987611cb508ee19b87712ce506cea3281bd0aba08ec0d9455f89da1d74b0041af8ee206ba02ac055002d156626b877b1e51122641e944908c100dea86833b091200dc9194551866e19b22a7c3310566177a12ec25d06c509ce18a8272835b174413181410359153604a80cc8a8f1d9caa845318b36569c77343b7862a18041c4978d0aee117a01cc039076e04a448a4527866a5c6222bc4dd01aa107a215c70b131e3b9c18886ad0942127c2f785e30a46056c16c86910d92186409b43d18b7e1c0a1e5c6d70d9a02c21b7c191038d0db62f095a686d70cf436e874c86d30114b2843578c2a173a175c33509fe0bac0e242df8f4217c2083c31300ae041a031c1c7022100e60318aa70072256a154c25f28f109a61a18356807300e41348aa308ea11dc485426980722454240847d1542048c134842b133909a60968a4a840b13fc20984df01de044ca1c850b02760b7caf840bf830e04fa01cc03912b60aa41db8205017e2452127c3132c11092627f8427022614c428540bf954602fc09184c306d20db4a40824f04921bc2127d48109860da41b6824f0493010c02b804d0492265c4bd85dd0b861f3a127c8a7133a137c3a981c500d6077c29340bf8ea6048c551872d017e0f2c096898d142a13fc18783e5143a294412781050946151a127c4c30086015c22b89c4817f02fc0968a5a817f1c24261875302462a8c38984ed0e5a018c1b4836f06d60db40968f8f131a285406387fb2dfe0bf451789f1138a0ca414e8231030e02fc84b903520aa406c3c6874529161bbc37c862f1f3e3f2411584b9210e3fcc213825f295e0684771420580722a8c15483b712b61534559853f09da1c24b46809b040a03a4091824f2dda246a102d479008613b4384836906da52044cb84c1040a0f443c089ad07f609a21e8d47900865a341b4836f06da3cb4b268f370ba2412c1e84205a8f2010cb46809b0e9e144479682050d5626822a6c3b714aa04b448a4547884e132ca1c813b05b6010229fc4ff038a0cd4a3c968d05d70bac08a4531809a04ea296c3370eea0f52154c95b00720aa455b85511566018c55381250a5a14c455186d3133a3bac3b68aac8a630fec303452d824a2674544876107ae2204293ca1b07962a8223dc22508f5114e3f381f52ebd10ae27f81b087cb106c06280a528690aa61548765156d0aa621582a92d1e2a7a154c0632aa2114c2988f2d2c9a0c5cae482a907ca51e2229c42b08a6160c52a445394be5204547442b862e1394031836906de0db41df85270a7e151cb268f2d2b921744349889f08a614b41548ac7157210ac56545478efa1d94539453f80c614fc3b28ad9025a24c229fc527077e0c5c27280632c9a3cb4ae485d10d26227c2969551055214c64d18125158d14b61df845300c60da41b7836d15b22b0c570842b88560fec6b0886085531a7c2b8836906d600c415493868a4f0efc031836906de0db4b51880b2d4a04e43bc85d108a61a4c296842b10c221441e48527158e141c56c452d9572141c561452787ee2a8c54285078c3200c2279c33505c50f4640f884b07a1114e0318453157a131c54944cb884e141a259c42b29fe3e5a22bc36906da17741e8885111ae1f9c3e7876114e5114e25f84c11519109e03580168797132434d424f86d20dbc1b684bf084d00e601c891481a30cec26f81112872030c255825f094e116201cc95b076e00e406884cb0172093c4ce426984d2144a127c0b5061202ec19a91c9022a127c12788a7146e0b2603b8c9884d316241e54039876e034409182c908a61d3c279899d00720b243a78123133a0cd422b84b30ea62afc3508f8f04d2289a259c30915ca1d7436f8ae088af1d3c0d7445381a20edc164812306d60dbc27584530f36221c43488d1109a0da41b6812d096651e402185270a7e13041e583fb08ae0f42293d4810a4e2a34a3c968d009a03aa293d479008613941b5836f09d6114c434884d06d20db4260853107a112ce1b4836d096626844d9898d09be130ca4096ff114e265c4bd80430bba0f42259c4eb0966296c5368f8f09865bfc50a8513138a0bf41fa87e70e3a29442e88a1d00b2195c16794ef287112ce550846d89be229c184952b04bd0f5e32b88548593048c4b082c9025a2532164c93508da149c4bb850106d60dbc275845310de204c3b896ed2db20f5c4b989490d7a1c1c25982c904f607f44a245278f5a1dca236c4c32dda25ca22cc0eb0f6d09a627883290d7e02ec22c829d046258920d8c309066a09a2068c3b703620da4068903503620344210844706d64154a48846c81a312fc278870906d20dbc30285e910b60342246c78703f9115e2e88a6700ae5a8c4e285dd14d906c60d8899d08ae2adc24684f3876e132e0968a54891b256c0d7c1fd035d115e1db8457156d0346068842c88af04b43b88a5488670c2419a86de87ab08b4a4443b780c62a9a111d59128f25a34175885483630484279848d0abe21a442e81b100c60da40918ad912d2298c56a968d0ed6026c7968693086106c62af80b901d2018c3b98123098e25a456a968f1525018e03181b1156d08161b4836f06da15f20d8c1b10f2615920d8c54700c608142798223076e06c405c8930836306c426580e70a9a0da41b7836b08a6) (ReplayFast.packedGroup 6 0x177c16d945c81170194361808b09da048c0ae84c100ca582c1c083fb0f4a184447288e70f3a218c479851308fa5bb4630408b89da048c0ae84c100ca0e041fd87a50c22238c47288e7101a1e7443188f30a2611f406c80e3011631a4630892f2dba0bf462c408b865a0c241108f9300ae5bfc64c86f1199a3244045892f0d7a0b021c0c12312d633020aec96b00ca05745d8806512d625b44b4815d00ca07140308335175a1e9447287ef03b20e04596496d82ba25b44b18ae692db047c0ae8b1292d305745d884ed175a2ebc57b8303125d057634a815c87030884171415d82ba04a44b68c4512d231046218bed07f618441c0496d866a0c1c110835b057631142768c411886301c2afc2fd125d057609181290a0a2f845f28be307f6175c3ab84ed065a1e94308892f0abe0e0447082ef128607cc0ae88d1285a052c15c94f505b25ac24b5d66d00c925a63a98c4292cf047c58049659606047c58f4963823e2bda4b0cce1199e322c2358c9680e713b4039873092bf25746d9875d1b6125763a987571b5d256e2ed95d492b30c24b33495787f631024aac3f71719254e19687092eed25461108c98929f14b45ed494d80865f2a4a5d54101fd252667087e718d5251e19a8945857e177a4a1c30305fa2f4a49fcb350fce2f2249dc5d70bb62cda49cc5d70bb631a249ac227285921fe15d887e9267048c63d49318ec61d84752492f8ea25dea244c75f0911054615e8150923f1d7c48f488b8c9e222a43ac76710e91dce3b2877283b307dc0ec473d88e61cf2190c329064121364268e5c88571d9421545078eda141a11dc30504751f261a187c88a471d94291419b8e0e066a352c75f1e750c8605d86a484930c7c191832118f501961248065125b04b4495c125162509260328249025a2e6a486c041002d09260328249025604b457b892b098224345a1492b8e9e1d6c3b085451d850926032812b025a092457b406580ca38cc494c3f71c51249e3f38b26924b2dec0948c1482630c4409884829247391c1fd8e3292431d6c5d8491f8bae51d2489c21d122524760b7800a923706340c783bc9233130425f8b9c922b07d459a491385b61a72485c09f1b8923ce2ed88f29213176c46e406580ca04940968b1300ca04b45a18065025a2e6c032812d121209244858879121b13fc5d7890d040a01ac0b382cf121f04ec08a490d87ca031c4868b6d05362d62486c45316da2d645d38b2d0d3208c418980572cc25862485c74f0eb61d842a28bcc849313fc385824892130194483c12d120b04ac57b45a591ba2bfa265c2f30b4911a627f8413040a3f9c03c845888a70bdc2294381860207dc44b4295809e0a52032c8fb11ee11a4265874f16fe019406383e5120501963a784ff01de104c26f80010976081403580651de60e02481ce491c8237fc2358dc2899738cc23488f70a8a2dfc26585451c9613b448196ff0a0a39246899273090221ca481c3e509da39247208dc3120311f441f44cb88d21eb21f2c4ff07ca132c02684270276044a47fc7070d320a7411880a10931132e27f83e5099604ec21384a291fb013c0e1446988d223ee5bf88f982463272234c70b09fe23dc124c4e528f223bc02682490276109420d803b0fba1b9c23448f796fe23d60948c1891e707dc32c48ef89fe1c2cb2684e528f200ec212824891db048c64d48eb9c761d5c71f48d38c22391a251d43905b6128c28548cb8dea5782462c2370d6202c245fc6ef2b8522f60a381bc8c4b17142c9865f0c4922d618388b4916f05e445ad53303790aae20982aa8dc313f437048ab974a048c65c48a3831a0102381cb61024632222bcc7010af21c0a44fc7531d49227629b922c913754fc44593f30c7a4fea445c6370c924fd23eac0f30fa9221eab8800a90ff052c897945c90f3130c2608ba28d131a04411862c808f1a2402340d3a3124b9406991e68af315e41e5408ba932022a43bce3d0ea638fa3d6c7ad1c9521d62838357016121be3b0875b1d85213642687630eb61d8476e48698ec23afa42ece47109f1d5c725484d909a1d4c3ab8e62909b39943ae8e669097104c8bd4555882613f4369876d0aaa515423248498eda1512422c7650a8917fe9fc863127fd172ea4e92c28943051c0e1403f8b9600fc1de408b8942022a2f6c5ff0bda02c2420c6e70dde099241dc13b028e010241ac83516f20a6c5b24835853e0a846de44a389460102413d49d28aa51c2146c23905192086007841b2ae90dc60578370903f07ac6b6481d831608340de48198c3a121a3ebc1bd001615acab647cf8f9e2f2c3ae8bcc8f9f1d4c3ab8bc88f731e945d6446b853a11aa3d6c7531c911e663d283fb00e500e63cc80388a0700ec28147a182e2282a3cacec70eae3b2a3c9cbc308fa3b2a0cac00f012206523c1c3152b911dce2fe815a8dbf056cb1746a18d42395c3ab8e5a8dbb1d942fe839f0dba3baa13bc7650bfa09dc7ff81990da258ba36ec6cb03311a36346809707b91b5e3b18eb28d431d8c3ad8ed28d37168c372467989aa5912336c53b0fad0566308818702b2233a30bc4c9099a3a522b2c3230ac9181e6428699198d1816aad887a827f184409f46018bae176469745e98b9642722e7c5bf0df914d638794c6807300e429a45c386660c1c0c595b50e49162604e809f1bd915f6180904c806f)) (q (ReplayFast.packedGroup 6 0x26342968cd30bb60fec1408cd50fce235446c885f09261204587449390c6130428985df0926010c37897cb0136331c303842e850314b4184833701de1c343b5964d2d1a51e4adf842907c2569c0da87af05da0a045ca430b8686564442a80f10e1a0c2c3918429007a1ed22c4c589181202846234703856a1b54b4f45c38e06170c0d988f5061a048c02b80ff04d232722e1c703024623d40d980652dfe582c2e18c7f1942327c39e8ca68e075d040d9461387f657acb9a45eb824604a4260898d17c22f8c275847707f657ac4a145c9ab22215407280fe8a470c3438687650d5a3b9c2fe85eb0a45170e02b83132b225bfc4a544ad860e577a252c30704421dc4b9041b3825a06ca22ac4e50e160c3c22a43e980de1a2c2d6849f0956030c2538228828f015c18983e901fe1294052814720590636119833b01e21b3c0c6830d29d6170a22ad5b90d5a1154bce426585c20b4c1324455a05a0ac42e494a5225d0dbe44288d1130501c615b821300e23bbc1b7971085835504b9480ae85531afc22a42078616184a0d9c929040e06cc7258065055212b44cc8eb70af613ac23b8ec1058251e40218d3d0bb636640ae82f90a4a37aa256c30912a23adc27584771d82184c160c3fb1a7a21cc76142a980ca15ecbd184c1095a0fec15484770a26221446894851266048c160870318d651e42ed818703ee010c0d582f90a4a322a160d60b05811c0e09189488553048c66b41b3840e24a4260806509da1c0c0d982a907f6390c23b8513110650bc4bf42a99c36395c3e186bf0b0202ec4718dcb0f363e3ca198e5083671c0c27682071252130403288f91246391c72184770a26220c442942f11a21e946b6806f0b5a06cc06182a913051c0e2768207125213040328123132e1c0c19a898907f6266447284770a26220ca1787a50f86357c685821510e60b8c70e48e580ca081c4cb892902461c0c2bd899913120fec27684c10ada266c47088e511ce23443ce88630a2611f469a87e711e626446d2499b8f4a36424ccc33500ae3e4c378849f297a04524c4ce1b1d661f0c35f85810176238c3cd8ef71d5a3e3c6f4470389da1304032870307f6266423b8513110650bc3d289889333019438189990af631d24ccc3fb09da13043d2861111ca239c3ce886311e6144c631847d2dfe331a381ce1b19a61f0c35f85810176238c381879b1f1e3bdc66549978a9e081a4cac06f130d26263e1857b18dd153e113854e92a30c244a845c3856253a409e81c7238112b60918cde840f081c0948c44840f05b4429892911ea11dc27584c10252081c62083fb0a26220ca178988840f13ac07884c118820fec2898883110a50bc46887a517ee085434585ad095a170c5f687e7040d264e82d840f01150f4e3e18d5e840f5ccc621416d80ca04a461e406780de0c1c39283d300ce51bca3682a702da081a4a1c9431cfd2646b768d9a931f085464c498d8252048c5ee4929acda392c032966d131a390c4c7892900de1a2c2d68987093e3e4c4bd899292530194b36898d1c86263c49489912b7237fc2c08dc2932326444c9c9832c9e37fa4c8c31300ae5bfc7c980ff093e261403581df12052616a5e8112925326344c780ef067624a438583170272582c4c24929931e2634032966d1c8611dcb5a89911a26392449488729323261c035833b0626015cb7f8f9301fe127c0ef95410229261e19d94390222127c4c3498facda23e24c6d66d11e9262e6f5873d1d5d26263e18c10930f0344061825f112925ee18b897a930b06fcb4685410329260e72487e71a2525fe3e18dfe92f71de4adc95c92a825a324bcd05f02851b6611686d892ef0bcc1788cf892eb1df439449738fa234b2436c86d0fa125c63ad8ec092df25bc3b18757171525be5e5875b170d25b63a78545109925ae2ed8e62920313b47254065920213fc3458064920325ac4808b1292d704944808b7f00ca24042bd896292d304945bf441988323fd2105c95d0ec231520b2c2130c3605920b4cc670bba3372029c31300ae082ca3286030626062c02b814c80430ce407783130316015c10581690d3a03fc01087d500a52406096812312012226053806d002d06ce19c80ef0626062c02b820b036622224b0c75b0ec63b024aecc230ea63092480cc9d00ca15ec429487f85a24222429c12902462f6a406c3fb19811fbe1fd88728117017c044406580ca160c045453f8a7e2c4408f8af48a7f04a40918bd88363176c0aec3fb0bbe1facb28408b81161fbc032408b82ba022c5cd415d8116048c656408b80ca25ac045815d169e36c4094812317fe31ec29f83e509fe031c6d98d590362359c3ae846b1b410576045896b00ca05744068b4309fe1d5c1fd84ed02522fdc0d883e50a7e365c6c789011aa12036406808b16852036091808b18e505765a5812902462ff463c84ff0a7e031c0d883e512ba36bc6b28d9f08d6355a045c08b1762022c4b5815d0eae2eb20aec08b02ba214cb05880d07f61e9430888e50f3a23cc5964853811620341fd87a50c2223943ce88f3165a2034045815d00ca088402b96ff0f4a23844688baf174e175c7d194f516b21a4c43f480d811625ac5d6408b80ca022c3f7c1c5066a13fc08a8381818a109a045c08b0701177e260886310a6598a1c0c12319890b06184822100ae5bfc64c89610576) (q (ReplayFast.packedGroup 6 0x11f605d80b9191d0786054833103c10f5671b8e3d1b821cf471a4331ab222154172c0c3084d08ce09688ec82631d9c1ab813103b314dc0ec41e183c2059c09681230a9e326a103c6bd058907860548167025a04a429f96d9182d076630c82e482db1b5482881e10b3e08cc078833d0e1a0582054c1671d2605b40b3806509da0cc410383d503b204b40948e371bfa305c23b858105525a346e08411015238d20ecc16702da081c1ea833109da01940968129024638dc71d8c17193611dca3c833b2c16026402689231a225e540e38513022216b444180611ad61fb40ec440182ce38ca1eac75b11d5081e198816d02ce01941ea8335040e3a2c2008129181e30dc3be81fd0eae14c2200d68d28f25bb429282e32a8201dc08843d582da059c032820707aa10043ab81231969100627681670246100429f43d5824632c2103c207066313b40b6816700ca0cc4096812902460f5471b978b1936305c71e847d1bfa1f0c2c080bb0d7e238c6e0879b1f1e50cc71a447d88ee38ec27680991c6a248c39e85131b82220c1f4942f0f4a35aa1eac16702da0cc4276806507aa11f421985fd1d163a444cc848d0f86384a2fece9d1c2e1f0c2c080bb0d7e238c6f0879b1f1e50cc74c447d82ce3a4423e816707aa10cc4a88995091a1e946c2448d91c223444b9447d82ce05b47474433825230ca1eac12302ce05b419884ed00ca14fc65883d50803323c3e1858101761afc4718c810f363e3ca198cae87ab0c2465b8cb512a231743e888cf285e1e944c78c7086631d5c44f416d87aa0cc425f816d02ce202c74443d58662130c1ea42a98f8602ec15443d582ce3a42198c1670866100421983310e9e05b40b38ea70ec238fc09183d5197110ce198874f02da059c032875b0ea6048c24684e5062e120c23e837d0d2617f4394880b0a4e370471a80d12eae10cc6fe45fd82ce0cc43ad81230d86326a246c74f10ee0f5465b44338642204c432433182ce10cc1988401825a048c71f852719710cc6219816d2b7201940b3812d024611f4198840101a2149c6fe85811b810cc6091812d02ce326c640822d0b023bec1988c8e88fb32c42938e36886704b40b384331c7e05b43c3847d07ab0cd41ea447d82ce22aa219c16d02ce10cc1bb8e328867059c032812308fa12342fe84331b8117f62c085fd086637f22fec9591c7a1cf404c8e34891b01940b3812308fa326c6408309045a160464c8c8e88fb38dc2198cb082db04b40d9816702da04a460b8c3b0a4e11f20b6c16d0366059c0948c17187649dc2468c0f0a631604602447d8ea630e20d9c53f02cf04b40d9874f098201940b387a10bfa1bf4298955109ca0c5cb268f2d08fa1a8439495c90ba21a4cb469479013655040218e470eae37347298411085e582c2d688611a3a35dc3f482f92ca114c62fe81b30a8e059c2fe8e46850f1b741a1839f1dd6564429888a1050e53aa364cc210eba308a185c41d061517de19b96fb0501151e3ae8e488a6b1d3c76b450f8612567a24ccca50eba329a23ec47708fa1a84b76879486e304a45f0416782ce0dc42fe84990a8e23d224cc16706e217f40d9874f1dd61af41cf951b0a020d0c078870d09820194094850f10aa564401f80b52bea1a3c84e905b012a306424984df007a0ffc17682ef093214d442d8dc31c921c8c720453590ce3bdc72044999ae2345c72c8dc71c023934192818711fd0dc60b384990a5a23e2104c2e50c321e9c10481370a6a47541b844998bfa25f20b3c1b30dfa1e8421987af02cd0ede05d86bf2865059e0b383b70dfa1e8421980ef036601943d6870b062e04e4b52880b2d1a06fc2a086931d92026c4bd85ad032a0c6c6e18e4b0e12130436485f705f237fc72084991ad917de2fb94830f051b2668b8e011c9a35c417c8499853a12620b3c3b70dfa1e8436480d18272150418b870b067603bc4ca968d032a06fa04cc0d100d6059c22c80eb05a2097c0e380988f5f56e43d647a18bfa23e224cc231030e12623c1cd071a2a1afc05d8ef68dfb17f447a45f79a0e0c8467a42918b7e08ac15b86810d06208c2f7813d0dfa1a7c14895e08b9f1ab477382b10bde178c09e85ce87a31ab415d83d0876f06cc3a785f70252143c3e987a108021e0cad08c010166306c0508925076e0dec8d047a183661d3c2fb87d30f591c8e34c97568d9306cc5eb87ac828f0c4c02b814701fe3e4c052849f084e2612309c55d1cb117de0d9874f0c2617dcb26967112f9184e0d986c30f5917f636181b3825a06ca2f5c07728f1172663c81fb18ad170e1ab87670f4217bca4344938626015c2e443df83f22fca1b7c3570ece0df41ef849f0bfa1dcc34f86c90c3202c20d9c1b30b8604a424985eb06de088c60c436f80ca170c24985eb1c8611dc27584c10c26248c1b785128c2706cc249885500d601942e185eb11ea14041a1870d1e161db401f803d2cde42741ff84df120517ae0d981af0bd604a40d9847709d6019418584c10c26255c289888511a2310c3f38bec8c271dd4b3845eb8366019409481af1879124e2e188fb036608ec03281b30bd60a0403281b3092613ac23b85eb024614b43048613101a0c2423b84eb024621cc66e85db0ee2575c0678c95017648a2309c4c118d231643098c668c0f0fecaf545eb9e12048c094894f0bd5124e11d812318c6) (ReplayFast.packedGroup 6 0x37240908c86845f055c36c822e8e4f1de410c84e10bea102c2fd8727083d07663bc8339239e57242f185ef0fb60b4c09e841506bd03563b3835703b20352148c127181508be11781570ef20a442058091101a391216fc25105bd1cce19d81110e660222117c157045608bc15b85bf205204e2098c7670261208e17f967e90231afc190858110221d3c43595c92866393a409c1f71a491b7e36f8ebc901f104c2ab40638676018a399c0c304a1081e384942f0fda206c1038732900713844ba415782ae58e411381568dbf18446c9415782ae3912335c127186916be2e983ef80de08440b1866b2ee20f040c9947282af055c4068baa86d7514c1b542df87de0eec00b41b786821d942fd82df036e0b4436f81990b5e02c236fc7650d3e535a16fc5410c421b7a0abc317143a055c74641ad857a06b20abceb91a6e0efc29f82f303f60b7c40797231006055c4098759024e304c14f83550f5e20a462687bf0ff62fea409c12718a1055e1a381569007203c16f81fb0bb60bcc1df853f10063af43ac88230ff638644098eb090471d64a3c80431c32364c14f846090270a7c3d7480f877e14fc40683bf10060cec04c845504b651e406180750221200e1df853f024232fa16fc3bf0a7e200c16f880d824e30fa16fc765077e14fcb71831704463cb4b2095c90d2600c40908cd11926321c66484c701420b7cbab48038eca0efc1a3971b2ac659040ab446185e61182117c31709ca59540a941ad845e0b2c18881ad08bd1fc61ab8a0b2d2e127c06045cf8be2108e0c381f510061ffc3f4882b0356108c26544578ef2173a0b8c871101e554a06ac3570ece115c06a85ef02e204da3e9c62928491f2617b829b034e5e7a3d7c32311211e4630881f926811dce26696268e2f0cf4ba146c586a60d44974427786821d9413b46a98d5232fa143c765062a03c414346a9823a30fa338d5a72ac509de13b849f2d221b1430f877282e305c491b465d89e22ea229fc0912b262eaa25ac74f2b3902465d59613012109ce2ee82730fcd11f642b87ea85eb593c3f34273a026235a048cb9b16fe02445d64161a4660a0c8eb82db018a23f2048c091175611f4ab58161168611f427d82730e9e197425a42738a7e55ac31481f904e62ec40fc961115ee2ebc17a963b07f22e32139c77b043a4d020b0cbab2ad603c4386959106861dbc1ec8273073e3bac34786d1114202540b0818f05da0bbc5a181f916da2d6414d848d0ebe2eba246d4f910521fb440487c888fb5844163c91115ed02465d68b7f17362eac04886710e26182423e8b2d2ad6123417b875f1cfe235c3f485d72ad613643148b43063e114c29f90ab058d11f65968bab2ad611f4246cb4305ee1d7c73f88d70fd2175c246969a88fb0f6423e46718ab22eba246c04515ed11863c89650812302445cd43698c2219c2048cbad16fe02443548b12812302445d58369091a2c4c389893b165a1d7c266891f119e50bc78f86bd05ee19c4307832309b2236c417846105322d0cb4a8b6d053602945ac448d86d22cb43af82f703f612341fa88970c1e2d0cb498bb0891b1364b0b8bb086d31ed45d68b7f0e2624ec266831f05ee1d7c48f88d711b61fa441794f906d21c4c49d84d9091a2c4a1b4c3690d53047457b4369960a0da4573448d81d22cb4163d6510e86010c0cd8105061e2d62048cbab091a1c5c5d08b7d16562d045d18b1103f61c2c08e8af501de0c5ca3c968d1f16010c04d8ba50eb21dec21a96b32f6a59341f08b5704b61a4c354869f0ba20244163838705360ce45b54717975e2eb45d58b7f16262cb408e8af703f61c5c2ed87590e161234077831728f25a34021809b0ef610d4b5997b507c22d6412d86930d521a7c5a18091058e0e1c14d833916d912365cd87170f5e2f245c48b37163a123449d811d05e613d43e28b010fca32a45b147af96261ebc5d6875916fd1ed63da8915170d1ed60fc81f7164d1ebe3d78b2d0bb62eb23d7cb2d175a59f4470948516fe2444b4d975d15ed1e463c884ca8e2f2ec47c58bae8573052c15c961d1dfe1c5cbcd47a78eda59ba017c155005d1dae27f890e8bef1dac2fb47a196761afc5a3479596da1afc5d4478395de1afc57d474d89f61e8a391c5bb0be61a0a052c30f201a029437ec25f02091b763aa8bb08d9f21ac3f8414787ca051a2a6c54d0d9d1a860b8874c8cd7084477745fd8a7e2d0a2e1caf11702028c5a9459f8b3a52740f5453f8c222ec2298c2152a6911f63b7839f0d66136423e439b8da60e6a25ac48d17162f2c3af8bcc891b12343a88759171112365c3875517910826266891e826359342f784b509ca0d5c18b80ef0e1a0cf409885c3041111f628083430e1a19aa201c5bb01610ffe4988e32850316ec15e814f045654ea0f0c74f2be906ce0d981e10152059c032830b050208cc1eac30f0e1a0d0c249959110aa416c20183ff03be00f41cf884120a10a06185816705010c2e0d9823b015106ce054816700ca0f540d982230eca0c2c140c12d0252305a0d9c3d50152059c0d9828104650f560f080a90e1a059c032847d06861404219959110aa03341348097025a06bc1ea84df213a00fc1cf955520a110ce0b3843288fb0784054816700ca033c0d9812d024632c46478c81196e326c23e846b0a5a32bc65a96ff0c1231742ec87712451)))) (q (q (ReplayFast.packedGroup 6 0x1ce03982891aa217e46b642eb8eba152a144c2890b1a2042144c81105121ae417587ab860e0cd4110952885d72034420948106120bac0548b570b6a05745b28b610f562c8a420cb590252301a409c0990cae029c066811090230a240398dc2901b37a43ab8dea900b5dbc0c146b980e60a246e182bf051201ccb418dc285131ae4039823b16fe08ec402828911e9201611d83e511e91ff61fe8e288f2b1d5c1eac1f707a91ae603986b90bf21e523edcb9b0fce2cb23cac79516fd1eee593832d170e1ed41ea479581521e064408c188ef313ac260851285d70bac03244e38f4a3102175c4e323960bac08247298fa22dd236ac7c316cd1ae603981290bf22dfa356cb270fa22e1a2fcc3351269148e6ff80c71c85130623b846f1775117e134836688ab0c641e5442b8ef208ba1eac4ed0c22176ca96407380e604b45ac436d8bea08ba188c05b0bf2587c36d407380e60c44032812b06da0a242198aea86db02a45a1431180e604ac4408bf6835313b4622407380e606a429181a908560c44356876508be0e7cb70836c835306a43dd806505120f5421983df8ec61d845e443d583662412144c33107a90a060fa83de8353078c0be876d05023baa0aec4eb175101ce3ca845512c20574039960b0f7906360d981a880e711540ae960b025613b4144818d0366019457a878315fe2bec26083fb0c22237403985d108de1ae457c4455ab4205761a3815d0e9e1d6c22a86d512dd1156188954b0e5256e40d4c12b160505760d4845502561e040d98065174a2ce45818bcb17860bcc7c785db28f22eec021846f02b91e06095968f1889115609595a5036656e458141a9835204ac27686ad0f0206cc03287db08aa1f74a3c85d100861ff417987e52d362efc70d963d0fc51ff62768b2b166a0fec46e47db89da2bd45748aff07f624223c0d68f0f0106a609584572b4a1de4adc86ad036601947738ae915de2bec2e882f303ea061c3e187af11c20a64a4285bf04565c2c0d44795825604b43ca814715ed1e5609687950eb61d845e647bd825631123cac12d176204b45d78b2d025a1eec483830f1f1e01940c381f505e6130c2768b9b17522e9c3f385dd08a61ecc2378411119e235446b8299028221cca17885f0fd204bc0d587950786591c92247bb9102241a3c0c12d15ed1d1e1288088829f0af4115814f28c11ca6219955101511c9e35f87c32b023bda36cd5eb123d148e1a185228dab02a427087288cd7102c2fc822e8c432dcc5e386bf1779186e0b18339056e1b54bb896992d4201b404a80168bf7121c3108006879703c43868343073e3bac42a83cb2b2117be27a80bd0d7e09f2123c4d10e0e0be402285ef0fce233c46c881b0f3e091a1f9c231064a5d541f945e388160164044425384620be441585e30ffe094a0f4c38303d10a163ba82848bdf177402296e70fcd004600891828bc71c1c414882b10362344b7a4245844e09122d3c2fd0e0e5d2a122ce451bce107c10e82110b4e08ac0f9824505422eaa122c2f11d72364c18f94f91056091469b4243830e17643838242848b17640c381a684870914121819b1025169e01d8ebb045640ea218c657040909163838b97048a5bac0d44425834e20aa20fc03b1d750f46b798d4a879700f4b6043b7a8a648c435d4321843a0c821a2c2f705421dca190c22b0c1109561db95810e71075e254909c80ef01dc42a403b8d2a00ea0d6c25506f611fc40288570861065648d84ba807739145d5803b1019055e0fc81d68077582c0ab803b2b4a00ec0ab81950f020f420cac53f035a00ec0ab8d192b7206520d6c1570ef259ac29f8157007656e40d6866b1c7106b620f853f0642055c3bc803b062257241e581ad024e393a0d6c04505fe039c1a283290e12055c3bc803b0e5212f424f86ad013e03ec3dd87bd0fd2049c3458d73030e06b440d43b789e20eda20fc157007656e40b543cb82ae00ecadc8c3e868b055c01d84571c310c860ab803b085656e4628853f0642149c0938e60864310acadc8cda86371fc42d181ea852317d4205822f84565b3a0adc4e10ef217d420f869f2a960b3c2fd835702b65b1c05841bf80da5ada09bc187103500ee34a803b026e34645998195824e2fc209bc03b026e37241488b5e826f391409b803b045e055c0ca880d0ef208c418e82f90a7e2bf427085f50bf65cf439380e7083e05f45da8b490d262f1c05181870be21c24b8b419596e6049c6094139830a079a09bc03b02d502462f185ef026e0f2c20c403b845e055c3bc83e72d4a202c04886930076346467f8d0d1a62350417882a1046202842638255100a215cbab8d4311de0484632403b82ae00ec10c81390b6e1de430d868128f201e40b2403b82ae5a9434996a30ba20f9c048880b0ef21394117870b032a088c477968d28f206fc01d809b00861094274831b1b9235546ef8def1be25a6c263847d2d550c6e18b831b1c06398472a80bb10210c6e17c82a106360d142f887fd084620241908da2868b358c7108e151c465a6c263847d2ead0c6e17c8dad0b9e389a0cac15707ce024436c81572d46178c405831701de08bc385831b068a5a340ca80ae86375a9434981390b6e5a8c2f1857107ce02443bc815b0a0e1864846874706365a34380809b053252ac2d381551c8a1f6c11896850be11f6e0908c928db3) (ReplayFast.packedGroup 6 0x243e17e8b2d10e22db2483cb3716ee2e243d0c2f310e104be03281b3167a2d3459087a1025e1f9a2b2c06503662d1c5c18b31178216ec2b28b71030e17740fa87c890db5bfc1f481b30f0e107458944c5857201cc5844289898a0a22408c50d282d1fc64698e4a8bdf234c6b641d381ee047c436410d8c2208c4074970f0bde074c086469d843a1a723c8c2f72c510fde27583f686d31d441b4437197220dc236cc4cd0db10ff63ae83fc8a4b019440842df89b60b7a0abc31f02ad0dbe3ac8790855313c4154428786de0a1a1f1c4c907c5089611285248b7701942dd461b8422186a188c40b06211d9e3b387f0850b08b4142416d83c605b2481c16712a916d62da853e91ff246429f46cd861259d220cc6cd083121e643c853e90430c2c6aa42b984820ae20b3c3bf02cd03ce07988209077031441d48fd8ea258ea0a4c5670291129e00784a6893b127400248eb89d623aa47cc8f92f0606944ea48f9a5063df4991487785321dd4b2b44758146007a1fbc3f708e91ff627584ef194111d623a88728fdf17744b546978d2e1f9a365c7fd1c8d17d60928cc28b9321dc639442b8bea10aa2dbc76d0816086430e8a0b0d9616da1bac7ef0b910c6e1ba82d306351d9608f8c9c86e70dcc3b248f584620a6cb8448f3a42a4fbc22593c691df46c40d1918691db3d9407c8f208ecb1d941cf90570b8a5c72475c47507f923960c380e7048d23160228ec10c0a3662430c2f110c122be14d84528847061c0fa82f10536108c26585f110561a4ca42959b0fb921c60fa886185361eba42dc3190eda0f2a00fc46f003d201e11888068ef307d4bb0460788de20fa140c2810c0d08a6182885b10e206cc11488608d6301bc2d6833f043252f415e81650d62099613382652b590fa60d98728845321c40d9824105720c1411483e90e53241c5bf422990e206cc1828b7f04820ae42d6887100ca416c345849f0452241a11ac0650366221446882350e521de2455c211078121c61828881120e23da240c48108ea2e0a437ce590fa2395a436cbe102563292434c3bd28f51ca64418885285e234436a87c30e522dda3bccbcb179a2ce4436877890cf2f6c0948b1290b704940918b7f060b090418282bb2cea0ae205ec0bd0e4d18066a286011a8d0c6e30e8767063658ba420d46b2f4d084e109837490071d845d747db963a1d84586479397861d6c5c144c1924e2df211acb9f17821f9c598419189821e4a036cb1508de2c5a028c86710d101060c8806d0776014402041dd807a08d202ac1dd00a91eb6054896e8417082c3ad895c8f0321bc3d645d58baa2ec225fc8d1097d1ac610c86b10d460e0c0a18816825f51ac097477d83d6079c2c983828d371a6c38046d5964a1f0c59c454b8daa2e2a292c33f01e2062c804830d12f222ba25fc7db175d0f56907844f27790ddea5e89168657583419586370c7a5012195d40d0c92501a15cc781061601cc438837710e21a5425f811f047621041958b0315fe1d5ca2788e111a222ac58087d105722ba2195c871097e0cac11d8841088e14947c794810f9e21e42a5846f177213045ce8bb7289e0f544708b2f11a20ae22a5c8710a4a210411d87cf0efa200ca4084eb10f2152a401c23b0a4a1f3c4418885285e2344401944f0f8624fc7418b74900708ec5d8477da90221e43e784eb174a2e84a2788e710c6152e2da851283bf077c07f44bf908212fc1bb8b1a897f08ec58f88c50576513c47088e7290a234443184bf15ce200c588854b10462c74582877d2c09200e57382bb10062c7442d88c90442016c2e89468897f08ec46284eb0a4a3e3ca408b15097e2c44237965290e321044b4884110c324b458646d98ec20fec36c484182462394475884106ee0dc2420c8e51082048c4758891047604a45f2875310e2513c47088d105722182475c8e50476520405448e5825a048c28286b902ce326a462c74f163e59ac3ab8b1a8dcb14ec29b86e48a6713ac5d284c10a662ce2455c4c3098a2c02435c46f174d0f7e1ef8b870eba2e2224cc86b0ec612623ddcb7d0f762e2a44bc8970246047c57d4897962e04a45ee47818f0201cc65e812317511e0644b878100ca5204091896291431ee45d8487790ee331244fc86117c1225e3c0830b00e659b444b45b78cfe1a042db8132912f019440188970b0652041b888912f5e1d743d288e111a21f4415c88ba912f12fcb6e887091232c740948be286e30dc458d4605830e07dc30287d090ef184466045bb83662e7a11bc7611d6900c611b876d0da6141c0188615118a02c42dd86fa90e3130c2628be290d321a4723486b89321d8466e48678eba21963b18e488f031e040398cbd024a390a3c0c0730f020194092812b11022f6a430cbcf0fa22f8a42dcae7160a20f458e44bf898612fc666478180ca01cc64e811f0f010da62ec830106d1215e02d800a902306cc5c147ef8fde07e40fa8c668fdf32940fb8c5a8a671d743f743fd89861f441fe95ea885313f43d3430b9aa22044185874f0a6610a4b358b4a88530aec3ae8757169a10a45a745338616204442d88570a661d4c6cc485b902221046cb4857908208ec4af48418a4a200c219430b80e620445a1830b11022032408c07310222cf40928b06902304b46b6480d824604a45e846b9910205aa303cbe703f62ff2144c6070a95)) (q (ReplayFast.packedGroup 6 0x22cb7f82eb025e2c445828b07163e2c6c1248794825f5bfc17581f30366141404c81cb0aca04bc0c681af094e5eac3c68321030e177422982732166066c3d942358456022a0d7cb39164e2184592418d974a2df44308b6a825f06cc0978b4e81a32c040958b888117022c068818d050a06bc34585ad093e472c1149540835f06cc3c784c5035e0cd417181b30b6a01940ae830911fe32644cc82350a2606445dc82fd04fe2d1c5df892f0b7509fe0328bb905fa06cc25f846f176e24bc5a2418d83662c4c068808b00ca06cc19a815d0a4a063403982e30f8e2bb45ad8b6116ae2d745b1846f051106360328505031a01bc1b285ac831b01940d983350a0a06342a888552b2201ac1b584c1066a03c418394eb04fe0d6a1b5c4e70a021c3407883bd10d24274242836b07b9063619a84f303191496b3680d181a20a120d8c6d9163a51e4b05804303622c12142c1b3162506d63cc8b1a81a3022c06885d30d1601bc2d6849f016a0fa44c38f9304525504b46828500ca06cc5ad8b5d16ca1c9c5a840d1811601940d984c507d2034411181b509bb124c260cba9036616d4032815d097e2ebc4358460897f06cc5ce860717450f0e2808716836b088c03281b3092606d45988b4717062f045d981f52ec2078c5b841b580ca124c11181b303c613740da8b9d17462df45b58779165506d603281b302ba14145d7890308c223042378b2f115e2dba068c1b300ca2ea40d984c501a206d41e144a7920e2f321e1c1b3173601940d9815d11fe2ebc253846116862cb45d38b7f04e610441e18696894f06cc4354461907e21cc59741b58366093c04d8baf01ab007c5d340d1857201940d9825b28f25a34b0580430136057406885b505d606d41ba80d5168e2efc5e1842392122cc206ac1b306ea18a417585b500ca057447f81d901aa144c2e888852c9a1f743ff86930de617c41958b74836b0c5c385833b0faa06d4b2687dd0dea1b9c16040d181a2108a06ac1b303b20352211c1b316862cb45bf842316d90dd65a08b7d16d6108c59541d980ca06cc28288c108de06441788b45165e21c45b740d58bbe239c3f586d50a965a6c5a1408b8366022c06a81d9162611b42d6806f00ca14141b2c2250b5e264a112c5d300cd076606a808b03662c4c0d985d30b5a02d41ba83e92dfe3e3c04c8b590c1214143c68065036608940ec84610fa21764467933b285e07ec1b24461977e2e1c5e588f51c350dd634584ab093e01bc1f484a701d65a3206ac08b00ca06cc26280d516222c5c58d8b0709d60dd4b768b1d2e6a235c3f4846105fa24bc573976d163d118617d892f163e1dc4b93882316090dd60d980d5160e022c58d8b11098a14140b58b0d2dfe0c7c1788375160a176c3ca8b1f0bce182458e8ffd0486114a06ac1b3098a022c06a8335128a03542c683352dda063626e818d03662e945818bcd118a5cb459c418dae5a06cc3dc84bf11c1035606a885500d60fa403a845881ab0354b7f809903961594282878d05d606cc3148bb1036604bc3da836f031904be0d9812f1681072eb7f82eb013201940d994792d1a010c04d81cb168e2cc42118b70839751e402183172dfe0bac04c82b9036613aca6e85d103962f2c5a78b39106a1182175c1b30f762cf20e5c5b516861ed446e818d90c22dd206ac06503660d5c0c6832d03960fdc461879505d60354593812b15d10bae282878d06ae18a43dc88e111a213045c38b8905d62bc2260c12b06de2bfa1fbcb8302562bea06ac315036603541ab41cb95ea04ac5be40d589d606340d985b529ba174406a8b7e831b06cc0c68b8a81ab04ac2d2408bacda035403281b30a0a022c2e9816b16222c5cb7f85e710b62c12045c06503661414045816b16222c5cb7f8b051016216a045c0d500ca06cc2d680b501165bfc7c7809903960a145b18b5716ca2d7459182f516a10a160d98065044a0a145cf8ba516fa23d45b543658a961492142c1b300ca07645d487e7119e50bc1fb824796d21f0c5cc422596ee2f345c488f51781076659c8b31164e23d459241cba97a5a32045c08b039606cc0ec812b16fa14945c48b2707ee24920ecc06503662bd457d8ae916020fdc57941cb8b5a02d434584e900de0cfc0d9818b044a22a40f3860f02aa076406181cb00ca06cc142812b171614945b386bf048d0a165818aef0f06091e1188b9283b3013c14a86631239022e0d9808b0452072e576812b16a5022e03280f1067e01bc2d681cb0d16127c25482412ac2076482d808b0d56473c78d844283b301bc0ec41cb83160d942a640d58366131426080d516261dd41b182991f8a154429682b903660a1442a95911dd621f4ab0806b016a1af402f84dd10da1c1c0e58b2b15ea2dac07383f283972bdc0738b2d030e011412390d9039643a2436cb3716ee2c0407388ed07e513760d98b4281ab130406a81b300ca5bfc2f384dd16222c1458b885b963a0fdc58744dd89be1c34ac880990a020d0c82d909d08b24ff478540d5857201944be885500d6035442d897d10aa05f43b6807d0e450d5e575812b167903561a185010e1a137406a8357077a4272260d66d10da0fa40d984c5162606cc15c8099101613045d28b39169e2e2c5e6883508a513062b282b9036613045a08b2b16fa25dc4388b6a898315940d9812f120e243c2a5946b0981) (q (ReplayFast.packedGroup 6 0x5aa09cc1710eb604e409787bc82e30894123973d02e1096e2e181911215091e2238505118204bc0598511045a46b42058170845b170c0c881291801089609c8780832302740508c1a827304bc09c810912f904e6097822d0272056c095843315ed04e61168761025e1d3c0c882b90272091c3358319044a049c3ed4247845a04bc3b0824682732c045f181390865091e2198bae845b08b40ad8170845b04bc0c882b90e9e05c43358319193a089633583ca83231d3ca8d85b703221f6a09cc66b08a904c677b86cf2aa504be3a79671026204e4097968f0f5904be09c968f0272179c09782b902621d3cb0583e12d1a026c3a7964d28f2010c2e88f2d0d265544338822d0ec6386c0928c7918ce322414d8224845b5e546b684471d92370c7208e471a2610440fb818705f210bc23e81aa82631d3c09c964d09ca1c2c07784470a0a04c411685f70a4e097445391cb2dda096c049850282631d3c09c853d026202a449081390e9e14f40b8413182721d3c29e8131024a05c2098c1390e9e14f4aa88191025e0ae409884e506fa3cb43498b09161a2c145838b0b2a9a089617894792d1a010c04d85ce8273141409c8247290221341ef82e307ae12641448139048e52043b0822485c704e4123948107be1414426812f057209dc0918498851321940908e6284ef5644aa08366848f04e412380a90f9d091e09c853507fe059c1ef41398272091ca408780848f04e4054966d0ba908ce34c84b2827308cc3b0813908be330c0918bae846704e422f852d11f5070e36896c6827314b409c8191100614b40b84139825e14b4223874f00e63c2c0f195911dd62154249860f016a1af403081710ec204e20b8c40116fd04e61a483531b2e34ec0b88e1c825f04e4097968f0e9e070cb268f2d0ae20c5c1a0870d01de5b8c2d582770d3e0e1cb20962f2ac62e54b4641c3862e282c10c861d06361d9c2ca868100f251e2097c1c30ec204bc2fa41c38e9e143c0e182258a8e391a0e1c74f027204bc28785b716fe06460b38232827306443ad81391761064609c874f0a1e2dfa09cc12d0e9e143c0c881390ea6392a0c8d68f015104e6097874f0a1e0762097c74f0a1e14142e985ad025e02a43d6897b0ba904be2e9874f0a1e06c4b47884c821b063406a8129188103560c8806d021a04bc09c83d706ce026c06a4139825e174c0868af7027211d45d3413980da136c482812f06861404386818d088e2dfc09c96d9025d04e684e83b90ee2415a097c12f120a043417e870704820634275806d15ee039c23a81c30d1616b4254849f02722dfc112827d048e2cb41448b6c848f130c5dd8b3911d6091a144d64f0fa1091e2ab869316522104123427d851201b209cc5ad016a01bc19f8b87179608541448b7504620ca43e186bf04fa23840aa81390f2d0a262d68041038d070e086890515ee039c17e84c3031a01b41448b7f17622d0c45088e111a21f4438e8b2d0ba20c1c1108e8300b6070c5b681852e1d0a260c68bac821b01b408687290d2a2eba124c06f042a1cca0c6c18d036a09240368123025a04a41429481110231fa142c50502d60c145e9424980da06d403982290362063409681292cda30020dac1b5031a1cf40368447024604b41249481193a01b4a408e4104ff2874167881306cd0926b36818d046b04a40968c1883b3048c0968ca68397048c44841b5831a01b409681b529020f9c72441b5825204b4036966d081610ac61141b3ad1e01b20d8c21900de178a0d7c2b9098a047c576418d831a06461148b58831b59b4394812f12562dfa0aecb15024a2e02097c06d143a0b4c167836701360164223810d003e04bc4668111038e52f2097c657174d0436b478bae817b2e240928b1c81172c140928b2680db022c2c6818d011601b4277810900ca06cc05e85bb112e2f0c5e0966d177e15ec15c8b470abe2d7205ec08b032215ec0c8812f0366063443c806d09de0ae405e8b5716ca2d84185832f07f659f43ca88e71646218cb7f851308de2d6a05ec12f0366063443c808b00da02f45a08ba517462e8417e8369021a2cac7418b6a817b0644097818d011606cc05e815d17962f345a78b390a662534302415d831a01b427780e903661c24197815d05fa06bc0d8892f16ea2cd4403893e83632c8417a8b3a835f153c045415d969a2cdc3ca8bc8817b0644097818d011601b40d98e832dfe015c0ae86f1013602f45e6801f177502f60d9887909de02f4a2783fb11ce09fcac6419180da06cc4b1418d8d2a022a05ecb75017a2eda0aecb4f167602f45a2412facda022e036812503662dfa03bc76d0e4605f2036c08b044e022c108823507d201940d984c5025e01dc0ae8b11162e2c340368b07163613ac17881b082bb06cc111806509b901de09781b307d2022c589885500ee01ac22c412f8366131411a83e90116019409788ff02ba2c440368b07163e5e8c0da415d83e601940d9821d031a05745cf8b9d174613ac23785b5107d057617582f100ca06cc0d7815d0a1a14240c88bb911fa09fc5df415d836601940ae85b508c22eba0d7cb45168e2d2c5a6846f09d61b620c6c21d05d60bc40d988ff057207cc03294792d1a17ac021804d0136018c1ba815d0b6a2d0c0c68513032207642118bbe831b220c447942f105e1ee441a94f8825f06cc262823507d2) (ReplayFast.packedGroup 6 0x7c6d64237803e353211ac77b2b6508b6610812117c108a6a0593ab074e4f52112c5f32e8908867248121024e2f8a0a1c143070607b2107c56b0721082e26b877b0a3102c63878711016107961a0884683b30b3c42141d383e60a5c0d181a52199072e00f8d0d0d7e350a0dbc01f0d5106d600f8eb88363007c61f41af803e107a0d4cd852ad632b20c6d6131d6505c6a2783d282cf090c244415b803e0f42098c5db193504be00f8cff1a960ab46a0412d803e39c2095c7550f5d04a63aa87c2824b1a643524123863a0bf41aa834f0922094a08fc01f1bcd043600f8eaa81ab007c69b40d1803e386205ec01f197d02a6b368050812317642eb8d108117007c75d4073803e364a036c01f1d790146722801f803e04ac0968af700e60144036801f025a0494440808b098a082c584408b80e6007c0968125036e0144036809101160174039801f025a2d0c5d48b2d03ea10c40638ba72ec22db2048c92d003d022e0ad801f025a2eba039c05100da007c0968125068e14140c680d5163605ac0ad805d017a022a00fc01f00a201cc094809101aa06d2048c07301ee05c200fc0a92cda01cc0948b4301a201cc094805101aa04345d480c7003e03dc0d780e70f7223840488b7512a62cd2048c0d100e604a4048810d01ee06bc18180e702622cb2086c0a90f560346054807301ee0344b36837081a301cc07b811f02522c1c054801f00a201b404887a511c22344464883d0ba206c445d401f80e604a400f8b8b2cda007c039812901ee25945c58335169e06bc048830301ce2f2c09880af167102460398129012202a4b8a8bae815f0884b9640a980e604a45bf409181ee14140b58695039501ce10780af025e01cc6038051045101ce0398af701221fec61e805101a21604608805104f902464298af680e72bdc091809100e60a12048d66d17ee2bdc0e980d1021a0bf400f80a90572130c02884e311c223447d1871b0e3a1a4c2e881b1187a02440b38c4b0fa22fba086c05103ca04345fb801f0352130c02888151851074e17e8af70246007c054880d2cda007c5f284ed09861c4c0288be11f9a2384468871d113e17440d8c05b04420afca34416789b6203a097cc19015f04bc2bd812f003e23ec5bf80a9036204bc47d87fb1c8601441148dc3041e007c5bf80a900ba23ec097836702ce16b404780510b0202bc04c81d8815f014411480ae82cf014400f8e651a3a23ac718412f825e083c02888fb00e601b45bf8167031a0624720846b0a45059e5bf816711f6083c6b6801f00a218a428287130f1a234c408807300a20cb403688d30fbe23844688fa311ce218c00f86290a0a1c4c3c6890100ba130ca008513044a11a423b81d2844b345472887b11add083e1078c430d2a23dc107c12f02b63922105c7fb16b90796028847701a907666fd8e0511d6341a0e9c86f1a2d06de58981b58ff62ea20d9d4b10cf90626218827e82cf007c725415d84b63062068cc45003f007c0ae80d10b1a014428286b900d9034600f80d102bb174c03940d1803e0344092812d1611034600f858d18fe048c5a9401f81a2007c2c6823481a3007c2c6870d00a20574078850106862154036868b01aa0d5c1fb86d31092062442280c7048e079406881b302ce04ac0fc8aef2ec22be20b3c16716cd06ce9ef83b92b861674ab7416784622bc4068824100a208b45c080b3076e1a64b8091c704e246020aec01f0b1a25f200fc05100da0d9c134892d003d02f602880bd11d62c3a00fc01f02ba56441c08854800f1b4c27e80ef0e1a104c9ef846507720eec00380eb0b3a2604a28415d8b1a23ea00fc05100da090400f83d704ed007e028806d0b1a1ff400f85e702ba059c02e8b0f0d96120426180510a26221446886ad024632941fe8c5a82bb01442c681b51c85007e028806d0b1a056c1b3809b02ce05740918ca1003e327a0aec05102ba007c5c1416783b22e220adc051036504e610782b32cba3262098c05101aa1c1c3e88187119e0de45d480c716d904be028948100d9024619a94cc80cb00fc25d40518d860244032805112c10246032885d00a301443a785050271014602880650dae04c2032c15b01221d3c097806508160db42ea81290415056e048812f00ca1d3c29e8780825f0144048874f025e0a44028809101521e4a097c55d0c261d6c76a409180a21d3c097815b0122059c096812507ee088c58b41679706059c71b412f8e9e1414097813980ca15140f782cf001104be028812e8123141c0f782d9059e1064048976910e904c60288e42825f08dc72140518e9e59c4028812f0ec6213a097c13900a225c4723405180a21d3c09895bf027204bc0db875d02522eba0dbc129175904c602885d3025e04c43b18764826301442e9812f0272074a097c0510e9e04e409781310ec61d740db95bf188506de5788225036e10ca0e5c1cb12ce2242028c6c300a104c609c812f188101460288139025e111c3a7850502d6091c3b1875704ba04a44b78b3d050e57d4775839f10aa56441b98b270f6a2d9c35e860f00c202d45c08325026109763858af1184a10ccafa8501073e0d0c82b84e10bd1091e4618129025a3082028c13900a1089636487630ec2314a0b8c11f10cd04ce099817082731b0c09c41718cfe1a0c30a84028273089409c812f088e141422b82b90d62))))) (q (q (q (ReplayFast.packedGroup 6 0x1c02161c1750ef90a969ee864927b1043e379810f267a0a9499f423389ba182420793ff04470fe424042038c22387a05fc5591c9100fe09695931c5200fc05f812d027f19e4271403f825a02fc1ec8e07025a00dc0fc80bf2b22215427d83430e1a55ac078862f053e1dbc35985b10d6a415c347803f0b9a025484e82ed09ae0bbc246875f1ce902fe119813f0eb204b401b8611044618bc10180bf046b05142714203aad613ec101877b086a08d4ab083950c52471205fc34b046604fc3ac812d006e184405f831f03f2516c18e8355105220b4a17879d0e6e513c161848b06ba383c3df8d2886bb0d5441588d10412589c2ec8d231a3e1354ab3431d869608cca2d813f0eb204b401b8611017e0c7c0fc84fb053e0a846db8d091c1e17641cc865907ea183470484c90e3a0c7446783e5285e513c705434b846602fc0969611063a04b4b088233027e1d6401b831f03f213ec1a58585289a30bc1aa882b11a208240a28c268697049c11942c3846604fc3ac812d006e18440fc83f50812196473485d71ce904fe0968233027e58446188127173104fe09682c30b621dec1ae8c311a5604fc05f8e1104663a1c268834a86bb0b0c09680371a56061c09f80bf1c2208cc18f81f92d1e22047438ddd0bb21f22161cd2b027e02fc7088233025a39b41618c3104063a1c266834b83522e62161c2330477049c271413f825a08cc3a7875f0b623a1c2718203069502fe0968233044655ac31780c306ba39dc096833b24660184063803703f2564c3ac8e6f09e2513c09f80bf11d20b0c690882f29f2013c8954223846608ec111812d09f6045419d8e770eb2107426c80a52ace374470388611cdd1076614812717190c7614f8127181908ee096803703f208ce09695931c51088e09684fb00fa044a0fec68b093e3e4a0d4c5d906020c740fd829f2c4d05c675b898b1d8500de01b874d2ad6363c01b85b3044616c4317841d0c1255ac0b88513002a3e1408481fd0ea22fdc0d48ce92a6e011403cc079222d07f601b8223083a16c40b880152ad608cc0fe823b08d21acc5fc8ceb0f82354a234cbff19e21f046ac423b9b1a1acc6c44233aad605c411185b1006e107428984e31072366411d8d5084471e2401b4171aad600dc2d98d96806f55ac01b8d8f09f605c4204860c82e3138c29e8233044655ac27d810908d21d646c881a9046a365c10488cf285e05c404c854688d355ac6cc4233846613ec3b795b2846700dc2994223aad635b401b82232ad6138c39d8b44844755ac11181271b1e55ac2348bf6844755a46c74037806e088c11982a98a7e138a119c2330a7a55ac2a34233806e088c063956b09b20f9411984b51abe365c2358d50846713642cc4223aad6364201bc53d2ad6104401b8b4308e655ac5a181091af219e40d484c706f6049c5fb84d92c22088c0528ce91b2e08cc6a840378a7a15143af84112ad62d0c6cc84730e7a0aa46a88d5f006e151e0938bf68a8b55ac08485450352365c20484388a8b14f4ab58d99077e138c23984110eb20aa4ab58d971abe0cec09384af17ed14fe26a84092acd14f6ab58d6c8a6b10441544533aad6363a182cbed060a049cac98d128a4f103468d4305860a2fb429987870a4d14ce5f6966b0a4f049c1854525802a06c20f8cde906d615f41b9405580aa07c2131c57104c5148e17f965b0355146629b96e48a2717642eb8ce68a232fac2ec8c38892324e462e85d9196d05a60b48cb485932fcc4ad8c3684c30a7411886990e3d005600a826107ca09144a34105892211dc235882080c7115c23f8418809b07f408f4015809a018c00a91c880c70054b6b849f297a472a00ac075066a0c2407f8105093e5b5c08a806b0029013619a8309009a03fc082849f0e7e5b5a026c309009a0b24031450f81a209f414e811e8a1b137430493188a1315bc2b986828a0f222c44d86430caa506a282c2d12c61140e17b962689e70b8c3aa82d8803f007c31044ef803e50c2276c01f2e0913ae00f973089cb007c36f4245803e091201dc01f0075138e00f853e89c3007c84644dd803e3a7a26dc01f2e45131600f906e8987007c83144c1803e388a25fc01f163112ee00f8b328967007c67644a7803e31da24cc01f1691124600f8daa8913007c7504485803e313a240c01f1d1911f600f8ec488ef007c6b14475803e304a237c01f1b75118600f8e1488af007c7064455803e380a219c01f1c4910be00f8e268857007c74b4423803e332220fc01f1769106600f8e208807007c7274401803e36721ffc01f1d990ff600f8ece87f7007c6a143f7803e3ac21f4c01f19a10f9e00f8c4c87c3007c74d43df803e39521eec01f1da10f4e00f8bde87a3007c65943cb803e324a1dec01f190d0eee00f8ca28773007c5c243b7803e397a1c3c01f1c710e0600f8cfe86fb007c6ef4375803e2d7a1b9c01f1bdd0dc600f8df086db007c6e4436b803e37d21b2c01f1bed0d5e00f8bbc869f007c5b94349803e2f1a197c01f15f90c9600f8bc48643007c686431b803e319218bc01f1a610c2e00f8d18860b007c6a442eb803e3502171c01f183d0b6600f8c508573007c61a4297803e302a148c01f18910a2600f8d8a850f007c5fd4285803e368a13fc01f1ae509f600f8baa84ef007c66c425d803e3982129c01f1d45091e00f8eda8483) (ReplayFast.packedGroup 6 0x14fc0088111077212641ba80c7063e061c3e4834e804b14fc0d780af02a200940b685d902ce1d3c3af81e11dd609fc1b683df08aa1af41dc8707107202ec14e840307e60f5c07382e282cf06bc0b685d9060202bc29f801102221c1c15c8167078609fc1b682e3030e039c46488cf06f2072c22a43c38bb2049c143829705420d7618f8187084a132a0b3c30109320cbc1ba83b9063e039c0b342b982a2117c012416d82a20094057853f002204440d7803b09660c2c1c0831f0ebe05b41eb84bb054204ba0b6c30b09162fb2012c245015e00920a8c245015e14fc0088111007618bc26e860902a21e34426933a82a318bc057853f0022044401d84dd0c12138c122809d04d2463204ec24501be4c8a008c0110a4a0274271809d035e27dc19a853f02da130c3af82f702a21744a3a88db105e079c1aa829f024e11d20a8c1af0a7e027419a83f702da21f4261821d02a20d7415c415185320544a5342b993ee1d7c17b96270bae049c15c416d866a027429f81af09c60f0c250816d07ed128610e95910626015c06184a087ef049c1fb452584d2093a1fbc75f05ee27dc14382b9052e07e418f85d70542589a1e1c09d007618bc1e1889d0a7e569a04ec0af01390abe1578da8866b0144057c03b015e022a181c1550f9502be2928303066a02bc06a43038606034429e875103c201b2181c3350606039c38383f700e615144678029107915160c38379126a047a1fbc7fb0ba60fdc03687512e6d14f629e80730a7f174c008453d818e0fdc41e88cf285e513cb6c806c8a670144289c1210179143e1bb8050854f0a9c747450d9866046c0938c9a89cb244425acbdb02423062207c3f1080b1724090824887e30fc407180d724390fc69b880d923f10fbeb16819c80731a1401c43a1a57a4b4422791dc86df10149b0435f867a1a82177c4f5125d0b9e58783f9045b08b4093811b1949095622a825d04aa100a161c57707410a9e74986111b09092ea1294210c8e5002124c5ef0fe235da0cac2e7032908ce44084e284471decae441e783f2049c14341cb866200420e2c12700a10446177830b03f212ca087c36d0e7a100a033c07d10a900a601d808b0ebe1b0c0284011807600440368751011500460888015066a0d1c1618245007e18bc087806f00ce1fec2d69561038a00441f782bf06b60b4cac181e728da51bc153817502de01040e58005034623bc9f9802926d1072e161862f0222043c03387fb048a0fbc020806f066a0afc1ad82d303ce05bcac1946f28da0a9c00880830a1e074a020c381046e12ec1fd85810641004601f82c30222043c0e285ad0c5e088c2078041038e044408782c3048a0044307881705a60afcb3a4011807e0b0c088810f038a1a2c27487fb0c5e019c00a803b002216a432d88b1116650bc46881cb048e0b64446823683971cdc3988329039610cc41e84748447005412285ad2ac21a2c255849f00ce00ec28691872ed60afc00292e301ba092c1ba41c58ff60fd4111824904fa01b408f83f70b020342008c111021e16b4317803f058609143fd94ab002a558434584ab093e019c01d81c500224c6c2868249230e32ac98e801f057e03749714011848a01bc19a87fb002a16b4ab0868b0956127c033803b081e020c020801107e2231c28c86230465004604180150362091478d8745038e0044655823280230044382918f01f3072c11b401181f2439c00f82bf01ba00420e2c245007618bc9869185260a51b420794770106437c1f880f90e8a0fb45f6410f82220b0c122803f0c5e1394314810f06de0d7c986932f2956071499283b500fa4c6a1afc35f02220cd416182452e590dbe317862909ca0cd412282332e5a0d7e1af807284674cbc1d69324821f18bc119862909ca044419a82c3048a1be41ad830700e652c4087930d279e4d740fb80e30975043e3178233007e044427282c3048a0cd437c835b060e01cc314835f264a4bac0ba817b01c64a84087924886bf07dc06a431d893207dc25d4233ace204461618245004b00ec01f862f109a1e3401284e50c520c741b7809d80ba0e62012c62f00761e3442682c3048a00fc19f806f096a51b4a378111004a062c0f3835f013a103c11193ff04660ae42eb8484846718bc3c6884d011618bc207822327fe08ec2eb8386813b05bc42b4025858600ec317884d0f1a044425a803f046606c4020803b011618bca3694770f1a213412285ad0ff655840e3862f1956131c2ec933b004a470c0fd801f013a0db2088c06f067e00ec01f87fb03fa261c0888233297a0d9a25ac62f00761e3442682c3048a00fc454881704660b4c50e8245078222a4317803b0f1a213425a93410362131c0fd8050898f0c2c245c12709750b0e01d803f0c5e0b0c30784e51152122c426878d0466220425a88aa846718bc11944b58c5e213427281b1011613440b1805104fa0354246c1a901a1122e19f821528590b0e2fc803b007e18bc426878d058618a420e836e88d3049c13e431da6820bbc18e441d91020e66028839584fa0dde09381b086df18bc207822328010d760fc82870697049c24c431d896608dc1b7830a85df07dc0fd827e85870b0c108806f03d60cfc0f685ad0ff605bc0b1817306ed0b0e31787fb28de51b4037833f00761e3410882c305de079c77781730d350bbe1c1859b057a)) (q (ReplayFast.packedGroup 6 0x19bca5540bb80760c54111803b0176584421a80b2817700ec337803b02ee0ae40f6851d09f60c5424194871f1601f434a84090efe08742718191017605d437b82370ff207aa05dc03b02ee102427181ed062a07f40a18695007e584410e84350175064601d81770812138c15c81ed0a3a13ec18a848303fa050c03e8695007e584410e8219019e025415781b305b602ec0c081750bc902ee05d827f0b12064423c8353045106ce0bb8315007610240a1821d010600fc0de81b302f6081211bc629081d07f601d81771f160c54204814300fa020c34a877f057208740fe8441087a0aac28a872128ca076400584e3043218a408a8179081d08660669241019507f6a43851d1e3644a20f6c77b007506ce10e80832a1d06860fc8248809f013c45e417780761dec290416587f200fa0adc4170885050e92f82c307190466258841b1146005a081c2cf02ed03b603e8083121902d62548417023102bea2a81b280e30fb403890cf034643fa038c1a1034a49b2037c34f05360dd2017d56b002206d4b36806f0ff616b401794bd028501beab5801100e206d2017d56b002206d403885ad016a1fec03788552ad606bc017837507720d241a783570eaa23d2017d56b00a21fecab58011035e040c0378855036a086401d833f005e1d5409380af0bc607f4129815b0e9e065c2ee86c5118e182c372971e805f55ac0e58011035e0bdc03785ad016a1fec42a81b5043205942f181fd008203b403788552ad61fec0fe8041002206d410c85e3039606bc26d833f287213a42d680b5005d040e19f806f287213a42d680b50ff62154ab58011036a086414c8071035e0af408185e303fa138c095805109b60a5c02080ed005f00bc237846109821cf43f38419119e50bc39b860f03da0334169952a805f08dc1f083710fce08c4467942f10121cdc13c860f005d08de2c082f506f903b603788552ad6136c00881af007605642d680b50ff606d410c810906ca0f742178253046208dc2ee87e7119e202413d82cb04f21b0440d815501da0f044528f4904b63cfa14bc06f10aa55ac0288303035d040e15e87fb0b5a55ac00881b500e201bc05a885502060592132c1c509c505960b2818b06ea0ee41a4834f11ea0d5a0c5c12706da0f7c198825c82cb0a5c17182d908ea23d41f34103aad600ec19f806f2872127c2d687fb10aa00440da821900e20af40b981af297a0f043e5860f030a0b4c0c58103025602bc07381650eaa049c1a4416586da0f7c12e876908a9050e037956b002206d410c833f057a0594acc81430d460992143c37b007d04b62ec835c807f04b4587803f1ce504b6b09812c84ab1d24033868283d31c4c44981ae814707a419783750146107a0eecca102363072085c40d035d02ee05d810b050d07063bd86ab2e3a5eec78d8520828f00440b540bb87260a1c1d283ad25f10096187814707ca03c4012870d2b2221541a18f0b20b60772012c147025603dc05d8f8f11020f94012845508c20c8420c842f0982136c26685dd08e610443aa871d2c4e235406e885f085a0dec22b4025828e04ac07b80bb1f1e22041f2871306e6009414c829f045616fc20188c104ba095429a860f0e9e19ec78781c082570bdc180830a804b0f9444081471f1e03dc05d8373004a0e1c0958252804b0f9444081471f1e03dc05d8373004a0144181c75500d90b2e0c282cb030e090413c8219067e0c0a012c237004a0c2a11bc4cd09b6589c3d785dd046d0dce1ef83e107f6185c1ee82f7053e136c2ee968686b705d40f5434b89fe044c062825f094604ea19cc1b50f0e59ac0da41e989da047a0ccc341033207a2146c1c7051a005a198c58108a908361069492856b167ca5442b38f1214c210ac8f901c60cc20b1c4d3225256ca0a9c3810fce0df209cc1630272054a0b1c2b32e0d054e1598163056a35f4199821506b61c94169965f0dda060c0a9966d28d90cd69968635265d0ae626b803a856b0ad415c433183a65ba215cc33910fe59d2144c3bd02360a5a12dc6610c11036e2e28f0f0c59034e2c595fa801b034c006917101b6460a0c8c25b0322300213fc27f233a46a41d991a684ff09fc8da83a5234509fe1d6827e8497092c2ff86350c76507a143d32120464c1a102c20501ba037c9a4936d074e4d5a102c205234e46d413fc3a7234108160719193075a46520f0d5450a39072e14f82a108dd06b61b683b7080611ac22a416d82da09fc196825c82db0c8c18f824082cf11ac23a41058932041420041598e121c1c12341518bb21d440ac871c815f13cc242409d85fa1a6405081ac804b0bd412e4011866a11a40d88025035e22047c78011099213342154011804a02ec0d7862f002202bc29f81110ebe027418f81cb091a0bdc01d8bed0642220405d84dd062e0a7c3b940bb84660cba04ec1af0ebe0094008853f015e00ec31784b30bb2027414388810932182414484cd035211dc198878d09d61f4a04ec53f06950096057853f0022044401d862f048a00944b680bb097612cc1858381063e0a84093812f17da0814218806b09ba1824075809d231902ee0578051017606bc2ec80af0c5e00ec012896d0a7e004408883c3018e054423781a9099213341b9818906f9054606384c306020a841ae9627055a13342008189051102ee0d785d9015e18bc01d802512da) (q (ReplayFast.packedGroup 6 0x8743088d3d05e6021c31781b709f607cc101829f05fe311426c851f0e9e53e4415948500f60a0c2858a1d0086189c15342ff849600bc09385fc85f7049c622424b810e0bec113802f0c5e09243148037036e13ec0bf843904961d3cb1a862f043a182417280bf02ca4fea125c2fb044e00bc31782490c5208740db85b10c120b9412542fba1a206da174c1651c650b261648bed0bb61442172c227043a024672480911a3617643f78e8e85c732ec08d812118350b0e8db80dd26dd0a4690080d72691078e0b581e305c50a2608d83b884af004493b81b4833700fc10793d680df01bc14e83b8830b046c05e4167a902015c3eb40fb92820b0c0da40e7805206d401d82e301ce059c07d82910236004465d416780220a2207dc02901f6059c24240fb805206d408d8011035e11ac1e540e7814604fc197834f083e0dd419287090652039c26882fb04620f8c34c8fa3119e235446c881b10021e7c0c2825701f605040cd804309760c1c35342e3828e06d216ec54929b653aa0e1d59304f904fe5d8813f04f904ce1a18011036e06d40be81c3081614ec099427b84f609e613c821f007e4c1a16cc2cf2b610a760378455053a0db216ac4f72f590b2e47983d5089a1124903420d903a0b3c106423b84760b2c8ae822322ad0b2e103822922a508ee8ad9155044a457a0abce41050e38ca0a9c35907190546271812107a1052605f82111b0902fe1138149017e38fc03f823b187502fe0a480bf00ff06dc27d8553036e136427d808500fe142a05fc1b70292089c10e81f302ae344460b80bf05fe039c0c3861109a220f40a888cf1bfa0adc19d815282af138c0938c328293089c0a4850d09c505267498cad043a34b40f984f5036e1364113801b02921f14719414982920bcc72481571b8105263f2804328f202946f1401b830e1844b3d88e111a25214074832d0e120c041b485a70e8621ec3cb87190992006c34381488497092c9fd863f0ca2192ca0d42c5858a0b2c0e881cd23bd0b2e88e81cf22410b168ed91ed03aa447a0d3c397034e4d5c2279372834f112c1b741238bb207ec3ac8323030e0d740d3812311c2125c7e64245a782083c9cb41b7848a06dc271822b036a004428942478fc61fa4a1788d72cfa1f9c12341b7836e08ac0da41b7836e09161138050836f09140db42c3802202f2122c881048906de00881b6813b004401d83ff05d6108c1fe830105de0da421594810139027e04f8522855f0ff43aa8402855b0cec052849f022a0aae172943880cb56441cf8eeb10aa072c032429b85360aac9cd820f27d90aae1118209274d0a6e9e8938f00624f1214bc4d30d5d0a3624e88f9044601c213fc3ef03f109ee97c9309041e4c8213cd2f704524bca135c4410826353c46f404f843a013a12dc02f017900fe1d9803e849b0ec401f424388f200fa11bc471007d08a61d6803e844b0eac01f4223875200fa10fc3a7007d083e1d2803e84130e8c01f4207876a00fa099c76d0265081619d828c832b0ba40ca41a98ebe06a20fcc40924dd07c6293830a80a702ec02941df861e077a069c02701a507be32f820e83c3087c11241c38eda070a0e5c45d0d1905de2b795cc806f00dc0084161843a0b520abc4350075054e1968206824b1dc438141238602090a083c21d02c1028626c8894800f05dc0034031875e00fa003c583000e08140b54007835e001c24388192d3a1d3c30f82050062160c0508107036a00ec097812300ba014a091c06f0246047c26281530642049420c415388d60432091c06f06ea12ec20f834f03f61a64091406f839601ba097c1ad0771041e243861f09fa1b4cabe94a30bf5028630d80078076001c045409d89921344148400783c20bdc10284ef006204bc1de84bf094e0a8404e8429036a00a40fc812729f20ab41e9882b08462344003820907a10276102812f097e00c41de81e1014213f436983cb013a1d3c093846b07a6108c26f957d2932041a04ec12f040a0f2c0f084bf00620ef415080a10076091427e81ef05ba0274014812708d60f4c211805709be104c00395e703b102761028031077a08c42aa866b08460f4404e803e825f160c10280a103c205ac090805d09c502862c18051040a028418d81210975028603980310076559410284ef03ea061c0f8815304d602840da80290bb21f241ba81cb025d028610280310b061db42aa81ef059e09f408f8121084613240508261001217741e8415381a208142778031007601cc0f88707030e07d412286d3067a1b8415b842902a606d401485d902ae1f8c467874310f653dc00d824d22da04841de41578c1e55943f682c502ae206c0aa8ffd0ad220120f8c205007609dc090832482a710a401481b5006201cc0978375025a12ea097c029040a13bc2c1812b06aa20ac46881b5007600c4097838102a607c400383c2825f160c095835510562344104803b006204b4093812f17da001c18b4205802221240da420183f201ca018c177006206d42c1801102d605dc018858300a206d4008830f017a07f6004812109c505de1cd876f0da651540bb41e18b0601420d9c47f007d00a601481b4805700ac225844923dd068e0d18563039a08043fa87f3088a18ac2974191a3ca00ac226931082ef13dc0f04169892205a20a1c50711360cd444d863b0c8e4cd205dc03b0176) (ReplayFast.packedGroup 6 0x1ac06380a5002e030c00940c7856e261c03581c706760454254849f018e0404a23825e818f005419d81150956127c05181330b7e01544c3806b018e00bc03a807d05820814a5585a30d121d3c373811d07d6043c271814f26ae4db410f8290823b58b4a77838a821f12ac24f80550e260fac13d829b09c60d34087811c826707a404540a3800e1cb4051814f027d028e051805502663d3c3b6805100aa072c9ba835325c9072e02a834d06a24caa0a7c1b3048611f2099c2bd01450496090835319760fa439e83bc8147028c29681328147001c032814f014602cc15f8124829f01940b54125824a1384067887722e504ce032853304f9019642a806b0eda3bacac881cb073e185401d850101e21c34099876d000e117c0328eeb2b22534c1cf8619005e00ec02a850102fa06bc3d385bf04aa053c24986eb071609ec033835304ea0a6c082869903ea0baa032c06500a104ce099886884eb20840fa838080cb04cc00a87750a0203c4386803b09ce01920c8c1910dde00aa0c8d2e104ea478a015c02b032109d622592e484970bc417e83b6805b542c016424989be54ac37e424588aa1d54217421d913a087211ac19b296207ce0f982450062088c9c541f3a7d24e8c10493cc833708d402a80830cce05ec00581f328aa080c0ba81b5002201f40c081d309c6066c18e41f3846a10240ba817b28aa020c03e80550302138c0e9c1d30406085407181f2846b515404f419b80aa0b64b3a8008813f08d40cd809f04524e2a11ad3a3280a087c9e6421b843657ca069d2b32732034c8a5422b8c6e505c9f1820f2771089e9819313041e4caa10ec2cf2bd908461e381a5003a4daa105d40d27ba083c9d94203a5f64c2c107932283e74e8c94193cd22c2446496541e581c64c8a0e9d2ad26b64d3492b92e9228a074c88c41dda61a4bf41079324836f4b7c970820f25c906a63a785170d6d067e3fb81e524610676bcd8934831b137490d417fab2601ea0b2c30105dd01ee03d8e42829301eca408e4280f705242048e8b02fe0c8c0c687590292102426c8f9300f63e3cb598165033a3ad46f284cd0a060a84271419d8c5e080a03dc1490812063431784d91f2601541c5819d0c120594101807b25f506760a4808328f105fe2d08eb68293052430684fb02fe2ea20b2c1fb1a6905260a4805904fd05260c685a109b23e4c02a838b033a3a2c3178165050e052497a877b03f618243009396833b18bc69f8ecb1d2a07ec3ac85db02ca4c7c98c877b0c1105269cf835325e904767268e490d32371a043d50d059e136408084fb084e128c13a407b850e3aa202ac08700aa047403d814902ff048465e414980aa089c0438e4282630774090812717b9021e08e807b044e06dc04384d909c9021e0db84f7010e146a096c50d0bb62fb4093811b026102e6a3c860881031364052405584560a7c108811d00aa020409080b9088e05fc096814882ff06dc26c822700f608743048519081208cc1b39617033e09240bf94a92a8e48949058225242505260db85a10422047402a8121044e0474124862904865032096c1b70ba20b9402c819c8103020408e805500f6089c08d84b4810b04847244055854e0154156807b198602060db877b28f202142904055854e01ec5ed87130102047403d821d03e6082cab2805502d204b4396832309e21d540d48149099a24bc28182a1042231b20d4cde9068a3a3a096c21d00f61c4c040805502d2082c08e812d1bd2337c41c81a8825b047403d821d0ebe04b462c8c6b0e7a06a611a8cba825b1d7c08e807b036e04b465d84c90e7a06a464583d918f904b603d82351989015610581b709b2047403d821d03e6102411996170e9e01546458cdf18d60a84096821118f501560db82330e9e13642049617043a1c4c1059565023a07cc19184f100aa37a41508355105250bc125873680ab087403d8c5f036e08cc3a7820b00b20b4c02a819c85a7047403d8cbb0e7a320a02ac21d0e2614640db8a1d05a60b3c119874f09b21024b0b8367023a01ec0f980a72942320c150812d18e6222402a4081854e0204156c07b17b502060db808122490a9e105812702390a7e08e807b044e1392125c21100f6172211ac6c7036d08ce2048520823b01ec58981b709c6047433c8bb1046a102429080590e8219d45d685d1046608745968b590f8a08445a1411d80f62c4c57b811d046b089c5bf420b80f6089c64e42038bb618020b8ce8f2ba23afa098cc5b0262329205fd4b10dda119204fc19b275901fe0b4811d059101ee115807b175a021c03f81b709f6183405f820b024e01fc03d81711d1e0114267802f044e07cc6ba8e5105ca061c04f4171828a06da05fc07b043a34e203fc22b00fe310403dc1b700f6021c868407b849605c43ac8087006e06dc27d821d0c1a01ec27184d508c6559c3bd865d1f9a2cb45d38715175d01ee04381b709f601ec12581710eb200dc0a2874b0416087431781270592059405f407b849605c43ac807b005e18bc3148087036e0874a00877b0406049c0a2874b0c120b249fd4203846a06da0b8cbb1010e06dc27d817104163b0a0b8c087036e13ec3068eaf043a34f41258127099231140d481711c3d01ee12580370c22021c01785fd00f60bec0b8c33b036e031c28f82ad013212bc3a7817080f700bc2fe824b006e)))) (q (q (ReplayFast.packedGroup 6 0x5400981af005e015401d95890082178c23d84e30716120406d814f013e04042ee80f927510106017803d00f2561c03280132b124a34036804d002206d42df801500aa00ec035807503be0254117874f0136010446595250519026e02a8f93049e076424f873e812b1984bb186fa80f30194036804d002206d42df966d007a005400981af005e015401d86810cfa1d3c2e8962d04f601e4035807503be01bc097810503ea010402e8f93049e138c24f84bd0136039408e81150282244a03cc011036a005403685bf00aa1a043a7867d00ca013401e8013035e00bc01d85e3047611ec27184811e1e053ca4d92cd08ee0a1425982f5048101b603294aa809b02540328011036a59b401e801300da0a6415e8179015e06c403b860f009a174403c84c70db6138c093845507be0db412e82312a5d01e60d88011036a59b403c850f007a06bc36e83b880f306bc268803d005e00440da966d02da01e41dc849903ea140a026c1b102f20af400881b5002a0154117874f0146002c146804c815f02540368179057a019400881b50b7e00f400a8013005e015401d84df04920624b7f82cf05ae02bc06d822f0e9e1bd4020828d00ea03f405a843e815f1a0433e86f524be5f240eb843a812b00440da85bf002a004c01780550076526c946867d00ee06c40c496ff1e1d01de00881b50b7e015400a867d0ba21a043a780652cda00f400981af1192233ca178051024e0d3c5d8812906ad01b600881b50b7e01dc04a806c814b06c400881b52cda071204ac0551f1e5bfc402407780aa00440da85bf03060054117874f00ee022404a80a30362137c2f1847b0492097c1c788cb01fa056a051c065002206d4b36803d002600bc03c83b909320d3c5d8835706ea138c3d0805b098d02567c7806c80f3019400881b52cda00f4009818a80ef01ac03a845900db06c400881b52cda071413e406580ca01b427f806b084e04ecb62406d89fe00440da966d002a01540448113069603140524065802206d400a80550076023405794a9097214dc2a0806d084e1d1c305403d90aa01ac1a1876b00f221540359591068600440da80650e1a005400980f100aa00ec0668095082e023c03b876d02fa3c2c01e822f0a1215c4acc82ed096e0c6203cc011067101b600a84270529013618284ba808f0a7415080130779011637897cb2a8100969b6822526ad0056206966d00a2102c271840d06ee59b42068051081a009400a811700e5005608580150eaa10340364025821600543aa966d081a102c02a8353008a3e3c37480a3021e057c15884e3004a14ca022c01502161d54206806d081a011c06a840d008e00542058353063e042cb36812b07ea061c05187070902047c26685dd008a034411883cf00861edc27182690a2501160098132802b103401d808b0326103400a8051008a10342058132808b013400a810d081a102c03984810026114c139804503623e3c037404d8816103400a802f0279005620680e904b6103402380d501d210340c781af02b2177400a8775066e14b40d880bd008a14041cf94390cc601e200ac1af017a00540d8806d065201cc4728787009903a60ac840d031e06bc383810d008e03a419381ad1f1e085c06a83010fce233c08f8231026e01ca0d6c40d081606c408d84e2831f103493b80d082b310342058480821b1034205848107ea011c20681af031e05640868217036105661fa8047081a06bc0c78159002a06c4086c10d01aa0a1c02283cc82b310340d681af008e03440c7803b00aa028c0ac80d506021f9c46780bd01d201cc0c383792b5e047a0d6d277031f102c0c784e28327103402380d4831f10340c7802f0a65063e206818f002614ca0c7c40d008e00ec051808b02b2102c1fa848101aa064c26685dd031d064e143810c831f04ac0b6871d119e235c46d942f10a220bc06883c900da01cc02880d5092a126c39a8187099609b4412413d80a204ce28984e2822f16fc2058055022e064c206804700761db430e834101461ad433d84a9093e2f5208bc07d0425040e989821f2605031e0c7813d022d011e06386692ce2031c331804700aa020c48e4047a062102c27180c70cce19a4331840d0a1e00ec02a80572dfe07840058179008d031e206840b00aa01f404184e30372040cb7f80c7038e053cbc3807282071034081966d010601f402a816b002606b409941c7810601540b7800b0ce605cc0f085bf081a00ec14596ff008d06e60f5816f041906b60b584ff2872044c0ec883b0372570a063c07d01060464081831305165bfc7c980c7093e550423341338816138c206850f00fa0c4c7c980c7093e261208ec133048a0abc08e824b04c104ce0d682f728ea2354400810d023e1a6412c411d86ca1d541b641038266103402a807d0106040c18388b706c5040e0f094a90a82150ca55808d00aa52c4a4e9031038e05e40e581030239072e24f84ff1f2605aa08ed4390df600ec08e41c78af2060a099c40d00aa19cc33b807d010652ac04694a903c235ec00581d90a8605e4a11805503b2523c01d86ff023b1aecb7f816a821f0ff4143825282030a1c1ff85dd05d5031e04180fe81330264018803f262d026697a820725f1004e12b83990132004c00881b48187100c1b6873d076d004e93b805100260e52052c1b104a20992009c33b130e) (q (ReplayFast.packedGroup 6 0x4b0c2c78038822b0a1c0d9939281a7034c08a41178266045a0a3c6f900ba007c0718010812305a40908090828b0a9431e863727ad050601f863d276504fe96a916703aa506a09ed79304de09c490f41358caa193ca0240d381a6081c09a40d381a6088c018938881a7034c9ca4137826e4d1a09dd349049a4db209cc031040e4eb41e290f8826f4d9c01f936481a7083c9df402da7324e5c9ca8135293a00b40694135822a08a401f938481eb00a407a9462823b1be4023401f823a04d4111801e826b4d1c1079354826704cc111803125e504ce982820f25e904be097813327d608a49e14133840e08949e7412fa80e4f6411193f4825707741018633044d04a604f864d0c9204969ed940b041e4ec2009c03f0025048e89d803f226d047e04c9320823b4d5c9b282092691045e983931504124bda08ac11527264e1c11293a0822b04549de821f27cd0456104824d27950446002820924d1001e0d48006810f021c003410f833e001a03dc07b000d04360bf800681030204003410ba24a001a083c297000d041616a8006820319e400340a18142001a07fc219000d03f613f800681f7564c00340f98382001a078c163000d03a6159800681cf434400340e5aaae001a06dc6c7000d03562a9800681a307e400340cfac6a001a066c145000d032e0838006818f076c00340c5ac2e001a061c741000d02f67948006816f06ec00340b5873a001a058c529000d02be3d1800681531f8400340a59e66001a051d50d000d027691980068137599400340959f16001a045c2cd000d0216b08800680f33e740034077aad2001a039c283000d01bea93800680db123c003406b89ee001a032c4d3000d018e27c800680bb1e14003405789f6001a029c78b000d01463bb8006809f1024003404d8ede001a023c521000d011628e80068087146c00340418a2e001a01ec515000d00ee26c800680531354003402185d2391a00fc031268900460088bac8037178405d889c8027001c204805528aa054c97d863125f90046008800709c60d9c204805500b2022400980e50292287416888812d1e5204b088233027e1d3ca558b2d16fe2d645d781fb10c2048c0c88b6d16860a6478b40138552001a008c00709c605140e182c6801b1e240034009ac26001e036801b001a007c1838007066604e405180ef00ae520400486f0800f01cc01d808b000e00f400f9481002206c2003c01f000e006c13e806d005206d401e804303622544b7f801305fa0084177842f08d60ff2010c27d00da00a4230846b0855004e006811e8023046c13e400985ba014a003c00d003609f403680290022011425281e3000e0c4c02780092dfe008402684ef024a019402080470025013e00d8045094a09f4008803b010a09da022c01b00aa12b400d804500da06d40b081470682006c006806d0626015c02e805305ba03fa022c00700da06d40228201009e01b4006801b005201da027c06d036a09f400881b103ce01e2022c011019e138403681b5028e01548f3801b04fa5bfc0a7400d857a003400d806d036a052c0288057028d003615d8055285600ec036942d009e011400d800d02960874a304051809e006c186806d00aa00ec005850504c6221a027c01b00aa016ca2e82db285a1072022c7c7003d006e00d80a2808709f408d803c8037007c2bd806b00a209f4008801b030a06c200dc07300aa00ec03694810c12137406a8029036a07dc99d8771007a010c244801b04a5010e01e805500da00eca4084dd005218240da80d503ee4cec3b883091932010c2198165085d010e02a806d0076520426e80290c1206d406a81f726761dc413e8247016e47ac027806d036a07dc0c3803b008a010c0d5887b05f20daa027c05500da00eca4084dd0c1209f415d81e525d100e609a85670072489a006c175001a00440bd804f2e8205ac036805500760c4c02b805d0fad013e0bd800d00da16f40c08063003e0c1c02780550076059c2dc83630e4a086c37986ed0c4a026c11e85ed09c613ac1f8406380da06d4063869d1d06051a006c01f2ce206040bd806d005206d402a803b0de61bb405180a5001a5db4a4086cd08da067426e860911be138c0828235013a06cc99192cb039e5032006c1810dda028c05286f30b7216f403681b50022015401d878d0e5a001c09f88ad09c2033c0378111033208f412f8341001a018a037c055039200ac26040638dda1bcc036803b0cda10543488177029e55240c6400d8022060437680a3014a01b401d878d000e033c270872d027e03bc2dc85bd05a20b84006825f00c619b482f806f012a47da031c06d036a01540cc823f0222410c0e4806323cd003617082d1016201b40da80550faa24dc006819902210296036801100760a4c2a7878d067a001c14782390195028e03680fb04f9026e0368011019e5264133826b01cd025602a91e3219206948fa824307f501e614483ba80ef5bfc026406d815201ae1a3801e80cb00440fe404d80760ee406183de808300440a8403d802202f200fc27d002214ca009c4cd036a00a43c84011807a00440da8015002600bc02a966d0b7e0194036804d008206c403b860f00d60ee424c834f17620d5c271841f003e1ce42788311082208dc47184bb0f3607d42289321044a4c52035c0a5008301e4032806d009a00440da85bf007a) (ReplayFast.packedGroup 6 0x31e00a801100e2052427240a9808252c40548041009e01141c480710106005406380110df203cc087863701ca4d6a087d3cf01c64d72079c0e501d618dc9b7820f269903ae9b8820f269d039607180dd01d618dc1f880e5237103ae06b80e30586486c072c08f0142537a063c041009e01141c4801500aa1be4040c1b70022038c02a80d701ba479c8c495410102537a054c04f008a0e240388055015202de09580b7018e190410540c7a7c24edc1079412816f193411540a9a962010202bc0c7012a4cb2020c057293a02dc054804f008a0e24041801500aa010499690e525f252a494e9321078e167403e8123265e0ad400881d50366361a020c057016e02a402780710106005402a9455018e0cac3a7803d00820004a5494ab0a8203cc00880a1015a02ec31b80df237502ee06f91bc80af02dc0278045071201c4041801500aa027c13d80110252014602b807f00a2054c05d94790259014600a805101d218a2063c095283e1904a0d40b7809e01141c4801500aa006c05b94a904f502de00a804f003652a402280730152013c1c48071016e19049ec80c1a75e083ca0340b7809e01141c480b9024a02a60278045071201c400a80550026174405c801b00e603aca5481030c7a02da039c04f002a0e4405d95a88027004c0cd80710c920154a2a8278802701c402a80130c62192497e803f0655004e0388055013e0cac0a08012809b0134a12863d267501363298639266901160388083009e005402a8537009a51b402280730b7a025406380a901ca03ac06040e5812a507c072941a815315d42b880a9116a1822063c05500e20054026946d00e616f404a80450a6e013c06380eb01ca4cbca0d83db275e0d4c0ab40eb8ca618e499a83db25fa087ca54930c81cb1904998932d0e5e0f6c97c8e93050e3aba063c05500e20054026946d00e616f404a85370182507c1ed94a90249030602a8071002a0134a3680730b7a025429b80c10c7a4cec1ed94a90205030602a8071002a0134a3680730b7a025429b942507b652a405bd3b9043e4f8a04ac095016e18c43249340816f0254a10863726650256319864d0c8a4cba039c015009a51b429b8071009e015405c94a9071616f402bc0570655011600a804d28da14dc038804f00aa16f402280b9065652a41c58057813e09ec31b8649028a083c9d7404586b200542de804d28da01c4041804f00aa011402b806b0dca0254072809702a1011603985bd008a0b3c00a804d28da01c40278055057200ec04a860900fa0c1ca1c815080e700542de804d28da01c4041804f00aa01cc05b8359008a00ec04a85750c1206f403e82db28720d840a840b7809a020c02a805700d61b9405180e502a101ce29c85370181013629c8537002a018c039804d021e1ad416780b701830ae406040b7802a01cc026808300aa018c35a82db059e05341ac85bd00e2013c3048095871604a40954073802a48c4017804d016e14c40a7407180e601c4045c04f002a0e2c1c6808781b651b203fc015005e019c31440738116021c03f802f022601c400a85bd00e6020c027805500fa066c0ba817b05b2002c08c81708117021c03f802f02260054039808300aa1be40bd800b02c6004203fc071002a18a40338071002a18a4058808702260134063808b002a01c4039815b009e025403f819a811701cc041805502f6002a043d45500e101ce00a8071009e006ca508073012a1822039c04f002a01c400d95a729420d040178055017607bc1c88573104e044a038c1590116005400880711c8e049c00a804f01060e2c0438c4080e300540b0807329520044027838f0116020c02a822d010a01e404b947901460e2c0758153059e06fc03e807103e20484633407180e223e410a822902e604fc6ca408780f2029c043415980e652a40b0808b01060054008807d02b2044e00a804f0022022c0418113012e08b2039c167293a0054027801b0a6e0584039838d02270054008808b010605a404f4073802a004404580831c8e01f409380730146310207fc06500ae013c03e8113020a03fc1c6843c82cf0054045808300aa059c008807d2f0e090c06c82c502b20054008808b010608b403c80a3021a526416882cf0dc65a820b3c07d02cd05a6116947902a5059e00a805503d636520b2c5410a6e41441af949882c7085469c4161802a013c03e818102ea52c446f817b0022022c00a808302c205660398e47014605620b0c055002a022c041804f045a025ca3c815303a5057e02a807d06b5056e00a808b1c8d05660938c4082a7013c00a8091010a143411685d70441054600a814f89ca0042003c0070089052600a802f073e068401b4119817656a415c948680f701ec098411582d2046c1644105aa8e52f419d82aa81934be432193ae817301740104097810a02e2010c5d100aa21640108149012e07b4304808300fa03fc08c802100fa05242e8805510b2025c07f808303da010408a803d0c12001c08281950b8e032430180730299025e01e800f012e5abc0034149804200f403e811309c607b43048085001a139208ac89d295100860f6889d2952008201cc50d05c60454173850c8043497c069805503da00342b586ed0df21bcc30185c1071a045c00f817b02ea051c1a68021000a4e4c011803882674f9c98a915b22f24b0a01cd3ef27da))) (q (ReplayFast.packedGroup 6 0x353c00086f3008d002e00180cf11bd001e001806b000e033c1c54007800201da002c05522aa4c1c93481a32579000e0008047001e001402a800300ea034405c88f1000e045c01a81f3034a05ec00686f90016007c1a68d10800700040078005000652c401b400f8002011c0028147000f52c4002c0030012000402a80d3000a001c0188207229e01d4a2a804701a2032405c81391d1d001e00280090002004406980150076019407180df026e010415e80b2800b0004069800300120154002931522b64f9c03a9455008e03449f580b90c7a006a002c0010006002400e800700ea011c0688004800f457c126914c80070004023800100c2015400380030111001605c81350035000e000800301a605e400280090022005c00a80130076019401480ad0166003c0a5805e800f00f4001800101a6055402a80150076019401494ab030602e4002801700060074004801100c2000400682bd0072001c01780cb024e0a02001d4b10005006e4788e8e8007002400d817b0022005c01e815500c2000402a8117039a008493093870b223eac0348fe10fb2000c3e68831008e039c9d1800d0242528440f4021800205ec0028017007a009c10481110046011c37986ed0df20a6c9e982a3003d006e0028017007a05540308009000201542cb8593022e07acbc38d950c864f3c10493a4800b006c000801700aa4c549c98009002200f40bd8005005a4ef488c81ff19c64fa40238021001a033402c84e4805b52c400dc03d0002005c9c980d3295200040aa806100aa04cc3158899262a4f9c2c3855b0b3a101c9f540178092005c00d800900220004016919f01c20112016c049002e006c10780090022037c00094b12349006e00b80490012004400080df0081005e024803d0002015402580d301320134a69808f002e00cc00d803f27ee163c45281092a8e01ac06a94df2ac20dfca62401b8002034c0478017006600f4030800920664e542c388a50212551ca54945500d6116c01680f50035013600080490012004402680d923fd0136000804900960024008803f01b24842025d4b100120044000804a809300240088001009252c4025c18101c6007a024c049040e00c400080d30012004400a80d900760194a6f92028093081c01880090022012406f91a28093002400880e3006201160048011008a037c8c840458002047201ec03d008a0124018820704464adca5892b080930004959803f041e4b14a5892ba808b00040ba949d01a501068cf803f235d00f6000803d0b9600f4020824d008a52749644045a96200f2020c03d293a4ad201ec00101a600f40ba92b4807b00f400080d3041205d495e403d8002034c0ba92c2806f45348aa820922b500d688190f7041243ea00ec00100aa047c12692f6800f02cc0ae8006802b0004021806b2955004e09d80dd000f46d412691a08003001c0328083009e005402a807d00025274a5894a929560ad4a2a808d0afe14dc00d806b082655f4008810702ca0e340478013003a02bc42584050a1602aa00ed32f22224ebc8b492d70422506a000c00700e2013c00a8055003a237c78d838d0002021c0224001802a001c027801d11be004402a8f1b00e21d3c01e8001006a0cac07180df01b2010442c8049045246ec911803726ed01260a2930a808300d400e8f1b009e237c038805500820514a4b930880830054003804f003a237c00880711e36015401a832b01b2038c3a78001007a08a402090a101764de401b9224808301c400e8f1b009e237c02a8035065608a400a80070022036406f80e30e9e000401e86371ff24b9c8c591e9006f10dc45f8104806b022c00ec0710106013c00a8055003a02e4008803500a2027a01ac01d000e019400a8175006a164c06d86f30b7a51bc314843b2f920e0c20b80ec806b0054003801d006e00d437c8011007a01f402a81eb01b602bc3798441020a103a01bc03d082602fa01ac6f9002a004401e804f017201f40038071010601540178067013a01fc19d803703b21bb40ba978702f602d407180df130a01048cc401d80e2015400e80b7003a001c04d8015006a15ac0c0815f01b603ec078801101fe551c2074035800e019405e805500e2007401a80150022013c041809700fa139403685310092012c10f81030c7a4ee2025d421266645ac2e481d112790126024827b0c820302024c21f0ca618e497e4035806a01249f1863d262501263298639261900d69ec93090c824f6a00ec01d000e013c00a819b0036036ca50401d80fa001c21080710106013c00a80550ba2013403f80730026015c008864d25f2439489d8561006a0f1c00e8385106e1ea40258049032e03dc09680a5022901ce026807f0ba2001c041804f002a01540bd80f901f60044005809080af17440038421010601540099113266645ac9d88035034a0f1c00e85611066012a026c5d100e2015405b404580ae025402640418ada184412188f91a79001e02080150102020c0278055008a03bc01d80790146042cba7872b00fa05d405082d9012602c4003404581020054008804101f60114039804f071201c40418055033601fc0bd800b0259020600a804f0152006ca548041008a0e2402a80c703020202063c041002a013c0548045071202e400d94a90302020c04b80fb0022031c1f8810f29be03ac07180dd2371) (q (ReplayFast.packedGroup 4 0x3ca024007800600141c6857724be00343ee8007010a00041c580470012019403784e329564f34007c05d012100360008003000a0e2c032806f09c613940008003000a0e2c032804300c6011c037925f071a138c00394ab0016015402980e928da04bc0a18c4102361722004c001000600141c5806500de138c0038009008d00160028001008e033400380110013090c086800d0025001606683bf000e52ac00580030002015400480750a56005c00c93bd279a4c1c09a8015001e05cc0bc8004802b037406b80148033005c0058001001201d402c805b000614ac02380cd00aa13941a3805300324f9c99081352bed00660058001000e52ac11d8055044a4c549f48649295e4b0c0b788b90031005e0008047002301740084015a34e551c904400980aa000407e80c30112011c0668009001a0044272800900220004023800d03da040406680072956002c001808506ce550c4448405025d003e0129364801700542c9800311be003c0008029018a52840bb800b05be029c07d8011019a1392007c001001d005600188df019a001c00595470012004400188df019a001c0008047001a1bb437c83f100f605d41498011000e22b400080550486069c165802b07420d34321813d1c09004e1218130801f1994023400b800605dc46f800b0952) (ReplayFast.packedGroup 1 0x18005071600342368003000a0e342bb925f001a1f7404280010716019403780470012138c00580070022089400793e88023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37297 : (runProg 6 (evenMask 217) (s37297,get4 s37297 0) p37297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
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
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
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
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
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
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [12] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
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
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [12] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 43] [12] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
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
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h39 h68 h72 h80 h84 h103 h108 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u84 (R u72 (R u68 Z173 68) 72) 84)
  have u66 := (R u84 (R u72 (R u68 Z179 68) 72) 84)
  have u76 := (R u84 (R u72 (R u68 Z184 68) 72) 84)
  have u100 := (R u84 (R u72 (R u68 Z186 68) 72) 84)
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37297 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,Z6476,(R u1 Z3 1)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z4392 u39 39) u103 103),(R Z7355 u108 108),(R (R Z1224 u8 8) u20 20)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5116,Z7814,(R (R Z2054 u8 8) u39 39)⟩,⟨Z2780,Z5657,Z2780,Z2780⟩⟩,⟨⟨(R u72 (R u68 Z391 68) 72),Z3756,Z6624,(R u72 (R u68 Z391 68) 72)⟩,⟨Z1390,(R Z4564 u100 100),(R Z7546 u108 108),Z1390⟩,⟨Z2260,Z5238,Z2260,Z2260⟩,⟨Z2891,(R Z5781 u100 100),Z2891,Z2891⟩⟩,⟨⟨(R Z719 u80 80),(R Z4070 u76 76),Z7008,(R Z719 u80 80)⟩,⟨(R u29 Z1509 29),(R Z4919 u76 76),Z7650,(R u29 Z1509 29)⟩,⟨(R u109 Z2424 109),Z5439,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z6068,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),Z4200,Z7224,(R u84 (R u68 Z1035 68) 84)⟩,⟨Z1735,(R Z5005 u76 76),Z7729,Z1735⟩,⟨(R u49 Z2576 49),(R Z5549 u100 100),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3305,Z6288,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,Z6516,(R u1 Z44 1)⟩,⟨(R u72 Z1241 72),Z4454,(R Z7382 u108 108),(R u72 Z1241 72)⟩,⟨Z2136,Z5144,Z7839,Z2136⟩,⟨Z2831,Z5688,Z2831,Z2831⟩⟩,⟨⟨Z475,Z3799,Z6658,Z475⟩,⟨Z1425,(R (R Z4623 u39 39) u103 103),Z7574,Z1425⟩,⟨(R u109 Z2314 109),Z5262,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z2975 124),Z5809,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4102 u76 76),Z7064,(R u16 Z783 16)⟩,⟨(R u29 Z1556 29),(R Z4952 u76 76),(R Z7667 u108 108),(R u29 Z1556 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R (R Z5465 u39 39) u100 100) u103 103),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3195,Z6099,Z3195,Z3195⟩⟩,⟨⟨Z1107,Z4227,(R Z7250 u108 108),Z1107⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5025 u76 76),(R Z7748 u108 108),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u113 Z2615 113),Z5571,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3339,(R Z6376 u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z244,Z3645,Z6552,Z244⟩,⟨Z1307,Z4500,Z7504,Z1307⟩,⟨(R Z2186 u108 108),(R (R Z5168 u39 39) u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2849,(R (R Z5725 u39 39) u103 103),Z2849,Z2849⟩⟩,⟨⟨Z537,Z3854,Z6712,Z537⟩,⟨(R u29 Z1469 29),Z4670,Z7604,(R u29 Z1469 29)⟩,⟨(R u45 Z2331 45),(R (R Z5288 u39 39) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3019,(R (R Z5834 u39 39) u103 103),Z3019,Z3019⟩⟩,⟨⟨Z883,Z4136,Z7119,Z883⟩,⟨(R u93 Z1594 93),(R Z4970 u76 76),Z7684,(R u93 Z1594 93)⟩,⟨(R u113 Z2511 113),Z5489,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3254,Z6150,Z3254,Z3254⟩⟩,⟨⟨Z1144,Z4322,Z7285,Z1144⟩,⟨Z1936,(R Z5045 u76 76),Z7771,Z1936⟩,⟨Z2681,Z5599,Z2681,Z2681⟩,⟨Z3458,Z6412,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z300,Z3712,Z6584,Z300⟩,⟨Z1354,Z4534,(R Z7524 u108 108),Z1354⟩,⟨Z2234,Z5215,Z2234,Z2234⟩,⟨Z2868,Z5746,Z2868,Z2868⟩⟩,⟨⟨Z581,Z3882,Z6974,Z581⟩,⟨(R u93 Z1493 93),Z4719,Z7634,(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),Z5312,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3044,Z5930,Z3044,Z3044⟩⟩,⟨⟨(R Z960 u20 20),Z4163,(R Z7153 u108 108),(R Z960 u20 20)⟩,⟨(R Z1656 u80 80),(R Z4987 u76 76),Z7703,(R Z1656 u80 80)⟩,⟨(R u49 Z2528 49),Z5526,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3280,Z6224,Z3280,Z3280⟩⟩,⟨⟨Z1187,Z4362,Z7331,Z1187⟩,⟨Z1966,Z5069,Z7790,Z1966⟩,⟨Z2757,Z5621,Z2757,Z2757⟩,⟨Z3506,Z6450,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3572,Z6482,(R u1 Z11 1)⟩,⟨Z1229,Z4414,(R Z7363 u108 108),Z1229⟩,⟨(R u72 Z2071 72),Z5121,(R Z7821 u108 108),(R u72 Z2071 72)⟩,⟨Z2784,(R Z5665 u100 100),Z2784,Z2784⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3761,(R Z6630 u108 108),(R (R u72 Z403 72) u80 80)⟩,⟨Z1403,(R (R Z4591 u39 39) u103 103),(R Z7550 u108 108),Z1403⟩,⟨(R Z2268 u60 60),Z5243,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u113 Z2921 113),(R (R Z5789 u39 39) u103 103),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z724,(R (R Z4082 u76 76) u100 100),(R Z7017 u108 108),Z724⟩,⟨(R u93 Z1529 93),(R Z4924 u76 76),Z7654,(R u93 Z1529 93)⟩,⟨(R u16 Z2442 16),(R Z5444 u100 100),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6076 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u29 Z1051 29),Z4207,(R Z7231 u108 108),(R u29 Z1051 29)⟩,⟨(R Z1759 u100 100),(R Z5010 u76 76),Z7735,(R Z1759 u100 100)⟩,⟨(R u49 Z2587 49),Z5553,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R u124 Z3309 124),Z6353,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,Z6530,(R u1 Z101 1)⟩,⟨(R u84 Z1245 84),Z4466,Z7391,(R u84 Z1245 84)⟩,⟨Z2156,(R (R (R Z5149 u39 39) u100 100) u103 103),Z2156,Z2156⟩,⟨(R Z2837 u103 103),(R (R (R Z5709 u39 39) u100 100) u103 103),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z504,Z3820,Z6672,Z504⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z4632 u39 39) u103 103),Z7579,(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2318 109),(R (R (R Z5269 u39 39) u100 100) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z2983 124),(R (R Z5817 u39 39) u103 103),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u16 Z790 16),(R Z4114 u76 76),Z7086,(R u16 Z790 16)⟩,⟨(R u29 Z1566 29),(R (R Z4956 u76 76) u100 100),(R Z7671 u108 108),(R u29 Z1566 29)⟩,⟨(R u49 Z2492 49),(R Z5471 u100 100),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3208,Z6118,Z3208,Z3208⟩⟩,⟨⟨Z1117,Z4236,Z7259,Z1117⟩,⟨Z1823,(R (R (R Z5030 u39 39) u76 76) u103 103),(R Z7752 u108 108),Z1823⟩,⟨Z2628,Z5577,Z2628,Z2628⟩,⟨Z3375,Z6384,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),Z3652,Z6564,(R Z269 u8 8)⟩,⟨Z1316,(R Z4514 u100 100),Z7508,Z1316⟩,⟨Z2197,Z5173,Z2197,Z2197⟩,⟨Z2853,(R (R Z5730 u39 39) u103 103),Z2853,Z2853⟩⟩,⟨⟨(R (R Z559 u67 67) u76 76),Z3861,Z6921,(R (R Z559 u67 67) u76 76)⟩,⟨(R u29 Z1475 29),Z4676,(R Z7612 u108 108),(R u29 Z1475 29)⟩,⟨(R u45 Z2335 45),Z5293,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3024 u60 60),Z5841,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R Z907 u20 20),Z4143,Z7128,(R Z907 u20 20)⟩,⟨(R u16 Z1616 16),(R Z4974 u76 76),(R Z7690 u108 108),(R u16 Z1616 16)⟩,⟨(R u113 Z2515 113),Z5499,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3260,Z6165,Z3260,Z3260⟩⟩,⟨⟨Z1152,(R Z4330 u100 100),Z7307,Z1152⟩,⟨Z1945,(R Z5052 u76 76),Z7775,Z1945⟩,⟨(R u113 Z2714 113),Z5603,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3472,(R Z6421 u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R Z325 u8 8) u39 39),Z3718,Z6596,(R (R Z325 u8 8) u39 39)⟩,⟨Z1359,Z4540,(R Z7532 u108 108),Z1359⟩,⟨(R Z2238 u108 108),Z5220,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2874,(R (R (R Z5753 u39 39) u100 100) u103 103),Z2874,Z2874⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3886,Z6981,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1497 93),(R Z4906 u76 76),Z7638,(R u93 Z1497 93)⟩,⟨Z2382,(R (R Z5423 u39 39) u103 103),Z2382,Z2382⟩,⟨(R u124 Z3080 124),Z6035,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z980,Z4171,Z7159,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4992 u76 76) u100 100),Z7707,(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),(R Z5532 u100 100),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3293,Z6240,Z3293,Z3293⟩⟩,⟨⟨Z1196,Z4368,Z7337,Z1196⟩,⟨Z1971,Z5091,(R Z7798 u108 108),Z1971⟩,⟨Z2768,(R (R Z5628 u39 39) u103 103),Z2768,Z2768⟩,⟨Z3531,Z6456,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3578,Z6492,(R u65 Z29 65)⟩,⟨(R u84 (R u72 Z1233 72) 84),Z4422,Z7371,(R u84 (R u72 Z1233 72) 84)⟩,⟨(R u45 Z2084 45),(R (R Z5130 u39 39) u103 103),(R Z7825 u108 108),(R u45 Z2084 45)⟩,⟨Z2796,(R Z5671 u100 100),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z440 65),Z3765,(R Z6640 u108 108),(R u65 Z440 65)⟩,⟨Z1409,Z4602,Z7559,Z1409⟩,⟨(R u45 Z2301 45),Z5251,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2942,(R (R Z5794 u39 39) u103 103),Z2942,Z2942⟩⟩,⟨⟨(R Z771 u80 80),(R Z4088 u76 76),Z7023,(R Z771 u80 80)⟩,⟨(R u93 Z1533 93),(R Z4928 u76 76),Z7658,(R u93 Z1533 93)⟩,⟨(R u16 Z2455 16),Z5455,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6084,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4214 u100 100),Z7238,(R u93 Z1082 93)⟩,⟨(R Z1763 u66 66),(R (R Z5015 u76 76) u100 100),Z7740,(R Z1763 u66 66)⟩,⟨(R u49 Z2591 49),(R (R Z5560 u39 39) u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3319,Z6360,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3620,Z6538,(R Z113 u4 4)⟩,⟨(R u29 Z1255 29),(R Z4474 u100 100),Z7492,(R u29 Z1255 29)⟩,⟨Z2160,(R Z5156 u100 100),Z2160,Z2160⟩,⟨Z2841,(R Z5716 u100 100),Z2841,Z2841⟩⟩,⟨⟨(R Z510 u66 66),Z3826,Z6680,(R Z510 u66 66)⟩,⟨(R u124 Z1443 124),(R (R Z4642 u39 39) u103 103),Z7588,(R u124 Z1443 124)⟩,⟨(R u109 Z2322 109),Z5279,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z2987 124),(R (R Z5823 u39 39) u103 103),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z4119 u76 76),Z7094,(R u16 (R Z803 u8 8) 16)⟩,⟨(R u93 Z1580 93),(R Z4960 u76 76),Z7676,(R u93 Z1580 93)⟩,⟨(R u49 Z2496 49),Z5476,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3232,Z6128,Z3232,Z3232⟩⟩,⟨⟨Z1125,Z4246,Z7267,Z1125⟩,⟨Z1830,(R (R (R Z5035 u39 39) u76 76) u103 103),Z7758,Z1830⟩,⟨(R (R Z2652 u20 20) u60 60),Z5583,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3385,Z6396,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u72 Z277 72),Z3675,Z6570,(R u72 Z277 72)⟩,⟨Z1327,Z4519,Z7514,Z1327⟩,⟨Z2210,Z5186,Z2210,Z2210⟩,⟨Z2857,Z5734,Z2857,Z2857⟩⟩,⟨⟨(R u16 Z566 16),Z3874,Z6951,(R u16 Z566 16)⟩,⟨(R u93 Z1485 93),Z4696,(R Z7616 u108 108),(R u93 Z1485 93)⟩,⟨(R u45 Z2339 45),Z5298,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3030 124),Z5856,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z927,(R Z4150 u100 100),Z7136,Z927⟩,⟨(R u16 Z1625 16),(R Z4979 u76 76),Z7694,(R u16 Z1625 16)⟩,⟨(R u113 Z2519 113),(R (R Z5513 u39 39) u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3266,Z6186,Z3266,Z3266⟩⟩,⟨⟨Z1158,(R (R Z4338 u39 39) u103 103),Z7312,Z1158⟩,⟨Z1949,Z5059,(R Z7779 u108 108),Z1949⟩,⟨Z2734,(R (R (R Z5609 u39 39) u100 100) u103 103),Z2734,Z2734⟩,⟨Z3493,Z6430,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z340,Z3725,(R Z6604 u108 108),Z340⟩,⟨Z1369,Z4550,Z7538,Z1369⟩,⟨Z2244,Z5226,Z2244,Z2244⟩,⟨Z2878,(R (R (R Z5763 u39 39) u100 100) u103 103),Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4052 u76 76),Z6987,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),(R Z4910 u76 76),Z7642,(R u29 Z1501 29)⟩,⟨(R u45 Z2394 45),Z5430,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 Z3087 124),Z6052,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u84 (R u68 Z1021 68) 84),Z4182,Z7176,(R u84 (R u68 Z1021 68) 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4996 u76 76),(R Z7714 u108 108),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),Z5536,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u124 Z3297 124),Z6252,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z1200,Z4379,Z7342,Z1200⟩,⟨Z1975,Z5097,(R Z7802 u108 108),Z1975⟩,⟨Z2772,Z5638,Z2772,Z2772⟩,⟨Z3542,Z6464,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3585,Z6504,(R u1 Z40 1)⟩,⟨(R u72 Z1237 72),(R (R Z4438 u39 39) u103 103),(R Z7377 u108 108),(R u72 Z1237 72)⟩,⟨(R u109 Z2121 109),(R (R Z5140 u39 39) u103 103),(R Z7831 u108 108),(R u109 Z2121 109)⟩,⟨Z2818,(R (R Z5682 u39 39) u103 103),Z2818,Z2818⟩⟩,⟨⟨Z455,Z3793,(R Z6650 u108 108),Z455⟩,⟨Z1413,Z4614,Z7569,Z1413⟩,⟨(R u45 Z2308 45),(R Z5258 u100 100),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2965,Z5798,Z2965,Z2965⟩⟩,⟨⟨Z776,(R Z4094 u76 76),Z7035,Z776⟩,⟨Z1552,(R Z4932 u76 76),Z7662,Z1552⟩,⟨(R Z2482 u108 108),Z5459,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3180,Z6092,Z3180,Z3180⟩⟩,⟨⟨Z1096,Z4220,Z7244,Z1096⟩,⟨Z1789,(R (R Z5020 u76 76) u100 100),Z7744,Z1789⟩,⟨(R u113 Z2605 113),(R (R Z5565 u39 39) u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3328,Z6368,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3639,(R Z6544 u108 108),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),Z4490,Z7500,(R u93 Z1292 93)⟩,⟨Z2182,Z5163,Z2182,Z2182⟩,⟨Z2845,Z5720,Z2845,Z2845⟩⟩,⟨⟨Z519,Z3843,Z6696,Z519⟩,⟨(R u84 Z1450 84),Z4651,Z7596,(R u84 Z1450 84)⟩,⟨(R u109 Z2326 109),Z5284,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2991,(R (R Z5828 u39 39) u103 103),Z2991,Z2991⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4130,(R Z7111 u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),(R Z4965 u76 76),Z7680,(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),(R (R Z5484 u39 39) u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3237,(R Z6144 u108 108),Z3237,Z3237⟩⟩,⟨⟨Z1137,Z4314,(R Z7274 u108 108),Z1137⟩,⟨(R u109 Z1905 109),(R Z5040 u76 76),Z7765,(R u109 Z1905 109)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z5592,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩,⟨Z3432,Z6402,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u72 Z288 72),Z3694,(R Z6576 u108 108),(R u72 Z288 72)⟩,⟨Z1333,Z4526,Z7518,Z1333⟩,⟨Z2215,Z5209,Z2215,Z2215⟩,⟨Z2864,Z5741,Z2864,Z2864⟩⟩,⟨⟨(R u16 Z572 16),Z3878,Z6970,(R u16 Z572 16)⟩,⟨(R u93 Z1489 93),Z4707,Z7625,(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),Z5305,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3034 124),Z5865,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z954,(R (R Z4158 u39 39) u103 103),Z7144,Z954⟩,⟨Z1650,(R (R (R Z4983 u39 39) u76 76) u103 103),Z7699,Z1650⟩,⟨(R u49 Z2524 49),Z5520,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3273,Z6200,Z3273,Z3273⟩⟩,⟨⟨Z1172,Z4350,Z7319,Z1172⟩,⟨Z1960,Z5064,Z7783,Z1960⟩,⟨Z2749,(R Z5613 u100 100),Z2749,Z2749⟩,⟨Z3500,Z6440,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u72 Z383 72),Z3735,Z6612,(R u72 Z383 72)⟩,⟨Z1381,(R (R (R Z4558 u39 39) u100 100) u103 103),Z7542,Z1381⟩,⟨Z2251,Z5231,Z2251,Z2251⟩,⟨Z2886,(R Z5770 u100 100),Z2886,Z2886⟩⟩,⟨⟨(R u16 Z682 16),(R Z4062 u76 76),Z6995,(R u16 Z682 16)⟩,⟨(R u29 Z1505 29),(R Z4914 u76 76),Z7646,(R u29 Z1505 29)⟩,⟨(R u109 Z2411 109),Z5434,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u124 Z3096 124),Z6060,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),Z4194,Z7204,(R u84 (R u68 Z1029 68) 84)⟩,⟨Z1712,(R Z5001 u76 76),Z7719,Z1712⟩,⟨(R u113 Z2557 113),(R (R (R Z5543 u39 39) u100 100) u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u124 Z3301 124),Z6272,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z1210,Z4386,Z7349,Z1210⟩,⟨Z2042,Z5109,Z7807,Z2042⟩,⟨Z2776,Z5648,Z2776,Z2776⟩,⟨Z3548,Z6470,Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3568,Z6478,(R u1 Z4 1)⟩,⟨(R (R Z1226 u8 8) u20 20),Z4402,Z7356,(R (R Z1226 u8 8) u20 20)⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5117 u100 100),Z7816,(R (R Z2055 u8 8) u39 39)⟩,⟨Z2781,Z5658,Z2781,Z2781⟩⟩,⟨⟨(R u72 (R u68 Z392 68) 72),Z3758,Z6626,(R u72 (R u68 Z392 68) 72)⟩,⟨Z1393,(R Z4570 u100 100),(R Z7547 u108 108),Z1393⟩,⟨(R Z2265 u60 60),(R (R Z5239 u39 39) u103 103),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z2892,(R Z5782 u100 100),Z2892,Z2892⟩⟩,⟨⟨(R Z720 u80 80),(R Z4074 u76 76),(R Z7009 u108 108),(R Z720 u80 80)⟩,⟨(R u29 Z1510 29),(R Z4920 u76 76),Z7651,(R u29 Z1510 29)⟩,⟨(R Z2433 u103 103),Z5441,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z6070,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u84 Z1037 84),Z4202,Z7227,(R u84 Z1037 84)⟩,⟨Z1736,(R Z5006 u76 76),Z7731,Z1736⟩,⟨(R u49 Z2577 49),(R Z5550 u100 100),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3306,Z6292,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,Z6520,(R u1 Z45 1)⟩,⟨Z1242,Z4456,Z7383,Z1242⟩,⟨Z2150,Z5146,Z7844,Z2150⟩,⟨(R Z2834 u103 103),Z5693,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z478,Z3800,Z6660,Z478⟩,⟨(R Z1434 u20 20),(R (R Z4627 u39 39) u103 103),Z7576,(R Z1434 u20 20)⟩,⟨(R u109 Z2315 109),Z5263,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z2976 124),Z5810,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4104 u76 76),Z7082,(R u16 Z784 16)⟩,⟨(R u29 Z1557 29),(R Z4953 u76 76),(R Z7668 u108 108),(R u29 Z1557 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z5467 u100 100),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3205,Z6100,Z3205,Z3205⟩⟩,⟨⟨Z1108,Z4231,Z7251,Z1108⟩,⟨Z1819,(R Z5027 u76 76),(R Z7749 u108 108),Z1819⟩,⟨(R u113 Z2616 113),Z5572,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3343,Z6378,Z3343,Z3343⟩⟩⟩,⟨⟨⟨Z247,Z3647,Z6554,Z247⟩,⟨Z1309,Z4506,(R Z7505 u108 108),Z1309⟩,⟨Z2187,(R (R Z5170 u39 39) u103 103),Z2187,Z2187⟩,⟨Z2850,(R (R Z5726 u39 39) u103 103),Z2850,Z2850⟩⟩,⟨⟨Z550,Z3855,(R Z6894 u108 108),Z550⟩,⟨(R u29 Z1470 29),Z4671,(R Z7605 u108 108),(R u29 Z1470 29)⟩,⟨(R u45 Z2332 45),(R (R Z5290 u39 39) u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3021 u60 60),(R (R Z5837 u39 39) u103 103),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z900,Z4138,(R Z7121 u108 108),Z900⟩,⟨(R u93 Z1595 93),(R (R (R Z4971 u39 39) u76 76) u103 103),Z7686,(R u93 Z1595 93)⟩,⟨(R u113 Z2512 113),Z5494,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3255,Z6154,Z3255,Z3255⟩⟩,⟨⟨Z1145,Z4326,Z7286,Z1145⟩,⟨Z1937,(R Z5046 u76 76),Z7772,Z1937⟩,⟨(R u49 Z2682 49),(R (R Z5600 u39 39) u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3465,Z6414,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3713,Z6586,(R Z321 u8 8)⟩,⟨Z1355,Z4535,Z7525,Z1355⟩,⟨Z2235,Z5216,Z2235,Z2235⟩,⟨Z2869,Z5748,Z2869,Z2869⟩⟩,⟨⟨(R u16 Z584 16),Z3883,(R Z6975 u108 108),(R u16 Z584 16)⟩,⟨(R u93 Z1494 93),Z4730,Z7635,(R u93 Z1494 93)⟩,⟨(R u109 Z2364 109),Z5420,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3045,Z6029,Z3045,Z3045⟩⟩,⟨⟨(R u84 Z967 84),Z4166,(R Z7154 u108 108),(R u84 Z967 84)⟩,⟨(R Z1657 u80 80),(R Z4989 u76 76),Z7704,(R Z1657 u80 80)⟩,⟨(R u49 Z2529 49),Z5527,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3284,Z6228,Z3284,Z3284⟩⟩,⟨⟨Z1190,Z4364,Z7332,Z1190⟩,⟨Z1967,Z5071,Z7793,Z1967⟩,⟨Z2762,Z5623,Z2762,Z2762⟩,⟨Z3527,Z6451,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3574,Z6484,(R u1 Z12 1)⟩,⟨(R u72 Z1230 72),Z4416,Z7366,(R u72 Z1230 72)⟩,⟨(R u72 Z2072 72),Z5122,(R Z7822 u108 108),(R u72 Z2072 72)⟩,⟨Z2785,(R Z5666 u100 100),Z2785,Z2785⟩⟩,⟨⟨Z406,Z3762,(R Z6632 u108 108),Z406⟩,⟨Z1406,(R (R Z4592 u39 39) u103 103),(R Z7551 u108 108),Z1406⟩,⟨(R u45 Z2297 45),Z5246,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u113 Z2928 113),(R (R Z5790 u39 39) u103 103),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4083 u76 76) u100 100),(R Z7018 u108 108),(R u16 Z729 16)⟩,⟨(R u93 Z1530 93),(R Z4925 u76 76),Z7655,(R u93 Z1530 93)⟩,⟨Z2446,(R (R Z5446 u39 39) u103 103),Z2446,Z2446⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6078,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u93 Z1070 93),Z4210,Z7232,(R u93 Z1070 93)⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z5011 u76 76),Z7736,(R (R Z1760 u66 66) u100 100)⟩,⟨(R u49 Z2588 49),Z5554,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3310,Z6354,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3615,Z6532,(R u1 Z102 1)⟩,⟨(R u84 (R u72 Z1246 72) 84),Z4467,Z7396,(R u84 (R u72 Z1246 72) 84)⟩,⟨Z2157,(R Z5150 u100 100),Z2157,Z2157⟩,⟨(R Z2838 u103 103),(R Z5712 u100 100),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z3821,Z6673,(R (R Z506 u66 66) u76 76)⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z4634 u39 39) u103 103),(R Z7581 u108 108),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2319 109),(R Z5271 u100 100),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z2984 124),(R (R Z5818 u39 39) u103 103),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u16 Z793 16),(R Z4115 u76 76),Z7087,(R u16 Z793 16)⟩,⟨(R u29 Z1567 29),(R Z4957 u76 76),(R Z7672 u108 108),(R u29 Z1567 29)⟩,⟨(R u49 Z2493 49),(R Z5472 u100 100),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3209,Z6120,Z3209,Z3209⟩⟩,⟨⟨Z1119,Z4238,Z7264,Z1119⟩,⟨Z1824,(R (R (R Z5031 u39 39) u76 76) u103 103),(R Z7753 u108 108),Z1824⟩,⟨(R Z2649 u60 60),Z5579,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3378,Z6386,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3671,Z6565,(R Z270 u8 8)⟩,⟨Z1321,(R Z4515 u100 100),Z7511,Z1321⟩,⟨Z2198,Z5174,Z2198,Z2198⟩,⟨Z2854,(R (R Z5731 u39 39) u103 103),Z2854,Z2854⟩⟩,⟨⟨(R (R Z560 u67 67) u76 76),Z3866,(R Z6925 u108 108),(R (R Z560 u67 67) u76 76)⟩,⟨(R u29 Z1477 29),Z4679,(R Z7613 u108 108),(R u29 Z1477 29)⟩,⟨(R u45 Z2336 45),Z5294,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3026 124),Z5842,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u84 Z920 84),Z4146,Z7129,(R u84 Z920 84)⟩,⟨Z1617,(R Z4975 u76 76),Z7691,Z1617⟩,⟨(R u113 Z2516 113),Z5501,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3261,Z6168,Z3261,Z3261⟩⟩,⟨⟨Z1153,(R Z4332 u100 100),Z7308,Z1153⟩,⟨Z1946,(R Z5053 u76 76),(R Z7776 u108 108),Z1946⟩,⟨(R u113 Z2719 113),Z5604,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3488,(R Z6424 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u72 Z328 72),Z3719,Z6598,(R u72 Z328 72)⟩,⟨Z1360,Z4546,Z7533,Z1360⟩,⟨(R Z2239 u108 108),Z5221,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2875,(R Z5754 u100 100),Z2875,Z2875⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z3899 u76 76),Z6982,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1498 93),(R Z4907 u76 76),Z7639,(R u93 Z1498 93)⟩,⟨(R u45 Z2383 45),Z5425,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3082 124),Z6046,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z988 u67 67),Z4172,Z7162,(R Z988 u67 67)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4993 u76 76),Z7711,(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),Z5533,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3294,Z6244,Z3294,Z3294⟩⟩,⟨⟨Z1197,Z4370,Z7338,Z1197⟩,⟨Z1972,Z5093,(R Z7799 u108 108),Z1972⟩,⟨Z2769,(R (R Z5631 u39 39) u103 103),Z2769,Z2769⟩,⟨Z3533,Z6458,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3579,Z6494,(R u65 Z31 65)⟩,⟨(R u84 Z1234 84),Z4426,Z7373,(R u84 Z1234 84)⟩,⟨(R u109 Z2110 109),Z5133,(R Z7826 u108 108),(R u109 Z2110 109)⟩,⟨(R Z2810 u39 39),(R (R Z5672 u39 39) u103 103),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z441 65),Z3767,(R Z6644 u108 108),(R u65 Z441 65)⟩,⟨Z1410,Z4603,Z7560,Z1410⟩,⟨(R u45 Z2302 45),Z5253,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2946,(R (R Z5795 u39 39) u103 103),Z2946,Z2946⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4090 u39 39) u76 76) u103 103),Z7026,(R Z772 u80 80)⟩,⟨(R u93 Z1534 93),(R (R (R Z4929 u39 39) u76 76) u103 103),Z7659,(R u93 Z1534 93)⟩,⟨Z2456,(R (R Z5456 u39 39) u103 103),Z2456,Z2456⟩,⟨Z3158,Z6086,Z3158,Z3158⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4215 u100 100),Z7239,(R u93 Z1083 93)⟩,⟨Z1765,(R (R Z5016 u76 76) u100 100),(R Z7741 u108 108),Z1765⟩,⟨(R u113 Z2602 113),(R (R Z5561 u39 39) u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3320,Z6362,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z194,Z3632,Z6540,Z194⟩,⟨(R u93 Z1281 93),Z4478,Z7493,(R u93 Z1281 93)⟩,⟨Z2162,(R (R Z5157 u39 39) u103 103),Z2162,Z2162⟩,⟨Z2842,(R (R Z5717 u39 39) u103 103),Z2842,Z2842⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z3827,Z6685,(R (R Z511 u66 66) u76 76)⟩,⟨(R u84 Z1444 84),(R (R Z4643 u39 39) u103 103),Z7589,(R u84 Z1444 84)⟩,⟨(R u109 Z2323 109),Z5280,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z2988 124),(R (R Z5824 u39 39) u103 103),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z830,Z4122,(R Z7100 u108 108),Z830⟩,⟨(R u93 Z1581 93),(R Z4961 u76 76),Z7677,(R u93 Z1581 93)⟩,⟨(R u49 Z2499 49),Z5477,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3233,Z6130,Z3233,Z3233⟩⟩,⟨⟨Z1128,Z4247,Z7271,Z1128⟩,⟨Z1832,(R Z5036 u76 76),Z7759,Z1832⟩,⟨(R (R Z2653 u20 20) u60 60),Z5586,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3388,Z6398,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z281,Z3677,Z6572,Z281⟩,⟨Z1329,(R (R Z4522 u39 39) u103 103),(R Z7515 u108 108),Z1329⟩,⟨Z2211,Z5188,Z2211,Z2211⟩,⟨Z2858,Z5737,Z2858,Z2858⟩⟩,⟨⟨Z568,Z3875,(R Z6952 u108 108),Z568⟩,⟨(R u93 Z1486 93),Z4702,(R Z7617 u108 108),(R u93 Z1486 93)⟩,⟨(R u109 Z2356 109),Z5299,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3031 124),Z5859,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z934 u66 66),(R Z4151 u100 100),Z7137,(R Z934 u66 66)⟩,⟨(R u16 Z1626 16),(R Z4980 u76 76),Z7696,(R u16 Z1626 16)⟩,⟨(R u113 Z2521 113),Z5515,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3267,Z6188,Z3267,Z3267⟩⟩,⟨⟨Z1160,(R (R Z4339 u39 39) u103 103),(R Z7313 u108 108),Z1160⟩,⟨Z1950,Z5060,(R Z7780 u108 108),Z1950⟩,⟨Z2736,(R Z5610 u100 100),Z2736,Z2736⟩,⟨Z3495,Z6432,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u103 103),Z3729,Z6606,(R (R Z352 u67 67) u103 103)⟩,⟨Z1370,Z4551,(R Z7539 u108 108),Z1370⟩,⟨Z2246,(R (R Z5227 u39 39) u103 103),Z2246,Z2246⟩,⟨Z2880,(R (R (R Z5764 u39 39) u100 100) u103 103),Z2880,Z2880⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4054 u76 76),Z6991,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),(R (R Z4911 u76 76) u100 100),Z7643,(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),Z5431,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 Z3089 124),Z6054,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),Z4183,Z7177,(R u84 (R u68 Z1023 68) 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4997 u76 76),(R Z7716 u108 108),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),Z5537,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3298,Z6256,Z3298,Z3298⟩⟩,⟨⟨Z1201,Z4380,Z7344,Z1201⟩,⟨Z1976,Z5098,Z7803,Z1976⟩,⟨Z2773,Z5639,Z2773,Z2773⟩,⟨Z3545,(R Z6465 u108 108),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3589,(R Z6505 u108 108),(R u1 Z41 1)⟩,⟨(R u84 Z1238 84),(R (R Z4439 u39 39) u103 103),(R Z7378 u108 108),(R u84 Z1238 84)⟩,⟨(R u109 Z2122 109),Z5141,Z7833,(R u109 Z2122 109)⟩,⟨Z2820,(R (R Z5683 u39 39) u103 103),Z2820,Z2820⟩⟩,⟨⟨Z459,Z3794,(R Z6652 u108 108),Z459⟩,⟨Z1414,Z4615,(R Z7571 u108 108),Z1414⟩,⟨(R u45 Z2310 45),Z5259,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z2968 u60 60),Z5802,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4095 u76 76),Z7054,(R u16 Z778 16)⟩,⟨Z1553,(R Z4933 u76 76),Z7663,Z1553⟩,⟨(R (R Z2483 u80 80) u108 108),Z5460,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3181,Z6094,Z3181,Z3181⟩⟩,⟨⟨Z1101,(R (R Z4222 u39 39) u103 103),Z7247,Z1101⟩,⟨(R Z1791 u39 39),(R (R (R Z5021 u39 39) u76 76) u103 103),Z7745,(R Z1791 u39 39)⟩,⟨(R u113 Z2612 113),Z5566,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3333,Z6370,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3641,Z6546,(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),Z4492,Z7501,(R u93 Z1293 93)⟩,⟨(R Z2183 u108 108),Z5164,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2846,Z5721,Z2846,Z2846⟩⟩,⟨⟨Z522,Z3847,Z6700,Z522⟩,⟨(R u124 Z1452 124),Z4654,Z7597,(R u124 Z1452 124)⟩,⟨(R u109 Z2328 109),(R (R Z5285 u39 39) u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2997,(R (R Z5830 u39 39) u103 103),Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4131,Z7112,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1591 93),(R Z4967 u76 76),Z7681,(R u93 Z1591 93)⟩,⟨(R u113 Z2508 113),(R (R Z5486 u39 39) u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3242,Z6146,Z3242,Z3242⟩⟩,⟨⟨Z1139,Z4315,Z7278,Z1139⟩,⟨(R u109 Z1906 109),(R Z5041 u76 76),Z7767,(R u109 Z1906 109)⟩,⟨(R u124 Z2665 124),Z5593,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3451,Z6404,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u72 Z289 72),Z3707,Z6578,(R u72 Z289 72)⟩,⟨Z1343,Z4527,Z7521,Z1343⟩,⟨Z2230,Z5211,Z2230,Z2230⟩,⟨Z2865,Z5742,Z2865,Z2865⟩⟩,⟨⟨Z575,Z3879,Z6971,Z575⟩,⟨(R u93 Z1490 93),Z4714,Z7626,(R u93 Z1490 93)⟩,⟨(R u109 Z2360 109),Z5306,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3035 124),Z5868,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4159 u39 39) u103 103),(R Z7145 u108 108),(R Z957 u20 20)⟩,⟨(R Z1653 u80 80),(R Z4984 u76 76),Z7700,(R Z1653 u80 80)⟩,⟨(R u49 Z2525 49),Z5521,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3274,(R Z6208 u108 108),Z3274,Z3274⟩⟩,⟨⟨Z1177,Z4352,Z7320,Z1177⟩,⟨Z1962,(R (R Z5065 u39 39) u103 103),Z7786,Z1962⟩,⟨Z2750,(R Z5615 u100 100),Z2750,Z2750⟩,⟨Z3501,Z6444,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z385 68) 72),Z3737,Z6614,(R u72 (R u68 Z385 68) 72)⟩,⟨Z1383,(R (R (R Z4559 u39 39) u100 100) u103 103),Z7543,Z1383⟩,⟨Z2253,Z5234,Z2253,Z2253⟩,⟨Z2888,(R Z5772 u100 100),Z2888,Z2888⟩⟩,⟨⟨Z696,(R Z4064 u76 76),(R Z7002 u108 108),Z696⟩,⟨(R u29 Z1506 29),(R Z4915 u76 76),Z7647,(R u29 Z1506 29)⟩,⟨(R u109 Z2412 109),Z5436,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6062,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),Z4195,Z7207,(R u84 (R u68 Z1031 68) 84)⟩,⟨Z1723,(R (R Z5002 u76 76) u100 100),Z7724,Z1723⟩,⟨(R u113 Z2558 113),(R Z5544 u100 100),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u124 Z3302 124),Z6276,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z1216,Z4388,Z7351,Z1216⟩,⟨Z2044,Z5110,Z7808,Z2044⟩,⟨Z2777,(R Z5653 u100 100),Z2777,Z2777⟩,⟨Z3550,Z6472,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3569,Z6480,(R u1 Z5 1)⟩,⟨(R (R Z1227 u8 8) u20 20),Z4404,Z7361,(R (R Z1227 u8 8) u20 20)⟩,⟨(R Z2056 u8 8),Z5118,(R Z7818 u108 108),(R Z2056 u8 8)⟩,⟨Z2782,Z5659,Z2782,Z2782⟩⟩,⟨⟨(R u72 Z395 72),Z3759,Z6628,(R u72 Z395 72)⟩,⟨Z1396,(R Z4587 u100 100),(R Z7548 u108 108),Z1396⟩,⟨(R Z2266 u60 60),Z5241,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u49 Z2895 49),(R Z5784 u100 100),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4078 u76 76),Z7011,(R Z721 u80 80)⟩,⟨(R u93 Z1527 93),(R Z4922 u76 76),Z7652,(R u93 Z1527 93)⟩,⟨Z2435,Z5442,Z2435,Z2435⟩,⟨Z3105,Z6072,Z3105,Z3105⟩⟩,⟨⟨Z1042,Z4203,Z7229,Z1042⟩,⟨Z1737,(R Z5007 u76 76),Z7733,Z1737⟩,⟨(R u49 Z2578 49),(R (R Z5551 u39 39) u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R u124 Z3307 124),Z6350,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3596,Z6524,(R u1 Z99 1)⟩,⟨(R u72 Z1243 72),Z4462,Z7384,(R u72 Z1243 72)⟩,⟨Z2151,Z5147,Z7845,Z2151⟩,⟨Z2835,Z5700,Z2835,Z2835⟩⟩,⟨⟨Z491,Z3811,Z6664,Z491⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z4630 u39 39) u103 103),Z7577,(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2316 109),Z5264,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2978,Z5812,Z2978,Z2978⟩⟩,⟨⟨(R u16 Z787 16),(R Z4106 u76 76),Z7083,(R u16 Z787 16)⟩,⟨(R u29 Z1564 29),(R Z4954 u76 76),(R Z7669 u108 108),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),(R Z5468 u100 100),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3206,Z6114,Z3206,Z3206⟩⟩,⟨⟨Z1111,Z4232,Z7257,Z1111⟩,⟨Z1820,(R Z5028 u76 76),(R Z7750 u108 108),Z1820⟩,⟨(R u113 Z2617 113),Z5575,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3372,Z6380,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z267,Z3649,Z6556,Z267⟩,⟨Z1311,Z4507,Z7506,Z1311⟩,⟨(R Z2188 u108 108),(R (R Z5171 u39 39) u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2851,(R (R Z5727 u39 39) u103 103),Z2851,Z2851⟩⟩,⟨⟨Z551,Z3856,Z6900,Z551⟩,⟨(R u29 Z1473 29),Z4674,Z7606,(R u29 Z1473 29)⟩,⟨(R u45 Z2333 45),(R (R Z5291 u39 39) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3022 u60 60),Z5838,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z905 u20 20),Z4139,Z7123,(R Z905 u20 20)⟩,⟨Z1604,(R Z4972 u76 76),Z7688,Z1604⟩,⟨(R u113 Z2513 113),Z5495,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3258,Z6156,Z3258,Z3258⟩⟩,⟨⟨Z1147,Z4327,Z7289,Z1147⟩,⟨Z1940,(R Z5049 u76 76),Z7773,Z1940⟩,⟨(R u113 Z2708 113),Z5601,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3469,Z6416,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z3715,Z6588,(R (R Z322 u8 8) u39 39)⟩,⟨Z1356,Z4538,Z7530,Z1356⟩,⟨(R Z2236 u108 108),Z5217,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2871,Z5749,Z2871,Z2871⟩⟩,⟨⟨(R Z589 u4 4),Z3884,Z6976,(R Z589 u4 4)⟩,⟨(R u93 Z1495 93),Z4731,(R Z7636 u108 108),(R u93 Z1495 93)⟩,⟨(R u109 Z2365 109),(R Z5421 u100 100),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3051,Z6030,Z3051,Z3051⟩⟩,⟨⟨(R u84 Z969 84),Z4167,(R Z7157 u108 108),(R u84 Z969 84)⟩,⟨(R Z1658 u80 80),(R Z4990 u76 76),(R Z7705 u108 108),(R Z1658 u80 80)⟩,⟨(R u49 Z2530 49),Z5528,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u124 Z3291 124),Z6231,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z1193,Z4366,Z7334,Z1193⟩,⟨Z1969,Z5072,Z7795,Z1969⟩,⟨Z2763,(R (R Z5626 u39 39) u103 103),Z2763,Z2763⟩,⟨Z3528,Z6452,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,Z6486,(R u1 Z18 1)⟩,⟨Z1231,Z4418,Z7369,Z1231⟩,⟨(R u72 Z2076 72),(R Z5128 u100 100),(R Z7823 u108 108),(R u72 Z2076 72)⟩,⟨Z2786,(R Z5667 u100 100),Z2786,Z2786⟩⟩,⟨⟨(R u1 Z408 1),Z3763,(R Z6634 u108 108),(R u1 Z408 1)⟩,⟨Z1407,Z4595,Z7552,Z1407⟩,⟨(R u45 Z2298 45),(R Z5248 u100 100),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u113 Z2933 113),(R (R Z5791 u39 39) u103 103),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z750,(R Z4086 u76 76),(R Z7020 u108 108),Z750⟩,⟨(R u93 Z1531 93),(R Z4926 u76 76),Z7656,(R u93 Z1531 93)⟩,⟨(R u16 Z2453 16),Z5449,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6080,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u93 Z1076 93),Z4211,Z7233,(R u93 Z1076 93)⟩,⟨(R (R Z1761 u66 66) u100 100),(R (R (R (R Z5013 u39 39) u76 76) u100 100) u103 103),Z7737,(R (R Z1761 u66 66) u100 100)⟩,⟨(R u49 Z2589 49),Z5558,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3314,Z6356,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3617,Z6534,(R u1 Z103 1)⟩,⟨(R u72 Z1247 72),Z4470,Z7489,(R u72 Z1247 72)⟩,⟨Z2158,(R Z5152 u100 100),Z2158,Z2158⟩,⟨(R Z2839 u103 103),(R Z5713 u100 100),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z3823,Z6674,(R (R Z507 u66 66) u76 76)⟩,⟨Z1440,(R (R Z4635 u39 39) u103 103),Z7583,Z1440⟩,⟨(R u109 Z2320 109),(R (R Z5277 u39 39) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z2985 124),(R (R Z5819 u39 39) u103 103),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4116 u76 76),(R Z7088 u108 108),(R u16 Z796 16)⟩,⟨(R u29 Z1568 29),(R (R (R Z4958 u39 39) u76 76) u103 103),Z7673,(R u29 Z1568 29)⟩,⟨(R u49 Z2494 49),(R (R Z5473 u39 39) u103 103),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3211,Z6122,Z3211,Z3211⟩⟩,⟨⟨Z1120,Z4239,(R Z7265 u108 108),Z1120⟩,⟨Z1826,(R (R (R Z5032 u39 39) u76 76) u103 103),Z7754,Z1826⟩,⟨(R (R Z2650 u20 20) u60 60),Z5580,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3382,Z6388,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u72 Z275 72),Z3672,Z6566,(R u72 Z275 72)⟩,⟨Z1322,(R Z4516 u100 100),Z7512,Z1322⟩,⟨Z2199,Z5178,Z2199,Z2199⟩,⟨Z2855,Z5732,Z2855,Z2855⟩⟩,⟨⟨(R (R Z562 u67 67) u76 76),Z3868,Z6948,(R (R Z562 u67 67) u76 76)⟩,⟨(R u29 Z1483 29),Z4680,(R Z7614 u108 108),(R u29 Z1483 29)⟩,⟨(R u45 Z2337 45),Z5296,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3028 124),Z5845,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u84 Z922 84),Z4147,(R Z7130 u108 108),(R u84 Z922 84)⟩,⟨(R u16 Z1623 16),(R Z4977 u76 76),Z7692,(R u16 Z1623 16)⟩,⟨(R u113 Z2517 113),Z5502,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3263,Z6180,Z3263,Z3263⟩⟩,⟨⟨Z1154,Z4334,Z7309,Z1154⟩,⟨Z1947,(R Z5056 u76 76),(R Z7777 u108 108),Z1947⟩,⟨(R u113 Z2720 113),Z5607,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3489,Z6426,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u72 Z329 72),Z3722,Z6600,(R u72 Z329 72)⟩,⟨Z1364,Z4547,Z7534,Z1364⟩,⟨(R Z2240 u108 108),Z5222,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2876,(R Z5760 u100 100),Z2876,Z2876⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3955,Z6983,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1499 93),(R Z4908 u76 76),Z7640,(R u93 Z1499 93)⟩,⟨(R u45 Z2385 45),Z5426,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3083 124),Z6048,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u84 Z1017 84),Z4174,Z7165,(R u84 Z1017 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z4994 u39 39) u76 76) u103 103),(R Z7712 u108 108),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z5534 u39 39) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u124 Z3295 124),Z6247,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z1198,Z4374,Z7339,Z1198⟩,⟨Z1973,(R (R Z5094 u39 39) u103 103),(R Z7800 u108 108),Z1973⟩,⟨Z2770,Z5632,Z2770,Z2770⟩,⟨Z3536,Z6460,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3581,Z6496,(R u65 Z32 65)⟩,⟨(R u72 Z1235 72),Z4427,Z7375,(R u72 Z1235 72)⟩,⟨(R u109 Z2115 109),(R Z5138 u100 100),(R Z7828 u108 108),(R u109 Z2115 109)⟩,⟨Z2815,Z5675,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z446 65),Z3773,(R Z6648 u108 108),(R u65 Z446 65)⟩,⟨Z1411,Z4604,Z7567,Z1411⟩,⟨(R u45 Z2303 45),Z5256,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2953,Z5796,Z2953,Z2953⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4091 u39 39) u76 76) u103 103),Z7029,(R Z773 u80 80)⟩,⟨(R u93 Z1535 93),(R Z4930 u76 76),(R Z7660 u108 108),(R u93 Z1535 93)⟩,⟨Z2469,Z5457,Z2469,Z2469⟩,⟨Z3169,Z6088,Z3169,Z3169⟩⟩,⟨⟨Z1091,Z4218,Z7242,Z1091⟩,⟨(R Z1786 u39 39),(R (R Z5017 u76 76) u100 100),Z7742,(R Z1786 u39 39)⟩,⟨(R u113 Z2603 113),(R (R Z5562 u39 39) u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3324,Z6364,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3633,(R Z6541 u108 108),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),(R (R Z4483 u39 39) u103 103),(R Z7494 u108 108),(R u93 Z1286 93)⟩,⟨Z2171,Z5160,Z2171,Z2171⟩,⟨Z2843,Z5718,Z2843,Z2843⟩⟩,⟨⟨Z512,Z3829,Z6688,Z512⟩,⟨(R u124 Z1446 124),(R (R Z4646 u39 39) u103 103),(R Z7590 u108 108),(R u124 Z1446 124)⟩,⟨(R u109 Z2324 109),Z5281,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2989,(R (R Z5826 u39 39) u103 103),Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4123,Z7106,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1582 93),(R Z4962 u76 76),Z7678,(R u93 Z1582 93)⟩,⟨(R u49 Z2505 49),(R (R Z5482 u39 39) u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3234,Z6132,Z3234,Z3234⟩⟩,⟨⟨Z1131,Z4250,(R Z7272 u108 108),Z1131⟩,⟨Z1835,(R Z5037 u76 76),Z7761,Z1835⟩,⟨(R (R Z2654 u20 20) u60 60),Z5587,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3422,Z6400,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z282,Z3689,(R Z6573 u108 108),Z282⟩,⟨Z1330,(R (R Z4523 u39 39) u103 103),Z7516,Z1330⟩,⟨Z2212,Z5192,Z2212,Z2212⟩,⟨Z2859,Z5738,Z2859,Z2859⟩⟩,⟨⟨Z569,Z3876,Z6958,Z569⟩,⟨(R u93 Z1487 93),Z4703,Z7618,(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),Z5301,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3032 124),Z5862,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z936,Z4155,(R Z7138 u108 108),Z936⟩,⟨Z1628,(R (R Z4981 u76 76) u100 100),Z7697,Z1628⟩,⟨Z2522,Z5516,Z2522,Z2522⟩,⟨Z3268,Z6192,Z3268,Z3268⟩⟩,⟨⟨Z1167,(R (R Z4340 u39 39) u103 103),Z7314,Z1167⟩,⟨Z1956,Z5062,(R Z7781 u108 108),Z1956⟩,⟨Z2743,(R Z5611 u100 100),Z2743,Z2743⟩,⟨Z3496,Z6434,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),Z3732,Z6608,(R u72 (R u68 Z380 68) 72)⟩,⟨Z1375,(R Z4554 u100 100),Z7540,Z1375⟩,⟨Z2247,Z5229,Z2247,Z2247⟩,⟨Z2881,(R (R (R Z5766 u39 39) u100 100) u103 103),Z2881,Z2881⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4055 u76 76),Z6992,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),(R Z4912 u76 76),Z7644,(R u29 Z1503 29)⟩,⟨(R u45 Z2398 45),Z5432,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u124 Z3091 124),Z6056,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),Z4186,(R Z7181 u108 108),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4998 u76 76),(R Z7717 u108 108),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z5538,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3299,Z6260,Z3299,Z3299⟩⟩,⟨⟨Z1203,(R Z4382 u100 100),(R Z7346 u108 108),Z1203⟩,⟨Z2030,(R Z5105 u100 100),Z7804,Z2030⟩,⟨Z2774,Z5645,Z2774,Z2774⟩,⟨Z3546,(R Z6466 u108 108),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3591,(R Z6508 u108 108),(R u1 Z42 1)⟩,⟨(R u84 (R u72 Z1239 72) 84),Z4442,(R Z7379 u108 108),(R u84 (R u72 Z1239 72) 84)⟩,⟨(R u109 Z2128 109),Z5142,Z7835,(R u109 Z2128 109)⟩,⟨Z2822,(R (R Z5685 u39 39) u103 103),Z2822,Z2822⟩⟩,⟨⟨Z471,Z3795,Z6654,Z471⟩,⟨Z1416,Z4618,Z7572,Z1416⟩,⟨(R u45 Z2312 45),(R (R Z5260 u39 39) u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2970 u60 60),Z5803,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4099 u76 76),Z7055,(R u16 Z780 16)⟩,⟨(R u29 Z1554 29),(R Z4935 u76 76),Z7665,(R u29 Z1554 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z5463,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3182,Z6096,Z3182,Z3182⟩⟩,⟨⟨Z1102,(R (R Z4223 u39 39) u103 103),Z7248,Z1102⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z5022 u76 76),Z7746,(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u113 Z2613 113),Z5567,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3335,Z6372,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3642,Z6548,(R u65 Z232 65)⟩,⟨(R u93 Z1299 93),Z4494,Z7502,(R u93 Z1299 93)⟩,⟨(R Z2184 u108 108),(R (R Z5166 u39 39) u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2847,Z5723,Z2847,Z2847⟩⟩,⟨⟨Z531,Z3849,Z6704,Z531⟩,⟨(R u124 (R u84 Z1454 84) 124),Z4655,(R Z7598 u108 108),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2329,(R (R Z5286 u39 39) u103 103),Z2329,Z2329⟩,⟨Z2999,(R (R Z5831 u39 39) u103 103),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4132,Z7117,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1592 93),(R Z4968 u76 76),Z7682,(R u93 Z1592 93)⟩,⟨(R u113 Z2509 113),(R (R Z5487 u39 39) u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3245,Z6148,Z3245,Z3245⟩⟩,⟨⟨Z1142,Z4316,Z7279,Z1142⟩,⟨(R Z1920 u103 103),(R Z5042 u76 76),(R Z7769 u108 108),(R Z1920 u103 103)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z5597,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,⟨Z3455,Z6408,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z293,Z3708,Z6580,Z293⟩,⟨Z1349,Z4530,Z7522,Z1349⟩,⟨Z2231,Z5213,Z2231,Z2231⟩,⟨Z2866,Z5743,Z2866,Z2866⟩⟩,⟨⟨(R u16 Z577 16),Z3880,Z6972,(R u16 Z577 16)⟩,⟨(R u93 Z1491 93),Z4716,Z7631,(R u93 Z1491 93)⟩,⟨(R u109 Z2361 109),Z5308,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3038,Z5871,Z3038,Z3038⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4160 u39 39) u103 103),Z7146,(R Z958 u20 20)⟩,⟨Z1654,(R Z4985 u76 76),Z7701,Z1654⟩,⟨(R u49 Z2526 49),(R Z5522 u100 100),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3278,Z6212,Z3278,Z3278⟩⟩,⟨⟨Z1180,Z4354,(R Z7325 u108 108),Z1180⟩,⟨Z1963,Z5067,Z7787,Z1963⟩,⟨Z2754,(R Z5616 u100 100),Z2754,Z2754⟩,⟨Z3503,Z6448,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z386 68) 72),Z3738,Z6616,(R u72 (R u68 Z386 68) 72)⟩,⟨Z1386,(R (R (R Z4560 u39 39) u100 100) u103 103),Z7544,Z1386⟩,⟨Z2255,Z5235,Z2255,Z2255⟩,⟨Z2889,(R Z5773 u100 100),Z2889,Z2889⟩⟩,⟨⟨Z714,(R Z4066 u76 76),Z7003,Z714⟩,⟨(R u29 Z1507 29),(R Z4916 u76 76),Z7648,(R u29 Z1507 29)⟩,⟨(R u109 Z2420 109),Z5437,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u124 Z3100 124),Z6064,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u84 (R u68 Z1032 68) 84),Z4196,Z7209,(R u84 (R u68 Z1032 68) 84)⟩,⟨Z1725,(R Z5003 u76 76),Z7725,Z1725⟩,⟨Z2574,(R Z5546 u100 100),Z2574,Z2574⟩,⟨(R u124 Z3303 124),Z6280,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R (R Z1222 u8 8) u20 20),(R (R Z4390 u39 39) u103 103),Z7352,(R (R Z1222 u8 8) u20 20)⟩,⟨Z2047,Z5111,Z7810,Z2047⟩,⟨Z2778,Z5654,Z2778,Z2778⟩,⟨Z3563,Z6473,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3570,Z6481,(R u1 Z8 1)⟩,⟨(R u84 Z1228 84),Z4406,Z7362,(R u84 Z1228 84)⟩,⟨Z2070,(R (R Z5119 u39 39) u103 103),(R Z7819 u108 108),Z2070⟩,⟨Z2783,(R (R (R Z5664 u39 39) u100 100) u103 103),Z2783,Z2783⟩⟩,⟨⟨(R u72 (R u68 Z398 68) 72),Z3760,(R Z6629 u108 108),(R u72 (R u68 Z398 68) 72)⟩,⟨Z1402,(R (R Z4590 u39 39) u103 103),(R Z7549 u108 108),Z1402⟩,⟨(R Z2267 u60 60),Z5242,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u49 Z2902 49),(R Z5788 u100 100),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z722,(R Z4080 u76 76),(R Z7016 u108 108),Z722⟩,⟨(R u93 Z1528 93),(R Z4923 u76 76),(R Z7653 u108 108),(R u93 Z1528 93)⟩,⟨Z2440,Z5443,Z2440,Z2440⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6074 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u29 Z1044 29),Z4206,Z7230,(R u29 Z1044 29)⟩,⟨Z1755,(R Z5008 u76 76),(R Z7734 u108 108),Z1755⟩,⟨(R u49 Z2579 49),Z5552,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R u124 Z3308 124),Z6352,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,Z6528,(R u1 Z100 1)⟩,⟨(R u84 (R u72 Z1244 72) 84),Z4463,Z7390,(R u84 (R u72 Z1244 72) 84)⟩,⟨Z2152,(R Z5148 u100 100),Z7847,Z2152⟩,⟨(R Z2836 u103 103),Z5701,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z492,Z3813,Z6668,Z492⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z4631 u39 39) u103 103),Z7578,(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2317 109),Z5266,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2979,Z5816,Z2979,Z2979⟩⟩,⟨⟨(R u16 Z789 16),(R Z4108 u76 76),Z7084,(R u16 Z789 16)⟩,⟨(R u29 Z1565 29),(R Z4955 u76 76),(R Z7670 u108 108),(R u29 Z1565 29)⟩,⟨(R u49 Z2491 49),(R Z5469 u100 100),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3207,Z6116,Z3207,Z3207⟩⟩,⟨⟨Z1114,Z4234,(R Z7258 u108 108),Z1114⟩,⟨Z1821,(R (R (R Z5029 u39 39) u76 76) u103 103),(R Z7751 u108 108),Z1821⟩,⟨Z2626,Z5576,Z2626,Z2626⟩,⟨Z3373,Z6382,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),Z3651,Z6560,(R Z268 u8 8)⟩,⟨Z1315,Z4510,Z7507,Z1315⟩,⟨Z2189,Z5172,Z2189,Z2189⟩,⟨Z2852,(R (R Z5728 u39 39) u103 103),Z2852,Z2852⟩⟩,⟨⟨Z557,Z3857,Z6905,Z557⟩,⟨(R u29 Z1474 29),Z4675,Z7611,(R u29 Z1474 29)⟩,⟨(R u45 Z2334 45),Z5292,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3023 u60 60),Z5839,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z906 u20 20),Z4142,Z7127,(R Z906 u20 20)⟩,⟨Z1606,(R Z4973 u76 76),Z7689,Z1606⟩,⟨(R u113 Z2514 113),Z5497,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3259,Z6164,Z3259,Z3259⟩⟩,⟨⟨Z1148,Z4328,Z7290,Z1148⟩,⟨Z1943,(R Z5050 u76 76),Z7774,Z1943⟩,⟨(R u113 Z2713 113),Z5602,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3470,Z6420,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),Z3716,Z6592,(R (R Z323 u8 8) u39 39)⟩,⟨Z1357,Z4539,Z7531,Z1357⟩,⟨(R Z2237 u108 108),Z5218,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2872,Z5752,Z2872,Z2872⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3885,Z6980,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),(R Z4904 u76 76),Z7637,(R u93 Z1496 93)⟩,⟨Z2381,Z5422,Z2381,Z2381⟩,⟨(R u124 Z3079 124),Z6034,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u84 Z971 84),Z4170,Z7158,(R u84 Z971 84)⟩,⟨Z1659,(R Z4991 u76 76),Z7706,Z1659⟩,⟨(R u49 Z2531 49),Z5531,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3292,Z6232,Z3292,Z3292⟩⟩,⟨⟨Z1195,Z4367,(R Z7336 u108 108),Z1195⟩,⟨Z1970,Z5088,(R Z7797 u108 108),Z1970⟩,⟨Z2764,(R (R Z5627 u39 39) u103 103),Z2764,Z2764⟩,⟨Z3530,Z6454,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3577,Z6488,(R u65 Z28 65)⟩,⟨(R u84 Z1232 84),Z4419,(R Z7370 u108 108),(R u84 Z1232 84)⟩,⟨(R (R Z2077 u100 100) u103 103),Z5129,(R Z7824 u108 108),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2787,(R Z5670 u100 100),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),Z3764,(R Z6636 u108 108),(R u65 Z434 65)⟩,⟨Z1408,Z4599,Z7558,Z1408⟩,⟨(R u45 Z2299 45),Z5249,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u113 Z2934 113),(R (R Z5792 u39 39) u103 103),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z768,(R Z4087 u76 76),(R Z7021 u108 108),Z768⟩,⟨(R u93 Z1532 93),(R (R Z4927 u76 76) u100 100),Z7657,(R u93 Z1532 93)⟩,⟨(R u16 Z2454 16),(R Z5454 u100 100),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6082,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u93 Z1077 93),Z4212,Z7236,(R u93 Z1077 93)⟩,⟨(R (R Z1762 u66 66) u100 100),(R (R Z5014 u76 76) u100 100),Z7738,(R (R Z1762 u66 66) u100 100)⟩,⟨(R u49 Z2590 49),(R (R Z5559 u39 39) u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3318,Z6358,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,Z6536,(R u1 Z104 1)⟩,⟨Z1254,Z4471,Z7490,Z1254⟩,⟨Z2159,(R Z5155 u100 100),Z2159,Z2159⟩,⟨Z2840,(R Z5715 u100 100),Z2840,Z2840⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z3825,Z6676,(R (R Z509 u66 66) u76 76)⟩,⟨(R u84 Z1441 84),(R (R Z4636 u39 39) u103 103),Z7587,(R u84 Z1441 84)⟩,⟨(R u109 Z2321 109),Z5278,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z2986 124),(R (R Z5822 u39 39) u103 103),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4118 u76 76),Z7089,(R u16 (R Z802 u8 8) 16)⟩,⟨(R u29 Z1569 29),(R Z4959 u76 76),Z7674,(R u29 Z1569 29)⟩,⟨(R u49 Z2495 49),Z5475,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3216,Z6124,Z3216,Z3216⟩⟩,⟨⟨Z1124,Z4240,Z7266,Z1124⟩,⟨Z1829,(R (R (R Z5034 u39 39) u76 76) u103 103),Z7755,Z1829⟩,⟨(R Z2651 u20 20),Z5582,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3384,Z6392,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u72 Z276 72),Z3674,Z6568,(R u72 Z276 72)⟩,⟨Z1323,Z4518,Z7513,Z1323⟩,⟨Z2209,Z5185,Z2209,Z2209⟩,⟨Z2856,Z5733,Z2856,Z2856⟩⟩,⟨⟨(R (R Z563 u67 67) u76 76),Z3873,Z6950,(R (R Z563 u67 67) u76 76)⟩,⟨(R u93 Z1484 93),Z4694,(R Z7615 u108 108),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),Z5297,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3029 124),Z5846,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u84 Z924 84),Z4148,Z7131,(R u84 Z924 84)⟩,⟨Z1624,(R Z4978 u76 76),Z7693,Z1624⟩,⟨(R u113 Z2518 113),Z5504,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3264,Z6184,Z3264,Z3264⟩⟩,⟨⟨Z1155,Z4336,Z7311,Z1155⟩,⟨Z1948,Z5058,(R Z7778 u108 108),Z1948⟩,⟨Z2731,(R Z5608 u100 100),Z2731,Z2731⟩,⟨Z3491,Z6428,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u72 Z334 72),Z3724,(R Z6602 u108 108),(R u72 Z334 72)⟩,⟨Z1368,Z4548,Z7537,Z1368⟩,⟨Z2243,Z5223,Z2243,Z2243⟩,⟨Z2877,(R (R (R Z5762 u39 39) u100 100) u103 103),Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4050 u76 76),(R Z6985 u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1500,(R Z4909 u76 76),Z7641,Z1500⟩,⟨(R u45 Z2386 45),Z5427,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u124 Z3085 124),Z6050,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),Z4175,Z7171,(R u84 (R u68 Z1018 68) 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4995 u76 76),(R Z7713 u108 108),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2551 113),Z5535,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u124 Z3296 124),Z6248,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z1199,Z4378,Z7341,Z1199⟩,⟨Z1974,Z5095,(R Z7801 u108 108),Z1974⟩,⟨Z2771,Z5633,Z2771,Z2771⟩,⟨Z3540,Z6462,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3582,Z6500,(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1236,Z4428,Z7376,Z1236⟩,⟨(R u109 Z2116 109),Z5139,(R Z7829 u108 108),(R u109 Z2116 109)⟩,⟨Z2817,Z5676,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z447 65),Z3774,(R Z6649 u108 108),(R u65 Z447 65)⟩,⟨Z1412,Z4606,Z7568,Z1412⟩,⟨(R u45 Z2305 45),Z5257,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2964,Z5797,Z2964,Z2964⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4092 u39 39) u76 76) u103 103),Z7030,(R Z774 u80 80)⟩,⟨(R u93 Z1536 93),(R Z4931 u76 76),Z7661,(R u93 Z1536 93)⟩,⟨Z2475,Z5458,Z2475,Z2475⟩,⟨Z3179,Z6090,Z3179,Z3179⟩⟩,⟨⟨Z1095,Z4219,Z7243,Z1095⟩,⟨(R Z1788 u39 39),(R (R Z5019 u76 76) u100 100),Z7743,(R Z1788 u39 39)⟩,⟨(R u113 Z2604 113),(R (R Z5564 u39 39) u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3325,Z6366,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3635,(R Z6542 u108 108),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),Z4487,Z7495,(R u93 Z1287 93)⟩,⟨Z2180,Z5161,Z2180,Z2180⟩,⟨Z2844,Z5719,Z2844,Z2844⟩⟩,⟨⟨Z518,Z3830,Z6692,Z518⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z4647 u39 39) u103 103),Z7591,(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2325 109),Z5283,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2990,(R (R Z5827 u39 39) u103 103),Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4124,Z7108,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1583 93),(R Z4964 u76 76),Z7679,(R u93 Z1583 93)⟩,⟨(R u113 Z2506 113),(R (R Z5483 u39 39) u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3235,Z6134,Z3235,Z3235⟩⟩,⟨⟨Z1135,Z4251,(R Z7273 u108 108),Z1135⟩,⟨(R Z1840 u4 4),(R Z5038 u76 76),Z7762,(R Z1840 u4 4)⟩,⟨(R u124 Z2659 124),(R Z5588 u100 100),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3427,Z6401,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),Z3691,(R Z6574 u108 108),(R u72 Z287 72)⟩,⟨Z1332,(R (R Z4524 u39 39) u103 103),Z7517,Z1332⟩,⟨Z2213,Z5208,Z2213,Z2213⟩,⟨Z2860,Z5739,Z2860,Z2860⟩⟩,⟨⟨(R u16 Z571 16),Z3877,(R Z6964 u108 108),(R u16 Z571 16)⟩,⟨(R u93 Z1488 93),Z4706,Z7619,(R u93 Z1488 93)⟩,⟨(R u109 Z2358 109),Z5302,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3033 124),Z5864,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z953,Z4156,Z7139,Z953⟩,⟨Z1639,(R Z4982 u76 76),(R Z7698 u108 108),Z1639⟩,⟨(R u49 Z2523 49),Z5517,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3272,Z6196,Z3272,Z3272⟩⟩,⟨⟨Z1170,Z4344,Z7318,Z1170⟩,⟨Z1957,(R Z5063 u100 100),Z7782,Z1957⟩,⟨Z2748,(R Z5612 u100 100),Z2748,Z2748⟩,⟨Z3498,Z6436,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u72 Z382 72),Z3733,Z6610,(R u72 Z382 72)⟩,⟨Z1380,(R Z4556 u100 100),Z7541,Z1380⟩,⟨Z2249,Z5230,Z2249,Z2249⟩,⟨Z2883,(R (R (R Z5767 u39 39) u100 100) u103 103),Z2883,Z2883⟩⟩,⟨⟨Z671,(R Z4056 u76 76),(R Z6994 u108 108),Z671⟩,⟨(R u29 Z1504 29),(R (R (R Z4913 u39 39) u76 76) u103 103),(R Z7645 u108 108),(R u29 Z1504 29)⟩,⟨(R u109 Z2409 109),(R Z5433 u100 100),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u124 Z3093 124),Z6058,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u84 (R u68 Z1027 68) 84),Z4187,Z7203,(R u84 (R u68 Z1027 68) 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5000 u76 76),Z7718,(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),Z5541,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3300,(R Z6268 u108 108),Z3300,Z3300⟩⟩,⟨⟨Z1205,(R Z4384 u100 100),Z7348,Z1205⟩,⟨Z2041,(R (R Z5107 u39 39) u103 103),Z7806,Z2041⟩,⟨Z2775,Z5646,Z2775,Z2775⟩,⟨Z3547,(R Z6468 u108 108),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3593,Z6512,(R u1 Z43 1)⟩,⟨(R u84 Z1240 84),Z4450,(R Z7381 u108 108),(R u84 Z1240 84)⟩,⟨Z2133,Z5143,Z7836,Z2133⟩,⟨Z2828,(R (R Z5686 u39 39) u103 103),Z2828,Z2828⟩⟩,⟨⟨Z472,Z3797,Z6656,Z472⟩,⟨Z1419,Z4619,Z7573,Z1419⟩,⟨(R u109 Z2313 109),Z5261,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z2973 124),Z5807,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4100 u76 76),Z7056,(R u16 Z781 16)⟩,⟨(R u29 Z1555 29),(R Z4936 u76 76),Z7666,(R u29 Z1555 29)⟩,⟨(R Z2485 u80 80),(R Z5464 u100 100),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3183,Z6098,Z3183,Z3183⟩⟩,⟨⟨Z1106,Z4226,Z7249,Z1106⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z5023 u76 76),Z7747,(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u113 Z2614 113),Z5568,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3337,(R Z6373 u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3644,Z6550,(R u65 Z233 65)⟩,⟨Z1304,Z4498,Z7503,Z1304⟩,⟨(R Z2185 u108 108),(R (R Z5167 u39 39) u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2848,Z5724,Z2848,Z2848⟩⟩,⟨⟨Z536,Z3850,Z6708,Z536⟩,⟨(R u124 (R u84 Z1457 84) 124),Z4667,Z7599,(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2330 45),(R (R Z5287 u39 39) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3018,(R (R Z5833 u39 39) u103 103),Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4134,Z7118,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),(R (R Z4969 u76 76) u100 100),Z7683,(R u93 Z1593 93)⟩,⟨(R u113 Z2510 113),Z5488,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3246,Z6149,Z3246,Z3246⟩⟩,⟨⟨Z1143,Z4318,Z7284,Z1143⟩,⟨Z1924,(R Z5043 u76 76),Z7770,Z1924⟩,⟨(R u124 (R u84 Z2672 84) 124),(R Z5598 u100 100),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩,⟨Z3456,Z6410,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3710,Z6582,(R Z298 u66 66)⟩,⟨Z1353,Z4531,Z7523,Z1353⟩,⟨Z2233,(R (R Z5214 u39 39) u103 103),Z2233,Z2233⟩,⟨Z2867,Z5745,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z578 16),Z3881,Z6973,(R u16 Z578 16)⟩,⟨(R u93 Z1492 93),Z4718,Z7633,(R u93 Z1492 93)⟩,⟨(R u109 Z2362 109),Z5309,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3043,Z5902,Z3043,Z3043⟩⟩,⟨⟨(R Z959 u20 20),Z4162,(R Z7152 u108 108),(R Z959 u20 20)⟩,⟨(R Z1655 u80 80),(R Z4986 u76 76),Z7702,(R Z1655 u80 80)⟩,⟨(R u49 Z2527 49),(R (R Z5524 u39 39) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3279,Z6216,Z3279,Z3279⟩⟩,⟨⟨Z1181,Z4356,Z7328,Z1181⟩,⟨Z1964,Z5068,Z7789,Z1964⟩,⟨Z2756,Z5620,Z2756,Z2756⟩,⟨Z3505,Z6449,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u72 Z389 72),Z3739,Z6620,(R u72 Z389 72)⟩,⟨Z1389,(R Z4563 u100 100),Z7545,Z1389⟩,⟨Z2257,Z5236,Z2257,Z2257⟩,⟨Z2890,(R Z5779 u100 100),Z2890,Z2890⟩⟩,⟨⟨(R Z718 u80 80),(R Z4068 u76 76),Z7004,(R Z718 u80 80)⟩,⟨(R u29 Z1508 29),(R Z4917 u76 76),Z7649,(R u29 Z1508 29)⟩,⟨(R u109 Z2421 109),Z5438,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6066,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u84 (R u68 Z1034 68) 84),Z4198,Z7210,(R u84 (R u68 Z1034 68) 84)⟩,⟨Z1733,(R (R (R Z5004 u39 39) u76 76) u103 103),Z7726,Z1733⟩,⟨Z2575,(R Z5547 u100 100),Z2575,Z2575⟩,⟨Z3304,Z6284,Z3304,Z3304⟩⟩,⟨⟨(R Z1223 u20 20),(R (R Z4391 u39 39) u103 103),Z7354,(R Z1223 u20 20)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5114,Z7811,(R (R Z2053 u8 8) u39 39)⟩,⟨Z2779,(R (R Z5655 u39 39) u103 103),Z2779,Z2779⟩,⟨Z3564,Z6474,Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37297 ok37297)
