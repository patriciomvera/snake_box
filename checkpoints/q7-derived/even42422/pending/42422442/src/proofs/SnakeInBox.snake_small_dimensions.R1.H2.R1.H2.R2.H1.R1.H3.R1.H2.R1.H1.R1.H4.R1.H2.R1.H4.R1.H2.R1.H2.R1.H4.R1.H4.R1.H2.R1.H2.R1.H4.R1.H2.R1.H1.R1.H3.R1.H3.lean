import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s40684 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140753999085758) (lf 9002947946860493013028) (lf 57349)) (node (lf 11611234443) (lf 16107462768) (lf 11611234443) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 8264898036627138740254) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 135251742646390) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 3359007) (lf 1098987168514752568) (lf 9597722763)) (node (lf 97318524493969) (lf 1116999922857476160) (lf 97318524493969) (lf 97318524493969)) (node (lf 8707854109071898132620) (lf 7527172394363048755240) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930661) (lf 91263223513096) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14026940559) (lf 3293511) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730989123407757334) (lf 9150404794865009737744) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14295916741) (lf 7379562419573154644020) (lf 14295916741) (lf 14295916741)) (node (lf 132507192107241) (lf 96766418944012) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 95119098552453) (lf 3187075) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228309039) (lf 131953073193006) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 8855446079352376918102) (lf 15101305045) (lf 15101305045)) (node (lf 9298262528114529304756) (lf 882795691481792534) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1204359) (lf 141304224751809) (lf 1062940778772758566) (lf 1204359)) (node (lf 97318390292621) (lf 918841536971112478) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512069) (lf 8264952079822667284510) (lf 13490512069) (lf 13490512069)) (node (lf 15638257831) (lf 1044949473161969744) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743115) (lf 3309863) (lf 9002902928456405270596) (lf 95117487743115)) (node (lf 8855301943827497320616) (lf 86871082516496) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 130855441318030) (lf 8855220876281263800364) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507057823949) (lf 129749620293640) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 47830836371475) (lf 3424599) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953542185) (lf 9150666003643397701648) (lf 35737953542185) (lf 35737953542185)) (node (lf 16577650899) (lf 7822284278442500816950) (lf 16577650899) (lf 16577650899)) (node (lf 132506789224625) (lf 1153051256375050252) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 88858040197222780681601030) (lf 810737552788455440) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1441187619047702584) (lf 116560447045686) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556802128) (lf 114359611817992) (lf 193520556802128) (lf 193520556802128)) (node (lf 135805995245751) (lf 134148203675670) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 130853695766584) (lf 4630683653)) (node (lf 8707655931444491223180) (lf 918841537910636588) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1925323) (lf 9298113863140357341214) (lf 1925323) (lf 1925323)) (node (lf 108807751456828358694338600) (lf 76969572139016) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 25840603766799) (lf 3424565) (lf 1153035867104346182) (lf 25840603766799)) (node (lf 8929043885775664726162) (lf 7822131135164449013776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 101553901350691461164236816) (lf 8265105209906579554348) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856929839) (lf 140750776483848) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1302559) (lf 3260771) (lf 1302559) (lf 1302559)) (node (lf 1007679) (lf 95668786282536) (lf 1007679) (lf 1007679)) (node (lf 1745097) (lf 7822338327135587500096) (lf 1745097) (lf 1745097)) (node (lf 1108019665060905138) (lf 738668407972724750) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1384489) (lf 11678277678) (lf 1384489) (lf 1384489)) (node (lf 1663171) (lf 117661166649416) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 85221680791566) (lf 1925349) (lf 1925349)) (node (lf 136905775554793) (lf 140751447654422) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4765048839) (lf 3244303) (lf 1098992670099800144) (lf 4765048839)) (node (lf 131403519221927) (lf 1008905279020367907) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724082829) (lf 9150368779262130241576) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855486620552901755048) (lf 130849265844232) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11745222791) (lf 3408193) (lf 1153056760107286632) (lf 11745222791)) (node (lf 1098981675319574692) (lf 6641611572038928285712) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8855446076609772716176) (lf 8265006131814288850990) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1958123) (lf 882782497342128140) (lf 1958123) (lf 1958123))) (node (node (lf 303139) (lf 3309935) (lf 303139) (lf 303139)) (node (lf 4362575917) (lf 109962706092076) (lf 4362575917) (lf 4362575917)) (node (lf 1007691) (lf 8265105225299742343240) (lf 1007691) (lf 1007691)) (node (lf 139104664576213) (lf 9002947934765865107470) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 128104447402149) (lf 13423370312) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670172896167502018) (lf 123159664394326) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 140748495478820) (lf 7047258181) (lf 7047258181)) (node (lf 14020088513050138345532) (lf 1098975077108449316) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 155655) (lf 17249050873) (lf 1153049058962374692) (lf 155655)) (node (lf 8633859947400709554314) (lf 16643981379) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 6641602572536254922782) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 17181139000) (lf 7986815079) (lf 7986815079))) (node (node (lf 7453250302387237781643) (lf 3490079) (lf 1071984262045827128) (lf 7453250302387237781643)) (node (lf 132503030849681) (lf 918844288233209928) (lf 132503030849681) (lf 132503030849681)) (node (lf 14027415695) (lf 7896125290236420390952) (lf 14027415695) (lf 14027415695)) (node (lf 68727060930605) (lf 140748628738056) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114910844559501) (lf 3457353) (lf 114910844559501) (lf 114910844559501)) (node (lf 104465887019174) (lf 9150449830861283524624) (lf 104465887019174) (lf 104465887019174)) (node (lf 16443482325) (lf 9298023803242437673012) (lf 16443482325) (lf 16443482325)) (node (lf 132507192074449) (lf 1098975075497836556) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 99517413499013) (lf 3416479) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575599) (lf 105565196386356) (lf 12953575599) (lf 12953575599)) (node (lf 16980353237) (lf 9298240000213807661152) (lf 16980353237) (lf 16980353237)) (node (lf 66528440148023) (lf 1071946878649925654) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 1335435) (lf 141303956250817) (lf 9002947947960004640806) (lf 1335435)) (node (lf 130303739125901) (lf 1080971123556745246) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638012103) (lf 7084369466302363254814) (lf 15638012103) (lf 15638012103)) (node (lf 16577781959) (lf 1062977065811017832) (lf 16577781959) (lf 16577781959))) (node (node (lf 112709673787525) (lf 3375405) (lf 9002947964452679057476) (lf 112709673787525)) (node (lf 8855301943827363070096) (lf 98965710602256) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 44535388905489) (lf 8264952087519248678956) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057627309) (lf 891820483057057800) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47832447049751) (lf 3440987) (lf 47832447049751) (lf 47832447049751)) (node (lf 11511056563710617616424) (lf 98966650126366) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 15101255893) (lf 9298023804341949300790) (lf 15101255893) (lf 15101255893)) (node (lf 8892402629997261095088) (lf 78069083848718) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 96218610196615) (lf 963877532305375248) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953575601) (lf 136351656640566) (lf 12953575601) (lf 12953575601)) (node (lf 15101305041) (lf 135250333057032) (lf 15101305041) (lf 15101305041)) (node (lf 9150697582724241866934) (lf 1044942872669356054) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 891820490170613828) (lf 13221798021)) (node (lf 1433647) (lf 864786790262095907) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 8855446048566051340318) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915945) (lf 1062926485121237000) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9961448974183116652550) (lf 3522871) (lf 9076861042636729712710) (lf 9961448974183116652550)) (node (lf 29140480991253) (lf 7084306408210998558736) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432081) (lf 9150666019036560490540) (lf 14027432081) (lf 14027432081)) (node (lf 1648379043718709294) (lf 1107999865461932040) (lf 1648379043718709294) (lf 1648379043718709294))) (node (node (lf 86441664369572064459407374) (lf 3211625) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548467) (lf 109962437656616) (lf 1548467) (lf 1548467)) (node (lf 2040009) (lf 9150503900445091135552) (lf 2040009) (lf 2040009)) (node (lf 64329148440629) (lf 792724803412082702) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 31338833174537) (lf 12080930868) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734412128261) (lf 138551887888456) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925351) (lf 1044920335231418382) (lf 1925351) (lf 1925351)) (node (lf 16712130793) (lf 747687701855387684) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 108862792384647) (lf 3490065) (lf 1099005864239333480) (lf 108862792384647)) (node (lf 131403384938639) (lf 900827140072210486) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 8264952085320225423400) (lf 130306155323589) (lf 130306155323589)) (node (lf 1925227) (lf 114354578178056) (lf 1925227) (lf 1925227))) (node (node (lf 9346855575561) (lf 3522881) (lf 1153056760375722092) (lf 9346855575561)) (node (lf 134153036538020) (lf 7822203192758487072784) (lf 134153036538020) (lf 134153036538020)) (node (lf 14430150867) (lf 7896125293534955274286) (lf 14430150867) (lf 14430150867)) (node (lf 16040911023) (lf 96766418665484) (lf 16040911023) (lf 16040911023))) (node (node (lf 1368227) (lf 3482023) (lf 1368227) (lf 1368227)) (node (lf 8389107757) (lf 123156845821996) (lf 8389107757) (lf 8389107757)) (node (lf 1810587) (lf 9298239987019668127816) (lf 1810587) (lf 1810587)) (node (lf 139104933028053) (lf 1153051256509267982) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1044931881915957412) (lf 14228414548) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8412670172895966150788) (lf 131956428636256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 1062940781927301158) (lf 7852564549) (lf 7852564549)) (node (lf 141304224653501) (lf 1044925280483213348) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 548883) (lf 17249018097) (lf 96768163774502) (lf 548883)) (node (lf 33538124849165) (lf 16913031292) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729796874309) (lf 7084333437505344225310) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 1062957274601717828) (lf 7449927751) (lf 7449927751))) (node (node (lf 42334217674763) (lf 3227941) (lf 1108015258624950328) (lf 42334217674763)) (node (lf 106114751766673) (lf 1080976073842098252) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040681671) (lf 8855392010868080934952) (lf 16040681671) (lf 16040681671)) (node (lf 110016382146554406048989228) (lf 114361021104136) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1543675923) (lf 3539277) (lf 1543675923) (lf 1543675923)) (node (lf 135252682399910) (lf 8265060158517142978576) (lf 135252682399910) (lf 135252682399910)) (node (lf 1761367) (lf 9150485879449511854132) (lf 1761367) (lf 1761367)) (node (lf 141303419347177) (lf 1044912086343680012) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 8412526040113757855906) (lf 3539325) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819292319) (lf 117659824472116) (lf 12819292319) (lf 12819292319)) (node (lf 6510338079) (lf 85221546491912) (lf 6510338079) (lf 6510338079)) (node (lf 136905775538359) (lf 11811618838) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 1089541) (lf 3187075) (lf 1153049059096592422) (lf 1089541)) (node (lf 103915728511117) (lf 1080956280485314600) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638077641) (lf 9150449838557864919070) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 140753058619496) (lf 1908841) (lf 1908841))) (node (node (lf 918813498284261508) (lf 3506477) (lf 9076843027138708570180) (lf 918813498284261508)) (node (lf 3691405331) (lf 112159850332176) (lf 3691405331) (lf 3691405331)) (node (lf 62128917192777) (lf 8264961094718503436332) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127393965) (lf 1071964470836232200) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10256777044239291965458) (lf 3408225) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 516157) (lf 112160789856286) (lf 516157) (lf 516157)) (node (lf 16711950551) (lf 8265060179407863906358) (lf 16711950551) (lf 16711950551)) (node (lf 1990771) (lf 1044913185855029262) (lf 1990771) (lf 1990771))) (node (node (lf 127004935774343) (lf 10603749406) (lf 127004935774343) (lf 127004935774343)) (node (lf 17248559281) (lf 116561118134336) (lf 17248559281) (lf 17248559281)) (node (lf 843877) (lf 96766418706444) (lf 843877) (lf 843877)) (node (lf 66528440295481) (lf 1044943972181000214) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1543577607) (lf 3227913) (lf 140750643134532) (lf 1543577607)) (node (lf 11142112669538808283150) (lf 918829992434565166) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162573) (lf 7084324435803647606824) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835899561) (lf 747675606019325960) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9731956871) (lf 3309881) (lf 1153049061915164752) (lf 9731956871)) (node (lf 64325255864341) (lf 8264898028930557345808) (lf 64325255864341) (lf 64325255864341)) (node (lf 16175079633) (lf 7084369475098456277038) (lf 16175079633) (lf 16175079633)) (node (lf 16175194347) (lf 1108013059601661960) (lf 16175194347) (lf 16175194347))) (node (node (lf 1843359) (lf 3359083) (lf 1843359) (lf 1843359)) (node (lf 1564843) (lf 123156577386536) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 9150548936441364922432) (lf 761931) (lf 761931)) (node (lf 66528305913909) (lf 1044931880103510030) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 57728185999397) (lf 12214362166) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747322053) (lf 131955086458956) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 129752774836244) (lf 1990891) (lf 1990891)) (node (lf 17249018089) (lf 1153012775078117412) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 9740061023700435124228) (lf 3277077) (lf 140753461706862) (lf 9740061023700435124228)) (node (lf 8781505959783715651726) (lf 900825489529700416) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323533) (lf 7822239234749645635624) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 90163711868936) (lf 15906726091) (lf 15906726091))) (node (node (lf 1224988445433233416) (lf 3227973) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424767508519) (lf 7084360451406527102992) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 8265105211006091182126) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946257) (lf 7231862344203410636812) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 29140078370853) (lf 3309943) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685058221) (lf 98967723868206) (lf 12685058221) (lf 12685058221)) (node (lf 120960373571738) (lf 8855401037858544992332) (lf 120960373571738) (lf 120960373571738)) (node (lf 139104664461525) (lf 114361021104148) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 127555161366692) (lf 14362632278) (lf 127555161366692) (lf 127555161366692)) (node (lf 98531217821732469624815622) (lf 138554572243056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 11812167736) (lf 16443580645) (lf 16443580645)) (node (lf 1153060609204125884) (lf 8560172045895129923620) (lf 1153060609204125884) (lf 1153060609204125884))))) (node (node (node (node (lf 1204357) (lf 17248952513) (lf 1098975077242667046) (lf 1204357)) (node (lf 11068532857727317475340) (lf 878301993499017246) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12101532530700077023300) (lf 6715425577628246376478) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 6912794663) (lf 1044943975603830854) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217674757) (lf 3162407) (lf 140753863868472) (lf 42334217674757)) (node (lf 132504104607913) (lf 1080981571400237142) (lf 132504104607913) (lf 132504104607913)) (node (lf 130855844004038) (lf 9298167911833444024360) (lf 130855844004038) (lf 130855844004038)) (node (lf 139104127639757) (lf 17181310984) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1243022085866012676) (lf 3391829) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 66524279136309) (lf 9150539902853831098384) (lf 66524279136309) (lf 66524279136309)) (node (lf 12618104422856248672326) (lf 9150593965840568942644) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141303419347121) (lf 1153029266142167052) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1368103) (lf 13087408144) (lf 1368103) (lf 1368103)) (node (lf 1564831) (lf 138550545711156) (lf 1564831) (lf 1564831)) (node (lf 1585320401457348688) (lf 11812429832) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775440055) (lf 135251742343190) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 107763951239224) (lf 4630585349)) (node (lf 130304812884133) (lf 864785697394393132) (lf 130304812884133) (lf 130304812884133)) (node (lf 5167996939) (lf 8265060166213724373022) (lf 5167996939) (lf 5167996939)) (node (lf 66528037642281) (lf 76967156219912) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 918828891648401540) (lf 3457327) (lf 1153051260133146692) (lf 918828891648401540)) (node (lf 16308936883) (lf 131951059927056) (lf 16308936883) (lf 16308936883)) (node (lf 12396716473473078755400) (lf 9150449846254446313516) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9298240007368015970476) (lf 936857579513495560) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 253979) (lf 3514795) (lf 253979) (lf 253979)) (node (lf 1007677) (lf 131951999451166) (lf 1007677) (lf 1007677)) (node (lf 15101239497) (lf 9150666024534118629430) (lf 15101239497) (lf 15101239497)) (node (lf 16443662515) (lf 1107963581577740302) (lf 16443662515) (lf 16443662515))) (node (node (lf 8486322024707362447522) (lf 13087604776) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 614467) (lf 136352327729216) (lf 614467) (lf 614467)) (node (lf 843811) (lf 936833944040112140) (lf 843811) (lf 843811)) (node (lf 1693419988264583224) (lf 1107994367903711254) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 2617368583) (lf 3178765) (lf 140750777352262) (lf 2617368583)) (node (lf 11142328850567594819598) (lf 1135014320159031342) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827885064449117683724) (lf 7527055300772736909352) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789159081) (lf 1098956382188716040) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10671480971) (lf 3506491) (lf 1153055658985029712) (lf 10671480971)) (node (lf 93091568025198314593337364) (lf 6641602564839673528336) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353741) (lf 9150404811357684154414) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192058031) (lf 140753461166088) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1843345) (lf 3162479) (lf 1843345) (lf 1843345)) (node (lf 1400987) (lf 95669054717996) (lf 1400987) (lf 1400987)) (node (lf 778315) (lf 9298276011418640646208) (lf 778315) (lf 778315)) (node (lf 112434528969722038816768052) (lf 936826793187803150) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10920940896786378440740) (lf 12885450816) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 125908377247941) (lf 123159530176596) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 96768030367780) (lf 1990819) (lf 1990819)) (node (lf 2072701) (lf 936845490522816548) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9740205152083120300038) (lf 3227927) (lf 1044942872669356088) (lf 9740205152083120300038)) (node (lf 106114751783085) (lf 954868685058244672) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306960629901) (lf 7527136365566029725736) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941613) (lf 1062939679260966920) (lf 1941613) (lf 1941613))) (node (node (lf 1225023080250834952) (lf 3162439) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 93694038668630720082395158) (lf 9297969740255699828752) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 9298167915131978907694) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792662171752) (lf 1153011673955860492) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 88255274378863047984037892) (lf 3424633) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 112161863598126) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 9150666036628746534988) (lf 8389402717) (lf 8389402717)) (node (lf 9298276040563618513108) (lf 1098992666072973332) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7181017131) (lf 15033720928) (lf 7181017131) (lf 7181017131)) (node (lf 13490512007) (lf 7084306415907579953182) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 127555161251944) (lf 15906676933) (lf 15906676933)) (node (lf 17249001663) (lf 7674737337554715590692) (lf 17249001663) (lf 17249001663)))))) (node (node (node (node (node (lf 90117) (lf 17181884606) (lf 9076734923155465437220) (lf 90117)) (node (lf 15772000427) (lf 16107044931) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 8855193846986918133790) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 17181311131) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624254603) (lf 3408159) (lf 1044949469739221048) (lf 13624254603)) (node (lf 132503030849705) (lf 1135012670153392192) (lf 132503030849705) (lf 132503030849705)) (node (lf 8707854107422429315212) (lf 8265042157312772997160) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722662989) (lf 891803990382395400) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 114910844559503) (lf 3342663) (lf 114910844559503) (lf 114910844559503)) (node (lf 93696104730988573316399126) (lf 7527136352371890192400) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16443416787) (lf 7822284277342989189172) (lf 16443416787) (lf 16443416787)) (node (lf 141303419363565) (lf 936845488912203788) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 125905692598437) (lf 3219847) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228309023) (lf 136351119769646) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 9150593984532266614870) (lf 15101305037) (lf 15101305037)) (node (lf 9298276040562678857908) (lf 891802890870751254) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1335431) (lf 141304224686305) (lf 1098969576328593446) (lf 1335431)) (node (lf 130304007577771) (lf 963877533244899358) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147973) (lf 8855247890182446678046) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 1062963871671484496) (lf 16577847527) (lf 16577847527))) (node (node (lf 112709673787531) (lf 3326247) (lf 9076689904751377694788) (lf 112709673787531)) (node (lf 8855234388183685070992) (lf 92368640737296) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1712209) (lf 9150368781461153497132) (lf 1712209) (lf 1712209)) (node (lf 132507057823917) (lf 130849266139144) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47832446984211) (lf 3539287) (lf 47832446984211) (lf 47832446984211)) (node (lf 66524816023605) (lf 92369580261406) (lf 66524816023605) (lf 66524816023605)) (node (lf 16577650887) (lf 8265006136212335362102) (lf 16577650887) (lf 16577650887)) (node (lf 141303419117745) (lf 738668406630432782) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 88859811084653856798556166) (lf 878307490117713936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 175926223028284) (lf 117659958689846) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101305041) (lf 114357464334344) (lf 15101305041) (lf 15101305041)) (node (lf 16577781975) (lf 135247849521174) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 134152230699064) (lf 4630814725)) (node (lf 8707709976289488486540) (lf 1080971124496269356) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663115) (lf 8265105202209998159902) (lf 1663115) (lf 1663115)) (node (lf 136905372803303) (lf 882782497342062600) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 25840603750411) (lf 3359031) (lf 9003056051943247773766) (lf 25840603750411)) (node (lf 1482805) (lf 9150296708473952649232) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 8855446056262632734764) (lf 14027432137) (lf 14027432137)) (node (lf 62129856897071) (lf 1044949469739221000) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10551816850382935736334) (lf 3309923) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 417835) (lf 98967321215016) (lf 417835) (lf 417835)) (node (lf 2040021) (lf 7896125303430559924288) (lf 2040021) (lf 2040021)) (node (lf 2007157) (lf 7674584203072756809742) (lf 2007157) (lf 2007157))) (node (node (lf 31338833174565) (lf 11677491246) (lf 31338833174565) (lf 31338833174565)) (node (lf 1728707) (lf 123158724870216) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 747682759824424974) (lf 1990885) (lf 1990885)) (node (lf 16712130805) (lf 140753058463766) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 11208351879) (lf 3375377) (lf 1107999869354557520) (lf 11208351879)) (node (lf 131403519221903) (lf 1008913530995081268) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886871749) (lf 9297942731852075089960) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150634525732254580904) (lf 91262015422472) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11745353871) (lf 3440961) (lf 9076870070726705397868) (lf 11745353871)) (node (lf 134153036538034) (lf 6715398548333900709904) (lf 134153036538034) (lf 134153036538034)) (node (lf 1728595) (lf 8855301942174068244526) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 1044912086343385100) (lf 16040943791) (lf 16040943791))) (node (node (lf 319523) (lf 3342703) (lf 319523) (lf 319523)) (node (lf 8389140541) (lf 112161729380396) (lf 8389140541) (lf 8389140541)) (node (lf 104576584825608356753915930) (lf 8855446071655795523656) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664576181) (lf 1153035863346249742) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 128104984289447) (lf 13691543628) (lf 128104984289447) (lf 128104984289447)) (node (lf 7822338331541218279556) (lf 131955757547606) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 96768164585510) (lf 7047258149) (lf 7047258149)) (node (lf 114852565098911132447113276) (lf 1107982276363206692) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 286727) (lf 17249050865) (lf 9076861023945032040484) (lf 286727)) (node (lf 1417261) (lf 16644595832) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 6715389548831227346974) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 891820488761327684) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 3522847) (lf 1099005860212703288) (lf 1155085)) (node (lf 106114751766697) (lf 1080973874818842696) (lf 106114751766697) (lf 106114751766697)) (node (lf 16040730823) (lf 8265060171711282511912) (lf 16040730823) (lf 16040730823)) (node (lf 62129722466349) (lf 11811618824) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14027202705) (lf 3391821) (lf 14027202705) (lf 14027202705)) (node (lf 1107989974220161190) (lf 9298023783451228373008) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16443416773) (lf 7822320306140008218676) (lf 16443416773) (lf 16443416773)) (node (lf 132507192074417) (lf 140749300662284) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 125906229502117) (lf 3441021) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575583) (lf 109963242962996) (lf 12953575583) (lf 12953575583)) (node (lf 16980353229) (lf 9298276029010826690656) (lf 16980353229) (lf 16980353229)) (node (lf 13798705064518622167094) (lf 96768163627030) (lf 13798705064518622167094) (lf 13798705064518622167094)))) (node (node (node (lf 1597579) (lf 141303419248833) (lf 9076734924254977064998) (lf 1597579)) (node (lf 103915728511141) (lf 1135014319085289502) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399365) (lf 8264961087021922041886) (lf 14027399365) (lf 14027399365)) (node (lf 16577781927) (lf 1071984265065775208) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552868493) (lf 3391789) (lf 9076734940747651481668) (lf 112711552868493)) (node (lf 1466419) (lf 100065222246416) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 8855247897879028072492) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590605) (lf 936856480001851400) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47832446984199) (lf 3490139) (lf 47832446984199) (lf 47832446984199)) (node (lf 11511308765289750364200) (lf 100066161770526) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 14430150857) (lf 8265042165009354391606) (lf 14430150857) (lf 14430150857)) (node (lf 9445818464107209818288) (lf 882783596853772302) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 127005338443943) (lf 1008895936393117712) (lf 127005338443943) (lf 127005338443943)) (node (lf 17248559295) (lf 138550679928886) (lf 17248559295) (lf 17248559295)) (node (lf 1843409) (lf 17181138952) (lf 1843409) (lf 1843409)) (node (lf 2039929) (lf 1062957271447273494) (lf 2039929) (lf 2039929)))) (node (node (node (lf 107763146522757) (lf 3383707) (lf 936856486444400708) (lf 107763146522757)) (node (lf 61026049810471) (lf 878307492130979886) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551710733) (lf 9150593953745941037086) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803301) (lf 1098955282677071880) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 96216999387275) (lf 3178809) (lf 1153051260267364422) (lf 96216999387275)) (node (lf 64324987412517) (lf 7379454313390888255504) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101206729) (lf 7527082325669036064814) (lf 15101206729) (lf 15101206729)) (node (lf 1648379043718676526) (lf 140751447654408) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 104464276209806) (lf 3260777) (lf 104464276209806) (lf 104464276209806)) (node (lf 1548459) (lf 112161460944936) (lf 1548459) (lf 1548459)) (node (lf 1117015867253227720) (lf 9150539929242110165056) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 68727597867093) (lf 747675607227482126) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 57728185999399) (lf 12080144436) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926090784102505085681668) (lf 116561923440716) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990887) (lf 1062934733740933134) (lf 1990887) (lf 1990887)) (node (lf 141303956283625) (lf 7674593222366639472676) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 22541129293831) (lf 3522833) (lf 140753059053672) (lf 22541129293831)) (node (lf 7010555477762724118670) (lf 1008913531129298998) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724033677) (lf 9150395800859894513704) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976939) (lf 127550328324104) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898509) (lf 3547567) (lf 44531361898509) (lf 44531361898509)) (node (lf 1499191) (lf 8855220860888101011472) (lf 1499191) (lf 1499191)) (node (lf 16309199059) (lf 8265060175009817395246) (lf 16309199059) (lf 16309199059)) (node (lf 1958063) (lf 882782497342144524) (lf 1958063) (lf 1958063))) (node (node (lf 1400995) (lf 3277173) (lf 1400995) (lf 1400995)) (node (lf 12953559221) (lf 131952938975276) (lf 12953559221) (lf 12953559221)) (node (lf 1728715) (lf 8265096220299510841420) (lf 1728715) (lf 1728715)) (node (lf 139104933028021) (lf 114354578178068) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1044931881915957412) (lf 14227767363) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1630279) (lf 136354475212896) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 140748629696550) (lf 7852564517) (lf 7852564517)) (node (lf 139104664527069) (lf 1062939679261130788) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249018081) (lf 882802295128490022) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 774708756708950046) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120437257) (lf 7895990176750040891422) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 140750642962500) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740152582149) (lf 3260709) (lf 140753326932024) (lf 24740152582149)) (node (lf 132504104607917) (lf 1135019269370642508) (lf 132504104607917) (lf 132504104607917)) (node (lf 13624729743) (lf 9298113868637915480104) (lf 13624729743) (lf 13624729743)) (node (lf 139104396091627) (lf 127555160834056) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 115460667555987) (lf 3178833) (lf 115460667555987) (lf 115460667555987)) (node (lf 1107989974220161190) (lf 8855355968876922372112) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 65426781003799) (lf 8265060178308352278580) (lf 65426781003799) (lf 65426781003799)) (node (lf 132507057856721) (lf 1062926485121597452) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8412490009117514285188) (lf 3383707) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564855) (lf 123157382692916) (lf 1564855) (lf 1564855)) (node (lf 6376054815) (lf 85221680726024) (lf 6376054815) (lf 6376054815)) (node (lf 16712130791) (lf 107763951239190) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 872488965) (lf 3195139) (lf 9076861025044543668262) (lf 872488965)) (node (lf 130304812916909) (lf 1080971124227833896) (lf 130304812916909) (lf 130304812916909)) (node (lf 1044949476249747652) (lf 8265042151815214858270) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66528037642343) (lf 1071986464089030764) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7527046280383705464964) (lf 3522861) (lf 1153049061109858372) (lf 7527046280383705464964)) (node (lf 7717969971) (lf 116557896908816) (lf 7717969971) (lf 7717969971)) (node (lf 53331750363153) (lf 9297978762848117375020) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007368016167116) (lf 1098986069003108360) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10256777044238822162438) (lf 3440993) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 499763) (lf 116558836432926) (lf 499763) (lf 499763)) (node (lf 1843415) (lf 8855446061760190873654) (lf 1843415) (lf 1843415)) (node (lf 7986913395) (lf 1062927584632946702) (lf 7986913395) (lf 7986913395))) (node (node (lf 100617059360903) (lf 13087522846) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231151792) (lf 117660629778496) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 942181) (lf 96767426265100) (lf 942181) (lf 942181)) (node (lf 66528306077753) (lf 1062958370958917654) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2617319431) (lf 3260681) (lf 936857585956028486) (lf 2617319431)) (node (lf 11142328850567594852390) (lf 918841538044854318) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928551661581) (lf 8264916056523206393896) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108474212521) (lf 96766552817672) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671497359) (lf 3359035) (lf 9076861048134287851600) (lf 10671497359)) (node (lf 64324987297813) (lf 9150341744470226436112) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206673) (lf 7379517380278345973806) (lf 15101206673) (lf 15101206673)) (node (lf 132507192090799) (lf 140753058463752) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12953313425) (lf 3391851) (lf 12953313425) (lf 12953313425)) (node (lf 1564827) (lf 131952670539816) (lf 1564827) (lf 1564827)) (node (lf 1007709) (lf 9298122889031309770816) (lf 1007709) (lf 1007709)) (node (lf 68727329300533) (lf 1098975075632054286) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 57727112224777) (lf 13087719478) (lf 57727112224777) (lf 57727112224777)) (node (lf 125907840344261) (lf 136353133035596) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 11812429846) (lf 1925315) (lf 1925315)) (node (lf 1024123) (lf 96768029556772) (lf 1024123) (lf 1024123)))) (node (node (node (lf 9740205138888510980100) (lf 3293461) (lf 1108019660563857524) (lf 9740205138888510980100)) (node (lf 8781505959783715618958) (lf 900827140743299136) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629957) (lf 8264961092519480180776) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 882795691481792520) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035389073414974177288) (lf 3260741) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 65424767508503) (lf 7822230214356251344912) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309182611) (lf 9150548926545760272430) (lf 16309182611) (lf 16309182611)) (node (lf 62129856913489) (lf 8560027917512914272268) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 29140078338053) (lf 3342711) (lf 29140078338053) (lf 29140078338053)) (node (lf 16980091061) (lf 100067235512366) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 8855446073854818779212) (lf 1810525) (lf 1810525)) (node (lf 139104664461493) (lf 17181310996) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1400875) (lf 14362001475) (lf 1400875) (lf 1400875)) (node (lf 12027736550504384708614) (lf 138555109113976) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241477) (lf 107763951951940) (lf 15638241477) (lf 15638241477)) (node (lf 1153060608667254972) (lf 8707745998485074772004) (lf 1153060608667254972) (lf 1153060608667254972))))) (node (node (node (node (lf 1335429) (lf 17248821441) (lf 1107982276497424422) (lf 1335429)) (node (lf 11068532865973856059404) (lf 864780749256523806) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12101424440460528091144) (lf 7379508364282998194206) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040927463) (lf 1062958374113345606) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887652990688889487364) (lf 3211559) (lf 140753998102584) (lf 9887652990688889487364)) (node (lf 132503030800529) (lf 1117015860944044067) (lf 132503030800529) (lf 132503030800529)) (node (lf 114362766901390) (lf 6715398563727063498796) (lf 114362766901390) (lf 114362766901390)) (node (lf 139104127639725) (lf 107756703383560) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1243039678052057092) (lf 3424597) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35737953558569) (lf 9298113855443775946768) (lf 35737953558569) (lf 35737953558569)) (node (lf 12617996332616565440534) (lf 9298167918430513791028) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 132507057660081) (lf 9002947933666353479692) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 30239724216359) (lf 756694357259911184) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581121) (lf 105565330604086) (lf 1581121) (lf 1581121)) (node (lf 193520556818524) (lf 10402332680) (lf 193520556818524) (lf 193520556818524)) (node (lf 136905775308983) (lf 17181310998) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 2483134469) (lf 3293443) (lf 114361021104184) (lf 2483134469)) (node (lf 130303739076749) (lf 878307491996762156) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679563) (lf 9150503881753393463326) (lf 1679563) (lf 1679563)) (node (lf 62129453998121) (lf 738667307118723080) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1171471) (lf 3506479) (lf 8560226107782356140102) (lf 1171471)) (node (lf 12282388627) (lf 136349106503696) (lf 12282388627) (lf 12282388627)) (node (lf 12396716465226405969936) (lf 8265060173910305767468) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9298226494919463764140) (lf 1044943972181000200) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1302683) (lf 3539297) (lf 1302683) (lf 1302683)) (node (lf 516147) (lf 136350046027806) (lf 516147) (lf 516147)) (node (lf 16711950549) (lf 7527172407557188288576) (lf 16711950549) (lf 16711950549)) (node (lf 16577880275) (lf 140747017994254) (lf 16577880275) (lf 16577880275))) (node (node (lf 8486285992611741450374) (lf 11544059948) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 680003) (lf 138551351017536) (lf 680003) (lf 680003)) (node (lf 942147) (lf 1044920335097200652) (lf 942147) (lf 942147)) (node (lf 1693419988264484920) (lf 140750776483862) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 4764852231) (lf 3195149) (lf 1044949474571255888) (lf 4764852231)) (node (lf 97318524510351) (lf 819754099167117364) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114947084) (lf 7822203205952626606120) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835670185) (lf 140747017928712) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 11745222795) (lf 3522875) (lf 1153056758496673872) (lf 11745222795)) (node (lf 134702322573477) (lf 6715389541134645952528) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556881) (lf 7527136368864564609070) (lf 123709085556881) (lf 123709085556881)) (node (lf 1974511) (lf 792711609138135052) (lf 1974511) (lf 1974511))) (node (node (lf 1843393) (lf 3211631) (lf 1843393) (lf 1843393)) (node (lf 855787295240175770) (lf 98967589650476) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1007711) (lf 8855355999663247949896) (lf 1007711) (lf 1007711)) (node (lf 139104933028083) (lf 1044913185855307790) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10920940896786378440712) (lf 13087801408) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 117111747289221) (lf 131955623329876) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 90170355810340) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14020088513050675347548) (lf 1044931881579905060) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 9740205152083120300036) (lf 3277079) (lf 1062957271447273528) (lf 9740205152083120300036)) (node (lf 97318524526737) (lf 1080969474624847936) (lf 97318524526737) (lf 97318524526737)) (node (lf 8707854109071898132676) (lf 7896071247040891846696) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722712141) (lf 1071946878649925640) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9731956877) (lf 3211591) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 7084369458605781860368) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262509879364) (lf 7379517383576880857140) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1657386792662171728) (lf 792724803277864972) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 88255274414891845003001860) (lf 3449251) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592311) (lf 116559910174766) (lf 4362592311) (lf 4362592311)) (node (lf 6241820749) (lf 8855446078252865290324) (lf 6241820749) (lf 6241820749)) (node (lf 9298276040563618513076) (lf 140751447654420) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3154468875) (lf 15033172035) (lf 3154468875) (lf 3154468875)) (node (lf 15503909063) (lf 7379454321087469649950) (lf 15503909063) (lf 15503909063)) (node (lf 15906676901) (lf 129754184507500) (lf 15906676901) (lf 15906676901)) (node (lf 17248936127) (lf 8560226089090658467876) (lf 17248936127) (lf 17248936127)))))) (node (node (node (node (node (lf 155653) (lf 17181819070) (lf 1153035864822644772) (lf 155653)) (node (lf 11745452171) (lf 16107724912) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453701) (lf 9150341752166807830558) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 127553751547960) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3440927) (lf 1098992666072973368) (lf 11476787339)) (node (lf 106114751783057) (lf 1135014321366990912) (lf 106114751783057) (lf 106114751783057)) (node (lf 8707854109071898083468) (lf 8855337967672552390696) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722662957) (lf 1044926379994693640) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 11879456909) (lf 3375433) (lf 11879456909) (lf 11879456909)) (node (lf 135801968418983) (lf 7822284257551779889168) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470319301) (lf 8265006135112823734324) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192107185) (lf 1044931879969292300) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 99517145063557) (lf 3375485) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228243487) (lf 138550143057966) (lf 4228243487) (lf 4228243487)) (node (lf 16980386013) (lf 9298167937122211463254) (lf 16980386013) (lf 16980386013)) (node (lf 2023543) (lf 936838887815544854) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597575) (lf 141304224686273) (lf 140748628885542) (lf 1597575)) (node (lf 95119232770189) (lf 1008895937332641822) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399367) (lf 9150395795362336374814) (lf 14027399367) (lf 14027399367)) (node (lf 16040911047) (lf 1107999867945271376) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835723) (lf 3424553) (lf 1153030369411907652) (lf 112711552835723)) (node (lf 8855301943827497320592) (lf 94567664025616) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53331750395977) (lf 7084360466799689891884) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091597) (lf 134148203675656) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 30238650327047) (lf 3359067) (lf 30238650327047) (lf 30238650327047)) (node (lf 66524279119913) (lf 94568603549726) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804116164807) (lf 8855301946572114755638) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445818464107210014928) (lf 747675606019391502) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 88859811120682653817520134) (lf 900827137522073616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175926223028280) (lf 123157516910646) (lf 175926223028280) (lf 175926223028280)) (node (lf 17248821469) (lf 127553751547912) (lf 17248821469) (lf 17248821469)) (node (lf 16577781943) (lf 891820483057057814) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 135251742343224) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 1135014320024813612) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 9150548917749667250206) (lf 1679437) (lf 1679437)) (node (lf 132506789404873) (lf 936825693675814920) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 25840603750407) (lf 3408183) (lf 9076843028238220197958) (lf 25840603750407)) (node (lf 31339638579237) (lf 9297870661063897497616) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101206733) (lf 9150593961442522431532) (lf 15101206733) (lf 15101206733)) (node (lf 1648379043718709350) (lf 1062963868517138440) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 10551960982613777399830) (lf 3342691) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 94905178124558540946620442) (lf 100066832859176) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843401) (lf 8265060184905422045248) (lf 1843401) (lf 1843401)) (node (lf 66528306159669) (lf 8560027918612425900046) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 22542605918217) (lf 13087653934) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 131954818023496) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 96767426281486) (lf 1876163) (lf 1876163)) (node (lf 141303956300009) (lf 1108015258624950294) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 13355835527) (lf 3408145) (lf 140751448440912) (lf 13355835527)) (node (lf 96218744414351) (lf 1116991674574110772) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 6715425583125804515368) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579047833768) (lf 107756703105032) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 6420178585566483398790) (lf 3473729) (lf 9076897092324469669996) (lf 6420178585566483398790)) (node (lf 134152566751396) (lf 7084333429808762830864) (lf 134152566751396) (lf 134152566751396)) (node (lf 5839167571) (lf 9150449847353957941294) (lf 5839167571) (lf 5839167571)) (node (lf 16040943791) (lf 1062926485121302540) (lf 16040943791) (lf 16040943791))) (node (node (lf 352291) (lf 3408241) (lf 352291) (lf 352291)) (node (lf 4094074925) (lf 116559775957036) (lf 4094074925) (lf 4094074925)) (node (lf 1810643) (lf 9150593976835685220424) (lf 1810643) (lf 1810643)) (node (lf 134706483601589) (lf 1153049057485979662) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 128104984289445) (lf 13690830915) (lf 128104984289445) (lf 128104984289445)) (node (lf 8412634141899923931268) (lf 136353804124246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 91269867438118) (lf 7315693637) (lf 7315693637)) (node (lf 141304224719085) (lf 140749300858916) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 548871) (lf 17249050849) (lf 1153051257985663012) (lf 548871)) (node (lf 24741897609229) (lf 16912769148) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453641) (lf 8264916051025648255006) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 936856485035114564) (lf 7047274535) (lf 7047274535))) (node (node (lf 24740152582155) (lf 3178789) (lf 140753058463800) (lf 24740152582155)) (node (lf 97318390276241) (lf 1135017070347386952) (lf 97318390276241) (lf 97318390276241)) (node (lf 14027382927) (lf 8855355982071061905448) (lf 14027382927) (lf 14027382927)) (node (lf 68726792233005) (lf 107763951239176) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 936845489248256140) (lf 3440973) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 135252682399922) (lf 7527172381168909221904) (lf 135252682399922) (lf 135252682399922)) (node (lf 134705007206597) (lf 7896107282434980642868) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363505) (lf 882782497342423052) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 125905692565637) (lf 3473789) (lf 125905692565637) (lf 125905692565637)) (node (lf 1581247) (lf 112162266251316) (lf 1581247) (lf 1581247)) (node (lf 1135030266232471756) (lf 11812429947) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 113038991888536552793096246) (lf 891803990382395414) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 1335443) (lf 9482761497348356702400) (lf 1153035864956862502) (lf 1335443)) (node (lf 97318390243469) (lf 774711505823563816) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035269) (lf 9150404802561591132190) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 1108013062084804712) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835717) (lf 3440941) (lf 1153035866970128452) (lf 112711552835717)) (node (lf 3691421747) (lf 105562780467216) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395921) (lf 9297969755648862617644) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127590573) (lf 1044942872669356040) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10256632915856606773254) (lf 3318163) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11511308769138242404392) (lf 105563719991326) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16711868629) (lf 9150485880549023481910) (lf 16711868629) (lf 16711868629)) (node (lf 9445818464106941382832) (lf 891790796242731022) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 100616656707719) (lf 1080971122617221136) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953559217) (lf 109964048269376) (lf 12953559217) (lf 12953559217)) (node (lf 2105569) (lf 698136016963354636) (lf 2105569) (lf 2105569)) (node (lf 66528440393833) (lf 1071964470836232214) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1105927) (lf 3178761) (lf 1044942877501489220) (lf 1105927)) (node (lf 61026049810447) (lf 900815593925050414) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928820162629) (lf 9298167906335885885470) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388489) (lf 140746883694600) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9731956875) (lf 3211577) (lf 9003056057440805912656) (lf 9731956875)) (node (lf 31339638464533) (lf 7527028265980833103888) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174948553) (lf 8264952088618760306734) (lf 16174948553) (lf 16174948553)) (node (lf 1648378493627318318) (lf 1062977062656868360) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1302673) (lf 3309929) (lf 1302673) (lf 1302673)) (node (lf 1548443) (lf 116559507521576) (lf 1548443) (lf 1548443)) (node (lf 778333) (lf 9298113881832055013440) (lf 778333) (lf 778333)) (node (lf 68727597867061) (lf 96766553161742) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 57727112241161) (lf 13087703092) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681079912863791333380) (lf 117661435084876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 140747891392526) (lf 1892547) (lf 1892547)) (node (lf 17249018101) (lf 8560036937906308562980) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 40133315338247) (lf 3178773) (lf 1108015262517346412) (lf 40133315338247)) (node (lf 8781505959783715651750) (lf 1116992774085738550) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960662733) (lf 7084369471799921393704) (lf 130306960662733) (lf 130306960662733)) (node (lf 109412288176133265261412394) (lf 747687700647411720) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 44531361898505) (lf 3178821) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339772796967) (lf 9150368766067990708240) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295916691) (lf 8265096203806836424750) (lf 14295916691) (lf 14295916691)) (node (lf 1974385) (lf 6125057699778824273932) (lf 1974385) (lf 1974385))) (node (node (lf 1466531) (lf 3211639) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 136350985551916) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 9298113888429124780108) (lf 1728667) (lf 1728667)) (node (lf 136905641205941) (lf 96768029392916) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 127554691580068) (lf 14228676692) (lf 127554691580068) (lf 127554691580068)) (node (lf 12027664485213765386246) (lf 138553498501216) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6778560549) (lf 11811618843) (lf 6778560549) (lf 6778560549)) (node (lf 1153060609204256988) (lf 140748494667812) (lf 1153060609204256988) (lf 1153060609204256988))))) (node (node (node (node (lf 1106053) (lf 17249018049) (lf 936845490657034278) (lf 1106053)) (node (lf 11068316684945203691532) (lf 878296495940796446) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729259970569) (lf 8264925058224903012382) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 140750642700356) (lf 7986798663) (lf 7986798663))) (node (node (lf 42332338626565) (lf 3309861) (lf 1099009158747635768) (lf 42332338626565)) (node (lf 132503030833297) (lf 1008922877850550356) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040681615) (lf 8855446054063609479208) (lf 16040681615) (lf 16040681615)) (node (lf 132507057873101) (lf 130853695766536) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 46732801122323) (lf 3211601) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737953558581) (lf 9150503874056812068880) (lf 35737953558581) (lf 35737953558581)) (node (lf 65427317907479) (lf 8265096207105371308084) (lf 65427317907479) (lf 65427317907479)) (node (lf 132507057856689) (lf 140746884055052) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8412526037914533249156) (lf 10939924496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819226783) (lf 131953475846196) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 90170355646472) (lf 1843297) (lf 1843297)) (node (lf 16712130775) (lf 108863462883350) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1153051258119880742) (lf 1409359877)) (node (lf 130304007577741) (lf 783720904101576748) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 7822338308443889827870) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 1108015261108060268) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 918828891648401546) (lf 3359023) (lf 8781713136357328388164) (lf 918828891648401546)) (node (lf 12282405043) (lf 117657408552976) (lf 12282405043) (lf 12282405043)) (node (lf 62127843385361) (lf 7896071249239915102252) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298240007368016167084) (lf 1107993268392067080) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10256777044239291965446) (lf 3473761) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 499755) (lf 117658348077086) (lf 499755) (lf 499755)) (node (lf 1761481) (lf 9150593966940080570422) (lf 1761481) (lf 1761481)) (node (lf 16577896691) (lf 1071934784021905422) (lf 16577896691) (lf 16577896691))) (node (node (lf 127005875364007) (lf 11275624488) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 123158187999296) (lf 565315) (lf 565315)) (node (lf 876647) (lf 96766419492876) (lf 876647) (lf 876647)) (node (lf 1693419988264583272) (lf 1071965570347876374) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 4764803079) (lf 3293449) (lf 1044943977013116998) (lf 4764803079)) (node (lf 11142328842320922066958) (lf 963877534318641198) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 100344827939109294114947140) (lf 6641611585233067819048) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803273) (lf 78069083783176) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11745239183) (lf 3391803) (lf 1153051260938453072) (lf 11745239183)) (node (lf 93089501971846011145191444) (lf 9297915697060171284496) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16174948497) (lf 7527091332868290822190) (lf 16174948497) (lf 16174948497)) (node (lf 16175194343) (lf 1108015258624950280) (lf 16175194343) (lf 16175194343))) (node (node (lf 15100797073) (lf 3457387) (lf 15100797073) (lf 15100797073)) (node (lf 1466539) (lf 136350717116456) (lf 1466539) (lf 1466539)) (node (lf 761883) (lf 9150593972437638709312) (lf 761883) (lf 761883)) (node (lf 68727329169461) (lf 1107982274886811662) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 57728185999369) (lf 12885426211) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713432342661) (lf 138552156323916) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 129752774836246) (lf 1925283) (lf 1925283)) (node (lf 1007731) (lf 882802294994272292) (lf 1007731) (lf 1007731)))) (node (node (node (lf 79791760605864921497911300) (lf 3326229) (lf 140753864360052) (lf 79791760605864921497911300)) (node (lf 8781505959233624260750) (lf 918839888039215168) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793800333) (lf 9150404808059149271080) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 936838887815544840) (lf 16040943787) (lf 16040943787))) (node (node (lf 1225023080250851340) (lf 3293509) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 30239992635415) (lf 8855247882485865283600) (lf 30239992635415) (lf 30239992635415)) (node (lf 8929188018558074372242) (lf 8855446057362144362542) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722695761) (lf 8707601870102859120652) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 55528894341157) (lf 3375481) (lf 55528894341157) (lf 55528894341157)) (node (lf 16980091053) (lf 105564793733166) (lf 16980091053) (lf 16980091053)) (node (lf 6510321749) (lf 9150593979034708475980) (lf 6510321749) (lf 6510321749)) (node (lf 139104664330421) (lf 114354578456596) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3154485291) (lf 14362894422) (lf 3154485291) (lf 3154485291)) (node (lf 14430052551) (lf 6346436652957855711262) (lf 14430052551) (lf 14430052551)) (node (lf 15638241445) (lf 108863463579718) (lf 15638241445) (lf 15638241445)) (node (lf 1139544861982818492) (lf 8781532974780047196196) (lf 1139544861982818492) (lf 1139544861982818492))))) (node (node (node (node (lf 1597573) (lf 141304224751857) (lf 140749300875302) (lf 1597573)) (node (lf 11068532865973856010252) (lf 878307491057238046) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12101532530700077006856) (lf 7822230222052832739358) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16577798375) (lf 140750777180230) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887797105876965343236) (lf 3227943) (lf 7674737355146901635140) (lf 9887797105876965343236)) (node (lf 132504104607889) (lf 1135030262339436640) (lf 132504104607889) (lf 132504104607889)) (node (lf 130855844003982) (lf 7084333445201925619756) (lf 130855844003982) (lf 130855844003982)) (node (lf 130307900154029) (lf 114354578456584) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10182981059645083369476) (lf 3490133) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524816023607) (lf 9298122862643030704144) (lf 66524816023607) (lf 66524816023607)) (node (lf 12618104422856248672278) (lf 7379562420672666271798) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303419314385) (lf 1153035863212032012) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 30239724199943) (lf 774708755769425936) (lf 30239724199943) (lf 30239724199943)) (node (lf 1441187619047702584) (lf 109963377180726) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 107762541953032) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16577880279) (lf 108856349229078) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 127555160834104) (lf 4630618117)) (node (lf 6936768500368374268044) (lf 900814494413422636) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772262603) (lf 9298077834343338311710) (lf 15772262603) (lf 15772262603)) (node (lf 66527500509225) (lf 747674506507681800) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 17043571204107) (lf 3375413) (lf 9002947965552190685254) (lf 17043571204107)) (node (lf 16308953267) (lf 138548129792016) (lf 16308953267) (lf 16308953267)) (node (lf 12396716473473078755344) (lf 8265096202707324796972) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 9298240007367613317292) (lf 1098987168514752520) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1269907) (lf 3162467) (lf 1269907) (lf 1269907)) (node (lf 516139) (lf 138549069316126) (lf 516139) (lf 516139)) (node (lf 1843413) (lf 8855337980866691924032) (lf 1843413) (lf 1843413)) (node (lf 16577880243) (lf 6125057700878335901710) (lf 16577880243) (lf 16577880243))) (node (node (lf 8486322021408760414342) (lf 11543273516) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1614019) (lf 112163608428616) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 1062934733606715404) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1693419988130267192) (lf 1044949469739221014) (lf 1693419988130267192) (lf 1693419988130267192)))) (node (node (node (lf 2617434119) (lf 3244301) (lf 1062963873080770640) (lf 2617434119)) (node (lf 105015240155303) (lf 864790095440904244) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114897932) (lf 8264925063722461151272) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579048063176) (lf 3758260232) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 96217938911367) (lf 3350935) (lf 9076861061328427384936) (lf 96217938911367)) (node (lf 134702859460773) (lf 8264916043329066860560) (lf 134702859460773) (lf 134702859460773)) (node (lf 132505178579089) (lf 7822284274044454305838) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194287) (lf 639588116658765836) (lf 16175194287) (lf 16175194287))) (node (node (lf 15101075601) (lf 3244399) (lf 15101075601) (lf 15101075601)) (node (lf 1548349) (lf 100067101294636) (lf 1548349) (lf 1548349)) (node (lf 778267) (lf 9298077857433082495048) (lf 778267) (lf 778267)) (node (lf 136905641320661) (lf 140747018272782) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10920940896786378424328) (lf 13423108168) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 125907840311429) (lf 136353669906516) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 1044925283906158628) (lf 1876069) (lf 1876069)) (node (lf 14020088513050675347516) (lf 1062946280089419812) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1006739467) (lf 3293463) (lf 1098986069003108408) (lf 1006739467)) (node (lf 132503030849709) (lf 1080971125838446656) (lf 132503030849709) (lf 132503030849709)) (node (lf 8117504253868195217548) (lf 8265006128515753967656) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722712109) (lf 140748494503944) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 97316511015053) (lf 3227975) (lf 97316511015053) (lf 97316511015053)) (node (lf 93696104730989123407855638) (lf 7822239221555506102288) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544200348022960848916) (lf 7822239241346715402292) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1657386792662138960) (lf 747674507715854348) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 88255274414894044026257412) (lf 3506553) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592303) (lf 117659421818926) (lf 4362592303) (lf 4362592303)) (node (lf 8389369941) (lf 9150593983432754987092) (lf 8389369941) (lf 8389369941)) (node (lf 9298276040563618382004) (lf 1108015258624950292) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 7181033515) (lf 15033983072) (lf 7181033515) (lf 7181033515)) (node (lf 14430036103) (lf 7527028273677414498334) (lf 14430036103) (lf 14430036103)) (node (lf 16443547845) (lf 130853696135278) (lf 16443547845) (lf 16443547845)) (node (lf 16577847487) (lf 8707800041680603316260) (lf 16577847487) (lf 16577847487)))))) (node (node (node (node (node (lf 90119) (lf 16510730430) (lf 8707908128071660404772) (lf 90119)) (node (lf 15772016811) (lf 16644333688) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 9297915704756752678942) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 129752774836280) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624270987) (lf 3473695) (lf 140751447654456) (lf 13624270987)) (node (lf 132504104607919) (lf 918844286085726280) (lf 132504104607919) (lf 132504104607919)) (node (lf 14027415751) (lf 9150485872852442087464) (lf 14027415751) (lf 14027415751)) (node (lf 68727060930637) (lf 1062940778772611080) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14026940557) (lf 3424585) (lf 14026940557) (lf 14026940557)) (node (lf 135802505322663) (lf 8855301925681393827856) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832804037) (lf 9150449850652492824628) (lf 14832804037) (lf 14832804037)) (node (lf 141303419363561) (lf 1071953477733564428) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 125906229469349) (lf 3391869) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575607) (lf 100067638165556) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 9150666047623862812768) (lf 14832804045) (lf 14832804045)) (node (lf 66528440377399) (lf 1044925280483049494) (lf 66528440377399) (lf 66528440377399)))) (node (node (node (lf 1204363) (lf 141304224555201) (lf 8560226090190170095654) (lf 1204363)) (node (lf 130303739125925) (lf 1008913529518686238) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035271) (lf 9297969747952281223198) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 140751448268880) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743109) (lf 3457321) (lf 8560226106682844512324) (lf 95117487743109)) (node (lf 8855301943827497287824) (lf 95667175669776) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 62127843418185) (lf 7527082324569524437036) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091565) (lf 17180327944) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47830836371463) (lf 3391835) (lf 47830836371463) (lf 47830836371463)) (node (lf 66524816023593) (lf 95668115193886) (lf 66524816023593) (lf 66524816023593)) (node (lf 135254360342726) (lf 9150449851752004452406) (lf 135254360342726) (lf 135254360342726)) (node (lf 9445818464107210014896) (lf 96766552883214) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 100617059377319) (lf 918841536031588368) (lf 100617059377319) (lf 100617059377319)) (node (lf 175926223011896) (lf 131953610063926) (lf 175926223011896) (lf 175926223011896)) (node (lf 1843421) (lf 129752774836232) (lf 1843421) (lf 1843421)) (node (lf 16577650871) (lf 936856480001851414) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 17181311032) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 878301994572759086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388921925) (lf 9298122870339612098590) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789404841) (lf 1044912086343319560) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9961376916589078724614) (lf 3424567) (lf 1153049061244076102) (lf 9961376916589078724614)) (node (lf 64325255864371) (lf 6420223621556246741008) (lf 64325255864371) (lf 64325255864371)) (node (lf 16174948557) (lf 9298167914032467279916) (lf 16174948557) (lf 16174948557)) (node (lf 13503521126143666995246) (lf 1098992666072973320) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10551960982613777399822) (lf 3178857) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564861) (lf 105564391079976) (lf 1564861) (lf 1564861)) (node (lf 2040033) (lf 8855355995265201438784) (lf 2040033) (lf 2040033)) (node (lf 68727329415221) (lf 1153011674090078222) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 57727112241189) (lf 12080021539) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 136352864600136) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 936833944174329870) (lf 1876131) (lf 1876131)) (node (lf 17249018103) (lf 792724804888477732) (lf 17249018103) (lf 17249018103)))) (node (node (node (lf 13356032135) (lf 3457297) (lf 1071984266475061352) (lf 13356032135)) (node (lf 131403384971407) (lf 864791194952532022) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510062301381) (lf 7084360464600666636328) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052578913616040) (lf 108856348950536) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1187857) (lf 3506497) (lf 1153055660864077932) (lf 1187857)) (node (lf 1098981675319574692) (lf 7527055287578597376016) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5704933395) (lf 7822338317239982850094) (lf 5704933395) (lf 5704933395)) (node (lf 1958119) (lf 738667307118805004) (lf 1958119) (lf 1958119))) (node (node (lf 1351843) (lf 3457393) (lf 1351843) (lf 1351843)) (node (lf 8389107765) (lf 117659287601196) (lf 8389107765) (lf 8389107765)) (node (lf 1810635) (lf 9150666034429723279432) (lf 1810635) (lf 1810635)) (node (lf 139104933028069) (lf 9076861011850404134926) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 96768366002340) (lf 13691805772) (lf 96768366002340) (lf 96768366002340)) (node (lf 8412670170696942895236) (lf 138552827412566) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693605) (lf 1044926383417786406) (lf 7315693605) (lf 7315693605)) (node (lf 141304224719069) (lf 936838887815708708) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 286739) (lf 17249050817) (lf 1153052357497307172) (lf 286739)) (node (lf 59926403964965) (lf 16912449603) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259986953) (lf 9150359766565317345310) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 1044942876092203076) (lf 7986864231) (lf 7986864231))) (node (node (lf 42332338626571) (lf 3195173) (lf 1099008059235991608) (lf 42332338626571)) (node (lf 132503030833321) (lf 1080976071694614604) (lf 132503030833321) (lf 132503030833321)) (node (lf 16040730767) (lf 8265096200508301541416) (lf 16040730767) (lf 16040730767)) (node (lf 110016824881924623630630988) (lf 108863462883336) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1204243) (lf 3490125) (lf 1204243) (lf 1204243)) (node (lf 135252212596902) (lf 8855337954478412857360) (lf 135252212596902) (lf 135252212596902)) (node (lf 1098999269653364932) (lf 8855337974269622157364) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507191877809) (lf 936825693676175372) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6641602578041397330052) (lf 3506557) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292335) (lf 116560312827956) (lf 12819292335) (lf 12819292335)) (node (lf 6510338135) (lf 129752774959212) (lf 6510338135) (lf 6510338135)) (node (lf 16712130803) (lf 936839987327189014) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 8707908129171172032550) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 1008898686447255592) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638012101) (lf 8265006123018195828766) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266164902) (lf 140753058881640) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 774698310208405636) (lf 3457325) (lf 8707908145663846449220) (lf 774698310208405636)) (node (lf 3557187603) (lf 109960827043856) (lf 3557187603) (lf 3557187603)) (node (lf 62127843418129) (lf 7084369473998944649260) (lf 62127843418129) (lf 62127843418129)) (node (lf 130307497500845) (lf 1062957271447273480) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10256777031044682629126) (lf 3375457) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11511308769138242388008) (lf 109961766567966) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1761493) (lf 7896125297933001785398) (lf 1761493) (lf 1761493)) (node (lf 9445818463007429755056) (lf 936826793187524622) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 127005875314855) (lf 10940039198) (lf 127005875314855) (lf 127005875314855)) (node (lf 17248559293) (lf 112163071557696) (lf 17248559293) (lf 17248559293)) (node (lf 17248821457) (lf 738675560435449868) (lf 17248821457) (lf 17248821457)) (node (lf 66528440393785) (lf 936857579513495574) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1006706695) (lf 3211529) (lf 1098986073030033476) (lf 1006706695)) (node (lf 61026049777679) (lf 900827139535339566) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 9150666011339979096094) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388457) (lf 738668406630367240) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 96216999387271) (lf 3277113) (lf 9076843033735778336848) (lf 96216999387271)) (node (lf 64325255864357) (lf 7822176171160722800656) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027399313) (lf 9150395804158429397038) (lf 14027399313) (lf 14027399313)) (node (lf 16175194347) (lf 1099005860212703240) (lf 16175194347) (lf 16175194347))) (node (node (lf 1581215) (lf 3342697) (lf 1581215) (lf 1581215)) (node (lf 1564851) (lf 117659019165736) (lf 1564851) (lf 1564851)) (node (lf 761939) (lf 8855401031261475225664) (lf 761939) (lf 761939)) (node (lf 66528306044981) (lf 936845489046421518) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 31338833158153) (lf 12215148598) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115941660810297348) (lf 123158993305676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 11812429844) (lf 1892515) (lf 1892515)) (node (lf 16712114409) (lf 8707610890496253411364) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 40134926016521) (lf 3195157) (lf 140753327489132) (lf 40134926016521)) (node (lf 8781442908838841073806) (lf 1135014320695902262) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510062301325) (lf 7379517376979811090472) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040960235) (lf 96768029392904) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361882121) (lf 3195205) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772698647) (lf 6715425569931664982032) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 9150539919346505515054) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946281) (lf 792723703766220812) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1351717) (lf 3252619) (lf 1351717) (lf 1351717)) (node (lf 16980123837) (lf 138550008840236) (lf 16980123837) (lf 16980123837)) (node (lf 1663131) (lf 8265105227498765598796) (lf 1663131) (lf 1663131)) (node (lf 136905641074869) (lf 936838887815544852) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 127555161366694) (lf 14362001443) (lf 127555161366694) (lf 127555161366694)) (node (lf 12027736542807803314182) (lf 136355548954736) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906709733) (lf 11812429880) (lf 15906709733) (lf 15906709733)) (node (lf 1153060609204256956) (lf 7674728330355460833316) (lf 1153060609204256956) (lf 1153060609204256956))))) (node (node (node (node (lf 1138821) (lf 17248952545) (lf 1044931881714122790) (lf 1138821)) (node (lf 11068532865973856059428) (lf 878297595452440606) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729796874249) (lf 9297942726354516951070) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 936857584546742342) (lf 7986798631) (lf 7986798631))) (node (node (lf 42334217707533) (lf 3326245) (lf 1108019656671526968) (lf 42334217707533)) (node (lf 106114751733905) (lf 1008923977362178134) (lf 106114751733905) (lf 106114751733905)) (node (lf 16040648847) (lf 9150593959243499175976) (lf 16040648847) (lf 16040648847)) (node (lf 132507057873069) (lf 134152230699016) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46732801122309) (lf 3244369) (lf 46732801122309) (lf 46732801122309)) (node (lf 31339772813353) (lf 9298077826646756917264) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426780905495) (lf 8265105214304626065460) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419347153) (lf 8560172032700990390284) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 8412526040113556504708) (lf 9664225296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564847) (lf 136351522422836) (lf 1564847) (lf 1564847)) (node (lf 1585320401457348688) (lf 91269867290632) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16712130743) (lf 114361021104150) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 2483101701) (lf 3227907) (lf 1153052357631524902) (lf 2483101701)) (node (lf 103915460010125) (lf 878297596391964716) (lf 103915460010125) (lf 103915460010125)) (node (lf 7181279307) (lf 7896125284738862252062) (lf 7181279307) (lf 7181279307)) (node (lf 66528037642313) (lf 140753327317100) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 918828891447050372) (lf 3408175) (lf 9076861041537218084932) (lf 918828891447050372)) (node (lf 12148170899) (lf 123154966773776) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192721) (lf 8265006130714777223212) (lf 62128917192721) (lf 62128917192721)) (node (lf 8855504637150434525356) (lf 140750642249736) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1269787) (lf 3490145) (lf 1269787) (lf 1269787)) (node (lf 499739) (lf 123155906297886) (lf 499739) (lf 499739)) (node (lf 2040023) (lf 9298167919530025418806) (lf 2040023) (lf 2040023)) (node (lf 16443662547) (lf 1098956382188781582) (lf 16443662547) (lf 16443662547))) (node (node (lf 6715398561535624495238) (lf 11274838056) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 581699) (lf 131954281152576) (lf 581699) (lf 581699)) (node (lf 843843) (lf 85221546852364) (lf 843843) (lf 843843)) (node (lf 13872496543863466164280) (lf 1098987168514752534) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1543626759) (lf 3326217) (lf 1098987172541661254) (lf 1543626759)) (node (lf 11142328850567594852366) (lf 1008913530592428078) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344237589254090412032012) (lf 7379481348182792060968) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803241) (lf 1044913185854963720) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 96217938911371) (lf 3473723) (lf 9003083079038570184784) (lf 96217938911371)) (node (lf 93091568025198314593337380) (lf 6420241635954756255760) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178579145) (lf 8264961095818015064110) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194343) (lf 140753326931976) (lf 16175194343) (lf 16175194343))) (node (node (lf 1581201) (lf 3244397) (lf 1581201) (lf 1581201)) (node (lf 1466523) (lf 138549740404776) (lf 1466523) (lf 1466523)) (node (lf 778323) (lf 9298167925027583557696) (lf 778323) (lf 778323)) (node (lf 64328208916533) (lf 140749300678670) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 10920724715757726105608) (lf 12886237248) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 125908377215173) (lf 117661971955796) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990851) (lf 747687708499165220) (lf 1990851) (lf 1990851)) (node (lf 1007723) (lf 891809494249029668) (lf 1007723) (lf 1007723)))) (node (node (node (lf 9740205152082650513412) (lf 3162391) (lf 936856480001851448) (lf 9740205152082650513412)) (node (lf 97318524526761) (lf 918841539252813888) (lf 97318524526761) (lf 97318524526761)) (node (lf 130305886822541) (lf 7379562412976084877352) (lf 130305886822541) (lf 130305886822541)) (node (lf 1071986469458493610) (lf 1044925280483049480) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1225023080250851336) (lf 3342661) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 65424633159703) (lf 9150395787665754980368) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 9150593962542034059310) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510992464) (lf 9002749775282748817420) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 88253503491431971867082756) (lf 3408249) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1135012671898681516) (lf 109962840309806) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6510321741) (lf 9298167931624653324364) (lf 6510321741) (lf 6510321741)) (node (lf 134705544077493) (lf 134148203675668) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3020251147) (lf 15033172003) (lf 3020251147) (lf 3020251147)) (node (lf 15503794375) (lf 6641584558137745408030) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 114361021718608) (lf 16443613413) (lf 16443613413)) (node (lf 17249001711) (lf 1153029267752779812) (lf 17249001711) (lf 17249001711))))) (node (node (node (node (lf 1138823) (lf 141304224751841) (lf 1044926379994841126) (lf 1138823)) (node (lf 97318390292645) (lf 900827138461597726) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614661) (lf 7896017198347805163550) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 140750776918086) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000834017446539126980612) (lf 3260711) (lf 8560181070686570725444) (lf 81000834017446539126980612)) (node (lf 7084346957107568115856) (lf 1135039060579942512) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 130855843971214) (lf 8264925065921484406828) (lf 130855843971214) (lf 130855843971214)) (node (lf 139104396091621) (lf 127550328602632) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 30238650327059) (lf 3359063) (lf 30238650327059) (lf 30238650327059)) (node (lf 66524279136297) (lf 8855446040869469945872) (lf 66524279136297) (lf 66524279136297)) (node (lf 14430134471) (lf 7527136373262611120182) (lf 14430134471) (lf 14430134471)) (node (lf 141303419314353) (lf 9076861010750892507148) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 56628540203047) (lf 810727101253836816) (lf 56628540203047) (lf 56628540203047)) (node (lf 1441187619047702584) (lf 112162400469046) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556818512) (lf 108862053597192) (lf 193520556818512) (lf 193520556818512)) (node (lf 16577880247) (lf 114354578456598) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 129754184122424) (lf 2483200005)) (node (lf 8707709976289488486564) (lf 918828892922937388) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 7896161313535881281566) (lf 13758980235) (lf 13758980235)) (node (lf 108807456308923179341512744) (lf 96766418583560) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 17043571204103) (lf 3391797) (lf 9076734941847163109446) (lf 17043571204103)) (node (lf 16308920467) (lf 7084261372214724771856) (lf 16308920467) (lf 16308920467)) (node (lf 12396716473473078722576) (lf 8855392013067104190508) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1957999) (lf 1107994367903711240) (lf 1957999) (lf 1957999))) (node (node (lf 1269899) (lf 3195235) (lf 1269899) (lf 1269899)) (node (lf 516123) (lf 94569274638376) (lf 516123) (lf 516123)) (node (lf 16711852233) (lf 9150485886046581620800) (lf 16711852233) (lf 16711852233)) (node (lf 16309182643) (lf 792723703900438542) (lf 16309182643) (lf 16309182643))) (node (node (lf 8486322024707295297670) (lf 13087637548) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 116561655005256) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 140747891376140) (lf 1892581) (lf 1892581)) (node (lf 141303956300021) (lf 1098992666072973334) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 4764917767) (lf 3162383) (lf 1071971072335528016) (lf 4764917767)) (node (lf 97318524477583) (lf 878307492533633076) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082885) (lf 8855220874082240544808) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150666052579048063144) (lf 107756703088648) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10671480967) (lf 3375425) (lf 1153051262549065832) (lf 10671480967)) (node (lf 103366241173668) (lf 9150359758868735950864) (lf 103366241173668) (lf 103366241173668)) (node (lf 132505178546321) (lf 7896071250339426730030) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194287) (lf 9002650696090946486284) (lf 16175194287) (lf 16175194287))) (node (node (lf 123158188507280) (lf 3285391) (lf 123158188507280) (lf 123158188507280)) (node (lf 4362575925) (lf 105564659515436) (lf 4362575925) (lf 4362575925)) (node (lf 680011) (lf 9150539933640156676168) (lf 680011) (lf 680011)) (node (lf 136905641320629) (lf 1153029266276384782) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 97318121824421) (lf 13422362691) (lf 97318121824421) (lf 97318121824421)) (node (lf 125908377182341) (lf 138552693194836) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852597349) (lf 1062939682415673380) (lf 7852597349) (lf 7852597349)) (node (lf 14020088513050675216444) (lf 1071953479344177188) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2885804043) (lf 3326231) (lf 936857579513495608) (lf 2885804043)) (node (lf 106114751783081) (lf 1116998271643877440) (lf 106114751783081) (lf 106114751783081)) (node (lf 8707800064226900869260) (lf 9298023796645367906344) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 59930564993069) (lf 96768163627016) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 11879456911) (lf 3260743) (lf 11879456911) (lf 11879456911)) (node (lf 93696104703966975552176150) (lf 7896026197850478526480) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12544308438262509879316) (lf 8264961099116549947444) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1657386792527921232) (lf 1153012773467504652) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 99517413531813) (lf 3539321) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592287) (lf 123156980039726) (lf 4362592287) (lf 4362592287)) (node (lf 8389369933) (lf 9298167936022699835476) (lf 8389369933) (lf 8389369933)) (node (lf 9150688575524852891828) (lf 96768029392918) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 11745468587) (lf 16107044899) (lf 11745468587) (lf 11745468587)) (node (lf 15503777927) (lf 7822176178857304195102) (lf 15503777927) (lf 15503777927)) (node (lf 16443547813) (lf 134152231018612) (lf 16443547813) (lf 16443547813)) (node (lf 17181884654) (lf 8781587017975575740452) (lf 17181884654) (lf 17181884654)))))))
set_option maxRecDepth 524288 in
private def p40684 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37062c587f292971104370880506a219da467c7f10fe61cd42fb85da906b213c419c013106a20ca439c78f100520f61cb88068d1f17cc1f045a98bea0784330406d8bc605e2005c0ef00a2015402785a91f5e3cb4005848f1f69002e02885a900aa01340298f8d1f2a013c796825f232e3ec40b480ef1f5e01b4073808b00161eac7ce87b30f621a3c7db8fbb1f7216ac1d88723105a18ac27087e5037e12243d391390a16152a347c7ab00a2015402680531f1a013c796825f232e3ec43d98fb71f7616ac21583b10e4620b47d287d90fca3ecc229866b0dde1a3a005c0510b52015402680531f1a3e540278f2d04be465c7d8860701de3ebc073800b065a3eea41cc39310010cb61d88723054d002e02885a900aa01340298f8d1f2a013c796825f232e3ec40778faf1b8201ac03680e7001600040ef8f831f3a178c3208949129620d441c888f119e05e4196820b04260e6c152871b1f6516a6077806b00a2014c027804d0b523e5c7c78f2f02d218b48cb81bb1f7a077c7c28f9f0bc63dac005800900020b340bd8895023220f443945a980a2014c02785a91e49225e31491748b5316a4028804f091a122c79a45a98c5a0144027804d22e216a48cb8897091a3cda44bd171009a05a431685a90376077c8cb8dc100d601b40738051009e002c000848d1e623c8c79486070bc619044a4894b106a20e444788cf02f20cb4105821307360a9438d8f328b5345c43168051009e013412f85a90f56225c0d38f391e6f3cc479b8f289e731c8421386649e6f0efc3d88f39084a321e2918400912f1eac3168169037a078c7988f371e5116a68b8825f0c5a01ac036804d0b52069c1df8425080214dc64345a9a2e218b40b4806b00da039c028804f009a16a40de81e303be3cc444b8f228a1b14142868570a33316540af519782d218840f181baa32b077c115829ea327021413280e48b671e342d98640a3230af41ad518f8b0e12028c6c2b50615462e1b183a2919b45ec466518585a240028b9c20b054944d65e9809716d93cae4af88ce9b830bac077806b00da01440298055009e01340058001226a37047d78f2d1f4a3e547c6825f02d206fc0db85bf0b921814315862103be3ee47d88f831f3a178c3d88641129220d444781790416084c8c28fb29b830bac0288053009e01346e08f971f1e3cbc8aa4dc185d6039c0288053009e3c942d4c3bf00a20154027804d02d218b48aa81bd1e56107c2008487091a45cc6e082830b523e4e28f85709e573cac7c95183877a460a8c4c3bd02ce0124017518789d215c28c2c4690e361ada8c1c3e909860f9a8c0c5870ae145fe4c1886e92b326044ac517d86d6057a2d4c5a908ce13828bcc60100920f9247ac92d11e944d689a82eb01de01440298055009a45e47d791551f1d45e689a82eb00d601b4028805300aa01348be8f951f1a05a40df81b70c56189c31081df1f723ed47d88f8322f23e728bec2eb226a0144029804f009a4554792c48d1e4945ee4c1888ea2f31ec444b51758e6a1ea289ac2eb01de01ac036805100a60154027804d22ea3cbc8bc848d09163c9479a81690c5a06f40f181df1e623c8c79488970f563cde3d887b31e723cdc39a85230f51225e30385e10016000489a8641012e253c0bc883f907e225a044c13f011145d6077805100aa013c8ba51799e5a097c7c64f2f9e5e097c7c751778b0610ec262847ca2db06040175161891a45b2440d161110145c6028804f22e245da425c881109624bc2ce517780a201547ca51759f2e45ce7ca9171891a3c9a8b7c579179145b624582709e57097c795516b837e189c3158806a2d305a40df516783fe09dc13851658dd6458e0718270a2c3264c497515f9bee12346fa515d8ba21dea8adc1ff04e145668a2859ca2af1bac402515582d218b40df5153902620544048d5690bb25bc42e51358c0e44d2438c8710239451e4af88708d1f003400085e5079a451c347495792de255a8a8c7350ef1453e38b87190e22416a8a6c58506e61fca8a5c98311dd452631681bca28f255c4b788f0923f264c48f48ab931222aa8a2d0f71261450e40588111ab124864218920a2831aac2ed513f84fe0eca89ec00d001600042f683cd02f644ee47a892d112944e62c58482a26f0db48925135801a00042f083cd0c8244ce4778983129144c63a683670fbd44be0b88fdaa25b19bc35a512b83fe09b2894c61d0cb9199e0ff86af030608fa332c6650b7e199a4b3c23d06b605bc15582d6908b21144b3512782d605b41ad512583fe090a891c3750d621fd2890c6390df9447e1bd9100a23b211443380f4a237441c1cf486991ce03d4423c84710d144660bf83710479445e47088bf931222fa88ac3c1078615c2889c4e509fd4446272851c92cb259437f510f856a442a886c3631791442e0ff837106b544263e983230e9a0e7c3ee9107a1ee2382882c17f054d334e1be837b19a5440e3fb9044a2030ab417e50ff8bfa0f9a87ec88d127b260444c48e9811603d2424c84911d120c6418893d0b7922e64b488b8916b264c45a50fb830a07b287cc6fb0fc225964b290f79312261a87ac13906fe0e8c0a390f391be43c64c98880911324e444450ef86920c2a1d3c371047d0e961d383310749168609c859106fe05122cfc5a10a9a167a876c67706b215c2875c4410931) (q (ReplayFast.packedGroup 6 0x3dbc91590010bd213e41e7522b8be21cd43bf87790f520ad41b982de9a1b3e1473a8ff924563f9c02692431a1a49367e581c900ee2c6c9394d0d9fce188490790011fb23dbc17282d1249a1f2429b90030a2e3432915c1c11f0a39d47f3804d248601dc42a892d114248ac939c2ef249501ae0358e74a29305a48a4525f80f21ccc3c6925f11450f9e1de83e6a4b3032490488fc90ef23b41f7c98110ed01ae7fd806b07dd491630f85dd03c6491492d9258a4db0bbc0d25267877a011c93652599ffa17947f7524f88761272035d1c500d501e60b18078a40b01549354961a486481247cc2ef1f0901ae47c925911f201ac0e08fd912c210a49264961a47e3ffc3108169038206ec1248ff9249e499c30889611ff923e647c8053009e49cc7e5524d90c2199247cd24311f249347fc52739fb249c47a1524da49a01da938c25f232d23e692188f8a4831734919c5cf005d48561db82f7242a492c480d233120123e6920900300aa23e49384961920219ac49689610d9949c630a91bea4df0efc2f78047084649b623b83e4a483490493652558be64952934c5250ae149069348fcb00a649049355237a38223e691b88f8a4d349a4936cff9190f0efc30e8429190d49a602a926924d7490c03b526980aa215c46e89031fb2499e91f8fff24cb18448df52638f1e176a922c1e30e2a197a183c305060e0d6a8d0c5b1235d0ca63f2877b23420b0c1cd8328a45748ac7e543ef9ff60fbc92252618846198292fc8dd12e549764c1893f0b7946863f291a10ef1493e2f781c1249d06f60b481bc87df47141f7525b8c3e108c2f9866287df0fbc0e084290cca21847ec52599f9607247f34003800603228e2c7d120090fbe1f78fe690c31c7c80243ef9ff201541db81c103923f2c7ec81690c4206ec91f825f04923ffc7a1861107de23e447e898112de213443080c9000601ca03dc16300a601e630b91c4800301e4000807aa4af1f9435e525588461972929c3b500720f3a927d24f0cbd494639a87e50ef1493e3889004a48b3fec9279244a363081c1ad48efa36223ba927cf8500a201e4926c84d130221dc30f83bf0852100429190031f0a49341798fe6a49b187c1df842908023e140288511026604447b75245a48a3fe2925c1630c320692922d243248a400c924c615235d49169228611248f48947ff5245a35e490e01a8f6ea36f058c17791b700f10fc61db81630c3206941f882eb0a221ea2920c85711ba240c8e0523f84c2465a91ec2ef0f660b4444c9202a477005401285fd0a160f9a91cd22900ed48de4c0884d00ed0886118822106b548d68a588faa46724b44505231a3ae23b2917d18b128d48b635a85d10ef148ae0f18fd8a453215c46e8903237d489e168811ca44b1fdc80243ed876e0fb2911c60903aa1e34195873105861dfa910c7350bfa176a90bd215242e04ca87fc3bd21fd00160288133000a01da90fc03900ed487617b9202a437100c21086410bc23fba90cc12f242f47f447f52158c2a145c1f85213a3d601544a6921180ee0c464968854861f0c3c1a78310a41f17c43e7866291970584465520d8ef20ae435e520382c6480a905c89d241325bc430520782c607240d19205963601da901c60d00ba0692900c16302220bbc0d291ff8266227c8fec95f10f50ba60c282e585d20d24172514980ce45228fdc6db0ffd455e1cb9156a3f310b42f9865c994b32b46848369194932b61b1835f06c232b28fbc393100547d63cb8838a3e7059c022818e8f070dfc2c88f9c8efb10ec24d46bd8f06170c3be46b98d7a170435c51f18fa615fc04b8f370d1a086c8f7c98d115f25a445751ed8e9a1d446a64087893e126404380e4916723ac45951eb8c1619028f4c1f504ad479e3008196a3cb020405751e38e6a1dea8f0c38f0611477e2ec802ea3bb025c5e751db91ba253a8ecc5f92259475e4c088f9237d05e60b0803b042605e28eac08101c902ce04080b2a3a7449c1ad873d0581474639a877e837f05a431581be88bb0e2422e48db868a23ac46d48c792f6231a8e7c0810161473609f80b0a39713ac3a051c982d6080401751c78c2a01548df91ad00f146be02a91aea38b0bc40d251c38046176a8e0c619237f0edc1f751bd912625ae4af896aa3770ad41ad51b982d2189c2ed51b7834a2c6e49e884c95e72c6c57c874b15e52c6e3a68751163546d60b385daa36701d4447c88f2363260c42751af876e0fbc03a91ad91f2260442651ab89f6262c48dc97b123543e63e990f8a3531bac072849aa34f176c39d8570a34b10bc32e51a38c36197a8d0c5391059261e1be839e9083261c42089310b3525e64c587b91087210c4bc519f86c61f728cec5790fb50f361da83cca33700ec0218ee0a317260447c51718ad215bc23e4fbb82c205e23eec7d30fb91f6e3e987da9f731f4c1b387dc9f6f0ed42f0841107993ed642e88909f671cdc2b848cb859a178c01f817a91330cac44c898111953ec60ff808501c93ebe3ba87f081730e6440240b5816a005c05c4fa5895a03d27cecf310b353e562c383d108f93e3e3d388029f070df48c54f6b8ee21d842ed4f3786d21a343f04f3586c615e42c78f338b3a3cc61d18f2f926e24e4473445d83fe09e4138445988b2154422e4f2d8aea165a794c57f0d0e43e2792c38d10093c8e28e89211109) (ReplayFast.packedGroup 6 0x481a4c0c40f242525ee0e491b692e71f4c794493f80c224fa4b7c36923e125a60b4916a92ab0ef44b94953877a48824a8c061242901b60b0806c928b1f4c79b49438be64692196c10b065924e640c9142828704e40a141478272051a3f1c7d30fc505f60b0817c82ef05840bb417b82c205ea1e5c3b5079524de18a911e829304e40a44145827205120d0c1630341068e0b181a28ccf09dc333492d8fa644c23efc7d30fbd0fce1db83f28fc31f4c3f048eb8f7e31d2464c8eb1191222e475888a90d723ac43548d99272236248ec939126d243e49c891c91bb24e4487485791ba215a41dc92d107521f6496887c928325a44a0490992d22422453c969114d219e4b48866920f25ec48348c192f62302452c97b114924ae4c4892a91af262446b4837931220da485c989121519b64c9866c924b264c49248c39326230a48bc96f122d216e4c1885a905f2604417466d92a219b24a0c9550cd924ae4a9866c8b7b25142de4929928616f2493c9410b79158e4948562924b24942b148d99256158a46bc9270ac50d1646c834491ab235c1a2483791aa0d12009c837002520be4178012907720ec00950018fca17dc9164fff80b649927fec06124953fe60b391e682f3179c0bc4fef80c247027f3c03f2335232e0e888ca8d1f0ef434745a98c4216a27e5c0632325044e09e8112841305ac10441bb82d206ea0dcc1690371065e0b38196832b059c0ca419182ce06420c9c167032506de0b481b687c70ef41f143e9877a0fa2200c3bf08010b060b682c089eb0f0c27a418f82ce063a0a5c13b02950f961de83e487c30ef41f04f8f80c649c27c2c3931f1d3dbe03391549ceb0ef48bc4c718b16448a4b9c46b07c9091e1aa835106150906120834b048d23462b3849c914701f406448998cde1aca43fc5f924cd21d61c7910e90df237445148618876120242ac6230cde176a3e6c1cb24791e36917863e801f15ac2934005801e39d400281d51fcd16ce12480c88a2b10ec24c40059cea21547f38e751ede00d40028403001e10547f7840f1ff216cc7c281110a2a144429190030c120bcc43a813310fe21f446e892d12e623443c68733200217f480287cd244514560028403001e39d42078ff91fce3dbc20a8fef1f0a21841de863108021814314862d20060c3c7e581ed05e62264900886f0a2614542a3854318e631c42ba85991e8713ec4b1c9311233262448c45b3877a003c3d987b12002400c91d85230c521002194c0ff01c9001673a800f12c60ca4288852320063e147f387b105e6001430485b2929f058c12781a2879f0ed41e743298652215473a43299fce0ca49358e74865339d4194885580a23e120d2c16303490ca642a892d1142215c46e894f12c60efc0078f8506523ff47e580670c5a3d0c20090030c12486a7fec1630c1a49b27a1c9630c523e14194885711ba253c1df800f00ce100490d8607248d0ca642a892d11a2228442b88dd129e0efc00787ab0f661ec48009003200a18a439a8f43244a0bac7ff92030c0e3f2c033840108423fbc2f0863f0dda1bbc7fe85f706513fee1b9835a92c73fe473a805512c6237442b92049fb303a403a4f43801e1eac3d987a90e6a400263ac5f724a1258e481800f11f3182c8df45b3929e25cc2d9400591ba215c43f800490e3036c017486f9fce0efc0078f8510c21004314862d20060c3c3d882f318e92186007806724763f2c91e90008f5f020c2b846c790ae476c31f4617a3b6215a307c6eb1079000e001807080d70174900400f9ff647140078fcb1fce39d4029886f1ff6183c032806b0be2400430b900311323dba30bcffb0bde3ff47f38f85001e3f2c1778f430392014c92381630c26093c33581a510e21b32035cfe71cea21bc3078f85001e3f2c17780651e86072402981631ff6187c03584030cc619740f386ed0e161c547ff8ffd0c26093c33586c70349183e0078fcb1fce39d47fd886f0c3e0efc03584030802144447c860f2002185c64390028c2f072402986170f5e497a307c86f00d6100c7fd861f001e17c4331865d10c2079a007c9631cea3fec43780671fce187c0358403077e10042888c8720063e1417980511fb249140f1923f24b619949078fff1fde1c5480083b51ffa1ccc3d7860f001d226616887af113125b621d857090df21bc4b1d1c51ff522660e482f1113201e24b0c0c910bf260442f495d8d8a25bc4ae495f80aa044449fc2f70a2e47fc925486f90de39d2363c6c710e3228c46e896290df3fe449f8fcb1f0a3fec03584091fde3f9c0e492430c320184939889b130621bc4388f6f240204442888517200618749159185023124fe7fd862100d6100c7ec81e30cc617cc7f784091ce9234e4c988d30689003e335878d12da25cc4c188dd127e21fc2de800f026521ee43d895f10a521d6179850b10e2400443a87330f5e23744b9878c90e313dc2858f6f20020444913406b80d621c40338e75009a3f2c7f38f8512c2185c30992472005495630f925492c30724177816312c20692438c06b10e23fea93ac105048949662e4865ea49b496493252178bde19bc38086b69a1b16c48df48719cea3fe47c28d0d1fce0134921842f0a9214d42a08fef249a490c7f383b7009a18847b7811110e2400c28b82f3242d21c67b78fe724ea48ac479900112be0b4427c8870a4eb))) (q (ReplayFast.packedGroup 6 0xcc449896121c6109c86486112471042663790b71e5604242fa8ed500063c7c019889312c2128c077844f08fe01d4566884f052a452c32f83cd0bd243a43e590e498df3cac08485f500063c7c4b090e31daa31bc94a90d301de4a5c950c42321924a6e3088f38a52f198414a8acaa52b1c84947c42d0cc131be79580031e3e258476a86050c3e188486490331e72434c2168c6e9e7300cc07791ae9e57100c8bc48cd887a19da12ec61f0cc104262fa81930322005408490330c4206ec0de825d06570ad418641098bea064c02490e30c2642dc0018f1f1126258476a8109109a24f40d18249049e3d9c19590d308fe03bc44fc44f01fe2b32195c7210207040c15141099daa00cc03b80710826102407490d3232e4322001ced5252a000c0188037251e402a001d09100064a543908109112625848718ed5065640cc30988cd109a01dc201927d2192187c24686611ece17d4127900b113e068a466d0e30c26000c4498961127a462c0d1824f1ece1234864927d237d0cae8488003252a1c84449896121c63b543108f8f1ece233403b884d10a6462c7958fff2192109c79c91490b5219843d582eb201617c419582cf21c92336310840324fa19942d4866121921eac80585dd0be2452487282eb059e05ec466832a91273b54029804f20663e3c7b3411d9126047294ad0e303c640cc3098ed500a6079480580372122000c390810912c2227c0d1824f1ece1234864927d246d227e76a8037113622848bd831100ee100c44f527d9daa49f42048047216d227e2d584e108d642dc2f680411ef9000e4b090e31daa434c00181e503c6402c8489033006e184c94a8403082642dc02385f307ce3df427b8fc502220b34945811d228e227a94ad0e30006078c81986131daa014c0f2900b006e42444b092a0a2e745cc0bb4003a1a63b5400190331f1e3d9c07692951daa3e3c7b3804f0c4225848719297216e00e403a884d23163ffc864842922f14a5e02385f3085e0f9c2a18662a52b3b542018413081a42dc86480470be60f9c92d80672529000e4b090e31daa014c30992971ece03b412781a3113a2284904831100054a5e87186131daa014c8488961252e31bc94d90c9084642dc01c92a180ee213494ec93d25163f1294dc96112023f12637c19921223f1418782ef18dd4a5e76a84030826103485b90c9008e17cc1f3929d00ca4a562968c74a52717cc85b528d8c26014c076927b849e01d458d81a2a2f345e487449619daa49ec94690dd2526258478f8045252d4a4e00a8019002e3b548369295216e104c949872121a54a5676a9189252d4a4e20181c11daa1024864861f0cc242442fa81cf20152586836928d21ba00c400a8ed512c24a6a8cbc48d1ecd258676a8f8f232e3d9c124804f00fa03a4039896110994a369508ed4a4f7438c76a92931e3e4a3495192952016100c0e08ed51c6a42440e4906d206649ec2d480670e42432420690d2a52b4a5476a529d9daa496c79c90b70826434a946ced500664a34864929d1ece013c0748073109e213442d885f25463b54074807d009e4a9c80581c5206641b403385b3232d4a9e30f8ed5006607042fa81930416027c22292a5216e113c86984270cc21c8483652a588460f9294eced5254a4a7486e52a580ca070476a81cd206641b412f929f8c5a06ea946ced5251a3d9c94f92a3a1ba4a860ea9090a53f3b5494ed06d1f1e4a6e819929983924242946c03301d24a328d6d1ad237d4a4e76a9293252f402c94ac1cf212149f676a8403081a102493e528d809e4a32949d0912523070476a81d520da4374947c22d25014a367ff91ada35a01ca91ac445237e48d41e6404180820b340bd528b80ba0bbc0d252898bfe0652943c2b5071e0c32942c37122494a0e055847ea50317d40c9527f91ee20fc0bd432f859a232c466832ea4fb434c85b85f312a9469630d91a4a4f718842fa81bd0376065443a8192a4f318040ca52778c02064a939c3b121d149c638690e89127451c449526d88d61382935c88d02f5499e2018421084a42dc86986f32285231630681cd0345121646282fc88ff11fc2b38484a4cb18b406a81baa4bf1aa4394525184d2189c8b44f3784d23cda899d1332261492e1c8830ca48f13cc39e8112a48b044409652438762057a91ec75b0bb534361c383b2897700f422784ba922b166c46b8930897712ec48a89132296462c686522f8de63f7a916c2b505bd48ae31581baa44f0af48e55225840e176a911c56b093948862b7849aa437186c2f787010cbd48562f7865ea4271c2c8d1520b8be218743e0865ea40f10ec23d520587260d6a901c3b1201148062c287eca3ff17e41f451f1824220ca3c6d1bf0de61e328f3c58308f5476e2ef87b30c8144c601e9130a38b17a41e751c18722052a8dbc3470625004e00980c8a2f31f448bc490185de24028d2c7070cb9466e1aa8308802748240095193887611f2478c91711e146162fc8860a2f31c7c332516b887e02228aac44f0799343668683cca26744cc8a1c5e10c7d3ff6312840092033fbc4808ffca1df43bc1d95131889e3eda481c9031fdd448e32887c90f9e447e3a085daa21f15ac24d50058192482c0d14903920621bc0d1500384c23cde31381ba9e5318b42004c758c3e10024c9c0c3106526262b3849a87e301841f8498380a6) (q (ReplayFast.packedGroup 6 0x11c23a83e482ef01140c94109909a0fbc49e884f02c64a2c17781110b6e06844c992448137026c939906c81373df476a90910b7240cc0e480351ece013c79c85b10212434c0768071109e21348bd893d034641b4124870f054a082c04d817720151c3e938800281373b547be80350b7240cc84881c91ece013c0768071109e216c105822d1e3e01f404d41099e7216c47be8ed5212216e481981c9006a3d9c027870f20da042403b8983109e092442d917b054a082c0bb9267201505de1668176821341b47be870f1e72177476a90910b7240cc0e480351ece000c2018fff21ba186c0848661109e21340f2917b127a402c93682cd049245ca7ffc4030bba17842f185df216e402c87490e49e733df476a90910b7240cc0e480351ece013c91f90d30e1e3ce486e927b00e201dc07484151e3e42dc2d58ffea4f716e48198f3921ba48fc869906d1efa1c3c76a9091006a3d9c027884f109a216c8bd893d119623148058249054a082c933c22d1e3e01f4074809a9e7348fc869906d1efa1c3c76a90910b7240cc0e480351ece0424427884d22f624f4933824924d9042676a804f0006042403b80e91e3e49f479c526d8b7240cc76a81c91ece013c00181a30c323ce2387c0030e1e41b291fcf7d1daa42442dc9033039200d47b3804f000603b40388311129a48fc376906d0e16437430684170c7d48fe836923f21ba3b547be80350b7240cc84881c91ece013c0768071109a24f4427917b24ce09240d082ef1f89499e15382a503ca082c7dd900aa47f3b547be80350b7240cc84881c91ece013c076807106222534426893d109e45ec30688cb082e23140d2900b20da190412482a7054a0c6418e817f15e13ffe215926c8c0318047ff51f1802a06528cbc04707c516e62dc906ca1c71ecc01a89809fb3180402483e89c6b23841d048f9806646ba2dcc0031ece3b5447c85b90e164a8a42fc675041116e600182610c4e07040dd8067002a3b5495190c9076e3f140e08ed5009e3f6484881cf20164a4478f803300fa03a4063c073109e21348c5885f237e0fb406385b923e123e600186271ece23e486e923f03c61c2c03390c91fb238d4427917b232e438c2a491a2a1c73b542ee85f50be2438c80551978006189c0f1870b1daa16a4330900b0bba17c4871c037254205ea7ecced508061024949866091f3000c7b38ed511f238d420b840f21a63ce624590c89c6b3b5402789611e3e38d4805803700ed38d676a81df045a01140c98601243e42da47cc00304c2189c76a8f67009e21348c58e352016077c47c4e35909e45ec84888cb1ef923e60dd80672192103c47c400380063f12081c25f02052586019804f1fb116ce07f83b1054d03260058000800738d476a927b1e3e00cc4b0805100ee03248058ed500a238d493d8f1f21c6000c86e860712c2213c188914b129a16cc8698f390d8e44c486485dd0bbe42dc872804924ce142c1f345b38b6641b2874c50b1fff01241f345b3909a217c8c5893d0192402c76a80511c6a49ec78f896121c643a47b38fff00fa03a48aa90c920664a5c31681df0b6606ea874c84d231638d4871800321ba181c24691bf2191032676a80511c6a49ec78f90e30006437430389610bc61b1c86980c9219248a44b08e351daa49ec78f8051006601da363c0330c0e03bc37986c700e9032676a927b1e3e465c00190dd0bc63b540288e3524f63c7c01990e30c0e258403a884f109a0c448bd885f129a01b431f820b20da1bb4874848d1ece01f4064824902160ec41524e35800643747e28e352016178c94a4e359daa100c00190dd082e434c20a90b71c6a180473a804908be119c1f385010ae14a5693d8f1f0006437476a841721a6103c86492950066258402880711daa000c86e8415216e103c864841721a6100c93d8f1f0066258471a884f109a45ec49e817b252e4a7495384871f254a9e233850707c217f4950cf7d05a6439294bc00321ba438c76a806700ca4a5a94eced50006437420790c9082e434c20190e31e52123494bd033252e3d9a94aced5232f03a48cb527b800643744b08ed524f6100c20b840f082a434c86490b7008e11ac4aa8e7507c617742fe900b09ee439401b8f7d1f8a0b4c088811d823a05ea93dced524f601447e2527b8006437494a900b0bc649ec4b08ed500ee213c8bd817b21220b347be5295a4f6258476a929d1ece013c03b929d1ece4a54836529d81f60114836822d23c94a5676a804f008a000c86e90e3109a0c4449e894d252a40cc94bc24f1189255620f8954a52b438c00190dd0c0e258411681df032617742ff90910c821ecc872527b9daa48e601a8f7c8f1b181c3c64003800641b2059c5ed079a3eec222820b0165475e8eb888c92ab011c4aa4c6f8be64a92436c4930ae1214648b88508d970b3c63746c98be21f2c32e45b58d9216d4365410980e23b52001c96121c6000c78f810903ca078c80590912066184c7be82cd253a3b54019886d023204447e251798bda0f328aac613006603a493d4c6f8bd605ea084c10922f1224e20491be821304248058c6f08063b540018f1f0066224c4b090e301de01d4427914b1e564a8485b4f2b8bda4552084ced500063c7c01989611e560424302861f2192224c91c8ed4821317d408490d30e4219840848c6fa1a63cac76a80031e3e) (ReplayFast.packedGroup 6 0x1c248fc91478fa2380a398c3b71bf615bc2b4856d21da37f42ed866b0c221cc266ac48d1ba63714074935c91e74d640bc41199b6637ec030834d06b2090c2b78569078a1794229848326c2084c6ec8dcf1b320f1401885690ada046447983cd11ee215c66a81910bfe37fc28784f9179533566cc803103820322479c35906a60d5c20a8409082637e46fa8df71d06122c643848d03c245846fe8e01062637146f78de3049e0bc466a41199b320d341ab8185023210542048df91bea187c9af82e282330b0c6e78031079a23cc8a381190222374a9b0c5690ade0f142418db31bf6114c1a6835904862d8a9afc403241d4d760288070a6b717c43e7865ca6b3225418880c8a6a70f3447780748e631cc4418528f8b224ce251ac523061901869ac806094270efc2504475827e04ec23a406180c20d341ac82430ade04f41a98569027e04ec6fd8db31bfa37649a982130902120c1de802f02d209b46f18a35049e371423ac4c901c901861a68359048615bc09e8569027e37ec6d993591bb2084c9a9848109060ef401781690b8e378c94781c108ea05e46fa888d0c32018449e81a30276284c24784c91b8a03044ce528f82d2378c2e785c7145a071c6fc8709251d4d4e6ec8213027a04fc9a9845108a637dc6f983bd005e05a42e38de307ca10b46cc81eb038a28b29accdb31bf615bc09e8569027e059c8c4802f090637cc22989e6a6af10246cc535586fe0e829a9c13d027e28fc520802e88eb15bc2b4935108ea0f929a8c42303d528de20491ae946b04f409f8a37146a00ba7d7c58906e63eba9a7c1a703dd4d3634a86a10bb54d2e46388e2a69308141385347877a0f0423d53458d3e1a4c2ed53438ec61dcc2ed53418b9616fc3bf533f8d4a120a99ec59f01ea21ae435893aa67701bc07c5339828e0876440859a8433087419a8218a66f003c2505335898e493a853c43b09053b0e8538ec3081242ea999d0791d36105c83b533181a20ff424f532f8d761ca2996d20d05bd4cae1b092d2a00f39e480381cd1f9d4ca62e88780a64f17fc0cb5325835a079a139c795100509be139835104dd4c8e31881f0a643035436f828904e14c7e408879523f54c763ca860ea637019420049458aee45644a253198d4a11ea98bc1a7061d4c5640b93138dba4c32696c7a7061933ee6968d11063a33ea696c323062a34b2988c6bd20e9091e0d3824704d945ce1919172a61f18c43da530d872e201296fc74d06d21a243ee898b131a230445792dea617410c79c8fd2904f16144135309916a0942983c62b03714c162bc892ca60707d44b7530182e20c9431c8fe8a5ff0dbc3f952fd80c606da97dc63920d54be631c87bca5ef40fc3f29042a5eb0da45e452f38bf6064a413c8270fe54bc62bf87e0a5df07d42dc52ed8e7613d2975c8d31152085a974cfe520de4b9e2fd8190a5cb1e5c40152e383360942970c45b0ab2165a96fc171042e4b761a182d6a5b7069c13652d98a46100296bc1f5130a263445a88af108a094c10b81c70df14b560c885ff0bf61fd2969c1f504354b46346857f0fc54b3e2bf8944a597135496552cd90221b748fa52cb8dbe035424e481f903e4b263b587f0a58f110c0668088a58b06cc8f052c3907624a2960c79f0f4a4afe35186970bb5422631c82eb03360c7c80f927321114af61b387550fbd4aee0bf82b705bd49c62c28375101a0e4c3f98803100a1a6c938524586ea4912956c0a725594ae60ff827b01aa1bac1cb8270a56f0c841cf52b593060c3a959c2b5256305fc16f52af8c421972956c0a1005d4aae2f7823ea5530a34953c17f03cd4a8e15a82e2888f111c27d52a18bf20f9a94ed11b0fbd4a660d68308a52f0e7c94ad1070fc14a4e2c287f0a523066417d41498706164c094878902920bf493ec8c7110949162c29244a4f706e47b786e7093d49ce31381b8a4e3188c467526d8576499e2768112a4c3071480b5251909225fa922c82321b948fe31c86fe92cb25943ed523982fe48dc3f2823ea46f05fc17051c5908a1bf28b9c7510f7143a60cd82faa1cb018c0174973895e25ca685c74b0e9a342a86ec6a70fe5434e0558242a1933ecc3bf50b7a1ee24b2848c355047d41b62be874b0fbd40ce2ac845aa017246c27d4fff871209c27fdc5030ae13f1610788369f4b0ab44694f8d8c4206e279cc5ff03213cde0d3826a9d0717d40c84e678322063c2df80150375398e04b80c1028e3e94433888680bb3cdc02e806100be398a02ecf371d0601747334f3780a2014c02a8f8c9dab17cc930470f8be23cda04dc041111e0002001ced52472000c04d849721923b5424790d3081a1c3a78fc77f0ef20ad47fd470fa0da3ce404d8f8f20663c7c38780031daa125c91b90c89e3f000c04d8f1f1da93ce604d80031daa3ce478fc0551e3d3ce604d80031e3e3b5491c8ed521ba103c30592291e713df642f835a9ecf018c9284f398e1e01dc76a48c58bc600dc427884d22f624f4036817b118a0d940fa88d48193032403b48d58c1a014c46281a5055a0e0412b88b911a93cde30d87070f96197a78fc4972191264e27c91c48e1f026c00181c113061c3c819498380c63cda387d2991da916e646988a9043516c64b0884f10b6027223ac48b0901026e2dc90331daa3d9c0278f7d006a42440e4809b01ce01c40848fc48343)))) (q (q (ReplayFast.packedGroup 6 0x4a944b08b1b26c94a96251856f0ad21204201840d082e104c70d8e291c2217cc952868f002a001c7fe870b0a5a49529b2c07d009e37a46ea8163006625844279365034a16dc41981111ba14d961778e06a00b093c309900491e323c41e6529f8c5210026e3c56f1b4212626dcd0f3074136b66fc840f1be93686033929e9b2722bc4724d919b26364407480eb1b4136466c880ed1b71364e6c98dad01de371a9b1c13b02bd4d861cd815ea2ff034408651239bd2375470d8e071c461864206897a90bb17bc011802506ae15b430d885c9b3b04ec2d7815e927f36746d2411b8bde1982064c0611b6603246e280e91b31032603280631b3237d46f18dd301de37dc06480ef1bee186401985ab2246373c6f7811103924a2c49f806b11363804288917f0f8e152c27b811a819318640198403086237e46f781d525162c6c0644e0b88161044705535f877e12629acc8090fe14d5e2028e0ea4830d641a9813f0276039424b826c8e131c2432e51a180ea213c8a591a1079945862159160a46317bc1a685690cc219942e487cf0fa21fc4359515da2ba1ad28fcc611235d3ed67da809e9b5f43f40d14709869a15a43844d9f806e00cc6d74cd58916367420a840f19a936766cf84071b39477e8ef8415082e38328efcda1082236728edc84f00e1458628583e0a2470d341a9813b020216ac1d9815e9b1b1c0c35a4cd58916382a534c03301911cc633791b8842337cc6fb81798bf2084208cc66f100901860308df9023226046cc411980c237e408c894702f200c46d980070e62100c6cc8415082e103c6f98df71bea01242348dd907c245840bd889506223352398c0611bf204640188db3000e366406487311bdd251e2f085e31be601246ec48f3831208f2398c311129a213c8bd914b00621cc46f985e1079e44c427b8df7128e190447987b11c01251e303860b1bfa122c6fa48f3a3b637fc4758e028e6301246ec88cb1b9d05e608c80070bf217ec0254119827a04fc4a3802f0b8a04fc09e8947005e0efc6fa811900c237e400387311be6101c6cc80550c1617846d9803d02f213dc91883ce82f304640308df9000e1cc46f9813f027a251c0178d9911aa36cc0bc8dff11e626060ea8dee91e70efc6fa84071b3200f46e788f31325251e0308df902ce37640b48de3038e07ac4da41799bf21cc46f985e11b6600f41df8df502f21eac6f78d9903aa26020bcc1790ef1235609e813f0bae477a398c5f90856084623483e4823301846fc8d8d1b66001c1ac813d026e0d3409f8df7023200bc0b381690b8e175411e8dd91bc600ec2f1860d038e1cc453491230c7e25244a3894d22f624f41888fbb02f608441069161254210846cc8df52536258446a51618a16373c1698dfea247105c6cc4a69800e01846fc813f027a046401785c70baa0d341ac8167047a05a46f1860d1bb2071c3988df702660d5c37686b51c061f946ff8a690806102c31b83e71bea10046e782e70a5a0b4c5324a699bee37e437981671bb205a46f181c71b6600ec6c681371b3207ac0778053133601d408680bb11891cc66fb8db30ade15a46f9847d082244cc37686b6823337dc0308df91b6615bc2b483bd077e37cc23e8411089e10cc54440618ade04f42b4813f0232018401783bd0e6237dc23e8db3077a37cc22789e68e6304fc09e811900c200bc09980070e260efc6fa83bd1be6174c2f78359069a0d4c2b483570862257c9ad87d10f921fc47008def0d6a08f42d493571bc60c2c1788a6880c3046409980070bde0d641a6856902ce175411e80610e2610c44af86b50e134d6c3984061869a0d640b3823d0baa046400385ef0ade15a4384847d00c21ada384c1671bb20d341ab842f1b9e0f9c2858dff05ce0b4c4e44133827a04fc92041199b3204cc0e087091be636cc003856f224637dc0778413023210a46fa80550976186c24c44bb8bde12ec37691470cbd04666cc80070266448c0e085ef023215bc30d861f0931448e0e085ef0e2610c43308ca79bde18840e48de2946f172435d48f391ee215c06441798fca380a099c7091be600c46d9835906a604cc302861b0c42187c1368df51b3205e451b487b880610a42188df5253637da099c7091be6001c2f78db302661c04337887b086237dc8b8804b089e1adc0c08b4a8267373c3848df30062001c2f78db31bfa23cc6cc914712be37dc0778413253637d42148663026607846f1495f8bde1c4c218865c91e7012c384c0070bde01246ec8d9902c210bc3848061228e197243dc01b003a17bc1ab856d10bb1c04337865d22461982398c7d10fe104ce0298c75190e374c2888e0102224d7417b887b02651c266e78d990c42187c30e8de30e6237d20bcc13f0276039c07480e51b89046633080618e22380a003c061023237cc0248dd91b32001c0b0c1cf1bdd001e0308dfb1b6604646f980491bb2084c6cc803102f2224444a885d062205846fc87091bee11440778417013e001c03a47099bf237640bc88950622366466a8df5081e23ca0b0c0491bb237ec6d98179112a0c446e78d990062006c00e870919aa05846fa86210c3a378c398ce0112be374a384c42f1b6637ec6ec82131b9e0d341ac82430ade15a41ab84811bee1a3c228850b1bfe0b9c1698ca682c317cc6ec8dfb02f22254188888d0bce058466a8df50e62) (q (ReplayFast.packedGroup 6 0x10546f941a38c26068c6ddc24f1b89046e030806500ce013408180071b36122c08d8dfd1be6378c6e28df91b6610548aa411b883e046a6cdc06100ca019c0818de31b8a37e46d98dd31bee00cc20b928d12c237f4426893d243a38046cbc7f71c05329e8ac87e0930345143f0411b88d239d2081c0070206366408d8161930237e208dc1c10ade0d342b485ef02c223140308d99194e18746cd806700c6365c33787012436046c3e287c10fe21acc261849a9b2f37f40e08161118a36640308d9b00ce37d46538d970c3a17bc2018da58f92198a6cbc611038205844628d991b6600cc030804d019246b2653cd99194e365a6cdcde3039237ba6cbc161038223140308015250217bc012856f1b2e486c331895f085212626cbc1670bde0d5c2b687cf0e82176c34b8549023523160228dd482c336640b08dd8884f109c24e41038206001a08ece051b3637a46d24103838215bc1a6856906ae040c6dd85fb023a08bc0228049032211f41718d97146a371c4624d978e2a36f43e79258946b28d46d28d970396366a462c56f020636ec0e0811d002a23126ddc103038215bc6ca8dc71b92366c6f48dbb1b49372608181c11b2a371c2b78dc91b76379a6e4c103038236546e3856f1bba36ee6ef8429093536566ed8d951b2e070c6cd462d820a11f2081c10b020604ec2d5815f076236aa081c71b0382383c2fd811d045e011400a819103820a8c12482a9069a0d5c1718e11146a040c801862d07623822316c1d51b76372471580e900fa013c3168403084a493470c462d8ade18b42504a359bf628d2708c4310f9e1992707c1c11c0a10c46ef8ddb9bb6073c0e48dd69bb737940e28dda9c0b37746f3ce0503a6376a6eec1d51bb928d670281cd1bc918b60e0835306ae07540e48de70c5a45240338a350801381e70c84091c1d37ee0ea81c91bcd37a60e881d51b2937766d281cf1bb9372e6e58e209bbf1c54310811a9bab17ec11d81929ba311c48e64dcba6ae38626dec7150bde1ada6d7c34d0ad21ae435b85f70fe1369e09e813f0ba61754017411d845e4bca084c5eb05a60472003cdfb000e388c09d810b0211223e44788ca963717f48b04a31a1fa3eea4bdc359069a04fc05880b5008a08fa194c0af099202da084c5ab02be0ec471b40c78a161dfa003ce0712f60ef40038dbd008e2c6c6c78de91b4e28c41948dcb009e03b40638ddf006e37546e8810900e1363e09e813f02d2019c017497b92f62c6e194856f0946126a4bdc0c71bbe38442f6897b01ce369c2098a311ba2026c7034a3183820ca40638ddf094615bc0e28dfb1bd2019c462497b894615a42b7847b1c220ca46e580c71bbe001c6de8359069a09848e6820b047e00546d380ed0826013c44f81c1038a37a4462d0030939227e2f6804323663eea194c0c71bbe001c6de84a3027e04ec6fd80fd04c2082c44f806506520394708824904c6097c02185ed1c6637a43098da7038a014c6d78fba913f001c6de8dfb01fa031c6ef84a30bc6369c0318de9038a386c6d3840d1baa240470345e38ade04fc09d80e504c61262194c0071b7a011c1de84a31bf603f413080c71bbe04f409f813b00ca0394017813304c6097c13e82771c6637a476a8e29038e1bcc51842618ade15a409f80b5015e011c23d40c7800e36f4251856f027a15a409f8045018e462413040c7818e128c2b7849b000e36f4022813f1bf603f411680ae84c311ec13080b6818f01946d3804d000e36f425180c7065209861168dfa818f372c0768dd504c2031c6f485e31c5218344bd8e068bc707946fd4261818e37a40038dbd008a100c130804d1b4e103420b84131c3638a47088dd500ca48ec6e58dd101da00d42f181c126ba042470345e38bea0d341ab82e3032909860038dbd008a059c09e813f231200bc1df8e11080a386a063c4a30ade031c0318260865301142b78569027e02dc93b847a826f075400040c7800e36f40228167094615bc09e813f005e0efc24d80071b7a04fc02284a30ad215bc09e918908f603ec8e640078946022c0638dcb026e178c1948de900c6001c0ef8dc68bc704dc6d384a30ade15a404584810806104c73a8e108653369c80281371b4e03bc0638dcb094615bc2b4808b090204f409f83291c52178c003918903ca227c70845e380a6066403291228653369c077803300a601d4427914b026e128c2b78569011612048988e111cea15047ec41379b4e00cc07780c71b1e04dc6ef8b1b1c52105c0e985e3065237a402986c7118a01d2194c0c71b96022c09f813b00c6001c12f83289b8f097c03190031b8d2c6e0638dcb01162c6c6f48f8f00c6018258dcddf163638448768da7038a3fba876c5f3077a369c251856f0ad2022c24083570ada100c20692a507ca1a3c70d90ed002a006c30f8c870a16447a7f7cda700a617cc01980ef018e372c251856f0ad2022c2408075109a462c7f783e5155e005407f80069fdf108c7f78e1a9637369c01980ef018e372c2098f2b1bf623dc7c788571bd2014c0e28074818f369c05d84a30ade022c58d80c700c20986033849a818f02ec251856f093a381c58d803301d601f404592a5018e07040ef81e312c2377c714884f22f6232c6e840c784c2013c6d08e1b1baa0edc0634b1b9bd22c6c802c1c91c0d2c6e6f4804f01d601f404590051c66) (ReplayFast.packedGroup 6 0x22761cb86dd100121ee3c9926290bb0e6405c88030daa498a3c6c39902950bb61bd81f5073a0d1417682508e27011411d819688e7118c2398570860317dc39842ff86020cec17f46f38bf608e40c944bb8b0e10ec8c344718c3a3692036c13d027e01b2169c2d302f510b631492d887e3130c3be42698ed21fc2108c7c90cb901360268d9882f317b40bc41a39c16385c2038e0c82f3010c1344137808617b47dd411b8d5202c2080c065248102ce03180e480f300948e1404d8de6040c00381a31bea08440808df700f202cc6fe804d00c2365c0bc404d800e013403c86f3034637d410881010ade21fc6f9811b01f6126a08dc103000e04fc05880af088a082c11d8dd90bda09a2059c00700f201340808df70de6068c6fa821100aa040c09f8611253646bc8df8db301ce03b447d887f015e37148a5917b1be608ec0598dd880f300cc09b8db2809b04046fb80070de6068c6fa8211009a040c2178df3007201e430e8179026501e603c804d085e37cc01c8101000e1bcc0d18df5042215bc216811b0932008c01280070bde040c1a685690cde1c043fb85db119e1cd435986b51bfe1114105823b0bd23764134c3cd22763eea08dc04d085a1f2403c842f1be600e408080070de6068c6fa821100aa040c2b788d5023601d4426893d23160fc46f1849b0de6040c0d180071bea0844080811b04d237f43088dac84d304fc09d826901f6039208dcdf71bea01542b7813b01ce03b46e291d509320924134811b1bc510b608081a30ade126408181a31bea001c3798211020237dc026842f1be600e40bc842d1c02185403c91af0276039c0768dc504d24752216c42d1c0105e6700817901da3714031842d9bc625446e94179a492380203cc04d085e37cc01c81011bee001c37981a31bea084402a85ef020615bc1ac834d0ad201840648db308fa0094011807510f6113c427884d1bfa452c49e866f0c36485c1e685db097608f42f481e11bfe37bc6f1873500f23802080c04d0862001c02686f302f237cc01c81a31bea084402a81030202111423880c92341040600381a3009a1c4c2b785ab09c2041c080806110ba12820bcc42d02f108462018409081a08420d1c89f08061e340328dc5077e1bcc6c78de300a60134081800710ba37f40d1824f113a482445080c9114636ca450c403077e363c09f926f1be6104c6fb871308e248c405b823b03cd227e3c680651b8a0efc3798d8f1bc6014c0268103000e10a442e8dfd22aa068c6d988a1026e0c4494680751bee039c6e8478d877e1bcc6c78de300a6013430f8103000e04f409f8061005e369c09b926f02ce37cc6ec85ed0f1a01dc427914b22f645e47dd84451b6d1e362f78403082637dc38984710e121aca379c04d000e005403080471be61bcc20484131bea37dc30f914712bd1bce00a80611b9e01146ec80471be600c40818def008201446e94041808211de908889482371864481409b8bda026a020c5ed00810136003811b009a100c43f8dbc809b01346fc406d82ce0114017404d82361e34036804d000e37cc6fb85f912a90136036811b0206001c09f8477002a01346fb84711ba202dc073820b0476227a23bc06d0f1a1bcc23b806d0f1a0efc08d810306b20d4c1368de31bee37f40298947008a07ac212848d1b76315a4a3c00708e2040c09e813f1ba200bc05b80e702ce082c44fc89f1bb111de3c6811b00da11dc379c48b1bed11de1df8d8f008a0d641a9847704e207c46d0447787d6457a036c11b0f1a2534036804708ee01140818dd91be6251c6e7809b1bdd11de081800701ce03b46f98dc5092e37f430386f3228625248a5917b08ee371c05a406d929a1e341df811b0206001c6c7806d1b92264c6e18d9b00e9370e09e813f009a014c01781671bad264e08d894d00da37243c683bf1b1e040c0b781eb1b8601d402789929b93001c09f80e7015e371c89d84769327264c03a4dc3800e366e427914b08ed264e09e813f009a014c0178dc301f6266a036c78d077e363c4a6811b020604fc05b91cd0416039c4c9806d112a0c4403a8053009e03ec6e14993800e04fc05b823b1bb1253608d8137000d1e3608d80070f1a19bc0818007027e37d402a860b1b3604dc03a884f0622452c8bd894d1b8e11dc05b8047128e37cc6e7863f23d60f3c4c986ed0f5613dc6ff90011b5d11de222847108ee37dc7db8df29b8f040c003820b047601b46ec4137827e04da6cdc055000e04fc0738d9b006200e405884771be5366e0738103000e04fc6cd80b11ba202bc22284771bee082c11d8df31f6e376447b883f00d9366e073860b020601146ec8dc7008e37cc4a3860b24691e3608d80071b36039c6fa8dfd00aa3724018878c9b9315bc6e884988f1b182c0818007008a251c6ec878d1bee11c46e3c0b50416475c0364db7841602da6cdc11b0206001c09f8d9b026f00c409b4dad9bea05a403191af027a04fc0188039005e0ef46f94137807200dc6f98dd908ee08ec05b411b823604dc6fa48f986a60d5c2b687410fca200a09bc061009a03240818df9081e182c47c860b081e48a409b8db69b3f17841e64d9b9b5a37d46fc8dfd0c0e46ba20fc7a70a4d046e6cd806100ce046c03280150206001c245841f1b3e378a20fc41f02f1367e6fe8d9f00c2013406481a311420c4403a8dbd9bf2))) (q (ReplayFast.packedGroup 6 0xb7a9ccc0c1070a4842952cdbd273206ea93dd2fd24f51a069d38b930d024a940af8db710224eba9e5c0bb0f194f169e28beaa75f4af41b193aea75b4f2c9d68c96a7970c9c18d8d34a7932e945a8819b278f43a41a18250a78b0c745d253c383362d4292fc4d724bd4f0615c8cbca77f204405c86cf13fa27e442e53bd81b208229dcd2bf193e176a9d9d0411bda404412588d2a6d7091438c823ca54b0d8c2a493b90ffa133436d93b3254a0e8c47090f717d64b446cb8bcf17b210ec44f8f94a54b0e4c36d84cd24de201c2a482b506c60dc4893835b2582080c1d1922911c219340c592a526d54eee3cf830ca7730e4c15a8dbd03321e3418680bb00c61e940dd865921da4ede5b48b7f276b0df47c181f526134c2446f53b3827e15bc24c849d07f203929d8c77905c54ebe1d188e121ee15049ab53ad863a31ca9d5c35504d94ea63a187b8a74f37f40af53a18b0e492a9c9d0f307454e2632c927f85064d3a6eac3d108fd327e326872892df43cc0a3468197264e4c2a4882d0d0202e40af47fd86fa0dfc60a4681905a0d8c9d0896f257a0e8c47090f717d2458434082a524fe4e22340c7fd0c462fa41b192bd0746238487b936306e2449c34082a7193e08841ad8f290406088c39a93a68d034d8c1b89127193e0d6c1018681197b1cd41714c9f8c460ae429a87a892df4e843fe882d0f3e2fa46ea82a5197a26444248f83193e25bc344927f20dd32f61b1916124fe41bc3448cc51b2e150465e527f88061ae489685dd0bf60f4c2f7927e9bab0ad49b18371224e0d6c1018dd50d014e9e3a191610fbe15cc2be911523be176c3bb8d6a8d03188c9b183630806411c9d28681132221247c18a5719ee176c19385f122be31729d2c37105c51a068b0874312a61f743ef86810ae644542ed818b0be249fa9d1c0c118914e864168dc302bd4e7e2c39114a73b0364017539b92d24e66031878c8f271e5c3c981b9272d3d9e7b3814aa72f2e945bf939516a11f263e48dc2a72b066c18d9010a727375c8ab87c70c1d4e460b485daa71f0d541a5835924494e361aa834b05c1035e06b802e94270f04509538b86aa0d2c1715389a0de411c3448cb1063a33129c3c2b90e8149fe7f2904720a241ac76a804303a249fa9c2c68919754e0e241842b09014e063a1876f0fbe15f45ec537f8afe2f3a9bec7e12387470c4c8537b8eda0b929bcc79510794dde2208676a6eb0adc01751c5a38a23929b9c3712216449c15c85da85eb094417a8142a6e326148788146a4531e94914536f908e239a9b6c73b0f514dae87b9356a6d309b496e8270a6cf10f421f8208a6cb18a43d4535f8ad215bc1308480a6af2fac6cb8bd8a44b449c912835aa67f0aac1aa82fb033209d2979c37f06f630aa783d05f1d2a03bc78352f1808a479295ec37d25794b7e87b8d96a5bb018c0de52d1a1ee4b3c5b452c18db60e4c9608806a57b0dec66b515b872e456a95ac2b906b54a961eb87770c054a6e67b80c118954a362e185bf0f51255e89982e69123255c448527786b6449c10185daa4df0f049af526583160902931c0bb029549660cd901ca49b0d0c129524b87a211ea924c0850411490629587a8a46f062412052358732201a918c6e90bb548a63cf85daa43b20448ab521b8406233290bc7970c1d48462c98146a4130dfc0a351eb89863e528efc4c310c1475e37188cc92df0d8c967896f13220cf48e1c849074546ce1c8835aa35f0a3c0bf91ad9b660b7a8d0c65921d946261e89206a30b04a42c98144a2f30ad470251618d0e4bc28afc18703e145561478d9aa28f1afc12951438bb6448c0da830aa2670d5412251238f221e642ed511f84ae442645a88dea20b1b4436b85daa1fb0ad492550ed851e4012872c4cd0e5940160bf81f09ff30dc413e818b0db307fc11f46d38da61b642ed4e63870a398a363c4170d8d335666a91de89ff15d427f4fef882244ca6f4c43b1bd1372e2c7911085a717ac16941a38346372a449c055112534b61c98d2c9f1f00d49ae4f378b164cfa795c32525bd3ca61b892369e47019c93247d780763caa336c7d70cd925063eb894092571f5c4954e1784ee385a6ddc3731b7525562c189549dab010c8bc4e378afa4af2719c61f1da938ae1b492d09c530d8c8844e23a2363ee2389c5fb0e25363e1df8d8e9c43012493b482786de209a70dc0671e5138660248ff890ab0e3479288551005385e1cb86e9035644aa708c57709561672707d2dd042916be2d784e09c1b21247c14e0b86e61dd41714e05834e4782700c43b098a12726ffc361073937f61ca80e3029537ee24c85711bef18a429284009bd3461423e4de39bc6176c15c910a9bcf0adc6d64de383561b648954ddf8b2204a428e85a10a9e08726eec8191e49376e069878c9baf20b48ab4dd5856a0dc443a910505bd374e79181449ba30c6c1d24dcf8732201c95a878c9b9302ec0a34dc7871e3cda6e1c399100536f61c883089b771dac3f74db78db602e26d9c355069205fc11f4dad84da09c404090e49b4f0dc46d2d09105c1366e1b8817f212248da6cbc36320d9264e37387930ffd255621d84c50901254625780f4929b03d4431886521e2242c8198146837f018c0df489f913e12724a3c8cd10f5240e3588dc091ab1b842ed48a39096051a450c4c710c1227e8ea80650931) (q (ReplayFast.packedGroup 6 0x3d9e7ae92fd204919d687880c104cb0bd42ad81468127502404986751bae0ad41b980e702be0e3c09d8dbd06b609943c646758126125488480e71ece0ad41b9815f072604ec05c835b0f1a19d49de5109812612541b98f67056a039c1c989fd13f24d8c1ad820302be0ad46de80b91b861e34315898326863ca27c6c59321e93d9e0738f6702be0e4c15a8373027636f41ad878d033207cc05d8b7f16d20df41b0825122120e8a7b3c0e702be0e4c1b982b5027636f4893835b061a18ac10192a51e521f9c88a9342892b12545f6467da22a233a06bc7f50e861eda049d409012619f48ab93c501ad096e0c282de81af20b41b9839701ce4d8c1d2912711c222ac5f489fd17d62da41b08f8d0b16035c0af825b1ece0d6c0f9820722820dcc81f87f526861ba482092350dde187481e425b8b1627f41b98397224e2d449db863906b640f410382e326861c3c30e923481af039c9b18373072e0aa406b835b04b64b428a0c6790fca085c0b782e09f1b2da407380b5179e1a2c04b8f1304321f949f940d786e60e5c0739363224e162c7c687e50d321aac06b82e49f1b162c7c64f67a22a0dcc1cb912706aa0ae499f8f670d3245027b3c35506e61fd48eb82db1ecd4ede1b9839706aa0ae499f93690dc6176c9a186ab0fe94cfe1cb86e904da18ac91a40d7856e0ae41aa9363030a077c0af8397222a176c06b86e904e94b463c6815e9f1b0dcc3fa936306aa0b6c8eb815f1ecf0dcc1cb9127222a4d0c37481ab246a18740f6467da812024c33e91569c2f0e5c0af93b7017119f61cb93d9105a039c4fe89f917d62e941bd831d074a4d8c46f88e511c6442c4618843057219f45a882771c2e36cc34d86ad0bb519f642289f913fa2fa407386390cfa2f3c25786fd0d7e057c1cb92350f0a4cfc3db80d70e864f4a33ecc710e861edc3c2860e812750240738f67054a024c5f592d11749024e416837301ce0a9495e8be913ee27ec5f58ba516fe2da418e836103ea50346f68df11bde237c470815f11a622ac1cc82ab05620acc9cd835b2022505c0cf819d02de085410b808d012619f434292c29ecf50241b8849501ce50645f68be913fa27e45f58ba512060c745e78f8d095e057c84380b91b860e642708f670dce1b849ea541981ce20b45f48beb174a0c741d288e510ce3e34a0c815ea83f07f43608256a83305fc1b8813b0732505c1ad82b728322f3c257941f048a508e0459421a79603d2a0fc7e5283550661cc89f913fa1ac4a0c82449f1b2dfc5d28be9054e3e345a8541d8fca0b92a0dc17f05c9506605693f0a82f0d5416f4f8d833618e48088f8d20791b16362888ca82b1e148fd5413a4b611faa08c6db1009503e4059156a81b37fc5b449598d4a3702362c9590d89502607394091b6e057aa05cc99033633e2a04c49510162fb2a03c6bf280b1e1491a54038db6227a600cc5d01823002a00c3f5093d4ffe2548459878e11629fec8e50739379e1a783551bcd4f4636f93d0a7f715942b58482a7f34d2401753f7856e499a9fac0e7274d4fce0b782e4a7d323841d153d181c64cd29e4c16d26e94f0636e80b8892b039c0af8dfd09294ede131814aa7030e446de819924c609429b7c20306b50bd609c90f1116a0bd44695357869e0d1c1714681a6de03da24ac495276e2dfc1b192bd0d020e8c47090f7092a2e949ab938105ca05bc5f488ab27462da24a3c94724694e8e344939783ea085a9abc0e7054a1f644168beb25a30c748234495892a4b4415a8d2d27e54c6e9f48b7ea5a30ad41b88dbd2792189c9685187a74633d23c9d31b093912569f280e70d021e4c1cc8f67092a4af41b183a311c243dc9cb44958f261b9c1cc837102764af41b187d9105a4fd46e183a302fe4f04470814b21ee12548c3874305c9461e1b187df26ae15cc8c3479387321f6491a80b9273620b43e293d1017248d43ec882d054e1e4a9cbc36301ce4e04172817f054e4e5a9fac7d9105a0a9c9d690468d031b6c34053e186fa09648848f828ebf1d7c17153c1a7821ea29bdc18b26f51a0634093e1276f0ad469693b727e71ff41b183a316fe4fbe46f90f127d14ede15a8dbd03321e3405d93b6a7c31a049e493e4a3eb20448fa53c986e20ad491a87a525a34ac4952511da23a221a340c0e70fb20b0c34093c902be0e649318ba516fe48d495e83630746237c3c293c7257a0d8c05c83a311c243dc408923525a24d5c5a893e10fbe1d0c17482e502ce4fbc2638bcea7df0e6493793ef24ce4fc69ce814aa7df0adc3c6939d81be4e729f6c39d27d743cc0a253a58eda4e929e3c8c3116a066c18d93c6a7d32cdc9cc8be0a7cf4f9c5bf53c981ce1f64161868127924f929f3c0c1166d0776037863d03b94f96073815ea7c715340a38b36a7930e6491a80b9273620440a580bb16fe4af41b183a311c243dc3c293e10fc24f245d253e1827615cc9bf84c71bf74cd421d80df1bf54f2633c83630746237c46188b50fa64f841a18beb063a4f2414793b2a7c30d8c1d188df116a0dc4128819b235e2d42125c34304960bea9efd2171bad4f761c28146a7b743dc3f0487181c221c29ecc13d056e442a9ebc34f05bd0c0e128834306054f560bf81ed0ca6176c06ec2b90e6a3ca206bc0dd01ad4f4e0c482e4a7a305fc0f653cf9e9a4bf480853cd84a2066418453af82de) (ReplayFast.packedGroup 6 0x1149e181b71e920a8ca41c819282139560778e54a787039c1c3838b036e03941d48f4996fe3d249e18c7318560304a4154898c365222a57c789295b13946e9c5931ba552ae0ff8277047d52563709494a9530664a53c63103d952768ea8015239d4986a4e8fdb24c23a4aa4ed49d039a074c7e354a5878e4ccaa51c35505b608fa9d2cdc30172188c33e411d823a024a8d6d41d047d047608e91ad27495286377903ca35b0dc414594a1076605fca0e817f06e246b2a50c17f06e24f5aa4fce99203a07147f2549d9cde071c73f549b87d23f64023823c9bf318e46fc53a5823a4e9413c83710712526640783b2a74b2d441c6811d101e524c9d28ba528de05a44fe9497900a200c3709228a74b04744078371071a0ecc14982eb28c60474a4993a5290a2dfc5f4819b17d60c7c31c901ea92b1b9c9a1549386e21dcc35687eea74b4e9408e548b8c42197a9d2c76b1b76419e11782e49d2b06e493986211d2a41040ea9066a4830d3c1714427884e128208ec11d24820e241ca93e4a483024c08e834f06e24ac408e8387274a066492081b925fa18841c3838b27ce522c5a853a5a4824a9c08e8387274a2e92a30d2bf26ee176a9d2d24116a204741d5901d261b066c5bf52418752047234bd379105a4c3213ac6eb04e9047634b93e51bfa04726e2c5931b911a5e9d2811d1b8a09e41b881ab0766069c0b489fd28c249040ff837102fe08fc33c804d0d2d490613c837113fa07fc0bf823f0cf2013488c86eb0c1e4f648858dad05724f4c0f885f70ef2490432e4dc5a74a0474a4981b304f205a44fe8dc4a9274e9408e827903fe50e6375860f0c564da23afc2b90ebd4b7696e878c9d73101c75c53a5823a09e4375912aa67f20541d94f51833639fa76dd4391d31046e08d823c9ca70ad4600d49303750476049811d06e24cfc600817f245a05fc0f8862122d205fc1b880e705be005400f8355057236cc88c85ef01621a7403c4c01a67e04740a78c009b7f394c76d80ef1e9d310e2b384a098030dc41d98c01056a0c345a8862b0376018c0128da102d2310c7a88dbf0cbe3d5638e8707093d36fe1b88dbe9ea34f9c793ce531ea23d32621c2b506e24e943e2936f16a205860b08d98980336840cc81b924e64c1c97e86211802205467b8c5d19ae0c7c8228789266e33c2600c8151802522c060929b18564cdc18f8c430f124112600cc7318023c9c9e782f31ea9524e315830ca923394c71f80eb1d21523e3bc82e0a91b10ec250548b9ca64f3c7a8c1d51ea14cfe08e92a7267d191e32385daa67f51bc99f4f499cfe3d240748efaa67f047499f8b7ea347468c32f94898c3a201a99fd33f1749520e7a48e5303923d32a3ccfb123aa090a99fc371076620545a8819b267e4042a39c2f71f21513e0cd831f2021395e1fa8498944b513c744411da8e6024c1498a2502d2520c15a8b5128f20ec4186862b03760094031811c8f83393c72a81d11cad047615a8371023a1f0432f8dbf831617c417047c1823a0ad41b893a50f824dbc170822d1b7e373208ec2b506e204749b793a529020d6c8c3929b043e18e4769908d039e40229d2c2b52749047608e822d290236fe6d580e91b7d521e4c1878ca90751cc512809324e64c1c1d88800a903396c7b281d51eb92896a378a24a8f7066c8124a25a8f62894a408ba529062dfaa42c65f2346187440054838336409499fc31f17d50c0e1c18143110e221445c88c704b20c0c35f933ea9030ec4049547f8c6e1bf2a3ec4f50ae12896a3c8093076251ec5bf947d174a09cca3f8a2502522f82512c873144a289c9bd88d4a8ff0e0459b80c10286221c44288b9118e096418186bf0f0a2002a3ec19b174951eea398b5091ab264c46a8804a8f3053c0495477a73a0adc1ad5475a04a3a240e78fd0a74b4e9489154738516024e0498bb4a8e31afc4024dc581ce21d49ec813f009a03240178679015a25ea059c13f01663712a37c2b5061151b605d946b8dbe09c2a34c18b1b4d519e69b8c9919f2502c0609465279e0c7c40a8d8aa8cb407497e8f56a8c749cc9838800a8c30a2c0bf94609bc7100c32046979ff21a5c6f1546183e2517e3e582e481270e6c049542d872e50b2a2ec7971b85516e33c86fea8b30aac17354578cf212028b1c27d03fe458aa2ac39522153fe63518ff8a2c70e548b150e58db64392a29c3930f4e510aa28c3932821513e73e81c71da551361cc944b902250428ded1bd0eb151261cc939aa817502c69b544786c61f7aa22c7a7100d510e36d8806a88309d40ef8270a87f186c0f8543d91be0e928b1c6df22c550ee1b08b68a8733c2c0748f56a86f152427054358d2a2332a19ce2105c950c63b782e4a2670dc489982dea85f03a4753542d8dd21b8c9b9542b901250a63cb91f6a8130e4c24ac7970619046612883350745024e24a837301261dac4048dbb0fe2162ca14940905ca0b8c2fd834f02321adaa14c49501261dac1b988090fe215a46dd80e70d5a1a6c0af80b91b860e64311878f224e27f42ed476d8eda509e0c382e4a7d31aa4120485d81721b3c42e51df8876120c8ef8600a6574cac1b088ab27d150963398208a83312bc6b7540d840e4dda99dc4a926752536257857b12994f561529046a77b1a2c91f53b78c6e1ef299fc785100d450622086e10ced44266ff867511bd))))) (q (q (q (ReplayFast.packedGroup 6 0x33d4386923499eb3c54a178f668e1f0c0c1d683af01262e4c5d28317208d0c0e5a8830301ce057c6fe8cf486072fb45d28303076233d49868317071220645f4881517d61d34795863920862da481e81ff0e1e17c4a7f4e958706461267accf517d93a161c08df1279e02ec74a4cf599ea039c0af8303174a3a1407382a70e1a024ca86930d06ce0ab45bf8381176a0e8446f88c3280a43a2a32c54317b13a165d280932a1a51247424cf586060ec467a9467029e313267acba5029e0c0ca3283b107562064a8d881519ea066c808951da60e49cc4034cf599ee33d48d1c74d0c72410c81e85f12345546e0498815199a308468c80c11ca15196049946519fe20541928d34a8cb024c18b831f102a3462181c30316a1098e05c82630f190c0e8ab8302a4f314dc5f54303974a2dfc0cd830301265434812950d037206dc31085bf002a06547f68ea719db074c8464781809249e2181cbed174a1e0418194650eaa1d3482383a928c651ec676527d8252164c17e927d028933b6676854319ed51960a79464aa3300641605465812633340cd8c2101823d9a3c0c78121320c0e0498317063e053c6668c211a32066c060830301263334060946486070ea41398d1702520c0a3c0cb510f022e92a8ac28707120eca3c0c0930f023ce4a8a5517873a445c16b5515a61a0c5c5b481711fd94c360498b929d0b4c34808478181ce3a140af8dfd0f01544e2f8877a8f032d440498e850f02024ca868b7f28f62e923c0c1b90b9616fc3c085430ef554460f988d2aa1f0c54823550daa1a33fc1908d22aa1b0c5c18d8d049d2b066c18b82ad1e9a37b48088e95049a234a742ce85071209e41d94e85871a2d44a868b7f28c63a145d2550d8126059c2ff9289003a024c401873511aa1deaa85c029003602c29e0c04505bd3d6640593c09e1f3c3c74e80e91eb145961b08216872b0e548b2550986c2086aa83c1292959047633884a081270474049550586e60b8a0cfcefb05de3ba208ec19f023a540e4079156aa0300ac00e80aea9ff522c13654fd86e61dd42c487f4a9f7133432283f7086553e62c384830ad6143aa7bc5f10ef2172c32f54f58dbe4cd2a79c1cb1d1135ce3468d72a9e30dec1ce420f841e1f72a77c5f50be20b9208ec093023a067ca76c3b122ad17462e885c90f5153ae2fb86b4919323244bf54e98c561ea2a73c16b02d209b28f7d1ef0fb9539693e82f8a75f074c7454f5185be533c0c9411d81262fb4a73811d056a0dac7a8874305c53d467a88369023a0ad40cf838906d62fa4344804d0fba0d6c4c681f3115e4ebc10b411d829e0472918c6e52461535ea4891e4823b2fb40cf86eb023a067c1c4836b29ce2cdc5d2838329d22fac7a8836917d21a2402694eb29da0ba4a7280bb29de07cc1aa94d723de531aa77c04d13fa27e40cf835b056e21c2a76c11d033e0e241b58beb1ea22fa434494eb009a27f44fc838306d21d0c3ee8985131a43c4433860f0e6a53b405d814729a6164c5e78be109761de42f8915ea9db09c41378355040e06aca6785daa9d72fa45a8831f0c7240fc81e85ef0cbe172435a54e9833e0e241b5933ea9cf0daca4054e586d60e24138835505c5524602282e4a6b309c413586270379217e1b9876b26b10216042885e9b7f52446df80e901da3c0aa71c58b1b821a649d254e1816a3c2a6fdcdfb2469537e2788570a9bb0d841d154db916a4f328a3c199228d536617194cf1f661de2a6bc13906d21f4c3f087dd0a9a1d0c0a38883115620dc15594c6a9ab43dc43254d3812e2542a68c4c70ef905dea67817705bd533e16f85ff05c553362fd82e4a9971b6c21d84c7113d532622086baa86b10ec263849d0da250d294cc391253146ce15a91b2a98f0b841ad816f03e6085aa62c1df05c14fbe2bf86870fc54d9e1b4906c929b4d9c1ad42db918a0b7a0cfc093033e203c5bf811d16d2067c1b982db01ce3ebc3f787f117b219e42c58bcf012e4fbc5f4838d1e4a0ecc33782a30d6e061c17082b5174a0e044a6814f166d4fbe16d819f06e64fbc3f753f38b161a943fa494d818225329f7d4810e0a37720cfc19f01254b0e1d1945327dd22a60cc830a833f053c79e836b16fe2fb416d8b3725460e145f4811d16d20da40fa8ba50cea22a49f993a2833b067c0ce92c2a987218423d94c1808e479216dc2db012552fe8ea801523c952f62268ed4a977161c23d54b98c6e1bfa16dc2db13f227f4a5b5471870a22d4a388256a96f203ca4a8f24a96b1e2427281290a3952ce1c6941085b7053c16d54b1856a34b241ac83500ed0b6e16d874329620ad46968f5117da0da45f4931b0d12220c87b87dca9631d0c5bf8b371ea22fb40fa8385174a0da433a8be9130a1a243ee42db85b6520e1b5829929030e3440c83b29ea304745b44e5183360c7c9e742db829e0b6c1b5922d1ca13cf61c694829e4f49241ad4e5185b639445bf8ba516a24bf47a883b1174a2d44742c19b28e93a062fb85f10e4939b67408e6d03a23a12728c2db27ce2dfc5d28b511ca206e43108f2707625202728c19b1e7a39427a8c19b1ea23f1c0e79010a86b131c24e86d70bb64d342fe847aa7871b544004f498d9e50d279ec19b1e96073c79e42db829e3d242ff811d0326005c00a804527860b6c600cc0128dd3d2607385ff023a064c00b801501ca) (q (ReplayFast.packedGroup 6 0x22c0598bcf22c21c4ea6a895081670db41459551071a02b4052843b1ea61c4c1ab80b306113d4e1128229264a51e467a86bd1ea51c4e145836d1a1a0e341ad82bb005e06b4992830f03061c4c3fb867724514e7e14580c906da0e341ad8243057a1abc34e9558952b080c1aa80c92aae3f840c193bb2ab24e7c54a55598bb648a43738806aaaf1af421d85870ae23ecc282877b0bee120aaaac1990d7e0952aa9c0ad047955461c6933e8e7f1cfc27882c0aa670c54a784d359a6a3414a998cfe9a6b5544a998d34aaa3355418c8d22aa9f0af4185554d855a0b5aaa5c277034e0e3c895554989e6044aaa3c2bf06b555160138019016104d61ab91ca826319e40b794aa801304d400481308a5b14b45ec5517855a0c54a8b550faa1e2e92aa1c3151a6d55060c081f0aa7f059c0b481e8aa7b123c0a542698b1209a2a9dc821076554e615d830caa6f19e437d553586460e829e5c6a50fd916e607385b92796057aa99c315063a346269ac3231a6921a643483a484cf0c541335531aa5e21ea79bc3bd0782540479b552f8b1654ba9e5cdfd27951e663cc923c8b7316e440793cb0b720dbc89f8b50a8e319e497f513f871244fa9e5cb692796039ca38815eaa5f1aac3b387eca9a70e4ca22523d8b1637043f886990d5648f2a38c5b928e22094a5954718b720dbc9e589fd166e27e45bf93e717d207d4407838d28e2218c402880329a61b9c3708bcf0b16233aa96c76110a954ae0d7830e8b7b1d143a785bca7972da42dc946d2795549e2c586a51141530e2c586a50876530aa8cc4e509f953863b487eca8db202c6db53cb829e16e404980e7054a2e4c5bf8bb52796519e191831517d64f8c5d253cb976a0df40fa809317260d946f68df11bfe237c47088b511a60ab45d293cb2a4d4f8e404945ca1df02ec8e04fc581ce53826e2c61d061d16e65f68fc516a2024c3e98b3717262da409c83670b723cf45da837f21de0a0c1cb8dc5174a0ab418a8dff11be238487888d321ee455c0f9881128da2fac884d3e312593716141837f01262e4c1b381a727263712877cb37176a0dfc5b4809317260d9c5bf81f521de2e9418a9108a587237c6ff50ef966e0dfc0498b9306ce4b0a2dcc09317260d9c5b48fc5166e2d445f486890b7243bc5d2838328ce2ed41d18e2911be2fac98e90f129ff3a545f0546796a23f142dc839701262e4c59b90ef174a0ab41c18b6917d21a241b381390fa609fca328beb0e9a0c643ee89851186234c0f9860f0dd6519a877cb6927be2fa40d3868901262e4c1b3827f21de2fac3a687dd130a263487888af1b8a0cf410b816f03cd371630786eb0f4e09bc6e28be08fc754646e345b996d22fa4344809317260d9c59b813913f627dc3e98b7f27ce07d41c293db176a54a45d282ad0cea0d1441b92eb0b72261444488b702ea05cc04693e30286507c12887e3023e53fa9edcf8321ea23842a693daaa530e4c1c2836702721f4ca8d8beb0e9a3ee44c288d30556536aa8dc3930f2e4eae40a88029c0b4c5c70287f7275543be1c388150f2e43baa8cc3551c093f167e28beca8cf519c13651538e7a54627e2c14f16a2024c3e9915317262da45da8367289a2fac191874d074a238445f90f7125a3ee42aa951b174a0ab41bd8fc505ad546e5da809317262fac19183a511be22d4470878d0176549c5bf8283034e4c5ca8d9042aa4f07d41be8251106e06641558dbcaa4b2044a2e5523855a348aa90c2bb1c09454e0a7930d16d22ed45f4868922a62fac191874d074a441c7dc515396a2053ca90930d176a2e9418a836729e2454c4705521976a2da43cb878d262e0c3c05d8b7f03324ed2a8fc4ed09d60b02133c37b1bfd02161338084aa371cd43bd864f0bfe07a28aed04322ba40faa89c343058a0852a7fc7470339519e3c29290a8cb20548ab48db91b626443ee515d8bee45726e7c7971b9d50be15d835a84b309645f652e5857a1d763ae91ca99eb02b4052926d005d096697283b119ea024c12c930d102a2fac192874d20863ce47e98171198618e48c2903c84b34b941d883af19ea09641818387012607fc40a8be917261efc5f58def0c721d341ad903d20860af4a89515b8dd6456aa02cf0b23e63f92972d15704b1454e87b8e3728c93d3640c915684b32fb47a683b119ea0c0c1c38093261a27e44fe8be925ca2fac3df874d0c72426484685f1292d095612c833d04a93d360a78cf506063d345f6809322a620545f5930d064a1d348218f391fa64f3e0b88b68a2a70e1c1d98349261a12548a98beb23473cac5f45153998a0c948234f4d99ea0c0c1c3839b0126039c1b683b32346346c67c8d89189a03048a98d8b064a18e47a6903d2912197c2fa85ef047e0d547e58308a3470c0c1c3836d076633d40498b9317d220545f587bf234546162f8865f0b961dea7b3c5f5048133d667a83b106060e1ca084dd589ae37527a2c1cf1e8933d667a8bec9d0b0e14a6d4cf599ea3d9c1814cf581262e4c7428b6902e220a467a8beb1fa61d3479c90429ecf024c1c383b3069212543df90469d0b0db4a404cf581261efe5c9832517d50c0e1818b508e1f1f143df887b07b2180a181c70f01ce057c6fe830301261c3c1bb950d01ce057c1a6835d068e0d245c98b7f174a2ed41c0819b055a0e7446f88c31d0a43a415382210f0a) (ReplayFast.packedGroup 6 0xd1c1a4820b03d23e0c46f88e1117e43dc71b8bd902621bb4147881117d60c8c714874d125a19e42aa857f26fe08cc0ce8ba484670df4156951711a60b642f381fd007e1a444488fba833b4a6467a819d0e8904c62dc80b30262043a118c48f10c104c61ae8b7f06ea2fb45da81e91f06238487b8be922c22f3c4168093172638dc5ec89f913fa1254a248ba5062a04c43879108826327e44fe834b068e08c411582330cea04c491a41e986ea1bd414781e88deb02e435f8bb506ea2fb40498b9306ba0d1c37a8be9174a25cc18a94f1179e238487b8e3727662f6411882330263161c09847459ea60c32387c34b0fee1f140f881830472251a33ac7f7119a1c3a24ac347069212520cec183048104c6a9e8860821f02cc073815f277616e405981312206202c5f48675179e12bc4048beb176a024c5c9946716fe0d7c1be83a311ca219c4fc89fb13ee27f449b9449174a1e3405d895101ee022c04a808f00160d7c1be83a311be22d405d941f11ca21140ce86790dfe18c431b81eb106a0604087939c833b02ec1af837d048609040f9816f03020944a8b939d0e9e1d14087819c926f0e641af837d0746239443388df116a50846f88ded0f1a259c04580bb2636090c7d295108ceb440c5bf8c710e86162c358880910162fa45da80931726519c09d835f06fa0e8c472886711be22d44fc89fd087615c47d98675174a1e34a8b816f048202b4a11939d094613b423d85fd0efd19d6638858b027610ec7d987430d6219d44b385f10fee24da881cbb516fe024c5c9835f06fa0e8c47090f717da440c5e7937f22c224b45f4881117d5440e0498b93176a2dfc1af837d0746238487b8bed1c6e2f642c39103105a1aa409d84c70db61ca432c8dfaa2070d7c5bf837d0746238487b8e3717b2237c4fe929128922e94156831522061e1488452918f2e4a429ddc0b301ce057c9dd813101662ed40498b9328ce411a9ddc0b3026216e4073815f03d3024c5c98bb5276607a45f58323208d07a6a2e93bf0cae51240c181e8a767024c5c98bb50dea543a9d2c64f0c8d440e6f8910327654e7e32b81eea52304ec1cc9127246a0c3c18681ad06aa0af467a82430d5e1cc2884d01128e6411249bd2f729424102098c0b301ce04c40af47878052008c07246759ea614161c995590dc2201a098c6750b720a3c059809313ee27ec5c98b7f176a2fa41be946706be0e7447088e511c622fc4338843252251245d282ad02622f3c257850517d61e3405d895101ee022c04a808f00161e1c5ec875105b204549db88348f0f2e4c5d2835f06fa519c1ce878d01760a3c5f488e5108a16243c387f50cf208bca5386fe8f0f16240a4835f06fa519c1ce88e31086237c45a87430fca545c0b7824503e6095c35f910924691416059809317262ed4a338ba517d22f3c257835f06fa0e74472886711be230c45a89fb13ee0e6409d80e7101209cc05c8dc304d22f8435f87850f1e2f6449b812b02461e3405d895101ee095c04a808f106a07cc20183c706b61384160907700320f8a098cb93174a0ab45da835f16fe0df4a33839d11c6210c47088bf11be22d44fd89f7073204ec4818c7110121d0c5f5951705b200fc3c680bb283e04c45ec81150f721e143c392350d7e095412b81f303f614141ad41318b1631c43588130a5232ed40498b9306be2dfc1be9467073a238c42188df116a27f49f18beb12ce1e14948917317b14a461cc813b224e4c6c2c492910fe918ce36186330df91ce63c487b88a0b1ce40ce85dd0efd04c609882210876162c2b8850522714c6e34d86ad24514a463a1910892cf1e3405d8966a2131e143dc4149873204ec89381490fe53e961a182ab27993d4e3fb921b2451259e91a9555061d19d605980e70cea057a45ec797100d19d62dc828f0166024c5c98b7f176a2fb45f4836306fa0e8c46f88e1116a43dc71b916117b22f3c45e8ba50cea150c41648bd97da2ed41478b7f0dea20b43cb92350d7e1e3418780bb0e2706649f046f597da2ed41b18be916fe0df41d188e121ee45845e788e3108623944338093172604ec6e1945d0f0a2fac3a683231c521e3484c87b70176555c37a88e88ceb161c1c08399027602e435f878d0176095c0f9835b0263547c4b640b38166540c2dc80b30cea2d4413c838d06da024caa8871317262fac5f68ba5166e1d3415683190706259c1b388bd130a0b5c0988fb892cf230c30786eb0f0a4a4489547138dd6552a33ac5b9016607fc13c839481670e342dc80b3101e2d441a2c36d05160eca0a4c69b274902ce5a8838d0b720db4049828b2aa202cc5c98b7f17d62fb45d2874d0fa60d9c1c082ad0632053c59b93e7027205245f0948117d21c4c04580c912ce07cc33a8345130a2224884471381262e4c5f6836717d61d347a98bcf0e264fba7a9c09317262fb45f5874d208637bc25d86bc92cf0d9c4b38243118219e44c58fb888cb161c2b884650a1d35fe3a88d7e952b0e047d240b38b720a2c1c6836d0126343440c8b9317da2fa41b3814f01662f3c8b08973130a1afc8789445263502ce0598b7f029e2cdc1c293e7071a0db4145809317262fb41b3955117d61d344fc89fd273e07cc1aa952929b619e44c2824120da05bc54a40b3829e4f9c1b6828b01ce024c5c98bed06ce55445f5874d1a1a20645f489f913fa))) (q (ReplayFast.packedGroup 6 0x49bc952946f02d216d470d90eb2452193c8af45b587262064a37816901c61b6c40387a5056a4a9409d9453101602ec93784030cb207c4394915f1fb223ac9148673060e0d742da8aad175e517404b8b5e8b6b19e46b686ed294e0df45538f07297216d48a78f711d22412c830895b0bbe13e48a59252a97312b45bc54a79f3a0e8c2c788e121ee1f845f34d5d8af215dc58b8d5d09664cf261ec5790aee30f2a50c579288d08a611482df069e4d9640392b526c94dd69ba835aa8e30e5c307947104e1523e9839336a90f17c439454858b9616fc3bc544582ce05b4a2254738ace12628e1c74318630d8c8e19446985318f43de4c11982230c46148e5117f151c61aa93e0a8cf4a3c99c838507063342a2ec4ad267951162ec85c7291d50f66cb83632235311e2148728988b16441bf88a2987f30fc6228d97188d30b6193831b185950862c88944a83f0e149474c0f97f230c418f8c289817302c18e8c0ea80b133472b9365093143a61c090e8a7df24ec42483a49adb15e42bb85751ad94f9e1bf814721e250f299cc59106fe4ce29f0c2e30e6a4ec29e6d3f727394ec6a6793b0a77f24742cf53bb8b1e3e729d9c2b727391a0634083a49a87354c65a92cf1a852c262c7851892732064408893919722c2467293031a91268e5428a4b147629dc98189a2a70b175c2e687a8a61b33446948afb1a3e4c0c65752fb8aca1d02974c43b015613248c752dd894e52e294dc5d70b8a1dfa926c39924994a662c4894b0fda1fcc7b583470dce2012944c58929c149f64c9927d0d32252a93ed23d2a620d1c40151dda3e611fa8e8c56928e2040a8d3c5891ed61fc28d1c4c92325461e0ab80b3156d454e0d380d504d544b61939046a1130dfc4b3506b8bde44b26bfc38d1005236e46d8d7f1a35236e3a688daa03f0e4c4024f7d9f960c1a70bc43b098611ea03cc78700f2176a513ce19032e17ec23d479981d23c72181c02705763df2115d50d18e631a418a8c7c833b550c68d4179842605e2059c0e71c2e057c05981c1045602e41cc819d290e0c0a0cad289032a17ec3f74303a03a411c0e081c303963f947a0906a833b02e46e18623073204ec05981c11c2e08ac049879928ba543496e83030fb20dd452b819d144e2a5e808927d1fa50c0ea2e80b303820c0a513ca27152e21ea7adc36d1e970e341d94f418bea521270bc22b071a1e64535c36d0765289e2e0936f22a606523dfc02700420392131d115234d096621d84c308f611fc2b482208457289c05981c10f32039c131822b045e29ac05981c101260e3412c92ff0fde16242ff91d11005098e07382630f7e057a3e0c321064a35523dfc38d10061e6413c80b303821efc513825923ba3c9435f81c117d22dfc5d2908917d51efe05981c10f3209643d28a2704c609e408791dd0f82039c7a080930f7e385c8c3929b0c723fa47a2d01f038a3a7a7a0c7a50f3e043c1b6838d0f0e527479286e123360914356931b00f301e401580e48f8302cc0e0809301ce06ec00f801500c602c47a087c125360c9461080c119991f063e081d51e893d067a09187253618e478880e91d3d3d067a08f5b03a61f02131c0b30382039c0a78263054d385e7a58f41038e3d6a54bc01d0329289e07380b30382289c535ce17054d289e3cc836d071a02cc0e0809304b250a452b8a27045e087c0ca92ff0fde00642b4875b14c70b041ad4a27871a200c3cc836d071a02cc0e0825914ae09e40a7942928c6024c3c2878f1b2a449c5138a6311a9289e1398093144e2352531ca63062e29aa52bc6ad0ecf1d9c3f74a27944e298c52b8a6b152e0e148d15291868e1fc293ec1c51d153c1677d8e3f039a3c12926c13b224e538a8eec38d06de52142f885ef0fdd468e156927ca21306140f351038e7a0b027d2c2ad1ae70e0c93e4d1583360c7c92690e899eb04e459b4973a20e261a3ccd30d12e61e6467a809301ce0e6c1548be901662da40b88fe51d064bec5f54cf58f3225cc073839b0552024c0598cf516d205c47f29405032254bc8ee4cf58736039c15480b301262fa45b4817125d21a245f647998f324c3246dc74b1a291e663cc8bb512e62da4059809302e2236c1b78db90f7e3fb246dc0b317d6468c5f6420d86ca083416782c511b51e665da8b6912e602cc049817104b20dbc6dc87991fda0c5c5d24799816605c4049836f1b723784073838719ea0a8c8938d7323ba27f43cc4db99e724b9c3f74d7386de0e1c6f08ef9224e02d4a80879884b30964059479986de1e6491e81b5061d33d61b783872a75330e1b782688e8b1a243a24a9d849e40724b9c1c101650b661af82d883ef07dc046821a92cf1a2471449478c1a184c37c406987fa01a249bc35f0745240e1b187e0915318a48d3489189ca0f1c27d474f83ea0d9441b47458e9a1f72387d0f70fba0b2e45588370596085a37ac1f506d21f4c4558837058a4e8a348c883110e20dc45c82ab115209422dcc5b91aee331c3458d888b7316e434393848b7335cc66140b381662d42087c375120502ce05980e7021e057a1cac2ad06f653c49a582fa821f16e408781ff04ee0e5233ac1812aa512561ba875b0fe108ce18a8db883d343cca78419da24e0dd454e413186ea0d6a087cb510166039c0af85b9021e0dd45f687d301662ed45bf837d01262e4c4fc89fd06ba) (q (ReplayFast.packedGroup 6 0x239c87b891d187e00262c7859a8003037438f87190db6202c40c88110732038c0008499005a002402081cb273607b20e5c59528a6152a020c56b24de059c0c28d2f2739002636d926f0732038c14f8041005a126421d80bb001249ec899808b013605e403b859f267a24c45648ad3159e4b7c56a417999022b2a04dc09b039605e40e381d31cd9072e04d81d5039639b20bcce71039a3f2204dc09b1e8a070c0e78e6c81373fa47e681c91ced01de25984a51599010609d8371224e087c0c49476805b1b6c24c843b21d6038c91a839924de00b42198041273643ec03b40419fb21e7c3d282e50bfa3222016c6db093210ec8759235053e0dc42198fd9005a010439a85fd0ef101067ec804100ef0fa429a928c80830dc40238956805b04ec1cc9127056a1e9403b40098db648d415a87a52549000606f86db246a0e6406e871f0e32202c40c88110c52000401692d9051e1b6c1cc9235000218a424983eb01c600241e983d522a21b6c91a926f008250142ec9247273901061cc879f00824e340f68f49272101060ef946e8013100c0e08445246a1e141cc81410dda0b0c23f847b23ca15cc0188045292207b43a1873527360c149d8877905d60d742ee8179013605ec446889522f60fbc47a894900123b547d480411f59026e12c809b1b3e3fcc7c08ff5001219ac303895d10f1026e476914b07de2524004809a84b33fc47c383cd10ee00220bcc58f0b3624bc498891f21ee2c243ef84e517bd026e7c38f890083181c31f402d8db648d431480e3073204ec38c926f10320a7c1b89127005a010423f8601048a0d54101807792a60b82020c13b06e2449c05693b3044100b609d839906e2449c24986db246a1c6493788111cae00b41e983d51ea64e74a029365056e1cd410f82e6805b04ec1b8912708fe096405693b2800318a424983eb0f0a037c06c80e3027602ec93786ed058616546b6858d10da1494271873b0802501427a8403056a006401680b127c251bc1ae834b232a36849bb82e5038224e43a189530bba010403b80010b3e24bc498891f21ee2c243ef8b1c800305e423b809b1c863c347788ee1111e000204dc44d1dea3b94724809b1e2511de7798ee31c8e3c5c04d8f1082f3114422790b51f5642bc75780510d8d01de5818b1715ce0df461840418082167c99e8005126a3f9c0bd8867112a03dc1888a68808312b40bc804100ee390c7758f0d1de23b8402888cb006e11da03bc0771c9238e47208e3b119644eca5e407780723edc47b8857107e01dc0bd80511dcd01067798ee31c8e3c5c7888037227a01020bcc0ef02f2398472f8e9b1ce63abc75888cb0cd6181c3624e619fde44c430388f71cf63a8c730883f119505e67568ecd02f239da06ec81901ba46626d2c6db28a60e4c20087a5100d311e0c585f11b4d1bce388864f07ce11fa23cd2611369037636d80dd0876126491a85230db6037421d8499246a18a41cc813b00ca49bc4088401193e11e41b886a9224e2bfc7a987a926ca0ae439a822505cd11e636d80dd0876126403292350c52100464f80e3073204ec937880b103220443768da5273617443d492490bb21cec9b289390ae6311c388847308f207bc31487a90e6a01942008403229e19e41ae82e50de600c49068f071f2e3e2c80990171cfe3bec80a80510bc21b1a7cbcf070c263e5c7498e3f1d1a3fbc7484f9780a601dc820884d127a3e5a906cac9158e0df4a534f979e0e184c9458f9701de3ba2820d03d2076410478090430bbe1b1a8a7d14f2022405c0ea8e7ea29f453c74981cb1d15453e0e681c92079369664f92350c521e7c6d24c9f8d42327a6d2c2b50ef2535c57f934d02d236f257fc72908fe196492d40dd903203748cc45b58802172c27a419f80ca18a4030852508010406080886c81bb1654405858d0db649bc09d8399246a2bfc1b8912701ba1e8c3ce8525257e43ac39485db0bea17c46d240dd873204ec57f8371224e067c2da80df01b21b6c91a85951016163493788110ba24a3449c84990ad6037282ec74b233903761cc813b06e2449c91a881101ba1ca447593d31ca300bc697c2b70225037694694890f5203743314c81a8ba320257fc19f0b6a038c36d923501be036409d859510161634937881115fe1e8c3ce852521d63224a77872911d65332644c5db0ef2059c17245258a4a21b257fc399273648d42e8928d0d761ca4a4486630f52176415c873b2212044c017419f8db648d41cc813b0b6a49bc0cf8371224e2bfc1fa87a30f3a43ac9dc4aff873204ec1b891270db648d4405926f10224a341b893e1056e48349e993f09273124c454419f8a6a16d407186db102248d42e8924902760e64405928d0d761ca432287a9256a0d7432c939b0f0a02ec217905d154e02d44058d6d191224e41be819f294e34bc78149399032202c98689391ca22b220cfc37d1f3a529c2c7845115fe067c780505d901635b482e8c8916f14176256945d20ba34be229904a991320644058c89261a24e47288c7899130df47ce83a30b1e237c64493c71a5d16d640c85b523313d9e031946e8b6b1b6c1c988070f4a1e7c15a926f027616d405a91cf2a160dc49b78189257e48a4a4382e68b6b04ec36d8393100e1e943cf82b524de16d41b8936f224e4afc9148f670e5116d607186db0726201c3d282b528a6) (ReplayFast.packedGroup 6 0xd441bc946705c6090c3a186451659232e2bc8b5680830ad41c988070f3e48a402088ca9593161c25d919310da10041ed84ed24652b1e2e385d50d7528de2df8a3692bb0dfc1d1402d90321654016815e92af1ddc17049398af215dc5ea48f580c623d2447c6bb0b0e22a203bc017002a0392016c78d0db648d401687231bfa1c7438b84c7094604ec000880b1032122437980df245601dc17246f38a123fea03bc1670b3e24ec42480bb0276453c379933d00ee022c1b8824306aa062417193cd0a124452379cac915aa3e0c5634077a67a2d2c04b8b3e805b1e3436d88111032202c0008513111e126421d90eb0de6037c07188f5017649bc91a839902764fdc0168e7500ee0dc489393f1008e505c9b54179895a34ea03bc29f127217e4394402da7ee126421d85670ad643ac937850f0e861ddc3b2852f28de1ea42e793f11272062404d804b011635740bc80770b3e4cf44988ac9005a2b5249cc29f265d223e36d80df085a48d2379c0df246a0e64a4486630eee17cc64384990ad6159c28745138a820002020c37124ed00b687b94468003000436d802d266a034421d92cb09aa1264020887901fe03ec28991090de607ba289c0010db600b499a80fb01fe034426a843b093201046d292cb10f2202c0cf80d30176206440885130e221936a33873b229e3a2c81e903b082e2fea289d4130e51010636d800109aa00b421d849907ee202c0cf9335019a0344965926f1032204407f80fb193e2bfc3888695008207c40f7953f030a3dbc01785db056a5522020c6db09aa4cd407f843b09320fd406980bb25963c8c3038040833f15e42ba8bde8083519c8a7873b00822fe2016c001101620440cf802d0a260a6c36d84d5093a110c24f810d0376019c43c839726420d2ca3845138db6000426a819f0a260a5438f802d093e133440588191022181c6ed8d6d0c9a026c3fc8c7718f22fe46288c7f094a50823fcc6c50f062c8a326cddb1ada16547ec854b0a46201c1a7834706f20b8c3a18645165a164410e859b1266210c5d6864d17721fe42528b9b05e60bbc81547f998f20c7c68f464d8c9a1ef4999841508223a72326cd3f1a9252946a546458d8a30c43c18b3c8c0f0e4ca374513833e00b436d800109aa127c24e8443088215bc937880b102204342898729118a181c1b8864527ae201a322c6a3101620443fc86290c89181e36d87290d7602dc2fb94908a271c4430f86630bea17c432642db978e12945e9402d8db6000426a819f093a1104405802d0536196439490ed22be1aea016c6db000213540cf849f07ea0fac24e856b086a202c6b688191022181c4039235069e0d1c1bc839305b60a54289802d0e864e1c9d8451386720cdc3628b2d0b2208742cd892f21e2247c4928513196a0da46a945138a2624e2016c02d165a16442cd892f126243c487b87df1a523a546a942db8db6181c4038347069e000426a819f093e043421482db0e51181e00086db09aa067c24f83f507f20fac24e8443088215bc405881910221e143fc888f05120a5447a82090c0e0d74a37814d1ada00b459685910b3624bc49890f1123e43dc6a189398a323a542728d2091ef349c74a8d50805b1e0c39d87830059223e3fc80010db613540cf849f07f2127422184410ade49bc40584290e5223ac44782e490f336947b741bba2124a9c05b419f837600042ca880b0b1a1b6c26a8811033e201c1a9854b10f2003e0078498833f06ec000819f0536034406a86db09aa49bc40885950ff2152ca2985230f461e744b490eb03de079c32791b48d8f05a40f341bb8002067c14d80d101aa1b6c36383930376201a363c65903e207bc7ec94fb22d106ee000819f0536135436d86590e5219e402680cd01a249bc40587f9037643ac44781f08377000426a86db033e0a6c32c872911d6035433c804d01a602ec2ca880b0b1a35b440c8811092606ec43682b50d8e3ca40cc88f726724a3c1c28b7491ef2cb45938b3d276a2c9247ad27b24560e4c403419f800203fc0cf4879892621e2447c1670bf6223c35d48cb803602da43ccf930a9506ee43686290a4a4db20cfc00109aa1b6c0dd872910f2220406680d124de202c408859501f6067c24c90eb0ad6232c35d83710a965114293879d0f464afa465c5c70bf6012c728488f86e2089c0c493748c8b0dc4403912722a24afc95a82272719067e2ca86db0e5219e4026858d0926067c32248818bf20f8243cc0010376165426a86db0e520354405858d102221e487584331fb217e435d82e506e24cb243cc6db0e5219e4026880b1022124c6d0886d0d8e1916403834f068e53620ddc80b102206ec322464da922369c05b4645a9de198c2e594890ef24d5a0ddc00110161b6c26a881910221914326842903751cee39d8c0e837743ac06a80d10376034c05d926f0a6a322443b8d6d28ce30446b6873b008121de1c9879f2a9d1cee6168b228d8f204436d87f90e7651bca02400190320004363483f8b224562363c78d2331133612c91488003000424485951016131c2c684cd1032204436d815f1b3a48d42b885210a951b161b0836316dd18fe094821c8c0f03743fc852326c911de4408144800300041f7c59510324b4212cd4531c3508762c8821d0289000640c85950002057a0e5d229100d037615a920480834ce4016c3a511c2)))) (q (q (ReplayFast.packedGroup 6 0x1a246534ef38b2215e445141cb871e072a40fc3730b0a207a778c31d29e13bae1c693aa9dcf10ec8c04ee586ae0d4c1844ee3a8ea07240e18e7c9dc3010c3654d5b8b0e120a589c3470692386c1844b0f9ab62c3c2528b129ab712cc2568d5a9cf33b8473c8ea103863a1a770cee1039e07247e74ee19fd607148104b0d896212dc5864ed5800a436416790869d8b042c082847e9d630dbc3f74e2386be1a247114eaf8c720c7c3de497992f2511a6f3c2b92462379a751c3630d124a54a6e4e7b8df639b64228934985b1a9473643d1985a0f445564e77864631da739c43b02764a6405c8dc30d561a6437382629ce31a9440587ec98db202493e4c2d8aea2acc4ca899918da30b42b9836f1ca6203c97f952d0fe1390e1b7882512b10f466168e731c862aec1e88575156631b47388aa518e21dd4554835f0646330c1cf4e7386fa0dfc5538dfd154139c61e88e5f99865372721cc6d132a2664616927d101231b2661d3bf11cd21e64108cc288cb0e5c40043d187a2390c2518575156631b44ca8999185a15cc21d877d0932397c37586e115723dac2588c71155e21e47ca86ab297e176c09d84eb08c939b640e92889cbf10ec72f849887a315d45598c6d185a0f443528ab9096215045574e618dce12621e8ce43094615d45598c2d0ae610ec90383d1155e12c455c86d70931390e2518c6d185a390c730861f07ee2abc2588ab90d4a202c3924e619c86128c2ba8ab3132a26646368c2d0ae6150455784b115721a9490383d91cc231c43b08c9e9cc310ec43c849c9c8730b421d84a30aea2acc6368995133215cc3128e5f157212c455783d11f2a481c35586990bb63dac2758e429cbf10ec35286d1240e3dac1ec93f3220a0d241a682632395395e4058958919b1a644664e538d561dc43fa4e5186be54d2724c80f1f09339e6738415081e4122723c1b9036e16fc8f84e45831e064400a85bf0379390e287842110fd38ee2c994b494af0dd452b4e39840e475a707c57926fd0b4e01f82d28dcb1b94a064ddf86b2013433c834d048522ee01b800485db22ec1764dada9ce36b26edc3651c1d367e1b892389b3b1e246ef4ca78af2329a6aec13d2a8d1f7e1b487de9aa315e45084d4da59e2d7a57fc54915fd352674881c52029003e30e800e97f317cc5fc4d438182507a6a0c0c127b934ee0b3816d05bd349e00f8015015d11de23b859c9a430dfca6e4ce7a09a102482a4c9f8bb6080ca304c899d263a342038e8e8c8b19142874c818b7e100263fc3730fe931ee1be93ba98f30d3c1a382e098ef4fbc2cf4b1d82ce2c7247bc06311ed31b62bc8abc98a30d5415a9368987f06240254c2d8aee2ac2608c13b2365303e300822d08fd2fe602383e6963b05ac11f4b178aee15d46a04b038aee15d46734aff8a6e1002573c60108fd2b5633c804c959b13c46974acb86fa5372564c4c72985268e8a78aa291ef394c97e48c5896612b45de44f389e64ec244fce7507c217f4172488fa0763a440e4901490f3162c02094c109011fe62f983e68e2f15e42ba8d4c8d8f051c87994dc8c8f0d845b6451386f630c2266c5770aea2f2a221c37129450fbe7228ec508a63aaa0ddc37326861fd2020c58b08f500b615b82b928f90006000802d00820fbc36d84d5093a110c220849f0536284c99a810d0a82144c0dd864d0db6284c0338e1b10f213a4697839727f10fbe1f78041805a000402087190e460a6c14784cd0876161ca5d848107b64792266c02d00820a6c14780b50db61c8c937871f000220642ca815f099a4f34216c16702d207b2020c001005a01042a086db09aa49bc06680d101aa14bc326842d093243ac2b58e510a2719340c282e903e21ddc3b28646885b21e463a81ee82030d3c1734041805a000440586db008210ec263849900ca144c3638101085a183a080c6db098e10ec24c80650b0e227c43c91930a020402363c6db098e49bc21d84990cb23e5464f925f0e52532c33c8695072e183ca73804d111d144e36d84c7087612640328587027648d46fd86f3190e3e5492f94d6808300b4000880b1032010425187170e3a12248cc813b01c6036406f86f303e245549fb8167030a00bc4d186c50b3e24ec42483a306fa2712020c513005a000440c86db0b2a057c937813b246a038c06c852f27ee19349ce910905d21334a248e1b0c561ddc87580408c9b059c36344cd899a142c17446459cea0b92266c185009508a61f2801b0bb500b6000880b1032204436d802d09aa193499a849d093e15ac2b3856f0882110c114871f05120a5410485411bb6368449c86db0a5e181c266809b0ff22d1a266c9391c42143c3a182dd26ca0de43228b2d0b2208742cd892f126643c442188f7175a133431e8c7b1d2a31b2266c7b50f7a0bcc5cd4229805a1934000880b1022150426a86db093e12742b5856715921ca426684410ade4cd42978607021a21fc462850f0eee1aec1b882289593187c92d920f0a1d193601680ff005a033406886db09aa49bc000851315961ca433c804d0c9a10ec2c384bb093215c42008ac909da173c054c0a9005d19364058939005a135436d8acb0a26035447a80d30176206440886070c992b2e28986db005a135406a88f501a60004405881910221c44565843b2976496c24c4acb927202ec07d94ef08e2201c187834f068e) (q (ReplayFast.packedGroup 6 0xf041df849b1e8a24d4422892f21e202ec1de86310dee19e494189b3071a16440a383852176294a203c3c1077e126c4fe859f126a21142038f450c621bf2203c0bb0b9a171432e840714e5381e52c84d313fa16641e186bf0b9a17141df83c1051a0a4413d865f093602ec7a284070b3e29ce85b8a7294b30f0c08583c3099e134c4fe85990b9a171432e83bf077a2962269c3c3077e00941e084d31c0e126a1e1cf810dd6281435f83c2939b0df41d143c393fa16642e285d7078627144cc8a0b22aa44c450885791de6167c66a89b3126224d4343813b21ee21144f3892d22423b9c4e689b90ef20a2c8a8513193fa1664898880f13ce00ac00e80b113fa282c1de859f19aa24d433c8ff5108a3ac497f84e10dfa14242188639253626e41459004a2ab27f44ed859f125e24ec45a88491e1a02ec968515199aa448433c8d9b137144f62c29114a263203c087504d8b5641342d38a42a09b0f041df849b004a285c703c0fb0b4e445407f806099ab39ec2cf4a6b871209e4535493f86e64b22384c4030b9a17141df83bd0b1644543848cd51c0e24fa527c3c1077a0f0c379904c943f290c24786eb0986132488a8a4f134a287c0608dcca1770dbca4c50b79276212449788b51e1a293a548c5d30b8a0f041de950108fa11fc4d6c58b0d69269e4d389ad095a2a4207ec67901fa01327a2c3bf077a133c2194a5999122782529ca530d0e29624d3c4ab134d3bae1b1916095170d8c7ce41e9862a0d7c0f48e9494ab0dac1d94a23937e3bd450849d38412298a4d4c4a3142d1f1e4d4859e8b3314dc4fa854913c21f1c0a689b30b1e288c89d8a55145612c42cc892f21e23a544e9942b1421295651180e50f8e14dc0ab8a0513b627d44f383630b1e1902525c579148f0d8c3c14a2381ca1f1c0a68549144627842588a04945703945024a238a8628643e38537077e0f04264849909361bac05d8a230b1e166449790f113663a540a3838506fe291ca8d8a4a9447288c52a8a1d8b220e1445147c78a92150c29b80e515163d1450c89f50b1e1f1c2cc4a198aea27b23e3c92f21e226cc74a87c71331285e1df8025078200ac8d484988f8f24ec424892f21e21f1c9cc8a192852546c4048a1d1f0628aa3e3ca170f8e1e5c8ab8a46942f183c7758a17148e292ca14837f10123cd452c4f4581ca1524545878d083e3d142478fe69e8b02e43e3923495173d144d684b315153d1625b84b113492c3e7a28a04961b2c3c2558b0c9fcf2784203c3bf077a3f9c76184070f93103c755441f8fa21f22072c41f102203927f3c3bf077a427475c90ba9e6f0e5ca3540e5a6260efc01283c100560392791cf2f07412a36026911495030004a084a5f9016514220fca0b14be107c4fa8fe7126224ec87b88491e462a0450883631b2e24b4a238ef113da27343a189d3254644f41b88a8d13cd3c8e2b985792276284489886a51e6e202c1ba87f2883f282c52f841f13a642dc508880b1e46239c48e91510b3d42de1b18ef111c243dc85b441f877e0f0c20f50b79b2e14bc4f64fe78012167c2b9913b09463f9c6a84f239f0a274c6eec31d07492a064058a5f073616546db8a8102bd039636d84a1150236dc0724a85873209ca52fca5f150313547914a5fa2a20efc01283c100561b6c2508f231bba131c53b857722aa039450e91570b22204440580010b2e2a045428a5f216e24c28aac6db1bba3c8c2638a770aee45446db8811101600045408a8514be3f24496515189463c8a89ec3bd0786161c2874f23877e0f04791513b8aee279a889c751222544de1ba86a70fdd43761ba90dca26313742c58fe6a1e70c8c1d246d98d4e1b62876c8251f5d42d68839354a15f162c42f5055856a5022826c5890a1d410613b87e2a0570ab418c87891ae5405e1e083bd0d6202ac89c501386c64a727fdc367223638da7fad0ad08a63c727f9c9e71422174c2e2801d077a00ac05b86bb137e4b3c346898f21723c8448e844f0b3d269e25b89a69fe324c487b8e369fdf0c841d24feb895a16727f3c3c1077a4c62546d2cf137d2a265448a8b0ba617141e083c3151a1acc34380070ae13f662c28a4387820f0c5214fcf84f244da7e6c10b020e0182521c13b0ae129065208a910d1a290a520c6870d1229027e4d3bf131d3d1625884b713c23d144cc44778b220e0c23b4fb79ac626fa7d6c583268d3eae2c180b09c3b3eac1df83c107863e042d685a7080a38742b84fab877a16b42d38e1322293ae620a8eb89f2f0ad47cac37125613e261b6828b2aa13bce1c28ef29f0f0dac7884f818b5616b42d38e2722293d4e146817f04813d162678a99877e0f04069849a9353166c2c7859109460efc1e08a230932126c36d80d3153212dc4d44f238db6126278bc66f0ce609c2108c4030bde18741084d8781d201c2644cce7191135963ba92a29ac70da434485790fc1313e6278c030c6e3012627c63b0c7a313a64acc95192e361c31d8d64992b358c64a86371905358e31c863d1ac535e60498ad09a7f12b46bc407b839201ea68ed18b1125340602888f099f733ec68e8d01063234fa454c3bf11513c4e01980ef00e923c620a921e898311342f288f10981168e2d18f929e2320a4a8a464189561a1c653460d8c1a1902786c37d07460cd412b4ef3896e03047794f0786fe16447994ef586d2) (ReplayFast.packedGroup 6 0x290600e9372947700749124a33803a4e3a42ec01d10b928ae00e9228945300749604a23803a36b243dc01d10f51cc600e8730860300741804a21803a4afa50fc01d22851b4e00e86d2943300748914855803a215250bc01d2689282e00e934c940b00749a149fd803a4ab24fac01d24e127b600e91c893c300748dc49db803a3daa467c01d119d176e00e85da805f007401749c58f2a1ffa4dfc37d11724ff2477c01d0c9a4e923ebc7d711de3c4a4d9c74f11c126a66328c67063a31aa4d3c6db1bf5266625b8f3292030074121823f010245b23e3c06d047d174e1aa834b05bd02a600e80a30151171600e85fb0e6101b600e806d00c10efe00e8877246100965b4868b17d1007601289b3209a27f401289db06fe164400e89a90b3e24bc87883bf028d007600e904d13fa276c69089bf077e4ce489d90171aa10efe05d89e0803b41344fe859113b60dfc00e83bf11be239c878891d028e17142cf45cd86fe08722e2c0bb0946127a2ccc32727dd0f0619383a4823315d42cd40e586be4ada012c02501ca14f44fe40e5804a16542e9402582a227f40a68025003a17342e280e50172290c2cc882d0b16269c08c85350cba16bc7f34119803a48d43c28151004a27f42cc80e5017220b4521858b029a0efc1e0878d017637f424c84e1080628643e3893b109224bc48f88b513b627b44fa8a0b133227142728dcb16122814193837d120204624edc02513b528160728a05142b12dc63b4a11896e330a4f3c579151526e625b859e8baf07fc13d82708ba727f4012801d01ca02e452185990b1220b2012c157209a27f42cc802514150ca61c3832a83470e3440340258ba617342e285d7029e279c50881a3003a0e2422e80bb004a552c1a2860f029e1eac82689fd270a203c4d48d51136616442ce892f126214bc87890f713da051c198838320da29ba012c1a303fe09e43d5832906da17342e280250cbe06f43078307140a37e44dc4a11829e2842509c38d217528462e685d30bae171400e81a3104e279e03c89e1803a284a4d2cf57153a41c2413c38904f244aa384ca25038a074c818462d87623f6c74981cf207916961d881f08347068c8268a2b13f9068e0a786ed209a27f40d184a30b4a18b237bc1d503a239f2316c9b3140a164451145a5803a0f0a2c0d1591259136e1c6880089a70354137447ba2b2358a1e1c80f1e490ef606a849e8653413407289fc83470efc00e83c10931057620584171d5103f66a48004803b00740ae80fd13fa13647d685830e0a19e4546415d82ba03f40ac89fc82bb03f44fe815d034638742a289a4834703f44fe89e7095215144f0415d81fa3e044fe415581764a3a0a9c1711ddd03f6072801da09a27f400e8b0f02a600744d480fd1365054e826801d13fa269c1e083bf0946126c05d913b1532055c0a984ab14524ce453e415394424ce453b40fda09a27f400e84a3077e0f041de86eb0efa02ec4e28385251e15cc88a934701fa11f2015c0ff01f6018200ec1a302ba0f0c00e83c1077a00ac0a981550dee02bc05b84db23cd05562c2913d069a1fca0a9c15502ba054c1e186bf13fa26fc2cf893b109224c487b85a50b0200741e083bd0056134c2c58483065211ea2c0c9db13663484522415587861afc0aa89fd0b3e24c487b8a430b02162c50885a59f6e28120aaca430786007401581551fb23eac37b41a382ba054c1e186bf034616944fe8599105a162c4fe8581937e134e5028a4f19a9068e5219115000e134c0d1880d13fa167c49d88490b0229f451d868b14ed16064f3858114521a2c50a458186fe53744df44d3804a00741e083bd0056120c23d8fcd015d05761e1815d0ba6171435a86b70cf20f041de84d313fa44f42d5804d0c5a2a42269c3c302ba290c2e985c50d6e19e40a9859502be2a341e083bd021618b20a9c15702a505762e985c5135a1ada0a9c1530786174c2e28a4102ba209c2c086b682bb05741c6880302ba0f0c0a98a4113fa54041de8a17222a134c8b88709143d285e1e1815302ba2904529814f071a27f42cc90bb0ba617142eb802b0ad2162c35b8eb1146609fc1048a171e3e138429a938494670f0c35f85c5004a00740c990031cf228ca529c15d0786054c520867906de37044df8a4f940a1a2c4f34a41aa021bdc4fe8599143227b42cf8a0b126243dc508874b0fbe26fa37bc5a70ba6171435a83c1077a445424181a3000d057650283c302a6206c40788150b8a175c3bc85d30d6a27f43fb86bf02ba284434489be82bb000c2cf8a0b126a211437b87b10f5a423a0a9c3c30ba6171401283c1077a057440d880f0d6a29040a98a4f222a001c0d18fcd08f5293e4fe8587137e26cc4f39421142129061e185d30b8a1ad44fe86bf2a02296452781a394822a7c522868b152505761e186bf0346162497f867902ba27f4527ccd5140928ce66a8a3282bb293c2c492ff0ba636bc0ae85818b562a420d1c3c30ba617342e283bf077a1ad4529950114b23fcc4fe85810a7614e454491150cba16ac0d14a5987820ef46ad4a538786174c2e286b514a616042c38ff313f9294e529815d13f9294e1e19115004a0f041de8fcd2976134e2e985c50d6e4bfc7f94407891e1e321e1c3c314b22a643758e0714b2134c4fe85990786281435f85cd0b8a101c32e8fe6880f27f42cc84070b3e))) (q (ReplayFast.packedGroup 6 0x59c1b7823d01f90e2e09d838a945f1ac412249f1895a12dc54749e99b0e030488e49a181824f9a3bdc34702d6059c93a810b0ff603fc13d828d072617542e3849d08761acc404880d0b9e171c32f816902ce1dec04d8a2e8ef727042e785c70cbe05a450089b5139e278c50384ab033618e4813461786360e82294c323063a296a289c63914590bf640b8db68007283443a89cf0006144c17e89e90afa0dec0b681671862356c3a1875513920b8463c83711f56512c50042fd8f0a0dec1b181672862151c4e489f9062a0ab42bc839f11be230c17e879513e2163c09489af029a3ccc4ca944d096e2802289c0030a8628344f4857d000621d44e7837b02da059c28987430eaa27241708c7906e226ec29488111d462802294cdc304e626bc2a389f10c7e27e2289ca0d13d215f443a89cf0a262832001c875139e281c18e8a0d06f6000ca1e89e8800728345038875139e0d8c0b3800302823dac77889f911c215e487b94a1125a1d0c17289c88007000c5038a0d135e185c4e490110a5227e230bc003140e21d44e78a0d02ce0b943a190151f4627e2001c875139e281c18e85cf0bb227c43d487890006185c4d7400390ea273c503831d0b9e17643d489f10f12426c3bd816702da0b7c1b892351b1a000c7d58a010e1a41123bdc5c70bb21dec4e489a1212d3e8e18e837b0a523e8a80ac363294226444248ef0a02315e4801c363064642d44964ff9a28a00227f9c393061539fe09d8e7e9fcf04a4a574fd981fa275a738c58b1ce13f3687b93049f5b15e42cd4fa393d250f45064f99849e40527c8c7b924a20e9277dc579186139fe1cc91269b1b17542e38d8c994f0df47ce4a2d874249443dd461782523e8a178ca2d0c2e0bc47c8461785ee185c8084a2da08a185c7cc499b86d21a242588ca681fb0e3407e44d789ae492a07ec16b02da03f41b7899a81fb03f47d6864d02d2059c73f949f145939fe326801b005226d473f8e3f02ae02ba73fc16902ce084c73f4ac7958e39ba71fc16902ce3bec71f81c51ddd3eb60b5816d075e266e1ad81571f5903f6026912701fa266a7dbcfe12032071474b49a1941a1d34503499d8f8a0c2a4cdc36b133626840b3816902ae26740b88e7f9cde3f4c563c1c91f8d26860ab89a0933705a40b381e702ae266a07ec04d224e17542e38fb70d6a2b1c263801b0052039c057816902ce193407e8eef1df63c040e1c1c3136903f6326816902ce26d407e80ef1d1639bc0e18e7e9f6f0ebc8374fad8036008c01480af00c12c760b5816d06da2c7456a835a87170e2c1b7912682370db400d816b02ce00a4149811b16393eae506868913753e2e0b48167152d3e0618a83a49ed705444d74f179376025c4f14db3803600a4057810f2a1535e60ad89d694830c5c1908a668db309f436c487582d205b41c983088cef1e9c30745678d2620141a383510fe6159c33b4839945620e2415c7a30ffd15b60c081e688bb1b74403401d803a377c1c493d903fe0dac1ab93c10dd6288a221c56d0a4d00761c481ff06d6449c8858f6b003a110c1c4836b076600041c4836b07663dac11d82e50fca07fc95a85f7221611749ec8a23015a20ac3bc86b30b92314480285410d9120ae2fb838906d60ecc3f28f110f961acc80285c918a1117611d82e50bee290a138c2710e6209aa221cf6b07120dac1d9845d088608eca0e4443871211747b58875221607fc1d38db3088601146388157105511767b5838922160dac89381ff08ba00761d3818b008a0072415d1cf1e264d6222ecf6b071207fc1b592b527b20ecc11d82e50bee117405580ad0d3a288c52087310c3650fc93085ad1af111767b5823b05ca17dc22e83890d663c5c07d882b02b6024a415c15b156d11767b5838903fe0dac95a9127076620ac7fc86d30126117407d8ab69ed721d41c4910b03fe0dac88c823d03123dac54f80db26b121ae07b886b0b393dae1b581ff047a0e2494285fb256a449c53e845d00c6209a316c62d1ed607449d74f6b9cde3d160ea8fd29e27007c00a80b087e30fd41f84ea982520c643c4838322013a4e1bf93931a81081e10388cc9cf313244304e738966167a70ec577095a3c1a703c68d1ab537ee375845c9bf321ac07b4de7993e200a6e5c58f023136be256859e9b5b1e8c3ce85da9b0f16446a04d5b86c64df26a8c6bf09b5175e3ca875b0fae1ffa2e2c1ff0bae09ec13591250b8a08f222ac3c708a928c61b987f0935716144018c9f100925e63a6832312f11f5e37386e10bb508e620987d680a700dc0e2805314620692113c22704720d6a30bc2f305de406a178cf9905e23e2a306c0b31355178e2f19220879f1fc42b48803224e21ea01ec03d079d17862f08053039a23c430b860c9a9300e4209805326a516c603e80e90b61287e2e482b50b9616fc50f449586ea125452b87f30d36176a64fc6230fe619bc4674c6d809e00cc6c34c6b88821b8424e4c6781ba1ea200ec01d1bcd072e00e81ca98cb00747394229803a08a2587c01d193d06ee00e81ba953f00749e44a9d803a469a54cc01d18d92a4e00e92989523007498d4a8d803a5562282c01d0a092a2600e923c94fb00749184a77803a5252539c01d286929be00e910491ab007446a4a59803a4fc2529c01d296d293e00e949690e300744384a45803a4e72521c01d2859) (q (ReplayFast.packedGroup 6 0x10b20e1c0c7038626ec3bd858b1cf213248c9802901fe1fa489392211012495421641c39376031c3bd878700520a8406a81c28f0f02ac3c349bba20204c4063829713691dee1d89101018e203401481310ef627e40a689e3135f15dc4eb89bb140212ac78389ae8ef71dec063816b02ce0dd493a477b818e17542e386b7051a26d21c5c321064e2992098c0c701fe00a41c581c1076204c40e182a082630e2c06380290762273c0b5816d0ef604c488049cf82d2059c6ca49c182d2059c1d6cee3204a3fb40e28ea68717171c01481c10b9e059c0b4838b04e902de0b48a0c805300a408280c6805300a46bc8a251436031c26a816902ce0eb413a8e790e162342014c029018e0a5400d80b7051227046bc8a251436031c26a828902d2059c1d682751cb61c2c4e78a7b038a073c8124d798e3e059c5128169013529ee0b481671e8e3f44384824f14a128e62bf8d5a944b031c14d89b4943703fc0634a0da06a40b477f821308a228fa4e7c16902ce40dc80781c51db1265672682131dad1c260028ef908a240321d6c16902ce411213ac709144a3f440e69008818f3734063828721a5070e0b4816b072e09d2063ca0d21c6265485b8a7b018e37340e1827704fe28e450d85911de9070e063859502be05a40b383b1075a273c6bc8de1038637aa53dcdcd29da29ea306c579096e1a2487c40c7a176031c3064d798762382484b40c7818e000c6bc4e5b82d2059c5128e891cb61c2c1278ed89b9b26544e090e30bb2171c2ea85cf00f2434c1d883a9075a373406089ae9b9b3734893510586d21e0a880c00313ad28360638a0ca1c704ec84b90d3a16e275a85dd0b70762275a85bc0c7000542d636d9334a1371d34618509787520eb48934ef5896e3bd2845c57922b238da835d07d21161044842504d8af2356a822c715013509be0c194aa818f031c4ca41a9835203841374a8990420dbc54450278b161fd2009c05700fa004a80dc4bb1c35042608881088f231e4415e830c89d713ac773501984fa449280bc5f10bde1fb280acb3d1c6e2cca2e2c78108fd09ae1c781ff04d606cc1ba85c513fa04f4a1745c586ea0e3c0ff8ddf232217127f3d3ef0b353eee1918a069f6b0754871439586be0e52731c35f1cc5269e09d89a69ed70e049e344d78b0e135a7b2c3831fcd3d6609d94549a0307546804eb988223ae26d9c38f1b65277614a89dc8f0f0dd43c345679016159a791c70120d511761cb845c9acb0dcc6b24e538b16394a519c35114653c5e40994289cff1a7490d42cb86ca0b2a106c21304190bd61c082f485db239c1764d1587023452181c13d06050e5618a83949cc70deca8b49a7898e269a71fc3972871379e1be932a961f29bc587402d86ae00b2628c34f18a1303e1178c0e9b670a048a9474586ca1d12546c3931519364619995129b1b025c99d4c8586d24e8a125c3810495311e2f78c4682930dd40a44a4f8726293a42ec81110b92d3626484bb244204fc09e83fd015200bc1ed9170907b20f41038dac969710ec264849c963b0dbc1c68a8694db12cc25b8c84948329045a7852f14d92a1e4078de7078529b62ba8b4c948315dc5208b4a84d320241344a418aea2d344658a410d4a232c063880b1525290646580c70ae629041b78e5316a612dc2cf892f21e2361c74a8b41168a203c3f887f30ec21a6453e88389483150c4658573148231c4358877514da2d545a18e77168d29b625184b3096e46246424a4196a6284459f8d21168d28be1c6881504e5281e791859a935720344d549f186ea1ac486949dd81564fa24e7c16b02da0e341ad49c980763ed47dd49bb86c226ea43ac5ed1a9103f658e80fc84670dfc1198e9485b30c5415682d88f0f05ac0b38a2e8db30dd436c466181823112063c0c706ea19841c6880f068a449c8e889b48cc3031c1ba8e7f13b911e6a1b9064818f039c00d8029015e031a1c5c65f0a921982133c3611d25031e1c589d70716039c1338479018e4d8c43a8787224e0d744e483a311ce24744dc8a00939305a40b6837b1b7a273a3c3c39908f1099ea93826688f327741c5c36f1b1a0ea41d8912723a20e2c13f89b4871736341d483b106de449c13380e71b1a390c151838b0f0e0dbc2c587f11b2210b426185cf26b5099e07385d50b8e11e413383b106de0e2c1d491270ad24bfc35b871b050e1e1c6c8426781ce277473f8f1706e60e644e4887508f205a40b5842d04ce27c407a80bb140e09d41524a0790161c2c40249f193e212b42598659150d277606393e4939311e406380e705520a7c7ac815e90eb031c4fc426793c6272443388e5018e26ec133887513f1099e073816902da057c4eb8dbd04ce273a43ac3b106de0e2c89f89af138214a62c88e628997290452e831b14b511e63268f171c7e26d2063cd7901ce16b46d98479248a132c78a8f1712b20dcc2a385850b8e176435284d908fe031c3f644cb8a8e21d426583731a75132e2948a6d062a299223cc0e70b5a36cc2a385cf0b8e05ac0b3815108f20dd4087823d202a26d413b87871402281c7b589c113c603042578f63099619744ee86371ec940562d6847906ea05ac0b380e71b66091433c823d073605b40e08103054e3eae1cb835a88f3039c1cd85470b9e171c0b481671f560a94326865f08f13eae2d691569f4718dc5164d8d82d6) (ReplayFast.packedGroup 6 0x29661b08f9c94a70eec1dc8139122929461af8361139628f44de434187760ee42cd8341125e0ce419b8924949f15e47fc892c948b29147734a4d8e8631c21a0c3bb0772281c19f83411229291627685b0947f162446a4a258dba552a17fc19b05fd282e4069156876b0ed4505410986de1a640844563887a03f21dac54513be05444d8856313ca16b429e8545076a28940a080e7120b10ec262858322ae42d4a01807722ee37a41f343b594062894482837f076a23941d283a3063a0d741b189d11402283a1dac4b5120a18dc1da83b71212106251ec77518e100ae25d88cf01a200aa51cc57d1ab528ae21d84d90b061a94411952700821fb450cc04721fd246e7008ffd1355243600a83e48ac7151c50485ad0ac64c4c4e18a19248a26f41b0837d0a8a277c1da83bb076e0ee429e89eb0af605644cb84a9012e115c4868911120e246c424841909f61ecc1cf4a198a8e14f44f58a091432283a2b1c56314050f8e1f183e1002a3202514c3e1110217f43f649058a8e28222b1ca29088a04e42a283b507760edc1dc89df094e14f4299854713d627cc504857b0b26158c31b8a0f0832203448289251c621a3c70a4a2982a226c243ac353069a21d22b1c57d0ac509ae13d826a944b05644cb4a218d0e356a50fc74b1861286e1fa89f294330ed41dd874b0afa46ac6cb488b87760edc094851b1246222c74a4a178f120e0c0948dd2941b0e4c1954a0b82b62762502c0bb0dd63802500c39310e9158e1da83bb07721f4c3a5900b0ac527f61b591ba84730ad4a678239065527e69fb85d893eb423476981c92061278e0ff8349057608fc80c8045005d276e80a8b2893af0ad4a8249cf87024b8a123c38f048d27260328c7491b7236c68c8d7d0eaa362a4e0c5df1f6926ee68e884c88d311a444049b5871e09fc12349af886a12824d6c6db09aa0a54353872a92030e341b7858b120126ae262877c865b0cb42d9849e89b7205426d499d8d0e28e2337c4c50a290476337811c932b46f40bd49538c3a1f1432e400380062a22135c00304d524060018a8691ab000c58e483d800620f2467c003169920e600188388faf000c3eb48a9800636b243dc003193d125600184948baf000c2eb4875800626aa438c003143d217600189008153000c05443bf80060efa0e5c003039521560018c648ff7000c58741bb800606ea131c00304c51f2e0018a9c8f0f000c54c477b80062a4a384c00311511b4e0018a908d0b000c54645058006141233ec00314f919360018a768bdb000c53945e7800629ba2edc00311a917660018a588bab000c52945cf8006293a2e3c00310e116c60018a448a73000c42e44cb800628aa216c0030cf90fa60018a288717000c43d430b80062882167c0030da508e60018a188453000c42a41d38006285a0b6c003141505ae0018a0482d3000c4fe4167800627d2098c00312a5046e00189da8213000c46740fd8006176a017c003005d006e1cb83930371000e07e811b003604241b980028037006c7c581308213046c1a380fd0736006c0b4813102ce4984084816d064e0c84265899d14c9046e0b3816d05be03f400d813102360e2c7c5411b8236042440e800301f9046e08480fd003605a4098816724c207042e785c702da197c7c587c50f960c8418d82e1061e296a07ec11b02ae03f400d81690262059c930810914ba08a43e58131003605a40b38f8b1f6e0b3c56340fd9a76006c0b4813102ce49840e085cf0b8e05ac2ec8347069a03f411c83730616198c53f8f8b063e299c2a08f1f03a63eda185c01b02d204c40b392610fa2042211cc347003603f40b4813102ce4984084816d14ba08a43e2830b09963e2a114c01b026229fc1928f8a82370424114801b02d204c40b392610382173c2e389d702361f4432f422980363f620e9ca7f15061d2c53c41c582e2376a0e1c58b279504264e08130807f00fc0844131803619344da40c78f2a48d205bc0011b6d00a68038029205e0714766402983a6071c743402386a6201200dc0c70baa171c01481310386042c08280ff085a0a5c14682810036008c3bd86b68047031c073816902ce11fc2f680b7151e29d451f8a5106c20df41d188df116a08a481a8023201908a60fa86850de2094c11482131cfa35247fb42299df2393443a8f18816f11fc0b38709016e008c228844d1e31008e7b48ed71e4242e402c8238803708a400d85c700460f941f485390052031c216828d052e27e40a689ae88473c548438451212508a64f18023818e10b4082810b004621842c580c7052e4402011c0c7085a171c08580ff0efa070c2e7801b0046108c1f38229080236ac25d442388461df2114c0c7085a0a3433c843b088a08a4140829701fe042c0988a4d147a29c424e81f51bce0df41b083a30d7e00cc46f88b50b62095a114c0c701fe041408581c3005217542e785c70036008c2ec84030bce08a41f385871cf21df420084bb06a6389c6d58803082e084471745e7818e10b414680ff020a042c0e181310052039c2ea85c70bce3b143bdc9ad2325179e2ea85c702ce1adc2f6877b21723d7c7fb8f190bce084c228807d13911dee0b384131cfa39344ca844f147d17b678e80051ec642b486a807d0bda084c7fa89c8885b04c44da41c38762031c08280c70ef6132421d81c30ff6286c24e44238846)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc5417a92c293b32f8441f8aff14de2ad41b18a8d0746237c8788b351c3a16444ec8c371b0e33a2537cb1d06c629bc1d14b1d86fa2df257fc83f156a2df45f18a111f051e2e77384ed07321e2a3bcc6af0ef120fe57f8bb31e7a20fa507cab5016a25ac785483f97c220fc55a814f163a164459a483fa8ca2ad40a7801d169a15e459a883f141d2d3625b8be2925320ec4944b1d97c63bd45b34b0f872e2a0257fcbb3029e2f845be8579156a350c59a423986e204ec15a839126de08e2563c639064a1ef254ec1d529e5098e2c3862302760e6421d86e104c60f64a9e9206953305fca2f81ec8f8b1f1432887d724692a4e1b489f292d72f3404b8b66909716444258d86924f12dca0c49038afa240a3acc3d3240d004e3ac896b124d00360068012906b003441a45bd801a16f2417c00d105d24a600689289523003492e4927801a249a418c00d106120ee006883a906700344194a8f86c603049ed4a8d86fe0df46094a898a023b9a543c6370f752a0e4aa92a122ed246e00a8077123529fe149948094fb0e4c53dc8172821218e06080f510c62194878890b2066350253cc6a91ba929d687b87d3120629d48cf4a7786c60df41ce88e10fa63a8c34481f51c4629d62aa82ca94e70df40fa911f1bfd29c6265923494df0e642bc88e121ee51345408a0e94cf0ab487446ef8f6a1bbc8ce4a5da56a319a52ac8b504a9283e5078be494a712dc2568d7094a30d9c320482990520a4c52a4a1b817642d24f0c81113c1283e4968b909413069c70249e38616278a39bc80914ae176a286c58b18e210ec35885710e6e4fec430850d0bfa460c00c84f494071afc4fdc4b128fd176e401878f0bb52106420892c93e741b48a2811893d70df479949e58d4e04ec638858b2a4e10ec26380411f6617f428680ad0bce1fec1f383f70a29195632a8c74892b264c24a49e1a3f61b6c3c7899306161fec325872493bf062c17049d99b9242d24e8c35f0f05272e2bb878293872094a8a49bd9f0e057a00ec279003926de40590dc936326c491a42f185d6512417849b1892e1e324cbc3930f4e04b24b9c5fd07c125c62c4811b0fd9175e2eb92fb0fad1a4e42f8dbb06e61dac2b2869f0d260f3c1c5834f0e821ffc36a81d29247022c33c8e7891af0dbc40787f0919f202c9489410911710ec8f5487d87261e7c403487b89de4e1a436c6ad0fad1f2e4028023068e10b42b886718ce21fca274c6cf0acd0ed691a84e9076a1e3222ec7a708b91e2e1ed85d88ed30fd421d84c3093116ee41680b28b6f130c9d042d9a22e0b6228dc7f710f50eee14d9324877321b429343418f4e0d04a6943b78daa20aa1dac4970a4d0d062488526867f0e643d3832a825b200c40386db1059034e4b992ce801b00344f983b513f60eec1db83b901a626c409c8591067e27641c6812d0682283c4078803122a148c70f4341867e276409683b513f6034c4d8859114b90cfe1da89fb01a626c42c8800d13e60cfc501851b141e202c7c289d1263e504436d8a09068e159c415831d1cae1f2c26683408a37164446b433f81a626c41bf83b513f6164400689f3067e167c497893b21e221240a38d21017626f428d89971a8228544e1931d072e1bac8b38a09064e26da28dc0d313620ed44fd837f0b2200344f983a30672294c2bb857513ca233c4f5433f81a626c400689f3076a27ec25584b113ca277c1f880bb267215d429589ea81a700344f983b513f6053c4ec851b09460cfc50184b7095612c44cb89e513be034c50d877c867f0e641da89fb067e4c7ca368a8111c228245078fcd1395146e0a789d9073200344f983b513f6167c497893b116a21243c680bb01c6270c1d28f0d0d7e534c40389d10f2a0c74504433fa63e51b4a298a09141e27441b18ef0801b0cfc4ec800d029e26c2006c139067e276400683b513f6163c1dd83b70772166c48a892f0fa6247c5078b09101e1e1419f8d7f13b10cfe1da89fb0b1e0cfc44589d1001a0e4c52e8a0f07760edc529859b068224bc48f8b090f0a0cac18789cb06460c8450489b7101206b40d78aff1c3d0cfe4d8800d076a27ec19f8a0f0732163c1dd83b70682166c497891f1612146c3c282f31b862744404832b14120c8c4e5400d801a265c1da89fb07760edc2dd8b09124621243c585b70ed227622ddc3b513f615d44f589e10b76150c50445bb8b6e27640068997076a27ec2bc8a0f0aea27ac3c489d11aca272c19185bb0f1705344d845bb876a27ec2db89d90aee15d450189eb13ca15e45078a5126aa239c48e859f096215044ef45b7801a055c4cb400d801a2764096c3b513f615e450780118ae62352006c3b513f60edc1dd8a67123e2c242c7851b13c2280c4dc893b10921da42ba89eb0af2283c2dd8011001a16dc50a82f313a235944e5812d064621f44b8878a93c31e141da89fb0af2283c2ba89eb0aee27946168a090f12395c738880b13a20d241a3834b0ee21d8440083131e922782533c3b513f615e4507857513d615dc4f288df125e26e450186a5185a53f450490f313951da61da89fb0aea27ac2bb89e50af2283c528858f11160dfc4e88d65139654d4504876918e253744de4a65901647ea19fc58f067d29763e98a52867f0d8c2bc87d307760ee448a833f1f39235e09c83b907761f4c2bc88d712623eb252dc4b71cbd) (q (ReplayFast.packedGroup 6 0x421485e90d720523efc763861100de01aa118c4cd046212cc2cf8931126624ec87b8843109211b43bf8b9911d345cc5f9477f86c63e0c8368e37199d11b65ef94471f062c14677423199f6443466983a111c243dc5e494471a16357c71b8d10822712b4425405f8a5e14d42ca815f046214dc08983d11bfa017c0878aaf08da2384498859f09622bd45908aeb160e18161be8e5088db43dc55f8a9d1579017e0a082310b2a2c3402f85231b8508c62ca823102bd0fb65548751157508c62ca8537105a0fb4118846c87db14dc2ca882d02262c34270859f155e0fb43c283dc87db0dd491a89b10dce149c2b284ef0fae327c3fa86c90bfa1f221eec93310862acc5568aa922e62aea089c5950226057a118c0ad08760dd43588c710b1644e48ef83dd048a1dfc1ac8fb2822714dc1f685950a6a08c4236810f0d7a067c6848dc30f0a14844748113080f101c05c41138efa145486c90871ef63b2c86085b10c46270408990d10576250c67d8409215911b621d882d0732162c68185d8846314d429b82310f0a04ec1f6843b0a4215c42b9858b11d21af42ca882d015a3424302846d1a0e123c05c46058a2a188c30248e9896612dc6b48d671a1e25e469e4605815a43648438f7b1d96430483289c1181e43444a1804a8463165429b83ed1a12149c2778231268231c44168dc287db14d42ca8b0d0b3e24d4433815f0a6a138429b81411a12017c41688e90f1a0dd48e785b109e2044c15f852706aa1e8c3fb8c9f28e643ac3fa82450bfe03f202fc53509c214dc2888fc12182017c7bd8ecb022204bc8fe88ff07e60fb4302860b081243444a190ac91d300546fe85370a6a20b43c68375017623a43fb87a70f3a1e8ca3990eb22d2327c07e87f5031a4d6c09881ed0f9216cc67d903a91d30dd491a85270dc21b9c2b284ef01fa327c0c687f50bfa23a40254d098a4626c2118c565151a02b468393fb04623422683cdfd1a0e052a684ce7f07ba03f2683c34706a2090c1228181054d340e09e94de99fb10ec24c8de90fad283e25684b717a1029650780a5005d324e0ff8faa99230dfc7284a9d953a2bcca2348a38b22228a58ecc5b17fe324c7798c90963303a478d4b15896e34fa1d3c17f051e0e9a582c92d06c61d2c7788cfc95e3260c8c64ac5958a341c6ac87551a952b168f68d090e96340a561c4b7095a351a560c4ab1e0d2afe5828b0b1c6e2bc254ecaf71c6e2c62547cac1157e2b0c6cb8ac4951b1abc34e80fc941f283c0174a83953a27d2537d3b127c213bc2934a539bf2167a173c18905cd1f267618eb90f9242723cccecb0f323d8a507c9ed22d505e6259817893df13bc3a049ab863a28524b5c6a72031249e1af8fba923749cc98381a2914314d427043298f4e0ca243ac6dd26f1218e58a84ab1641136626c8c37012a0a4c50944d9903e455c4118595103e2ad461b810f09b233a459a884b16f9208e0a78094903f30dc40780948ecf174c8d6466182fe446412087e5271913664938a531b0102be31b83f6812b30dc3308585012a491441180af0d4a1fb426c935f114217b4a609206815f30dc3308095248a02d44118ab509a215144b58bcd178212a478e40958cc202543b38c370876161443a880d22ae15c408785450a7a246c54180af23ca349c01385b513550fde3a887bc82930fdc7304095986e19845058be3179a30dc330880d103e05245d98a8d156a12bc61b86610b0a2f94431837502ce27bc5be8b350fe62e8c0608679063a025240fc767176630dc330881f156a20342c28f17092a0a9405a896b1b6a2cd45be8b1d17222d9c5378ba2829330dc33085850292218e1528a0e812b4f9c1d2854d11be239443190f110ce211404780950286047c5474d3b804210023b3c1510cc117b621d8fb30bd9159e36d941123f6264c2b383470f1e0e2c0e987669823295c1c5466182be1984a368c3688cb0e2c23248f7856a3d648e0839111ee36f2330c66117c12d361cc813b0a1a3b9c05684ed0bb12c761af8b9094b705cc0ba89288cc34e9c55a8b4d17c62ecc3308ab516ce2df4488c37d14b519865d98ab5186e24446088d3b0d622df459a86610b2203042ba93e717ae53f458e4d3b99d219865be8661166930466088be49a3b002c41a4c1186ea26e41cc893b10920e9458e831d1746304419582b50406533c2654911986e1cdc1cc815e916705fc2e945599012125222dc361096e15dc04b868b1a7638442ac845b122221244598d1c9a770d84498893b1156212468ec21b067a537210dc0970d16086a674c5771799327e356869b01f93206056850c8c6b18d434186fe98cf0c1c39e94e898cb195c408899323f61b6c3c7830b0e4d30de41f8be6985b1a2c37d4a8f81ee1bfc91f800b0c6e20d24eccd8721e224bc2c885771fd520fe41f815b107e27640a88bb3262a2a3c375860f0cde380403286290a8a1002547cbe3166a2f341bf899c94f71bf4a0387b693b32ecc4ec883f0a8e2df45f2837d14f60e4c5d1831d287a14f45eb49d9907e2ecc5f1854713b20d8c55a8151151a0e8c47088e521ee219c2c18b7d17ca2cd46cb80c1151e131421d8bd70cf212049d0808b178212d407a49d982a22a344ce8bcc907f27641cd883e93b327640af4c138c9e49fa58ecb9106462f924eccdfd13b12bfe6e78797262d29be0fa80c106fa) (ReplayFast.packedGroup 6 0x38fa0d5c1ff0cce19d40d58d070b8d06ce375802681b706cc3d7806d06b50326013867700be009c47a827901920db46498819003a07fc30786eb01b6440c29a80190b5e02c4677852321d622a247ac05f1bf6009a0bcc27903fe0db40bc40c9809a0324447c67912f51ebe15e81b513c5110e3a88c40814b35b42218fc9014a33ec58e888f109631643d78c62911f2ff460387af8d0e4172052c57714822ff2013c53500be203c02f80a50f5e123c25180271a0214dc40c94d3034619942d78c550f0a1e743d189c1229e2a34465814f0e0e110c03c859f126224cc87b88430f6a1d0c297946917fd1ebe02f880f004e029423a853700be20643328d010f5e453c53647af804e029423a853700be20643328d01029e223c465870700f2416a23ac98311e9029602f881901490ca65208b22814b009c29b866500be34044078a63094616bc62d852f014a067c8a78c552962167c49890f713b6212c3d740a58a5e128c1b688cb0b3e24c487b8bff06522b3462a806908ea523453782b9164101a605680690149298e01385370cca34045318b0d14da343c3be4a63804e14dc3328d0120b640ec53181d51d21298e680805f2076009c29b866520b6203c4658c5b08861ec4381852320c51c1e62b884b17f511d6291848b0345110e630884b180901e6627884b18c218dc62f4027804e017c1d5828b0a6e0db469f814f00f21aa4a3c80651a161c1c11840798a6a01e469e8087a3aa021a03cc083001e01e42218475037e2afc6854079801e123c041807914c6018c2d44a638f7e333c8ea8fb10b964464531407983de40140df80789a7f14d402f859506da14dc1458027029e2064a4e84e1010e003a69ec0631a1637142364087a9a634b43708355057a33bc342400f8106021c0318d0b0c5e003c23640878106333c04386270c5d2afe30e846c8f5f1ebc5c140278a5e009a541c28b002a060466785a50c42079a2d4d48908d9009e2d483f1004e16a402f828b0a6e0db439fcd2d0e7e0d5433a40278b520fc42d48027098e16a401384a300be0eac1458537010652340a5880f0a6e1fdc2cf893121ee24bc878852709de017c145819f0fae147c6238abf13b6212c3d7cb85125a2dc23d0c35504060c343d080fc8b5314d402f8027103216ba013c05f051614dc01385351b7e02b439f85a88c070c3c301830c8e7f534c696862f0c070aec0d680a48b53017c40c805f051614dc29a80830e0515b60bf87668a3f0eac145836d0b4a07bc802818312d227040d884431505020e7b7873e804f017c1d5828b06da165429a8dbf004e15b4412851f1eaa020a0f0c30f061a0784848408380be20941458dbf232e14dc2ca9541200a02c435e80830c05147e28f85230f5e0c34aa0818106aa1c4411f456d80be0a2c6df80271a22017c1458dbf004e14d41d5853706da148c39f83fb061a0d542b6865d0b524aaa2b6c05f051636fc28f85952a82203c3d740278a6a017c14585370b2a34f4412856d1eaa3c4c14581ef004e172c8b4456d8a3e3dbc2b687ae9a7b3c4c1458ccf0b96009c30e861b0345009e1d5828b06da55042d29005239a02c4112802714c5344624d910f06811c0e24f910f0fee149a301c49d1a221c0c38381830c05344624e87af09de179a667d16908d91cfe236861f03dd11b60f7846d03cd18be0f781e70bea469203cc52709de1cfc669936f1f9607ac317818300f113c627889ed19a51ebe2c680b1239a1eba0bccfcf02f208fa541cccf0a4d27d62618a8d274107364fa8a831d4e07348124d0f9b42453a685c06303dd341e6ae80fc98b7053c02f49ef848208f4546835513dd31567b792fd24e6523a5ffcc5510962ffc5fb8e37180d315662d8c631c6e3152680c3b100bd33ee62f884b180533be12185fb0479334e39f835a999f13bc39f936f01f9323625b84ad191920ae27488a901fa1b543ff449586ce2eea139c273069e27143ca84948baf1b9c415449594ae175c24a4a9d8b2a4e9a450c7b505e61ef2429c37b06fa2b8a3bccc9f1b7504be1018f4880bf16540af805f025e14bc29b8778825f14bc097859502be02dc02f418986e246ba097c595114214dc2ca815f02822a7402f85110a6a2c3444f81891d96421c7bd8fc1215a014401c8111025e47f44298d0100e243440e086648313057c4168399159a17640c493d30ba61dcc32687e526ee22a491a49c18fee27024abc3710db60004540882b0ffe0d3c3ce87fb0316255a54ec52f15392c8637387d7160f2a349324b05a80e095257ac31d17552a762ca815f153a14dc02f87798f1a036406f8371159a00bc0c480ad27a60b7c89982b90d621de254ec595153a057a55fcb831b0e2cea54ec535118a017c566878d017616c40c4933d0116227c0254a858b1606ea4e0ce7f115125e64dc8e73178919c633e883c885b19c421649438f4e0c3a47fc50b214d1dfe2bc8bba8a4b15d45d8452187b602b423f448986321ee2236c5f50cb90f764048a84846310ec263849880d741947ab80ed1d31017e297919900be01ac26386db0a2a148c91a406b8b2a01ac0af4179808a473a035c06b28da017a035c59502be017c29b86db246a1e1429a806b155e0f742cf84a5156101ae2ca858d0a6e04ec3c6805f0db648d4292878528a6458ca2486bd0a2214842b8848904622b145d681791ef2))) (q (ReplayFast.packedGroup 6 0x7d41b1837d110643c444488ab21ee20dc46f82ed2a12459471582b101b6031406180990bd620ec18d889502f5112e22588d897ff0db44e149e189aa27824d9c37d062a0ab44d980da8ee315fc3b84bfd8502371a228c6f908a244825fdc3750d5a09ba590c74d064a410a3b8c37d1c0d0036090800c86270e4c403914706251d863b087710d0906c63cf84cb03a606c253fc36d14fd2c760b8939695830d845604b1586ea0ad49b781ae888f111c46c4af1871a09fc504913e957f0354541c2810fc5087e10f85d2879f0dc4404876b1b76295c34d83ce94df03fc3c64623901644dc2748dc30172188c0b541af856a0e4c0d74a6d82fe0dc41c982b502764dbc0c584cb246a2bc43c641af9e5205ac3d281af231929ae35687e50d361b4c531d2270d09268e10289a2948310d448a4a0783fe36ca4fecd910e9d260633c898093eb12c42cf49ef8aea281a4f1c36116c52706410893e935b17e42fe8eb093470e3c8dd49879556025c5ae496b8956167a4b4c82f1099254e065891b819e00ba47ac0990019223e6908b5a90e30d845924863908a48fa42ac4ab277908b606a822c84d7035413543f58d1612ac1fa88b125a50fd62bb891d11ba4b82042c3f5010a43ac92447bf8f7e24e2415c4b71f92358a3dfc87909991ebe82f8f991e9d1e863ad80fc831b05a464f82430482080c4f6818d01f91e2e0b593868e7f2f442588bbc8e6310ec4fa4707962a218a084c58b021102b640580ac868315ac1a0470390123042364c13b0f151a4e1b892ba8ceb0a3c6324387870e27f2317c80b135912561af84948c5b0dd44b545679016159a26cc00f09b1180e40486928bc30e3c43843cf90120f3a106c7d304190bb61b082ec8b5f0dfc9f6432f881a47e20e8c1d1065d16a62c488548b4b0d843c145278af2149a236c80b09d211b2293c363140d11b61b9846d02d615943f7869f03a622a49c3451f86c62f52278c35f140d11b61b9816b0fe111862bb8b78876b0fd42678d10875b02ec24f8f6f1f32417a0f0c37d03c10eae49d830790922b2a13ac687209909ce69492cf195d08b62679400844f202413941e18d1a41320e6cd4d177506c61b987730fdd05e631b83c7083904ce0b587ee81b70d844c340d386c6034a056d1fb0f3a20aa02fc6c5092a329200ec4150bc1003e02f836d001e09e41c4801d076502960ff80da803b017c40c800f0cee017c007801d1bf60e2413c836d0dd616ba00ec05f001e203c2ca801c810f334c2b8401d803a09e40ff836d22b61bac30781790f3a19e40268c930582551429a8cef09c21acc29190ea81071e9c1da4027809a223c6ef400f80be3cf4297808300be0e34517800f004e0eb45514083801e020c29b8da100be16540a79243004e2a8c29a8aaf0cca18b43008c88810714d402f85370b2a053c921800f004e19944d1400f80be003c3d7406991a2143a007c535001e017c041814f05160db40348063010d020e007805f05160db41d580a501062a0c0348063037e333c0998621200a13c4293406987560a2c03440a5945e017a007c00f07e2003c02f80a503620a2c1b68387035e02b43cd873e815b180c056818103e21b244f741b180be0eac0528f6f001e0a2c0138a2f101e51244b4851f03621974623852f15422abc2c88ab909622aa455e908b15650296007805f051607bc05283fb0c365232052c1ef0fa211b2034c1ef145e16a2007c05f05160db462d800f070e01a405280631f9651e48ea827500da33bc8c8873129a502960f3818329a621dc3eb40698a6a003c03481af00be0294145836d070e28bc3d3865d0bde0782052c00f00d206b40d7805f05160db41c385a5030601b43d0822d060e1412034c05f0516003c0f381ef030601a414581ef03ce060c21894010fee21dc282406992a60c3a007cc5b00be0a2c1b680690f7e003c0318fcb28f2475413a916900da44642e582c10756089a007c05f051607bc29a8c5b00d2017c145859509c21f4400740698a6a017c2ca84e100d23dbc3814069851607bc3e8862f0ce9009e013806914d6017a034c02700be52cc0344079837249cc310872680d314d4034853711ea199402f836d004e01e468692fd014a073453640a5a0ca123c792406980f223d401380a500be0db476d806b08c211bc6868c551a0601a21d6cf85123607347a083ac80f314d429b8027014a043c47a805f0526053c297838d100a1afc0cf80791f0a246c33281cc80f329b43838cfb00f21bf4736859e91eb017c01387af86da0a2c7a5467589c2020c24f40a580be02940138f248ccf1bdc76942759f62475411e40a580be02940138f5a845b0e1c8c841b39cf61672052c05f03660a4c14580270a6e0e347c2880312361b844548275045a551433383ad0149199e7c2838d06da2354a49856923a509d602f838d05260a2c013853706da09d47a085ef048909d6013805f05160db413a818d0316065429b805f0526009c7c2828b12360734052427580be0db412286ad0a6e017c14980271f0a0a2c48d82748367017c01383510516032410f8223036509d613a80a48367009c401805f029e0a4c14580270a6e0db42ca83ad191a0ca405287ef241614d4270870700f24342052c14f191a14bc05240c99f0a3152013c05f004e03246fd838904f20db40d985af904e39fc0ff81ab29a6) (q (ReplayFast.packedGroup 6 0x1a6e28d88028d074014101876311dd19ee006862f08b119b61a7866186aa0ae413846519a5604a46b04459801a503c22c45b382e231ca2acc14d166d11660068b7f16d2297c95e84588a27202c26a91fb2446234424f86290f9511b614d939e815b202c26a86db015a3a0434f87ee88b3202c0a684591726180c7d783b7166e2e945f58bd91eca2f8222cc14d085b2cdc0fa836110162e940f4831517c2036c46f817d0176135436d941123f6175c24e802311a20d1c21643b790160edc23641b189d2202c8fb87a5036111461b1831514ea38d2006c00d179d08b635f822c889f0dd4959444b8ca2060c0f8443786ea07fc11f9125072e4f640c58a230dd21b8c521856903750fee4048436879f0ad41ba87a5099605ac4ef432d8b121fd43b0826584064502113c3931179080646d931083fb346462d8c6883b71f041918c96820f0e4c1468b15020e380a0ecc41900aa06320d7c4a708b1063641991da82fb43c4132412786ea0f3c3b59240820f0a340d7400d976a05340068b3717d22fb41bf8e0f144100360068bb481930dd4146856c80ff1b8432687d7115221ea01ec201258d009612d802e801b00340be8ba5004a4ae41138b7f17d60c7401e81fd019251ec5a8403d974a00941138beb25722dfc18e83a511c6210c1ba807f0dce1e8c1fd880706a200f45c9818d18aa2d44196944e807b0fec2978bd901ce00f40e0828d058616fc5f58bd929364d043a8904f20ae41cc74b83c7238d01fe5f48ba5004a089c5f592b916fe0c741d288e5108a229c46f88c3116a082c4fb814d166e4bcc073844b17262b34083844f0d7e193443d87d7193e062c2288b510c72066c0ed81d904a6095401b834300fe049c17c4451851a369a227c22717d64ae45bf8ba517d2201c1a8818d18aa2d4431c819b03b205bca2792b906ea042c2d9810518d6488c122878b193d06361a8834f051a367a083cb93044e2fac95c8b7f063a0e944728845114e237c461820b13ee039c3c287f70f3a041c5a8863903360bfc7b581db03b2030c01b8126820f327c1ba828d1ea606340839330889714bc1138beb174a0c741d288e310862f643a88e6302de00f414693230f7900f65f58751174a2fa47578b50804b2fa40128b6906c249e477888e5108a00f20bec17d17690d060d682bd031905f60a68b3717d20dfc7c288090a5e534ca58834117d62f643738b9306be0c8c3a883a311ca238c422884302fa112c97c8b5088970dd43d38f85051a37bc8218d2d061e1f9c7d982bb035a06320becbe9004a00f696e853517850036006803d176a05340be443794ae0dd44c987370ab20d3c21b894b0f421fba21bc5650d36327c3f587030e810f5e419884f26b907f6146904682fb4bcc59b8be1174a455c5bf81e917263ebc5ec8f6517d6264c3b5893f1b76159433c817d16d21de434d878f0f1505f60f48b931d2a220c455812903ea45940b78c7910061e14a56403d801a50a45da800d17d6455c2e783930b8616fc401803d193e1e141ba94930fde2e4c3a1817586463e42006c809176a00340a68098824f047c0928833105e213c446807302fa1a0c96e40d7886e1b0433d81fd0cd9026659b8be117d62e942c9831d02521e246b983330b5d0036006809917d62ed4093839317d22d441e083270c72238c42187bd01ae05d45ec4127829a070414681af06ea4ae459b8be913ee2f845bf859317260d7c19183d70b5e4f9c7458f0117b2049c09080bb0186041c2c4903b18d6129c3b088350fea00dc11d8fd2835f06bc15a82031b3d0f5e2bd837f06be0c8c3a883a31be23c0447088e7020e2464223903a8133003495c809885a70c9c63440d78b120dd41c98541192a1ef406b8743100e489c43687f481330e4c5da8be917c22fac5bf837d05a602645ec42d3829a2cdc2c9837d13ee0e4c6b2858917260d7c19183a30b5e4f9c47288e3024e0484422884305a62d4431c80d7100e1afc22840d786ea1e1436980d685a701f40e0828d1d1600cc4b48c6c8133053459b859309ca02645a883c1064e18e447188430f7a05d63dd87510f0a0cac5c940998af6022c0a68cf5051a19845c9835f06461d441d18df125ee112c473400d801a026201ec14d007a02660a680990c1e2afc3c282d281332ed40128b691bce2dfa006c14d01ce05d41248abf176a2cdc4fb8be117d62da42278b510b260d8404c8327001a16ba169cbb5166e2fa45f58b6916a20dfc1b083270a2505d60a6803d889e02ec1698d6509ee0534227807d01762ed459b802517d227dc5f08beb16d22dfc5c985931a420d8404c81f5018a0c8c47088e50b5e22ac422812122ca4b74419882f02ea05c45e1884f11da2584267803d18d63a6c75083d70d6d113e5da8b3717c22da41bf84498b261b1a169c08b029a33d40738bb5166e00945f489f717c22fac5b48b7f17b20dfc2c98d2106c2026404881f50af6139446f88e111ca43c44558919108a051c0a2821725ba03140908bc3107620cc2678895109e043403982a103820b4c224844f1b462492169c4e52a320b4c27d4c5b864e0e7a223c1390b2613942234c59989e4b4a62bc2cb11c1313e6c980da8e4f190c3934c1192960e2a602c7970a0923667b588df0c2f0df430b4889899647da0e9c76303a520de440868f0e5d0bb6193943c85631f4c09c89b30d1a) (ReplayFast.packedGroup 6 0x13242e785c30b7e1abc6f485630ae6426c6be4071801a0d7c1d188e121ee38dc055879717b2161c9728504809f003418280ab04164bcc1158ffb0036111403380e7058e0d244168f1501fe3a9c7ae803300fa013c04f885b109e01c403984030c7619948464349a5e60d7c1cf88df1ff643c459b852d0f410b1e6bd852f058d0c1600d800d08920a82163cc491b0207a469941fd8fa64bac163864a803729bc00d8d05051233341be829500ce3294654829b001a308450d834910221c3418281fd29a6237c68b90f124210d26006801b0512333450d829519520a6ca28830583ea34141be8c69045633fc06d819b2611006e14d8b510512003426e829b052a019c5378305196e33846ab8c2f02e207d43e98139070a108c216801b0691192e8f782168693514414d822b0691108e1b286790e0a1c64350869525d620e4a914305801a137414d8295060a10b400d84228ac711fc8c783d90ac5006e38f8289001a137414d801a88470c141908295279e0d2600684dd05360a542168fec860b0c840338295195a0a2400686790e0a1c64350869510724af41cf88e111560c146638b1d19f10c1619082950512003435087190e0a1a5441c92bd0cf238a4182834916d10c1638c828919ee0c1460a434986ce05c40fa8c4f042d0c16144870523ea335c1448705138a07a467842bd886615048ff4069869246da018c29d0579003600683b1001a0a748c3400d820a003200dc09b0db611d2006c00d0036019c14a829b051200c4390871f1d0601a4182867b0f823fb42118171197501a6018871f0036192c60891fa8063042c144829b052a1bb400d806701ce1b6c3928811060a11d433d87c10136386479c818f00621a6c46d80ff244601a234dd08f210a41ac260907c88eb368423a849e8cf734140ed867a860b314c1828c8a8cf7346c6548d13199a034c682430599321a3434d401b80360a54006401b8cf6150c03386b905364b9c38c871505121c1451b86790d360c1400d809a860b008c182467b80ce1ae41448705053628dc33d91f5045606e435b85f726521aea35bc0670d720a6c97387150e361524440809b193231a46478c830eaa41aa33dc0670d720a6c38c86bd0d6e0e4c33d46b780ce19e435c829b05121a6c38c870500461c54182c80125ce026ca31922b060a007c1bb942506b51a6e64c8c7d18d2317464b837d1c5119ee11588db213119c60539236873b15a434d802280cf019c33886a7073a19ea341c351233519ee0ab867a87fb13548bf416989aa1a9c566816901a20ff499889890da21b5c0dd43a7852a1a9c1d386831b3519ee33d8bb48ce3019c22c815700190e76055839c88b302ac358839d8b1639e2033c39d06e6019c72b84588a271b6c289455985121b7c269445982ae2ed40ab84588a37162c40e86a50fda1d6c4ac83472a5e13a41c593c301f90e761ce8b6889031a9440584e91cae25c41a386d510021874392442d9c3247721f8c0cb26910e760ab8b93029a0fc41ce8067085a2ed221ed341068e04c2216d2f308590fc6033940f16fd0e7652f8066826311fc0988802826b02a409a42d3a51a174435b406782ae019c5da42bd8762461a033cbe900ce2da208dc4c902350aee1ed847c840f4594491821481330ad4a828373072e1dcc04c416b916a094c0cc860680cf019c2ac413588fe12041ed843f005d019e1cd800d0892019a080c1010d321aac33888a90ec621ea080c58b18fe38e454287730dd220f2033c06707360034a1d813502d501fe1b9858b087613240be8d03019a0344054802f10c211f46f48699009201fc45487ff100e1f94080417d8b1610ec264924f0efa340c63583fd015212046f487d7115213bc47c857082d70dfc2c58b7f174a07d421d84c90f0e340c9e28beb073a237c472817d108a02ec92783f10efa1afc5e183fd0c6e02a4a2b86f8826b019c1bf839b001a162ca6e88df116a534c35f87a716fe07d48f4831301760af415d84c90a0a1df41fe80a881331d8c381867d231a081c0da816a80cf0e6c006943b00ce04d40a0858b013104d61cd800d05a60dfc1ce88df21e21e8208dce530b16493c63586e70a361f5c08d813509d5019e1cd800d2876019c4eb877506e648b40b782b5299e50ac1c9837f0b160cac28d878b099610f446681f329ba2384455854b042a022c9c141db8736076a033c39b001a112403347038b16146c10384ca889303543814067873600343a0942b07260dfc2248d17199a019c0fa83490eb2537405d8e8511bd11261c9858b0646360c264806706921d6418680fb0f162182033c37f00ce02ec224474187361d0400647598876132424d8c6b08760d341a483930b160c241868e1b0f161d64384474186fe50ec1ce88df116a43c41c98be116fe48440fa80bb0992493c63586bf04a606643a0834906111d0621d83930b160c0c28d874106260d5c15e947c8e83162c28d874088cb0e5c404952f08ca1fac33e820701f91fae40488728f4353fc5d244658b921ba4232409990be0262169c39b0f0e34d20edc1db05a634623c5c6990d56132a3bcc7f10fe617dc2e747419ca61d845314067899210ec1c9858b249e126c28d8303061e0c3403382bd015214162648de90a091cde3558a848e071bac5a546e383ea2b2c6c9916488ab129c22a46c791ea06ba34fc36118b1)))) (q (q (ReplayFast.packedGroup 6 0x239a11ccb0701f902161778252805b00b40428b7084431b24a7c4085805a2a9c0168239010a08845c1813b073202dc5c08a15064e0c745a08b1516e508865c1822116b10916a5889ab1935088605b8373170212dc22d8b790b1631dc193831d16822dcc15a8d65238243f416f825b23ca1e2c8ef4085805a08e4042822106e204ec1cc839b0b2a02dc41680b90dce04b40078a5d06aa13642c786e1170a2e042bc836313e619044cc8b7b16f20dec2758b73299e1a12110c0b70736165441680b90d7e1b145ac8b850c1a2e02042c239170600b6042802d155102160428239005a2e5c1be8221001e0dd426c858f05e22e342bb84ad00123e7463b892f126a0cd4193831d116a219c5a18b87238202ec12b825101ea1afc0cc808b246a21f434187a50da64ddc07e818304890bc609d89e50a1a2e541cc808b096e498c99e422196b62b2c473891d137251b45ca4085805a2aa401680850a0a1362042c02d073632944e688e7123a02144dc8b94810b0e6c65289cd11ce247436d859f096612b45cc8b8b171a15e43b483dc805b00b41788239010a0e6c00780950b1e0f442cd893b10922aec1e0839b001e02542c783d10b3624ec424813b074a2a8c18e8399162a2aaa042c39b016e0a941be80850b1e02541108acd073252c42ec944922122aaca278aa2844b04ec93489b084432b341be8adf03ea2b2c1cc94b10f1a237c2ec9449160202ec45a910904a2066c569408587a23e741b08aa4805b0214178823909b2163c007837d0276188c1108225099a0e642e280091f3a24ec5078339066e212463b83c1063a192c58a8ba109ca2904016464b91ee2d122e2c623001e08841be8225099a13642c787071e66167419c833712762f7442484e5122a10d401688f716aa37445d4402d82fe3e5401682e50fce193405c42259aca1dd41128a0f18ee0c9c18e82e502fe2d12112c4d90b1e1c1c296859d12762ea44248dd128362d52110c3730276162c358810f08761434a7e8399005a0d6c11082250ecd021611c808506fa171405b8a0f0b3e24bc49d88b510922b2c4e683a5066a0c745ae82b5270117165e98b6d08b602dc5f7452d8aee2f4a042c2f1073614e415285c5010a15d45ed891116c9021611c82f10a5a14e41cd82a50b8a162c1b980851372285449d831d10922b2c5ae91c121fa48b43c592f123bd02165b5839906fa0e6c09d836103ea2b2c7ce88df11ce156c2ae858f123a234c04a859f05561e3425184b306b602145e245c58876162c1b9813b1aca1dd4a7e85411ca613ac1cc86990fae03f436494490f1a48d4a448a450e120ba48a78c89169114b632389cd11ce2474296853986e600044ac452d93722fba1d5c3ab0b3d0d262ba8bdc85e308e41788abd06c60f441cd837d0b2a0e8c77d88df11ce1d0c48e8abb143e002404a8acd07321e34a58812d0bb202ec3c282e90a5e2b3c7b58afc85e308e417884d9001e14e41b8839b027616545f98399016e04b44168bf101722854373832714ba22cc5ab42f186fa1b141d188e7123a08e4178857906920f760048c3686930df417885790d8a0e8c46f88b5073616542978349143e1e3405b80bb105a0a9405c84070d7e41948f484b7197d0d262ca878d016e02ec41682a50172101c35f906523d212dc66442f186fa1b141d188e7123a26e405b8bf084730bc41fd823885e308e41cd82f10dda0a941ee8aa90dda16541b98809249a0d242558ab087bb0e6c17886ed054a0f7411c44798a862dea1eec3dd16b6116c3c38b8c87bb12dc376859506930dcc404924d08f10bc611c82f106922bac3018ae086930bc41cd83d1154a14dc1b08c7b01290bc611c82f116e2180c5c042f184720bc41cd83dd06920252211c91d1b950d265ad8acb11ce24746e58543171d0bc61b9837d0736180c1ee880910be2dac04a924d0ae60d842c78a0f1e6508e61a4823905e213645548b71096e0df479a8b9885e30d2411c82f115b22be45708d63220e2b2a178c34904722dc425b839b06fa2e6479a8537012908e617882390846171442983630a5a13622e2c3630af213642c784b7133227ac1bd8b7288470bc426c8abd0472512421185638a86067a211c58f090a08e45d584b70b3a24ec4248dd116ae05fc7ca82b90f8a07b2178c423170a15e482a82f115ae214c75142f1a0aa1bb41cd82a508462e1425b82f1186e163c79a8ef506f6326a178d4b10f2a0bc45b944238d8a0df41d188e7123a108c29b8c370b1e3eb2211cabd06fa1b1450883a286930d24a268b8086930d2426c84230a0914e61be83630a5b15e49dd45058b1e0df44f38b98890b0e64216d37b0bb5108e1a484d90b1e0df4211937b0a71108e4f38bf08693513436289cd11ce247429b8c371b960c162a18bda858f1b140cf8f9c841f137405586a90b8a2772038c365070a01c2106c2ad07021d3c242409f855a0d94470809f117e55320fecea911921ce204fc7d311be238446990f7041d00c6733914e801b00c40068bb480e74ba42758a8c809f0d9c3e9870e80370ab40cd8e9502525392006cb9300ce2fb40a6801b001a0a34140804e80e307d434487d303fa0b1410692ee809f0d7c3fe83a311c233d40278b6916fe1bd45f4404f97d22da453b8b7e801b0c1413d87fd060a0034027835f0036019c1d188e121ee38dc038882d0156) (q (ReplayFast.packedGroup 6 0x2ee42bc859b126a21142eb8535175a18dc25880b7175e1a1c96e40b789924344a77865c80ff0f2410f8245016e02f42c8807f0a5e13342cd893b0a6a21245658bef16d60f045a9828d02fe4a9c0d781f0819315d45ed40bd80fe14bc266859126721e0c2cd80bb06c224d449d8909108a21241d28535113e02f45ee8bd316da2f1ca5883c717520c6c5aa828d0192414205ec5350a5e0c74a588ba129622e745cf8b5d0c6e12c405e40b7976e0f24122807f043e14bc29283850b222ee45d78bb1095638444518935017624244228535175a18dc96e83c70d16106405b8b5e879300b459a802d043e09141e48b2d16720df423d8b3104ea2cf223dc37d16762cf42bc8ea3209a287c592867908ef4ba459943c9805a087c122838716720f24a588b3b08b72cac598831d095631da1e4c459167201fc22d94b10791116e473891d0b3e12ac59843c99596302c1d24387805a2cb219fca9112b61b32170c3c9006a13f210fc03716e108660ab84d8806f086401b802d071a055c10f882909b241541708579164e2a9c5c08b73096e0cfa170c03705c2087e10c8037005a0e340ab8a2f043e20fc540858f070d087e79e821f083f2e1443c8b7a843f055c5938a2f043e2e14a158b72843f15d45c28aa716fa092c507833e8433087c10c802d164d087e01b821f05c3049c5c2425b86fe3cc210fc0370a8600b401b8b2716ea14dc12d8b7c806f2e0c1708157005a00dc1708b27083e29fc1b584d90af2002449790f11d2a24cc421893121ee2e045b992a3245a1d0c0bf919d168219e431c821e883f0b8479e802d006e2c9c2c8838796b22e0477a8aa685c300b401b8b27043315e45238b74806f00b401b8b2704322e1210fc2b5141a1e143da874305c209940c584ca8433087c87681b1076e2df410c8b82843f107c5c1880f1f5e0dac1c6839d14262df410c8387043e055c211ca1305460ad4509836b0c0e1754a62441f92020f0c0ab86bf001e2e045bc8b5909561a2c66a4037806e00b420f8b27170a108c22d8cf308ee0dfc10e81290362336223bc3730c1a395c581445b8362183410c8b7c8847337c211892f1b96183466e4423a1e23a540d88cd0883f00dc1db8b8484c715d45bd4037805a00dc5938b85048a16445ba841f08c217341318b7d02522e0c230859b127621241e08b731f2e2d0220fc26316fa2e0c35880ab1ea628f45bd8b410b32372a131cb7d083e2df46b2825b84c6096c5bd441f84c6237c8788e9516e50916016919884332dec7b28b7283773cbc6904037805a2c9c5c28b830a5e52c412280370b222c0c2cd893b10922dd41e0826316820a3495490050a6a06be62392ae817b0f1c20c80b787d618dc96e86fd0cf21afc1328c43266e1e8c0dd40378b222c0c2cd893b1092003c05b8383251e087402b811f006e338ca6e8ca0806f24ec424841f127621246ee8935108a219c498890b1156292466e8ae5193a336c5618097017a1a2c0d7821901f248fc01b8834848b2e0403f94b10a5e1644007824515ca2bb45718ad710a62ba418e836113dd091600784b70b3e24ec4248245083f33946908ca2848b12dc2cf893b10922dd46908244816f02dc668433f825211da173c3610aea1e0a131cd2116b102de6908c9a805b02dc016814f16e9092e2c589c0816f053c05b802d1711048e5cc8b5b1dea2e5205bc14d029e02da06ec679233902de06e802d016e048c1319449067e165412587ab05ce0bc41538b9b289e2d1a178cfaf06e20bc2173c26306e24fdc1cc812d105a4a3405c878d0fae16c415c876505cd092e125812285e3116c2b6426386e20bc2125c39917721dbc9e989f882472ab419f80950496163c1b88399027616545db8bb1096e3cb44978931126643dc42182630f1a02ec0918b1511ed048e1cc944917361e240918b4702fe1a4c17285d90e864c3c87d426397621eac1cc882d025a2eec05c906d0d7e1b9c19a833102d61ea415c93e084972ee4242905528922a6420f82a7229e2d1a091c789049503760a78399005a165405b862301ba4fdc09182b5238243f46b28f670b6236f4416922b0b9e1ddc1744123867e188c1528595155a2edc25b812329fa19e45dc8bb70b3e24d442286ff0c6e04ae2a08bac82470e64096882d0ba24a3405c90650d6a098c2a084e081bb00b405b833f0c46149404a858f073204ec5568bb716be27545dc8bb108f612dc1b98f2d126224640918b9b2382037405d9249267a19cc04b8423175d048e2c784b71e5a24cc421892f123e22d40fa83810f12444409581230f1a02ec435933d04960944019808d106a0bbc5434623867e0e642a185c506e61dac40485db299a1fba23dc5250b1e2ab45db8b5f177612dc23d45c58b8a2eda306c80b1f5d0cfe007814f016e0a9419f94490f1a2b3405d8aad176e2d7c5cd84b703ea167c49785b1116a44244e78b468b8b2eec5af8bb11766358c8a28dca85ff1e2418f82ff11921eea282c369105641b45ed44d796ba20ac5d3424b918622d418f8d150496273a22dc77520ce53f2139c2731a3d108e21d813b0b1615c42718373204e1d0c3b184fb09ea052c1e2801923ca44e219bcab9157a358c5524231898e10ec19b84d7266a08c44e48728805b053401643dd81561aa457389dc866f1b5c21d84eb0bce05b41ec94ba85e329b4916425b8846) (ReplayFast.packedGroup 6 0x2d7474a860f0dd630dc4548fff030e505a012d28f01761bac0d48fff26920d54012465f82ee02f46fe8b25167a520c16340c98b3e166c25b80c88c8f15e45b7462b8b220ff22d7c52f186d1416415850517dd15b62958bbc8a13163c74a8129110a16bc4908d9d0c8d0f0e1c18129142e153c10e4329825216ba0dec32907a1068e0d186671d4d068e0d18ced1fd9068e0e786f7201105de58783c282c32064a8a40bd8b2a37f40af950322ae2a741c485951bfa45f431586712486068c2978541186e199405e8161229e452433d86610a821654171817706b646c4a7585091f9623fc2708b0d0f9236fc55740bd8b1e232c2cd892f126243c487b80bc834737f454e859524860e248be86710ada06f40d1865f0dd6314232fd3e10c1d15b6a77865f2916172c2b693b0837b37f4338862b186e067c2c7859b125e43c449890f7017a1654921917d229e06f433dc3551c7d06f67a881bd05c502f605e8e95168918ae6fe8595056a4b141c7917d250e4784951922d299e1cd43158a3b02be01b433e83b11e4919ce09f89a28ce337f42ca917d153a0004a8a41bda90a00540de46618a1650ca326cb45063a2d1a325c57917e5033e2ba8dcb09ca3d0a044c39727b20dc413d80ab0112377c649408986e207fc13d80ab0112147c1218cef019e00ba21fc3731cad028e431893481130814065843f01460222067c0cf0cc1190e5f38e951755068e37487a3034517062df85c10e6d16de21d85b6817b300c05e8bf48c4720246dd45d9a1c2431c28b8fc289af135c5d545d79f82145c860456d86aa0ae433e826c8a530dac89f451f84f607fc1b888f2878716546eb42bb8af218e42c78789063e1eec4ba897712fa22d446190f7123a345487485970de20ccc3f040cd8b0e10ec06880cd01520aec01742398f4a1e7c11c43b7901e3eba158c2b11d2908660558a7880ff08641c3807f043e00b428f81571c862ad46748b3502262f3210cc07f0432087c016807f070e2cd41e18b670a520eda1e1c02d043e01fc1c38b350ada35c467483c28adb240428fc157186d0f0e08383b782ae2ad21c3c07f070e0f0c0ab802d043e147c1db800f0aee044c2c8852f0a6e0ff228fc157076e003c28f43c3843e0e1c2bb856d0226164403f83c302ae003c2eb89311c222ae22ebd0f7066d0f0e1c6880f0786055c40186bf0f462ae42558e11126a211437d8679016d15b603f8387043e00b40ab800f0ada147e5508b2526062cf21c3c07f02ae147c10f838700fe175c31189390bb22ac4425852b118917662eb85d88c4743b42ecc4cd1a862ac22ebc52f0a6e390c0cf800f0b2217566a183fd957a0ff4559451f80fe055c28f459997a62d8c5ea8a931795147e1c3807f0a3e087c2b689391562283c425456d871a003c509880f07860a8c401879d0fae1754a13451f80fe0e1c007821f145e2404297819f074e147c559810717b5147e2c88d4307fb2a945498aba874f2af40838bf0870f01fc01681571e7a2cc4480800f167a2c94163cb3910562a820b6c245167105a6395872d0c8605b205ecd63180d01fe016807f02d20b1c5d98b350c0602f2163c169012a01fc10f802d058e0e1c59a80bd0aee0ff41d3859117ca2d3c1938fe687fb2d9c2c8837d0aee29621c3c16917650b1e0b482c7179905a629b816883c3078459e4169870e0ff410f807f005a05a42cc91990aee16442cd893b0a6a212428f83c10c8e1e0a28fc5910aee166c49d8849159613545b08b3f094a0a6c000906482d30e1c1fe821f058e01fc0b489390a3e1e0a0b4cacd0ada05a429784cd13c61e0a2b6c591001e278c7498ab087fb14bc163838700fe0ff458b8baf0ada16662eb84d88adb16442cd893121ee35321fec3b717750e1e016821f00fe0b1c1c383fd0ada16644ab81e08b330b1c0168b308adb0ff41db8c3d0b3215b42ebc29509aa173600086db23f6175c395879d061515b62b681e183c22c922b6c37d0ad9166661e837d1f06238447390f7123a2a3c6d7856d9876287c61a43fd876e2cf20b4c6a7052a19c40b4803d07fa00ba29cc37d083111ee40884dd087642d436d91fb1326034424c878f0caa15b2163c2c708f601fc2cc8539017916661638bb28adb05b439244858966212a163c47b00fe087c2b685390a5e12141c28591058d15b610f847b00fe0e141db8001216a1b6c05d802309761c5c947447b80fe00b423d8b3489fb15e459e4485898e136429a83dc88f746642638001216a1b6c8fd85d70f3a05b407f872a883321c47ce43c9898e481a099c575166501fe0998be3026601fc10f802d07922cd41c2841917662f9c13a8bcc88332ecc0938ce9179a2b045b343c9826601fc0168b35176642bc05e4245964a358c59e41af8af215d462041338a6e01fa083c4b7109502de1b9894b026501fe1e4807f176602dc05eca4b17cd02de10f8245079201fc1b98bb3070a16445f280b717ae02f46748a3d02362d9c05d896f159502f62cd893b1aca21246ee8ba2816f16442ba81190f0624ec1b0884916ce0f041d28b4f063a041c5d1407f843e0f24122807f016e02f41c2859117e22fbc293831d29622e9a05ec5910b2a292c5f980bd1272166c49d8849132e2bd41d240bd817a00ac0cf40bd9496164499c859b017624d429a8b4b108a280c5e440b7976e165441685911776))) (q (ReplayFast.packedGroup 6 0x1fc2c7859b043a24ec094884905722b2c5cd42b9826635945ae4187876e04ce1618025005a01fc2c78133030e08165998b3b164a2a4c59e41878266067c0c382c3004a00dc1c2813300fe163c947859b017624c449d90f7109208145f98a4b177108162c78511040a2b2c0e685c5216a1662102cb6f16ca365c5af418782ae04cc0cf82c3004a00dc099807f0b1e1752099c2c3004a01fc2c7802d006e061c10281330a722cb215bc0370b3609c649d884904cf2b2c59642058586009403f802d030e2ccc5928dcb126a21140ab8aa104ce081459c4267871a2a02102c4b703630e3440788d5100a162c35f8c2d1661061e161802500fe163c01b8385030e06c42ba8525099a0d245b283ab0b820f0c56584a31742237c8788147017631ac1c984cb065506c6161802500fe08140c38037070a163c10e928f0b3604a405d892f126224ec45a891f1216212413381f515962e6c5d884e503620e4c3038bb7065606643c282530a321afc1f5948d093e12845d784cf086a1a2c22a8bac84cf0b0c012807f0b1e166c497891f116a00dc1c2928f01760874094818702722d745b28b5f09ca0e4c303832b03321e0c3c2833506721464129891507d61afc4d74205830e0b0c012807f0b1e00dc10282710aea14941338ab284e308142ba8b64840b0b0c012803700fe061c2c7859b1a8624ec4248aa515962ab205ec3850b1e08742cd8d43017a04a449d830715f5061e0ab82c3004a00dc03f81871e7a108a0c3c1770a9e15d41a48a17174105de1c2821d1a8604a455541618ade253205ec3850133350c10e812915b500960128543017a00946fe809907360584592836102ee2cec6b2852f16562cd41bd831d0f1228b430681871672061631c8b2282c302641cd8a9c813302f46fe809902ae2cb204cc0bd1bfa061404c8c370b1e08140b08b2c840b2c9459e8b391dea2a8205ec0250a8602f2065cbf317560f0c5f340bd804a02f40ab80cb0c1a05da065c025019608141bf82711aca1b1494385410f0a0adc2bc864b119645bc5f883271f450ade0128271040a032c0c28d650b4a191c5b68b67167e0f04797800884e308141bf8185004a02f42c8854104e25374473891d0b36167c2bb84490e7d09c65b68b5d16ce0c742844205804a02f40ab82051aca05da102c185017a055c080cbb917360f0c5d940cb804a02f40ab8591030a061c0658271020206ec7d6837f29ba237c8788642820304045b640cb85020ad40d39521258a442401780cb040a2ff2138c77f0b2209c42cd81a9925e24c40d490f121ee0adc6b18d251d2a353a15bcd53025234a2138ccb9195e0f0c65a418785021dd4a7e8e0b05d20b949c5834f05720adc0c3867d04e20fc448d41a98b2224bc87885a1028a0e0c5cd40bd804a150c6fe859502be058405e41858a5e009205ec419017a0cdc0128595035220b41b5852f186e135c9168673056a5484962818489af00242bc864b07862eaa0d4cdfd0b2a06a220ccdfd0b2a4d8405e9179083224bc8788931066e009422d8e950b5d116e87b8bab1ac62e9a0d4c1a902bd106605e8b5f06d62bc45af81a9125e43c4012852f103e3a545ae4337804a150c04cc0250eea02f41748e0b05ca4e2c1a782b9056e061c33e85c7288100966fe8099004a2c92080cb6707862d72012c0250a52164404c8b65023224ec424802516da135c5af83c1167e04045b383c322f22d72080d4b11bba2d7204ccb0f1bfa02640998025066e2cb46fe8b390a522cec0808b350012163c49d841910920dec1e08b2b22f22c8a080d4b10202116a19bc0250a52135a04cc099281e009204cc591004a14a419b837f05ce2f6c5ee94dd11ce24747088bcb020202645eb83c317410cde012852909ae0cdc5d844d7901e06a219bc0250a5237f42ca84d701ce02f419b815e89af00942ba85290b22166c49a884509ae055c5db8bb90c822ecc7b28b9b013245e45d78855168d19060ab89d50b2215d42cd893112160924a58810117362ebc1c1928f043a047c32085351759190634586c68a530e5c404876b0c4621cc40294cd0cf9135e05e8aad066f203c29440259bfa0cdc59284d70b220cdc012816116ca2d7c1bf86c513e62db44088875259a22745b38b5d0f0a541a012c4d70b220cdc0128aa516d6055c5af86c50c8211245b144d796de0cde012819f1bfa0cdc5508157072e2a045968b3d0b2a2ce4751837b27be2caa19bc025033e16442cd893121ee0cdc26b83690fc24b3c33381570cf61e0c1448679175e137436e88110e5519ee1b48591220a19c65dc89f31761199e0cf8591004a0cdc26b836907fa3e1c3c18aac89af2af40ab85a517750cde0cf85910b3624ec424893121ee009426b833702ae34845dd44d7833e16442cd893121ee00941b48d63066e055c3c18bb6830b0614017416186d605820d4c1570a5202f2012cdfd0b2a039c01289bd0352067c07380250b22166c49790f101ce37f43338c371d2a485c26b46678b2a28bc0af465f97b63bd45ef41a981ce06a2282c79b250d06a60128dfd167a2c9490e82c6804b02f40bb865f035216440cf859b126243dc49790f10a5209fc1c4836b10322bc428284d70c860e0c56680248353067c32f85910b3624c487b892f21e202f40bb827f06d62dbc5b28b6d0e961f6c836867906624a3c05d86e50fc6) (q (ReplayFast.packedGroup 6 0x7d44d9874f04a62c245d082ab03321e147f942b9844a42d415bc04b16662ce41228dcb13ea09ce59a8535165d09160258931127643dc42482451f020e94595832328562cea112c2250096009460e8c0904e642d4611427384e6372c4fa8c1f0a6a306a139c931127643dc4248d6329ba2b2c1d28c2706f6087c60c8465184a0c9c5418bf6844b00945c782e716b505d602580c7804a2e3c5ad82e71651023614d810c8097053c012808d029a08943c680e3005a037ca368377018e02d436d83992886513409d85410a5e208c0ba84a3009616c4933926d09da0afc94687a923c60f9431494730a1d012e36d944300320adc6d287a50f3e51cc24c90eb01fa15ac1ef850f0bfe012a112c08d018e053411285411619089611280c7029a02d42ca808d1bfa0a94016813b0a82138481d90651e063dc4416822105a20c8c18c906117361bcc220876082eb163c49c859d126243dc13981750399088689a8aba818f053c046813b097602340a685951bfa00b4063813b0b0e25b46fe85410a86140c4d3882d054a411c7b982d120e9031e09d808d09d6161c4b686c90f1a150406380df0572128c91a8df70a29031e6fe814d011a16a43c3813b0b0e25b427684eb0d92208c1cc80250f1a140c05d82b9246a031c99e808b04421e2c3f482b6818f00b42c783d10b2e24ec42480c715590ae621d848f0fae1aac02042b78ba2440c79340c7a1e6031a139c9390b1e2f542c08bd284cf37f45ba424b8a822d82114c3190f122a1a112c543011908464b19112811b02341338dfd011a0534108878d01762acc5b2802d02ea2f745bd8323159629cc47086bf21ee02e49828bdf101626e45ed42118a6e37f4046814d10462d942c78ab316f62b2c473891d289a0322063caed06fa2b2c7288ade811b02340a6814f0b2a0e6401280c7171237f429b8bb90ea208445dd8e37025a265c4c587851736210c2444211804a2e245dc8751155a2d7c3c680bb0aea04eca368bb7054a12dc2cf933d14a624c4045809712322ebc2c5843b12da089427184ef09f633f41e284c3091e120c5d692350422339a063c08d029e0e646fe802d0a6e031c2ca812d132e1e1411483a511c2238c87b88431c6e23a2063cdfd005a0534046878d0176031c29b817528da14d44bc417586be24ec42483a5139a0c8c5c140c7805a00945528aa706fa2b2c46f88b523d21afc063923529a60fb455d878504523e4207bc32327dd0236125808d029e2d7a067cff116dd02360a78dfd005a0d9412581750aea053404a89d516ea372c0fa892f126224d445a88ab123243dc43388451c6e2eec1398bb90ea2444c0678115022e0f143c680bb28da2edc15284b7043618cc07b80f5175e002c045808d0b1610ec4199193090623ec24684072002224c82b427387324f8c4048b9b01720e0435f926323d106a63a881a8849705341cd80951b9624ec424893121ee37f40168e3706be3e041d289cd16e60c8c5c293e3170505d60a68175029e2ab20bac14d156a372c49d88490496053455a8dcb1276212449890f7004a2aa47f78e371f022a8c55e8aab034e50ac1878abb07da1e140ba4267829e2ec2125caa515962a9a114c31506462ea20d7cbf1096e2af20d4c3190e71061e09482fe82ef0d8462d4133819a028e09e84ed12d9026634584ab0146165a012c2c3004a00b4099809902ee15cc42f8543035d05de161818702ee0264012807f0b1e00b415b418782ae0b0c0128133005a0dac1c6933f030e05dc04c8b3d1e7a0b1a0c3c815071a21cc301862305461db4114417781320b0c174409982ee04cc2b18098817b2eec6b18bb68133061c04c81770586009401b8385026601fc2c78511043a166c09489311276415487b8849017a2b2c0d4847b04e5061e1618133013205dc0128037070a01fc2c7821d0b3604a449890551e7a116a04cc13320aa05dc1618025006e01fc04c83850b1e08742cd8129127632cc7068cae81330b0c0128037070a01fc0ab809882ef04cc0bb857310bd05de0c3817702660b0c012807f006e0e142c7821d0b3604a449d8849159650ac5cd41878586009403f8037070a0874094813328562d720bbc1570266092c3df876b06e60b0c012803700fe4a8c0bb4133860e0b0c012802d02660ae427e807f006e002449d884915962cb4161802500fe00b409982b909fa002449890f71e7a05b2099c1870aee04cca7e867905720b0c012802d16762cc42a0843f165e2ce425886370b3e39b437f4187860e0b0c15c802500fe163c01680370b3624ec424818704cd0c1e16182b905d300940168b2485730c1c2bc82e905720b0c0128037070a04cc03f858f0a221dfc323893901960eac56584a311be43c40a38337817610ec2a086071c36126a183c2c3004a01fc2c7859b1276212449890f7006e0e1494780bb05d20ae41838acb177607346b18baf216a2eda183cb6f1f062d7a174c2c30572009403f803705d2055c3238579070a0f449cc80c1110e43c445c892f23d2167c35f84b71e4a20645f842e982ae0b0c012807f0b1e166c49890f7006e350c1b582b902ee4a8c3a18aa50fbe2af215cc2b9058604cc0c394fd0cf235943ba8373004a00dc1c2813900fe14442a9810105d207d456583610dc6237c469816f28b10ba65ae83c316d90ae61618133030e35940128037070a) (ReplayFast.packedGroup 6 0x136a0e6c5950fe207342c58b0c839b1fc476a858b09c106ee8688f7b03a2421a001c8210b2a19243e7800309c22c3476a401d80be20841b787ab004a165470c81df03ca0ea40dd8dc109c22c3476590ad205a007486841bb8bf6176a0d9c1750546519402f401782ea005c29b8025186e163c0d1c1231551005e02f85751426017c410836f02ea012c01285950346070489f821f002e138458680b516523f047658f1d1ef60e14425928f00a200cc03e8111133e063200bc1750346017c410836f0b16000c3f887c32a56017c410836f0b161fc43e181750346000c32485c90b960ea489f87ab004a005c0f6862709b5005e70c81df264e005c00c820905820d6c7178dab1c2600746f541a380be20841b780250b2a36e40d184e1161a00147659087039e2d0a0d1c58b0fe21f3c0d18b4282eb055c02f417396a62d5c4cd8b4882db1a2c25581b282d32f9c5ef8bf302622eaa0b2c7d30e96111a0a3c1a703cd03e63a884e7022a13fa05fc4ad012e166c49a8867126222ac3458099043603e407a81f702ca02fc41a41338f0a4c3a098c751063207f208dc2111e5904663a8889081f70b64a9940cd8b1e3eea05ec37d182d02b63a88ac6815305c419281dc81233fc46e540698992033202fc05f0096466202fc04b00d22cb42c8802517122d7c1b2805f0176024405480bd177202b45dd89f302e62ec2056c80b28220d1c1c980ad020102f65d785911022159c0e6898521e250441bc8146815301a40488baf176e12ac0258b2d0aee017c05d80d5143a2dd2048c04b00d22cb42c880251712017c05d80a901221dfc5dd80d502562dd45dc838526e224b2048c4dd0902146c04840a9809601a4596859116be017c05d80d509922dd41c28147110643c487b892f017a1e1c08c8bb1019a14bc936810081231374352880b09d2395c7388347268203ec0984069809616540af809100d2017c0258b2503762cc405480d5164e09c40f0800910162cd4a088347015902a605480698096466403480918b22017c05d837f028e43c446f8025126e223a034c05f009600945928b2900d202442ad855d0b1e2cd4a2980d5165626cc593409189ba012c0128b29164a02445938acb11c2239c87b891d02562cec08c93051666120459e409189ba012c01282890dba0244099811b040901a60258025165201a42c78b350a5e0ada034c04b164a2ce40128b2900be091406a8b271596238487b816d0b16132408c806882671a94405872a82574c7c23d40919022137414486dd113a1e3c0b4406982662cca02fc04b0b2a057c048806900be04ac85a85130a8616440b9c02517122d7c5d78bbb1772251452784a5176614ac5d6412b80962cb402fc173025601a4048802502ea144c02f89ca82fb150c5b64175804a2e342898bd52022150c5e9417382e604ac034804b16622c9c28981e082e702442a08069012213542ac86df093e14bc70d412ba16a01a208dcb29167a2cec527817480d305cc5db809102e605f4034859116be2ebc3458e11126a21142a18bb925ba04aa034c17d02e602445af8bb70a8200ac264924f0d7e1df42c88bad1c3612c44cd8cd5177619e43c3811b0ef604043fb8068840f3aa4464822882fb05cc0be41758a5e2cd20b9c1730122009405481750aee2e3412d859f0a821cfa0bac175015106ee2bb8b308153009402580a9165105ce04880e7004a161c2248225027216441bf824b0376154c5c089ff16d62e540fa836129ba237c47090f111a622ac2d08147055e015c061820702e60b240b882c5031a39720ddc0910892089412585910376166a125c37f0b2204e40ba827304b6167c258824b06be0e8c46f891f0962128c015877d0a820fac2a7855316ee45bc70d8bc11366046c28c8b9d0f0a01a2139c025111e239c48e859f096215045c542638a862fba12dc35f04b506ee4e88025037632aa0bac5910b3624ec42489d102e90896048804b044a15045974225809608942588b38844b012c012859f1652091459c417d80962cb2063c315065102a60258b39166209144b540918122031c05484cd00962ebc59685910b3624c487b85130399024605484cd0096031c59685910b3624d44228931115624bc09c8025175e2e245af89d517622edc1b2868b095608945ba81f5070a0fd406b8c2d042e087494780910d7e1b0c02b817d175a14d42678bb3093a13940908435122a1f5452d417d8d162464485817c844b031c01280a9099a16445d78b5f044a2d1c2cd893121ee07348ab8abf1012098c29a8100844b12ac345859b126a211404c8bb90dfe152431d8bac82fb11541e3855f0ac20b2c27d40c78152133406389d1099a16442cd893b109205d61bf802529ba2d6a063c0a9018e012c0128b33166205d42cf8dcb094a09ca0bacb25126209c487b8b27281e276a063c0c7015213344e88174818f012c15b80c6815342d4112852500962cb42c8859b126243dc497891f116a16545af8bb1017a162c2248b7503ea0e14264924f0efa1e1c0be86bf07d62ecc2a5810104a6139421083f90726066428c919301521e14034830284c72e245d88bb90ea224cc4218bad0c6e1ef43da832506321e145a393171735089611282b906fe04e44e885530a9e15d40cf8b6529ba237c47088e7116a247c48e859f09461124927877d02fa098c35f83eb17ae))))) (q (q (q (ReplayFast.packedGroup 6 0xcd41bf892f21e222d462280bb000604e403f8e95024e06f415a81b1062506f61d288b517520f04326828d05e24aa48028ba10332311c31084e502fa197449286bf086a109a0ddc00308b22e340d1807f024e2f4c1e18b9f03670ad41c9830d03631b4c13283ce806f053459c8b29035601fc01b858f06fa06c427e8a8b167906c60d5807f0b1e000c22c8b311c2224ec093884916760f041d28b23063a113c59541aba572000a0d1c0a7000506461ba8ac7247e1d4433c832d1761029e13d8397014e4f6421b89530cf21ab4336804d2215063e2bd82e0826b161c09a417d86fa094a0bcc4dd07b9028e2c380a2814f029c28f41758a220e1a0b9c34d0739028610f8ccc80ff0b0c03f4037858600da01ec0a1007905b61cb8a0882d309dc0d5403380663472099c817120904c612483ac8247129c0bc41098afa287a067c35518cd012e3e587fe804b04ec52240118bd62652001c0cf0096000c02f817502462c942c8810900222dbc0128b5b154a12b42ce893121ee24b40be4123819e017c5b141098aee2d8a02fc0cf009600945928b5b0b22017c3238b6f021221045b6405f80be000c2c388d48237215c53440cf80061504067411383b21072067c1b302ea033c2c881130262044c2bc87d902ea033c2c88003004a266c0d18ab90966167449890f7125a098a089c05f0006044c51f8bc88227017c08d8175019e000c084813302462fc455e81af0b3e24bc49a90f1108a361c4fd8b850d7e0e2413f816902262bc20b4c52f0195048e0b48ab90966167c49790f11b0e048c5c041698b1212c431b859f126a2114407945b25fd04ce51f8bf2824709fc509411b82ea033c2c88123023604c65e28ef5155d048e02f8003004a046c5c58b49178a2f2443c836f0b1219945e392d52601046e0ba80cf0b22017c001804b004a048c08486650262046c09981bd154605cc5a9859b096e0dbc2c48637126a211437f8679101e1fca099c1710c7a0c947f4411b97de2d5431d811b02e2480a098c5951c324b9c0c791f303223ce400a85bf29f214bc2008b0d09c21f22091c175019e164402f8003004a28fc0d1411b8c7644ba067c1b3019d044e1a592da8213150c00140cf8246004602f8a3f000700440018b648023000c0088113021216442ba80cf0b35044e089805f02ea004400180bf0aea2a946a18b588227044c00885910aea000c0ba811b16d6166c49890f71c6e2dbc02f836f0b2215d42cd893310862db4552880f0ea2041c5638b59227e2cfa08dc0030211044e008800300be055c552805f0aea2dac083946516b104260128b5a81330c94614401180962c94001c05f1e7a012c0018b330132164432f80250006026402f801106de203c5ed84b7022615cc26688d70fe64d0433c81091aa23352089c05f0096000c5998099020e540c5bd4011800605d402f804b00222acc5998f3d0b22197a008c00300be012c3ec836f013200447218f11166613345e58113083d004629b804b00be000c04c8b330b222f6c5eb84b7023643c449780110b39046e74a942b1741026600181751565000e0018535013205d461b8025023604c4001805f009604cc0b480910b1e07720b4c6bd0aea2e6459e816917e6350c3a88b8527122d5c40c8325213104ce2c780250362024455e413182ea02640988591023606ec0b68365000615d402f81cd035e2fc41d38bf30b3a2e143a8893310862b1c5ab827f026614d406541cd9dea27cc5f741bb8132046c098859102ea0ff20d8caf915262bda0b6c025034504c604c812382ea012c0e640bf86de270a04cc1b30246017c2ba804b01322ce46a1950317010266012804b00be000c08d81230132100c2ba816d020e06c4a8180bf0a6a2df205fc80f096e16442ba859d1262246407c810706ca0dbc098911316e6045c05f8b791b821aac2e74133a69e04cc98b41b1824605b42ba810700be046ca818b8282db048c25b804b00be167c49a8845036102665ca857516522e5c04c8107043d02661b780991686203c89f4099896e16442ce8935108a0dbc04c923f171a19e44078dc0824705d455c81750246164402f8575071a203c46a88050b161afc0b68ab0824705d40258aa08237152400140178aea163c08d40038006012c00b8123178e4bd4597859113e62f22091c1bb0006005c0d9812283bb00945cc8a93172d048e2ba84b302ea017c0258025039a164424281232116165c5f98b8517e224d449987510c6e211442186fd0f6a0fdc35f8785064a0c645ab89b5175507361638b3c8377005c0018175009618ac55040178aea05d402f804b002e2abc0dd8e4306de2cbc4e181cc8377012c557805f0aea2cbc5e295030375005e0d9801683a3390c41289ad07c1005e001817500be00942ca81d10966203c2a58e4911aa162c27080b51e3a088404b8017171a0c6484341d180be000c2ba8175009600942ca838d101e23542c5880309c22c3405a87851e3a088455085910b2e24cc4218aa90ea21ed431b8ab8839b2ddc462884a8377041c5bb4003800606ce79e805e803b2aa459481131719005e4c38b9e8007017c5178003002e05d402f804b186e20540488b3d1b9624bc49890f11d2a50a422d400380be284c02f882106de005c3d58175073616540d9801d000607b40e6875b0f8607446e084e1161a06ec00241d18602) (q (ReplayFast.packedGroup 6 0x203c1c688031e4a1b9c0b9836f016e29741118a12815b053c00080ad017302e400d40ad814e017c001858f0036203c79e838d068a030c46a8f250ae6162440186bf0f0a166c49a8933108a210c0568a0f018a212c37e8185167503165c18b41018a0c943dd40ad95662aec0568aa2818b2e0c31c8b4081872f4455c8b8113b22ce205cc3fb0005029e26c800280bf006c407810f00bd021621d84eb09860524398401b829e000c05c801b043e00040078c37149e024423c8b82803702e42bc80010006003c61b8f3d018a021440a94291f12150c053801b020e2ccc0488b28810b15e4000800f186e163c1b68f3d018e2ce459d8a4f00122ca44978931126622d448f90f71086030c599906d0e960cd4198810116561e2439c91110dde0212061cf3d16720db40618b2b05762c8c145817f05ca174c3a180dd047d030e000836d071a0ad495180c324da533c3a1876500ee3d9c8ce87d70d0a27b433c9376818f15e46a140c581720004001800f186e2a841c280c715520314000800f186e031c554857915760f0c555928f0176030a063c001149e024455d8543156502e65c280011e7a02e406384b70195040615a816b27621afc43e40c386da0e3415a830d01860c22065cb3d074e361c4f48939033e43c4045888b125e39cc5e440c780022af2062c815014d030e15a82df299e05fc2658da1023a099205ccf3d17e1029e1c6842c8113162c56485ec80ff09f48954057862e299a00dcb81172a2d4c5d38b39062e0e1400d40378172089c4164017815613242c392e9014637a434e80690716493c37387d700e60d5c3ae40018006005c14a814d02ae000459689e1257218bc5dc8b75006e015c5c4808900fd015e5dd8b2d0b22125452789f3176614ac5d84037a5722dd41c280a70db6135414a8bad01322ebc94784a5017604c424f82590f5d00060018017052a13544f0803700ae0dc454080010b9a0d3c1c991fb21ca187465e87a880af005c00192b9006e1b6c26a829500ae1964394925f07d207bcaa08f6f0579015e00180170c5e4ae44f0814d02ae00dc02b8a4b002e05340ab800313c24ae4317803700ae0dfc2c880c5018d015e0018b27167a2cec1be805716522a048d0807f0726163c39d852680af39448839304806f005c36d80030c5e4ae44f084d5052a026401b80c30196015c54080010b9a4aa41c991fb1c3606fc24f405786fe164449c810100ae1b6c5c58b8d251e129405d8131093e1ebc0d68da482032fcc4938b988197030c1bf89390db611d4065800102aa2692065c37f0b2224e452580c680af404416d8056818f2fcc5ab8b99064e13c201bc003002e18bc04c89392572278426a814d052a2cbc59d8b31094a00da062c19f043224e2061cb83043e40445c240a78aee029c3bf40998d524ba40bc408980062a048d0800107262d1c8728b9b0c62061a01bcb27167a0df484d906500022ca200bc157000600dc5db814d165a164404480170efe2eec24a8a51175e02645d98537005619c204cc0911762166c4c092e8802f022401b814d165a16445db800306ea4ae45ba838507f611645dc8baf1c2224bc49a893321e221144218145002e2ecc29a8bad0c6e4b7433c80c3013222843da8b4717361e14146839329a634b418795390dce0d02061c7430ea21fd42c48bb0802f0e142c8800308b22ebc708892f21e205144998843126a211449889190aee12ac45180c501860fec5dc89d501ce14440908101024606445d88b47002e04641468117175a06342678e90814f11645d74089806e05345968591176e000c5c4837101122ebc708892f126243c487b80a717761a1c8ce8743257201fc74a92a31735029e5c48003014e049c0ba81b3020102265c480030156022410f807f070a11643bf84c9251e087405d812918d61df45cd83930c0e0cac6d0828d0471015e2bc80ca806f015c0a68b39006e031c5f8857913a1031e02b814d167200dc00189d10aee11645e84057806e0d7c001859500ae0dfc4e885730af2031c0cf893901560e8c46f84c900564ba48788de90d3a190c2e784cb0d0a4b9441640c7806e015c4e885770aa60dfc2c8813906be000c1ba818f0346133423082690a5a0e8c19188df11ca048c9f38845173e0ab406388d319d209344fd856c83471164001418f800609ec0ff89f1099a15dc2c8835f04d62e7c063852f19d1032e1af8f0680af032c02b814d09f9032e01b81ab0006015c0a68b27167a0df413a904d18622cc433c875508ed015e01b81ab0006015c255814d07f62c9c59d8cc30c09015e0018459029a2cc201bc03700ae032c5258bf081972e5400181a300fe032c5f783c303662e9a065c1270005015e02b80370196292c5cc40cb80ae00dc0018595035601fc0ba81b1105a063c0cf89390af24ba406586af0b9d063e0018371031e0ad4a6785ce836301fc82a8563031f0dfc525863f1755044e264810c80af00dc1bf8591000606ec2bb84ab1c2231144978931126a24ec05d90f1123224244228849028a015c0d5821f01860e940d883fb172e0c741e08b8716860a340918b8f02262e441da94d314062e2a089c1210225048e1ba85890ef229ac1ba832c8227271c07384e502262e2c2678e91031e0f5a089c637078e048c0c78112836300dc2c881bb1c2224ec42481ab043e15dc25589eb0672) (ReplayFast.packedGroup 6 0x8fc1378045059e02c46ae8952803719e4351804d0035035613b954b2082069c0ff80d51e2655148e7885d0302037644c85ef03d5036e00081591aad03360008b7e818739d480d860080e3124c7c9405780022ed400bc00102b2019c5f6800102b22e4c00b8159029a00041b18be1166e08cc5d24017800205645c980010726015c0a680c30dda0564006806727be1ff4038801706422d4422587911809005e0008363073e3fec4708bd921ee005c7758bce80e300043fe87d319ea2cdc5bf8b690d1201c40fa8dff18ae388a061c00102b2019c02b80cd1b0a3624408814d189a50a4000837f1022019c68d80c31a6e3e9415681291d2a1e14442889d118e0be40cc846d28150336000815917d200040ac814d00ae20440668a611a2e30844f0942922ae04ac6548cff01420ac468940cd8002015c0ac814d19ea1f4c5f08b37000220444f0942922ae47ec5b48ba516fe1e1418a80da812300045e1408d80022f3a02bc00100ae03ea038c13900e1015e00080f700ae05640a6800100ce033c046800125e60c8c5f68ba50e9a0242046c0cf011a0004191800d00ce082c5f68b370e9a0dfc4b38be9011e2d440b8930a811b00041918067019a02340008cf517da2cdc5d28b7f0fa61e2406dc1290419033600087fd00020c8c5f68ffb17b1023600083930ffa33d4105806706ee0004936832300ce0d841058bed16fe1f4c3a6896701a607d406d8be9179e38a446f88e109ba161c33c88d3115622fc09a82ab002a0584513918f0776022c0e28b5080af000407d800101ee0004066805702b22fb202bc08d01ba05640a68001001a2da459b805700021d3407284cf17850396000837f0646081c9db8ba512fe212430280e516fe281c5a840578b26400c6488e0f11be02ac87880570219023607c800101ba033404681591b12331c080814d18990406000832306be40ac69b84d500020e4c1bf800d025a1b6c1f487850e5218c4516408d81ba00040ac8be916d205340008b3709aa164c648900311be383c87880ab041e482405d808c81f705645f540f9800203de0ac8be081bb00040ac8b92819f00045c940cd8002056403340cb819630743a58c2681971d3422140c988d6465a063c00103b63554682832518f9030e000819c817b000410040ad86be03ea053c0010b7502962be8ea2813f0dec0484093835249447c0409186ce0e7c8098555013d023e36e83970506069c123887704da1e946098a3280bf0004049402d800200b2019c5931d2500b62d98cb0804b22ac4fe401b83fe0e3c8c882cf04fa07fc1c7919100fe06d4052830b047d003e90383db00490026721815e80070d7c4e64001800237f406340018002000c01680c28007031c004944d018e006c000800309b2017c0488009060a000400184d900be02440198dfd00120d7c2c785431566003c5bd405f8066000c6fe800907f60d7c00084d90b1e06bc4f58b848067000c00483fb0ac5006e00d80010006136401980910012150c5d840338036000c00483fb1775003e1be89988013000400180c3011e02b40078003003600cc5dc835f017a025429680ad001224ec4248f81139a017a047c03300362ee40478003015a162c01989b717de00cc26c8abb0b1e0d7c1a480ad133212dc1be837b0b3a24ec424805e811f006c0198bb90186000c01980ad011e51b45f7408f803602f404a858f06be00cc1a480ad0dda1c1c00489eb127621247c0805f874a0c845c18ba900be2d5202bc0bb241100ce0008033018e02b4047800300ae02b40198589136e029c5078e76814f02b4019801b017a025402b835f018e0f4406681231bfa214a02bc033018e02b402b808f8006003e0078b4c80af02b4019858900ae26dc0014057803600cc06380ad011e2edc00d800300ae0c640534057803602f404a8ac304ce006c00183750b12015c053c1231735015e2cf8935108a18cc499884310ce24bc46187890452015c3dc8743014e54dc3fa40a7855a0e0436082fb02c6093c2de8a53023603d2047c01b155900ce00080a7018e02b4a36858f0066372c0648ab2806703dc06380ad0066006c55684b728da2eda019c0a7018e02b4a3680ad0036167c5568003126a219c06380330a2204eca11850c8067006c2cf8931155a24cc421893510ce24642928bb1176e27545d78751023203e4563878d01762544529808f0065031e00080c280bf2fec02f40c5a3222fec33e954a8187006c8cc40bd801e000a05bc37f017902b606280ad00360004001800f012a293c2c78579016e031c0618bd3095a29442ce8bef127621247c08ba9144a3fbc5aa40c7818a02b400d80010006003c04a8091149e16545ee81ff0146455c416827d0d523cdc26385210b8d031605b80ad00360004001800f012a293c5c1858f06ce15e465340c3815a006c001800f012a293c55d40b7815a006c0008003001e02545278bb8815b000c5f98001015a0c8c05b83d1033e24e450a8bf11cee1aa425985b7179102de00d8001001e025405b80ac81731aa411840b786464fbc00440ad9776006e000801b1bfa006c001800f004f09e41b694650c1e1bac00e8827004e033c649405faa96069c1df401d83fe09e41b6838d1bf6183c37580e1104e39fc0b48e3f03963df435787c68037000405c80ad005a006c10f805f0006003c46a8573003a))) (q (ReplayFast.packedGroup 6 0x24dc47088e5117e219c6ed8d8d012200c42a0812080631d442a4811c804b4fd4222820b01ce017c05a821f012e0a7c0788db51b6200c40c0837d02be43bc012403181ce082c14f8445016a025c0e4814702a63a0c01841c986420462078c16101420c840724025819e07d404b802510ca22dc078825103920462127c11b012e023211fc613129d06fe2b5844111520ee20c5c097026902be40e823e80bb05342998113029a14dc299852f029e04c402e811d014614d41d288e31086048404880d5015e033a02ecd090f1a053c29b814d0a66028c2978dfd02821444a36818b28a61b6c11486bd037e42548408fa11eee408c02e861307e6044490c424d829a046a044c9e50111091e0c780f7272a0712122c35f0c2e4d2c533423f8d4e295c89b875b0ff6179c39342219dd602320aec2210f923ae40ae423d8a46108494f42399f2616d2110c7c90442104c2028eba84433ab4206909e8423083c0728385033908060ac803c83bb056455c417f8b0a28c20bac07d125104fe1a18333137e095a09ec17500ce05fa09ac13d164a054409a413d826a04f40ee8b6d027e2a9440d8817101a08045af8b6b16de0dfc4ce810907462d8c5b288df21e214bc5b39399242228145ac4201826a206c40686c516bd077609a8813027b04d409e854716d904f609a8533027904fe0ac8134827b04d45b382010b26077409e8b5f027e04d2100c159154904fe74989a106ba1b1418e813e83bb455c5ac413f94022d7209ec15b0269041e08e80d51e56033a081c28703b903860b1831f02f101b606683b1050e0882031c583240d01860ab813b02b601841439243044101860ad810302ae01b42468359027a04fc1c4848f04da018c0178061008e02446fa8d99081237ca036c0e100da097c083406d80c201b4026410781c2040c100806104fe09e414385e30422056c09d81070457490c0594211842228d4a77825c840304fc09e802f008a53b4026c359069a013433c823f04c1040e09e810302ae171c026867906b20d3400a806100da25ec11f84c326bd040e142825f04fe09e41438103050e09e413f828502b607740838d95250228d2081c15b020607761d880b2820715a4083817f0402040c345867903ba0f5470b42119b2a3a0c51a41bd82ea1d2c0b140a38262044c0678323023901a60518069216906ae2f985f90e5d062e1cc94428227017c08d403d829a055c01e92b9022627840988067000204b612281e0822708e403381e1007a383c95c814d03520474000811302ae04b40e6831d287a091c090412d86e248b40c58393025a1e943cf85cf0ff620b2089c157026208dc0ab80170226053401e80671c1e0d8c0d581bd0452511c4c8884928a6083c10883a0837b055c29780168357055c29b80168227035403381e1007a023401e8e0f02ae053495c81310d0e00046ad40d19c1e356a05ec1bd063e063204cc22b035501ce12d813080af121c2b8403d81a200f4039815700ae14dc04c8067105a00ac05e40d1807a14d4055c15700ad00f603980ab099210ec01e811301a2093401e80ab00e6044c11e854101a20dc403383d5153e00bc2a484f31a5d08f6055807306e2093c13180490ba608f2131c03d0156044c0688371153e00bc16f80a30c01093e01e80ab00e6044c26480d10876093623e8565187e0932039c07301fe093a12dc00104b30d8c94b407380e6132407f924e80e709ec1468da1052a02ac264807308fe38cc12c809b0231096601e800d099202ac0398e790aca11fc9748c0f00920fe4126cd2f005d01ce312827b051a3684148800d0cf21abc117824d00e6026c0a3424d849a484a039c14d04f60004146806700e6026c0a24073851a356c2be81190242040c039424f89921df2126c37126f61d7c3eb424b838a0c6c087424786c60dfc12381cd1de2237c8788e950a5e06c2123c37123864a8a122ce0f01aa2884046423982ae04c211bc06703c108ce0a681a88447104c111400180021ff2115c0010ca10036000800c80cf000403342298002236a112c0011929088e00084c0844300048c340b3800202ca10fc001045508760008cf4843300042dc4211800234d2107c00125e5083600093ac84130004a05420780023052102c00119f108060008b1e83fb000454d41f78002362a0f6c0011aed07860008bec83bf00046ba41dd80022c420edc001097d07660008cd6839b00045d241cb800233fa0e2c0011a6106f60008d228377000469b41b5800235aa0d9c001198106c60008be0835f00046b741ad800236120d5c001186506a60008b36834f000461c41a3800230aa0cfc001184106760008c2e83230004625418f800235120c6c0011aa9061e0008ca8830b00046894181800234120bfc00115b905e60008cb082eb00046634173800230320b5c001197505a60008cb682c700046624161800231720aac00118a505260008c72828f000463e41458002326209ac00116d104c60008bb4824f00044fb412180022f6208ec00117d5046e0008ab6823300045a8410f8002322a083c00115a104060008c9681f7000425e40f9800212e207bc00119d503960008ce081bb000467b40d580022fa2040c0011899006e00d90412a42171a00dd54b003609dc51281a703020374120401b803608dc13b81468037410404082772a9607fc1c780d50036) (q (ReplayFast.packedGroup 6 0xa04033820101ce086405e8169027a000406840bd80ce07840a68e0f026200047514073836e1bfa016c121029a08040d78225053a00340828119051200b404680bd00e604d205ed4b1042100b610081af044a0a7408282890dda042c016407380ce07849678991109204c40bb811c805b002405e802d1c1e069c09a868d00e5042e0068201044a046412192a305ca38842a0819329de042c58980a8832708040068289032600541c982b51801090e0068225051208043bb87650486137c07f8c6b0d09090e3bb82b5048a090c7a88015141a132c3d286cf0cc6100480f8723015109163bb82dd141a2c4c26587a50d9e198c80f809b0e4648ac48680a8820b161c00682010cc204148d14225848a01b42a08067023220b43328225211a04c4106c327023902f610680bd028d091612481570301090e710922c838b0da409a41af8a8604820d3c211021e063c0e280f7034e06bc2c9812927d6185a05ec20d0179090638291d880eb100c03a41db8806076a11fc4030795088e20183cc8443100c8df40f9880603e2048c63b0121087e20a8090842b12a40484203896a02420eec4130121075e2088090839f103c04841cb881a02420e4c40b0121070e2048090837f101404841b9882e02420dbc6370121003e2c3800e82cb243c0b2415d885e05720dac0390445005e1cd801680b3016411f41ab81b62c2a0bfc17f01f505962bf816483470dec228413385fa04ca0cfc8170ffd065611081e08323159c40480b2831700b4107911b0309061e2be8120830b03547758219120606d20c1d1c51f0506061508201054d059e059811a82bb14f4347415386462bba061c1dd01a901260248d8f0842030a038c61f00e21002079cf0f01e6395476e4115894e0242081c3ff093e186c05440fb80ce044a07ac0fb10a23e3a079c0ed01d63902078c1ab07cd02a621980a881bb0f1c04840af82060a8a011d157098a160c36d81332996464c0118a8881530574048c0910152151c5e340a9812202a45e48151165e03741b98a01015d037604880f101ba2f12078c09102a22cbc057809102b62eb40ac8b8b0dda0c8c0548bc9101a282c0b393d4815302a45d6815b012102a60548533012102a65e0809101e603745e280a901e103ce0ac809081bb0374078c151165d037653e80af973a14cc2a3853d17822f1c7b28bbe8153164c1bf8363155e00cc4ce90f516ee28145de40878e520352030c01d0226031a013c20b0d12457200ec14f003a02bc0ab80a9102a2064407924301aa078401380cf023a18e4192903c804f07048c280cf1642047200ec0af02ae02a41b6838d101e053c06e827903fe37ec00e80270c1e018433b879d19260b04aa2852f19de16340df808681bb02a440781e101e603740a7821d0152206406a838d102a055c08d836d0352047408c80cd0e9a0a2c07a888301e243dc707892c81eb03046a093990a9a207c496894329a626140cc86bf14a903c6060838506ce1f4c441888721ee219c71b8fb9024219e4078808b01ea12d42db809081e30904121818301e103ce05780ce81e307cc10184cb0d2103760a780a9101e2054057815702320a2c06e881f039a033c0d4902b023903760e680cf023a078418c874d208614bc35e40bf8b120482057c157022502a60508f3d016502860ab811a81330dac91640898d7e1c4a03ccb9717ba1d545f94045839a066c066402d86c60da40b4400983c202a406a8009011200b43538045104a0a4c5ff8079039a046492c80cc812f033c1af8130808b02a402f80cf01aa02a40f08009011200b402f8119008a087c13e80cd02620734122878514c9011600480d501520784044805f043e039c01686a7008a09043168f010f02391c81f903908a6091a022c21f1e26011436c81b7152d01161ba804510160652016c05f01ce00b408c80a1013202d404b813502a63a0c7228f04814304d402f802d012e039c05a882506de36e408c8153019d00b608c802d00be04d4012808c813306140128186805b017c412836f050e01b46dc91d1075200b40db81b9003e00842e585c913a500b604b80e7016a00b4776819b039900b6016819b1dfa073c71e402d805a072a044c0d501520784a368e4327c900260f080a901aa026400493d102761a942c580e713ca0174263843b2a4e0f240448ac929a24cd46938047038631fc7fe8f6f0e1a289c9a840098152039c06a81e10012026607881e10152039c06a93e5053202fc0508657015e150c05a80970a6e15240e8939f1ede322404c8ee8814302a406a81e101e24f9414c80a1104a3f1404bc0e7012d028605480d503c203c49f2836f104a0a641d98351017e039c35382431e264754823805f01423d5c06081a3033e0c640c840a183b2037418c80a081e30354a3681e0815f0a3c05740a983c2019c08d40978316093c0b5406f8116128c434405b8c720c943db40318b0625b2012c0cf039203c40128131023205c41b288ad116222ac05488a51182241c46e884711c20484018818105a900c63a487570af604640b88127012e045c08a84f90062024403784a927fe106c0eb845701e619fc30c805b087224a20e4c025026204640b8836501e222b445588c111c20b5c0c0c33b1bfd02a645688a50152150c08e40a9823202a42a0809081e30094098811902e20d9404b8215067a) (ReplayFast.packedGroup 6 0x6fc763405583a605fa028c8890d9e407a01cc61d0e6a407c3d4403580723f6c01a8051084a10ac7378fd71faa015402b88f10c1626ea028c09900a1015e73780391e8a3f6a028c035007215242a08e6f000a3f6c7e981f103aa04043d887b31fca3f8c7f087f711d648bc043403580723f6c01a8005037239ba01ac5ab00723f6c01a8fd7039e39ba01acdd900a23f5401a845f08ce3e4c70d803903d649847e38fdb1eda3dfc7e987cd05de3f840a4923b047a0c3a028c0391fb6087c73740359cde3dfc01c8fdb039e087c0dc80511fae3f540028b1b1eda3f8401a81110bbe015c1f180c908d214cc29b85231dde3f747f1848b091a18243d687331fbe3cfc0fe866b02e9015e6ec85070a02015a01cce6f00c201c47eb8039000a10c40e18fd51eda3f4c03a80811fc20b94039408188621f3c285808101f6044ca4284dd26b502063e793410d7a4d6c03381d1014501d60388fd70072001421881c31faa3db47e980610d1e2c6c28385010c8a3f84039c2d1019d018604880399fca16b40388fd70396018432d8073085e3f5401c805501aa3f9403a84af00be020411088fb2296088c11f85e50bd213dc7ee92571fc102067f286150c223f8c3fb8fde80eb3f940388fd7039601840e0842f1faa00e402a8075065e21347ef918b0fee3f8c30a822080c301cc0308eef01de026408d8fe500ce1f44040406180c202662d68fe480c301cc0388fd703963f943e880711fae14d42a08f7f1fa602640638157075e207c03085171fc6187490592151fc2409c114409981f6044c040c157105901ce0388fd7039610bc7ea86ed0cb201cc79f8081112623f448b80f9089a3f743888fe480c302d40308fd28103184430c8fdf13063f1a039c6ed0396015407681b503b63f74489870123163f7c308822080e310a40388e6f00e6026400281dd01023f542f9925b0a6214ec32a801507cd02662d5807080e710a404080730cc902060388429010102462d580048103079c2998e1a80e301c479f8081000a01cc7bf84291cde02440ee80ed088a3f5492a925b1eda1bb40e080f480e3020400280731efe10a46ec806500e239bc0ee8fd524aa17cc92d850703423db437681c10d1e3bbc22280ef01e9024605d80051cde07740768fd5023631bc023810c810301cc040871d1fc9020630f80811fba123479f84290cca0244264811b0876376473780e91dde11bc7c98e1b03cd02462708067007a0862040c95f00e71f447f2400d8b124ea43fa86790a820032016cecf219a072c861402981d603bc727400d840601ca000c06703c2036c04080d1005a019c100814d001a00a4000809104321a3414d810f05da077a048c081029a0264014c00d01020e6c068806704020a2414082190d7220b408c820d21250036006802901020ad4068802d09ee019c10080a505120a0496285e10a0a035410c8185023215244c680910802211437f86f909461afc1de40a581b60344052868d01190296040814d0133000451c802c8103003401480d1005a019c10080e701fe035410c814d010205a409e816b02e60a5c2be815520aa058c0de8a0d0c721f6c3d38965131e05940d9408180ce078410080d100ce03fc10c80d5001a00a4016857d06d21f844c688af016e32140b78099026100a6119802d0052036c04080d3026208dc06a83850149034e06d80810052034414d81310dda002406987710495034e376800901a60232040c0db028200a4068802d01021bb414d828900120584072800101ee07642be831b0d1a0962040c0db028200a4016806701aa0204140820501ca0004052408181a2019c10086b90432035406d8029005a039c06e81ab031e051c2be83690fc2263442280e10a92045404040e1828e035427b818d105a1d2c31c90e729ee437a06ec0290302080406880670432035406d802d06fe03840f681bb028a0c6c6ff88df11ca247c42280dd03ee38ec31c923f035a1be4116811481bb034403382010d72086401684f7001a152444f80dd20f503860a084f700ce062c08c831b039900a60a681a90402019c0688285052e0a7410c86b9071a01b4014815502f2066ca8e9035102a03848104029805a080403380d1050a0a5c14e82190d720414006811900da07d406a857d06d21f844c688af190a05bc09c87d3070a261446982ab071a001c1b592d70d7e547440380292416531a082c38d037608240a2951d206a2054810831f03ed034603381e101a2035414480cd01a2035414e802d02620df4084812b023903fe14e813081b7080409a40d1840202f4068868901b5034605e820101a2036e0ab816881a302f4068814d01b60e140ab819c81b70344016857d040207143f0898d115e32140b78845130a22d40ab81f504921bb40c084c901fe493c35f86f92952094a05ec0d1005a15f4100837d017903460a6802d0afa080403680d1040e05340b980670d1206743768d5b27be083a068c201005a15f405b837f017b3a8c09a40b780da04c2040c0910dfd00b609080bd005a053414b8281001a019c10080d101b6020405b86c5074600ac26488df035a43c474a9211066e06ea068c02d052e04c4016829b01aa05341408001040202f406681350d120da42c3806707463a8c6f388df0a9a022c0d490f1241239e48d184c90176090492740bd805a0a6c06a814d052e)))) (q (q (ReplayFast.packedGroup 6 0x46c02f80cf02320c841d288e31086239442288e121ee000c09a808d032a12bc1ba83fb023a48fc04386790e861d4405f87f48023003406a811b00be033c00e813102320c8409d8003026a003c1018dfd08760214066812106fa3fec0f083fb18e2162c864400f8236003405980d5003a04c402f80cf02320c841d288e3108623944228009039a000c09a8dcf023a20b45268086801b0074098811b00be033c00481cd000604d46fe9525019a04741be800d10160784039812f001e1b6c538400f8012073408d805f019e00740988dfd019a0df408c8321001a202c0f08ffb0242549408e909b0ae638a433c807307b20f22006c00928a20732004c11b00be033c00e81310012033400681b103d2009a006c537023a00240668397003a04c408d805f019e3e044718843000604d430786eb0f0a0e540cc807f2256035413b852f023204843a8805a80130074098811b00be033c7c088df116a00340048119001e057a006c11b017603043c681a88013070400e81310236017c0678f8111c2246446f90f1062a0ab41bd80970006049c00481a903d226840098143036215342ab81fb024a047c29b811d0a5e04843a880ad1cc6045c417888d026e13ea004c01d0262046c02f80cf062a0dec1758003026a04ec02e800d0dda0a3c33a8009023a3fec7148073024219e4118400d803a04c408d805f019e3e0402e81b111c6210c4728845062a000c09a80d50166004408e882d0f12024c1ba800d0241004600e8131062a0dec001813507f607847fd81ae801f0074098811b04920bac02f809711b2011458240038006033c0898003019e03ec0f0800f01aa1a24000801d026200440e683930416005c08e882d225a41bc08c88050b9e3c8c8af40178006033c00890550399003e0a681a9003a04c41b0895d0022073400180cf20aa03ec0f0811d11c243dc9679367002d000e00180d5058600440e6801d02620d8400780cd08ba06c46fe81a90056046c0478f8d004a02eca7a808c802f02340348120801f0074098837d0006035400881cd06c2003c08d8017035200cca2981b0802f00440e6801d02620df4007800301aa0d84a92878d023a028c05d83a114e6238c35f8843203e48d4405878503c21d343dc400f858600740988067002e078429b852f023a061c84d4003801e000c08e801d0262019c0a681e1211206a2007c01d0262000c08e83230dda00440e683610236029c01d878d01760e9446f88e111c622d44558843009e03341be81f523d2086c35f808d246a162c21d87850f1645cc09086c9001e01bc241404f9bfa00ee00e815e800700ec001811a807714dc015c2c30155000e00881cd00560e44376801d0262052c6fe80bb019a000c1be88df116a47a435f942b006d00ae00e93e48023004400e81e100ce057c6fe82eb00220024376801d03c2019c09880fb019e3e0446f831506c2082c06682a503ea00ac6f68a948057007409880cf062a37c2009c1391d26156c4694011803a04c4027811d063a00ec0d480130236000400880d506f60d841058ef1287a237c470812121e243dc74a92cf036200ac046404f8a6e004406a8811007606a40d881290b26150c0908e95110a248427294150a3900ee126801380be033c00e8131062a0dec7fd81210a860074098811d0e9a027a008c01d0262004418e811d06f6150c0c38ea280231a2400e81310dda1f643e9837b06c2049c6ff825911be23842aa857f0afa22d445590f70fba004402780cd0d3e29dc0fa8c8504a200ec469817d0bd601f415986c10d86004c41887ab10b2029c04e404f8dd60074098837b1bfe237c87886ed0d2e06c474a80279bfa06a2008c01d02620d84344837b1bfe238487b87dd11ca211410581270332251c01380cd002207cc0fc804f1c521d4c3a38a911292256c37586cd0dda007409886fb0df20e5c13680bd02360aa410181c11bc5013e093801d0262009c06686eb019e049c00e8131004e03340cc805f023600042694011824e00740988027019a1a241bd8dff11ca21144a3836111c243dc3ee88ab11be09642be8e0f0aaa15cc2a887d90fa654240d188d3042e022c01d82b30bd6013c00881c70dfe128c19f86ed003a19a430791571bd20e2c41640118dda007400887ab1bad013e4a3892b0df220c40e3926a804f1a241bd8dff11ca21144a3836111c243dc3ee88ab04b215542a888df0fa61a7c53b81f5190a066c01d88d30bd60acc0bd888d10621b044a0401d8142007403a824900da017c067804f039a020408e8f4d06320354059880f03c21d3401340819e7a205405940278dda009c09a407580ea053c0d4407580ea3cf406a4075819a030402f80cf009e073437680b3102a203c08e81e100ea007409a407586ce1f4c3a281f505ea2612027c04f00ce3cf408d880f0165013e0ab807503c23cf408d80b30102013c0b680cc809f053c08980cf02363cf406a801d026a1a240d4821d070a03040fa804f110622dc8f492110d7e534c0d840818236053c79e822a80eb078479e801d02ae046c0578f3d003a04d408c81570226033c083817101021d540d7402b8056131c03a84ba8133414482c81c31d31024676581c32181021e31c8a7a810300d47418f3926163a5c0ea906880eb2b549af40739c1e426a038ceb5037e3afa030d0ab217e070c76440579d7a) (q (ReplayFast.packedGroup 6 0x11c004807905ca18040074047809e48ec35e948501520624907400980121fe4016403f806a01a40028027006e00cc027803f008e21fc3008a190e4a0b947fe805580f200b60168055039e072476340559d7a06e485e40478152100431491fa807f00d4034803717f200fa01dc04f011a01e4004403380da01ec05a402f80fe4a32003c05f23f5001602a8035004e017404a8057006e016c015806700d21eac01d8e1b00e2028404c8c751392187c00a8f13008e01cc8fd807f282201bc1a7834705c601ac0028089210a3a940ee907c800b022c03181e50e2a0a3c0028007006600bc0768e4a808f01b480b80470fda065c331871503cd01ae5798ac50196164c079806b06461e641478ca51d260854665409981420154033803500d200ac01b803b00e2017402b80170076386c3d591fb00fe504436d8099119e4a341a783470e4a1cb417194c9045e0a3c04d89a906462d1a050c05500ce00d4034802b006e00ec3d591fb00fe225a01cd1fb0db600e201dc00f0d1e00ea04cc01d23f61b6c314879281132ab418e815280ab01a40338053804e01f2023c05501110066029804708e64a8404c8019002a08e204fc00b003502760ee81d71da5010e02190cf1da2072c862409988c62202048c3531005012601b803a80270124009821f03723e9a03bc6df00ed00ee04c80910076072c7694099a1a243040e78eca812f176402185d700770724048402580760092037d28d08e100ee01d81bf03ba3a3a01dce8d03964122003c007005600dc01d4007805600dc76b800703ba00dc86a405980a601649034007800e01bc02c80030876014c5448f93008d01be03880372171011e0378031008e0f9c2e185bf1a7613d2038c069006a0f8a021c0431d7e06e485f406180c201c40ee81cb2145024e30085f50151024686381b91d81023e30d8000811b1f3c35e40499cd239940eb8e6a801b3b3c0068eb280530a3c0f7804903e1001600280291ded022e784906101de3a5a031cedf1ec203bc72c400380c6000a044d14d0005021e90080028047008c001408582ba000a041d293000502060cf8002806300c4001407f94fa000a03ec133000501ee515800280eb19bc0014073a62a000a037c955000501b6922800280d314f400140678a8a000a02fc817000501760ad800280b705440014059898a000a02bc5a70005014e2c18002809f151c0014045808a013c76481d71da1013e10f81dd219d01168588eb5037242aa021c1c9039e3b22020c21507dd00fe63a800e805716ac001400b801600ac558403da2ee000a000c6650002197201dced721aa072c86540358a66000a015c11500162ae2013c1590005007e33280012251003e007802a803b1344001400b840608545e840018016193c01b801d0ca617c42f985f50002007c2f98098803f0704246848b003e386c8288487006a380c0138e990086225418885a31f3602cc9ae401f8382414480e803b003e41c201dc89b22f6009e01a8ee120e9000600580370c9e000200fc61300b24a2c79d401d8c9e002c01b9047000300042d581668017007401b864f0016059c0009064801717cc2f885f5003a00140e0800b210a41dc7cf80271ee9002e2f980370be217d400e80050bba0704832800103c6002c00f86cb02f60b347bc401f8bea00742f9800b0bde018c01b86530382223444a893d06223b2c015902d00f63f0486d935d190e007c00a806501621e6201bc5ad000500ce78d802f842604d2012c025209500ae04890ac804f13e401f40259d22070c829401d803a193c329802517a2085406140258bde17cc251864f003a018c06a401d8006194c08a82030946056455885f30bde018a00dd0ad1d96087c86840178036005c0ee81d71d3d006e83b8e9d043e420a00bce9b037241e2009cfbd03ba3ea2000c1590001004621f84811cae39c435284e90879003e00781bf03963ada007cec103ba4292004c009217a3b1c0e190a8801b075c10f8ec68017001445d80431d55002600490a103963aca004c1dd00ad000e0048003007a04d2004c03b001207341c98003026a04ec006801306ea002c06681ff0189002e008800f011a046c001805f003a00243c6800d002651b406a84af032204740e080bb012e033c098812706fa273446f88e111ca22d445f8867108a035c4a886810c6618d40058017246a1afc12a813f00a6069416b886f0b79005e08d801d00be025c09889cd11c6210c0018135001207340098191023a033c3c2917302460482009c011001e003400481cd0236017c0678003026a007409881e10036383c066837d025a426ca92811c8023007400481cd0f1a02ec08d813101462bfc0c88797044e0c3c066808903c1003e00e8009039a1e3409d83930236017c0678003026a04c40078191023a0e94471884300ba037c06c8123190200bc09091730f0a54e2007c01d001207343c680bb0236017c067813103c2038c066837d1ff6048400786810022035405380370d7e125c0c1853f039e123c83f401180120734041800d0276000c0088134801f00240e68083001a04ec08d8003026a003c06a8011851e02e2007c003026a0214101400d8276046c02f80cf000604d400e813102320c8400680d50026003c00884a304061abc1e98dfd08760214066804102420df47fd81e08027003406a801d0262) (ReplayFast.packedGroup 4 0xbdc00b8de50031004658082031a71003e006805d006a009c04a802b006e019c04b400d805600dc0338005009e023c000800f001301d404240079bee008497640018c3e0002002c067003a009c0038005007d001e00680690012039c02d8037000e36fc01280f1106e01dc03a400780ae00dc003800d000a01a4027800900a2407c049870b0152008c2fe8011005200b2003c037000d008e0278a29010a25cc44f8054800f015c01a800d000a01a4027800701520094011870b01024a342e892470c3a03f2003c00701ce4a3403e83e080530b9403c4023809e02a4012870b0102201430e92ed0f520d3c1a3804b0e6a0b8c01d400d800a01a40278009006a00a4019802100ca009c02d803700ae00e401f802f23f6008ca0886db02064bb43d4834f068e012c39a82e300f22f4c031800d042a2c62017c035006e386c027830f005e173a01fc04f157500e601a80090066009c02b803700ca00a40028069009e187c01e91fb007201fc46794110f521cf41a382e3157636fc38a804f011a2f4c03c821500822c640314033806a3ff42008629010100a601a806900a60f8a004c035009e01a40028027007e00547898d270d52002470d803300b21fe4014809b16a900ce354860100b10026013803f1e26349c354801500d2001401b8033009e))) (q (ReplayFast.packedGroup 3 0x3b940188071013d002e002804f006a019c01b8057000200240158069000e002c3148401002a386c01392a1001a3b942b88491203d003694685d10d661ad401e8031047608d4026400b8c52002c0068083069a0dd4589803105a500362fb87350b9e1ea2005c6290fe6021c58991748013019c0158005009e000400f8048800300ac0338005009e01a401a800b001a023c000800900c10036015804500860f8c00c8e2d1c4a06e46d4400b806a00dc0338069001e002c01083e28017001401a806900ce00dc013802b001a003c00d8e1b061e013c00580210026005c00e80110f62027485940218122006200ece1b05e6) (q (ReplayFast.packedGroup 1 0x13c0348035006e009c0158001003e00243148401002a002c003928d07ce000c04f4007800a013c01a8067006e0004004802b00d2001c70d801f004e) (ReplayFast.packedGroup 0 0x67000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40684 : (runProg 6 (evenMask 217) (s40684,get4 s40684 0) p40684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h64 h76 h78 h80 h103 h108 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s40684 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 (R Z3259 u125 125) 127),Z7543,(R u1 Z3 1)⟩,⟨(R u93 Z1076 93),(R (R Z4174 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1815,Z5203,Z1815,Z1815⟩,⟨(R u113 Z2558 113),(R Z6486 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3460,(R Z7702 u92 92),(R u65 Z221 65)⟩,⟨Z1233,Z4544,Z1233,Z1233⟩,⟨Z1974,Z5373,Z1974,Z1974⟩,⟨Z2745,(R (R Z6807 u68 68) u92 92),Z2745,Z2745⟩⟩,⟨⟨(R u80 Z388 80),Z3649,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1385,Z4846,Z1385,Z1385⟩,⟨(R u108 Z2164 108),Z5598,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2867,(R (R Z6971 u24 24) u92 92),Z2867,Z2867⟩⟩,⟨⟨Z921,Z3866,Z921,Z921⟩,⟨(R u29 Z1564 29),(R (R Z5111 u14 14) u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2356 109),Z5853,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z2997,(R Z7310 u75 75),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3303,(R Z7583 u92 92),(R u65 Z25 65)⟩,⟨Z1124,Z4220,Z1124,Z1124⟩,⟨(R u108 Z1846 108),Z5242,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2605 113),Z6606,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z276,Z3505,Z7738,Z276⟩,⟨Z1249,(R (R Z4751 u14 14) u78 78),Z1249,Z1249⟩,⟨(R (R u103 Z2029 103) u111 111),Z5427,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2772,(R (R Z6834 u68 68) u92 92),Z2772,Z2772⟩⟩,⟨⟨Z525,Z3719,Z525,Z525⟩,⟨Z1424,Z4898,Z1424,Z1424⟩,⟨(R u108 Z2218 108),Z5656,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2885,(R Z7030 u64 64),Z2885,Z2885⟩⟩,⟨⟨Z957,Z3998,Z957,Z957⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5131 u14 14) u78 78),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5998 u68 68),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3041,(R (R Z7350 u75 75) u92 92),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3331,(R (R Z7639 u24 24) u92 92),(R u1 Z44 1)⟩,⟨Z1144,Z4336,Z1144,Z1144⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5296,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2652,(R (R Z6720 u68 68) u92 92),Z2652,Z2652⟩⟩,⟨⟨Z308,Z3566,(R Z7775 u64 64),Z308⟩,⟨Z1304,Z4777,Z1304,Z1304⟩,⟨Z2056,Z5494,Z2056,Z2056⟩,⟨Z2791,(R (R Z6855 u64 64) u68 68),Z2791,Z2791⟩⟩,⟨⟨Z724,Z3771,Z724,Z724⟩,⟨(R u29 Z1476 29),(R (R Z5074 u14 14) u78 78),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5718,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R Z2942 u125 125),(R Z7084 u92 92),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z989,(R (R Z4134 u14 14) u78 78),Z989,Z989⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5151 u14 14) u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2507 113),(R Z6106 u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3080,(R (R Z7376 u64 64) u75 75),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3385,(R Z7664 u24 24),(R u1 Z104 1)⟩,⟨Z1181,Z4449,Z1181,Z1181⟩,⟨Z1954,Z5337,Z1954,Z1954⟩,⟨Z2677,(R (R Z6760 u68 68) u74 74),Z2677,Z2677⟩⟩,⟨⟨(R u103 Z345 103),Z3615,(R Z7842 u64 64),(R u103 Z345 103)⟩,⟨(R Z1355 u92 92),Z4813,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2082,Z5537,Z2082,Z2082⟩,⟨(R u127 (R u103 Z2827 103) 127),(R Z6907 u74 74),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3824,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1502 29),(R (R Z5092 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2309 45),Z5774,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2978,Z7149,Z2978,Z2978⟩⟩,⟨⟨Z1019,(R (R Z4152 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1759,(R (R Z5178 u14 14) u78 78),Z1759,Z1759⟩,⟨(R u49 Z2525 49),(R Z6398 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3182 u64 64),(R Z7509 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3291 127),(R Z7556 u64 64),(R u1 Z9 1)⟩,⟨Z1091,(R (R Z4179 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1822,Z5209,Z1822,Z1822⟩,⟨(R u49 Z2577 49),(R (R Z6530 u64 64) u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z244,Z3465,(R Z7719 u92 92),Z244⟩,⟨Z1237,Z4556,Z1237,Z1237⟩,⟨(R u103 Z2007 103),Z5384,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2749,(R (R Z6817 u64 64) u68 68),Z2749,Z2749⟩⟩,⟨⟨Z395,Z3656,Z395,Z395⟩,⟨(R (R Z1407 u75 75) u92 92),Z4856,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u108 Z2174 108),Z5606,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2872,(R Z6979 u24 24),Z2872,Z2872⟩⟩,⟨⟨Z926,Z3875,Z926,Z926⟩,⟨(R u93 Z1581 93),(R (R Z5116 u14 14) u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2361 109),Z5864,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3009,(R Z7316 u75 75),Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3308,Z7609,(R u65 Z29 65)⟩,⟨Z1131,Z4240,Z1131,Z1131⟩,⟨(R u108 Z1852 108),Z5247,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2615 113),Z6654,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z286,Z3527,Z7745,Z286⟩,⟨Z1253,(R (R Z4755 u14 14) u78 78),Z1253,Z1253⟩,⟨Z2043,Z5438,Z2043,Z2043⟩,⟨Z2776,(R Z6839 u68 68),Z2776,Z2776⟩⟩,⟨⟨Z531,Z3737,Z531,Z531⟩,⟨(R Z1434 u12 12),(R (R Z5060 u14 14) u78 78),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u108 Z2269 108),Z5661,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2889,(R (R Z7057 u75 75) u92 92),Z2889,Z2889⟩⟩,⟨⟨Z968,Z4028,Z968,Z968⟩,⟨(R u80 Z1640 80),(R (R Z5135 u14 14) u78 78),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2476 80),(R Z6022 u68 68),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3049,(R Z7356 u75 75),Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3339,(R Z7643 u24 24),(R u65 Z71 65)⟩,⟨Z1148,Z4377,Z1148,Z1148⟩,⟨Z1931,Z5303,Z1931,Z1931⟩,⟨Z2663,(R Z6726 u68 68),Z2663,Z2663⟩⟩,⟨⟨(R Z323 u39 39),Z3579,Z7789,(R Z323 u39 39)⟩,⟨Z1315,Z4788,Z1315,Z1315⟩,⟨(R u103 Z2060 103),Z5503,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R (R Z2811 u39 39) u63 63),(R Z6861 u68 68),(R (R Z2811 u39 39) u63 63),(R (R Z2811 u39 39) u63 63)⟩⟩,⟨⟨Z750,Z3794,Z750,Z750⟩,⟨(R u93 Z1485 93),(R (R Z5078 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5722,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z2956,(R Z7095 u24 24),Z2956,Z2956⟩⟩,⟨⟨Z997,(R (R Z4138 u14 14) u78 78),Z997,Z997⟩,⟨Z1730,(R (R Z5155 u14 14) u78 78),Z1730,Z1730⟩,⟨(R u113 Z2511 113),Z6146,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u108 Z3086 108),(R Z7490 u92 92),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3397,(R Z7675 u24 24),(R (R Z139 u68 68) u75 75)⟩,⟨Z1193,Z4476,Z1193,Z1193⟩,⟨Z1962,Z5347,Z1962,Z1962⟩,⟨Z2681,(R (R Z6771 u68 68) u75 75),Z2681,Z2681⟩⟩,⟨⟨Z354,Z3619,(R Z7848 u64 64),Z354⟩,⟨(R (R Z1359 u74 74) u92 92),Z4819,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u109 Z2110 109),Z5553,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u127 Z2831 127),(R (R Z6920 u24 24) u75 75),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3830,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1509 29),(R (R Z5097 u14 14) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2317 109),Z5784,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2984,(R Z7166 u64 64),Z2984,Z2984⟩⟩,⟨⟨(R Z1037 u92 92),(R (R Z4162 u14 14) u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1763,(R (R Z5183 u14 14) u78 78),Z1763,Z1763⟩,⟨(R u49 Z2530 49),Z6430,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3199,(R Z7516 u92 92),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u127 Z3295 127),(R (R Z7567 u24 24) u92 92),(R u1 Z16 1)⟩,⟨Z1112,(R (R Z4184 u14 14) u78 78),Z1112,Z1112⟩,⟨Z1830,Z5224,Z1830,Z1830⟩,⟨(R u49 Z2587 49),Z6550,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z257,Z3491,(R Z7725 u92 92),Z257⟩,⟨Z1241,Z4608,Z1241,Z1241⟩,⟨(R u103 Z2015 103),Z5399,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2757,(R (R Z6821 u24 24) u68 68),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z408 1),Z3679,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1411 u75 75) u92 92),Z4871,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨Z2189,Z5614,Z2189,Z2189⟩,⟨Z2877,(R Z6986 u92 92),Z2877,Z2877⟩⟩,⟨⟨Z931,Z3879,Z931,Z931⟩,⟨(R u93 Z1591 93),(R (R Z5121 u14 14) u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2386 45),(R Z5954 u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3029,(R (R (R Z7332 u24 24) u75 75) u92 92),Z3029,Z3029⟩⟩⟩,⟨⟨⟨Z35,Z3318,(R Z7622 u64 64),Z35⟩,⟨Z1135,Z4298,Z1135,Z1135⟩,⟨(R u108 Z1861 108),Z5265,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2628,(R Z6671 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R Z295 u78 78),Z3533,Z7757,(R Z295 u78 78)⟩,⟨(R u29 Z1266 29),(R (R Z4759 u14 14) u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2047,Z5449,Z2047,Z2047⟩,⟨Z2780,(R Z6844 u68 68),Z2780,Z2780⟩⟩,⟨⟨(R Z535 u12 12),Z3759,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1468 29),(R (R Z5064 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2274 108),Z5675,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2893,(R Z7062 u75 75),Z2893,Z2893⟩⟩,⟨⟨Z972,(R (R Z4123 u14 14) u78 78),Z972,Z972⟩,⟨(R u80 Z1652 80),(R (R Z5141 u14 14) u78 78),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u49 Z2490 49),(R Z6053 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3061,(R Z7364 u75 75),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3353,(R (R Z7651 u24 24) u64 64),(R u1 Z90 1)⟩,⟨(R Z1169 u24 24),Z4386,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1940,Z5316,Z1940,Z1940⟩,⟨Z2669,(R Z6735 u68 68),Z2669,Z2669⟩⟩,⟨⟨(R u103 Z333 103),Z3586,(R Z7807 u64 64),(R u103 Z333 103)⟩,⟨Z1323,Z4794,Z1323,Z1323⟩,⟨(R u103 Z2064 103),Z5521,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2816 103),(R Z6872 u68 68),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z3801,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1490 93),(R (R Z5083 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),Z5740,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2962,(R Z7112 u24 24),Z2962,Z2962⟩⟩,⟨⟨Z1004,(R (R Z4143 u14 14) u78 78),Z1004,Z1004⟩,⟨Z1749,(R (R Z5161 u14 14) u78 78),Z1749,Z1749⟩,⟨(R u113 Z2515 113),(R Z6214 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u108 Z3095 108),(R Z7500 u64 64),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3417,(R (R Z7684 u24 24) u64 64),(R Z162 u12 12)⟩,⟨Z1198,Z4514,Z1198,Z1198⟩,⟨Z1966,Z5356,Z1966,Z1966⟩,⟨(R u113 Z2713 113),(R (R Z6795 u68 68) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3635,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1369,Z4827,Z1369,Z1369⟩,⟨(R u109 Z2122 109),Z5572,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2843,Z6949,Z2843,Z2843⟩⟩,⟨⟨Z894,Z3856,Z894,Z894⟩,⟨(R u93 Z1531 93),(R (R Z5102 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z5803,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨Z2989,(R (R Z7230 u24 24) u74 74),Z2989,Z2989⟩⟩,⟨⟨(R (R Z1041 u68 68) u92 92),(R (R Z4166 u14 14) u78 78),(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨Z1789,(R (R Z5188 u14 14) u78 78),Z1789,Z1789⟩,⟨(R u113 Z2550 113),(R (R Z6451 u24 24) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3207 u125 125),Z7525,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3299 127),(R Z7575 u24 24),(R u65 Z21 65)⟩,⟨(R Z1118 u24 24),Z4208,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1839 u44 44),Z5235,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2591 49),Z6578,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z266,Z3498,(R (R Z7731 u64 64) u92 92),Z266⟩,⟨Z1245,Z4680,Z1245,Z1245⟩,⟨(R (R u103 Z2024 103) u111 111),Z5410,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2768,(R (R (R Z6828 u24 24) u64 64) u68 68),Z2768,Z2768⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z3708,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1417,Z4886,Z1417,Z1417⟩,⟨(R Z2210 u44 44),Z5644,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2881,(R Z7000 u64 64),Z2881,Z2881⟩⟩,⟨⟨Z936,(R (R Z3980 u14 14) u78 78),Z936,Z936⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5125 u14 14) u78 78),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z5982 u24 24) u68 68),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3034,(R (R Z7341 u24 24) u75 75),Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3324,(R (R Z7633 u24 24) u92 92),(R u1 Z39 1)⟩,⟨Z1139,Z4326,Z1139,Z1139⟩,⟨(R u45 Z1880 45),Z5280,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2646,(R (R Z6714 u68 68) u74 74),Z2646,Z2646⟩⟩,⟨⟨(R Z299 u78 78),Z3540,(R Z7762 u64 64),(R Z299 u78 78)⟩,⟨(R u93 Z1287 93),(R (R Z4764 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2051 u39 39),Z5461,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2784,(R Z6848 u68 68),Z2784,Z2784⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3763,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1472 29),(R (R Z5069 u14 14) u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u108 Z2279 108),Z5702,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u113 Z2928 113),(R Z7066 u75 75),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z984,(R (R Z4128 u14 14) u78 78),Z984,Z984⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5145 u14 14) u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2498 49),Z6070,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z7368 u75 75),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3372,(R (R Z7659 u24 24) u64 64),(R u1 Z100 1)⟩,⟨(R Z1173 u24 24),Z4416,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1947,Z5331,Z1947,Z1947⟩,⟨Z2673,(R Z6745 u68 68),Z2673,Z2673⟩⟩,⟨⟨(R u103 Z341 103),Z3595,(R Z7816 u64 64),(R u103 Z341 103)⟩,⟨Z1330,Z4800,Z1330,Z1330⟩,⟨Z2070,Z5529,Z2070,Z2070⟩,⟨Z2820,(R (R Z6880 u64 64) u68 68),Z2820,Z2820⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z3818,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1496 93),(R (R Z5088 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2303 45),Z5750,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2970,(R Z7120 u92 92),Z2970,Z2970⟩⟩,⟨⟨(R Z1011 u24 24),(R (R Z4147 u14 14) u78 78),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1755,(R (R Z5173 u14 14) u78 78),Z1755,Z1755⟩,⟨(R u113 Z2519 113),(R Z6354 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3158,(R Z7504 u24 24),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3425,(R Z7691 u92 92),(R Z166 u12 12)⟩,⟨Z1229,Z4526,Z1229,Z1229⟩,⟨Z1970,Z5364,Z1970,Z1970⟩,⟨Z2734,(R Z6801 u68 68),Z2734,Z2734⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3642,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1381,Z4836,Z1381,Z1381⟩,⟨Z2156,Z5579,Z2156,Z2156⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6958 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z906,Z3860,Z906,Z906⟩,⟨Z1553,(R (R Z5106 u14 14) u78 78),Z1553,Z1553⟩,⟨(R u45 Z2332 45),Z5811,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2993,(R Z7269 u74 74),Z2993,Z2993⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z4170 u14 14) u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 Z1798 103),Z5197,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2554 113),(R Z6470 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u127 Z3244 127),Z7531,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 (R (R Z3260 u111 111) u125 125) 127),Z7544,(R u1 Z4 1)⟩,⟨(R u93 Z1077 93),(R (R Z4175 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,Z5204,Z1818,Z1818⟩,⟨Z2574,(R (R Z6490 u24 24) u64 64),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z227 65),Z3462,(R Z7706 u92 92),(R u65 Z227 65)⟩,⟨Z1234,Z4546,Z1234,Z1234⟩,⟨Z1975,Z5377,Z1975,Z1975⟩,⟨Z2746,(R Z6809 u68 68),Z2746,Z2746⟩⟩,⟨⟨Z389,Z3651,Z389,Z389⟩,⟨Z1386,Z4850,Z1386,Z1386⟩,⟨(R u108 Z2165 108),Z5601,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2868,(R Z6974 u24 24),Z2868,Z2868⟩⟩,⟨⟨Z922,Z3868,Z922,Z922⟩,⟨(R u29 Z1565 29),(R (R Z5112 u14 14) u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2357 109),Z5854,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z2998,(R Z7311 u75 75),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3304,(R Z7585 u92 92),(R u65 Z26 65)⟩,⟨Z1125,Z4232,Z1125,Z1125⟩,⟨Z1847,Z5243,Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z6610,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z277,Z3506,Z7739,Z277⟩,⟨Z1250,(R (R Z4752 u14 14) u78 78),Z1250,Z1250⟩,⟨Z2030,Z5428,Z2030,Z2030⟩,⟨Z2773,(R (R Z6835 u68 68) u92 92),Z2773,Z2773⟩⟩,⟨⟨Z528,Z3724,Z528,Z528⟩,⟨Z1426,(R (R Z5057 u14 14) u78 78),Z1426,Z1426⟩,⟨(R u108 Z2223 108),Z5658,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2886,(R Z7054 u75 75),Z2886,Z2886⟩⟩,⟨⟨Z959,Z4008,Z959,Z959⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5132 u14 14) u78 78),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u108 Z2472 108),(R Z5999 u68 68),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨(R u127 Z3042 127),(R (R Z7351 u75 75) u92 92),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3333,(R (R Z7640 u24 24) u92 92),(R u1 Z45 1)⟩,⟨Z1145,Z4356,Z1145,Z1145⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5298,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2659,(R Z6721 u68 68),Z2659,Z2659⟩⟩,⟨⟨Z314,Z3572,Z7784,Z314⟩,⟨Z1307,Z4781,Z1307,Z1307⟩,⟨(R u103 Z2057 103),Z5499,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2794,(R Z6857 u68 68),Z2794,Z2794⟩⟩,⟨⟨(R Z745 u16 16),Z3773,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z5075 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5719,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z2946,Z7087,Z2946,Z2946⟩⟩,⟨⟨Z991,(R (R Z4135 u14 14) u78 78),Z991,Z991⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5152 u14 14) u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),Z6118,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u108 Z3081 108),(R (R Z7387 u64 64) u75 75),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3392,(R Z7665 u24 24),(R u65 Z126 65)⟩,⟨Z1184,Z4452,Z1184,Z1184⟩,⟨Z1956,Z5338,Z1956,Z1956⟩,⟨Z2678,(R (R Z6766 u68 68) u75 75),Z2678,Z2678⟩⟩,⟨⟨(R u103 Z346 103),Z3616,Z7844,(R u103 Z346 103)⟩,⟨(R (R Z1356 u74 74) u92 92),Z4814,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨Z2083,Z5538,Z2083,Z2083⟩,⟨(R u127 Z2828 127),(R Z6911 u74 74),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3825,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1504 29),(R (R Z5093 u14 14) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2312 45),Z5779,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2979,(R Z7151 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z1022,(R (R Z4154 u14 14) u78 78),Z1022,Z1022⟩,⟨Z1760,(R (R Z5179 u14 14) u78 78),Z1760,Z1760⟩,⟨(R u49 Z2526 49),(R Z6402 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3183,(R Z7510 u24 24),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u127 Z3292 127),Z7559,(R u1 Z10 1)⟩,⟨Z1095,(R (R Z4180 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1824,Z5210,Z1824,Z1824⟩,⟨(R u49 Z2578 49),Z6534,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z247,Z3467,(R Z7720 u92 92),Z247⟩,⟨Z1238,Z4576,Z1238,Z1238⟩,⟨(R u103 Z2009 103),Z5385,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2750,(R (R (R Z6818 u24 24) u68 68) u92 92),Z2750,Z2750⟩⟩,⟨⟨(R u80 Z399 80),Z3672,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R Z1408 u92 92),Z4857,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u108 Z2176 108),Z5610,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2873,(R (R Z6981 u24 24) u64 64),Z2873,Z2873⟩⟩,⟨⟨Z927,Z3876,Z927,Z927⟩,⟨(R u93 Z1582 93),(R (R Z5117 u14 14) u78 78),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2363 109),Z5866,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3021 u63 63),(R (R Z7320 u24 24) u75 75),(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3310,Z7610,(R u65 Z30 65)⟩,⟨Z1132,Z4248,Z1132,Z1132⟩,⟨(R u108 Z1855 108),Z5253,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2616 113),Z6658,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z289,Z3528,Z7746,Z289⟩,⟨Z1254,(R (R Z4756 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2044,Z5439,Z2044,Z2044⟩,⟨Z2777,(R Z6840 u68 68),Z2777,Z2777⟩⟩,⟨⟨Z532,Z3739,Z532,Z532⟩,⟨(R Z1437 u12 12),(R (R Z5061 u14 14) u78 78),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u108 Z2270 108),Z5667,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2890,(R Z7058 u75 75),Z2890,Z2890⟩⟩,⟨⟨Z969,Z4030,Z969,Z969⟩,⟨(R u80 Z1642 80),(R (R Z5136 u14 14) u78 78),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R (R Z6026 u64 64) u68 68),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3052,(R Z7357 u75 75),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3341,(R Z7644 u24 24),(R (R Z87 u68 68) u74 74)⟩,⟨Z1161,Z4380,Z1161,Z1161⟩,⟨Z1934,Z5304,Z1934,Z1934⟩,⟨Z2665,(R Z6728 u68 68),Z2665,Z2665⟩⟩,⟨⟨Z329,Z3581,(R Z7790 u64 64),Z329⟩,⟨Z1316,Z4789,Z1316,Z1316⟩,⟨(R u103 Z2061 103),Z5512,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R (R Z2812 u39 39) u63 63),(R (R Z6862 u64 64) u68 68),(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩,⟨⟨(R (R Z776 u75 75) u111 111),Z3797,(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,⟨(R u93 Z1486 93),(R (R Z5079 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u108 Z2289 108),Z5735,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z2958,(R Z7096 u92 92),Z2958,Z2958⟩⟩,⟨⟨Z998,(R (R Z4139 u14 14) u78 78),Z998,Z998⟩,⟨Z1734,(R (R Z5158 u14 14) u78 78),Z1734,Z1734⟩,⟨(R u113 Z2512 113),Z6150,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3089,Z7493,Z3089,Z3089⟩⟩⟩,⟨⟨⟨Z147,Z3399,(R (R Z7677 u24 24) u64 64),Z147⟩,⟨Z1195,Z4496,Z1195,Z1195⟩,⟨Z1963,Z5349,Z1963,Z1963⟩,⟨(R u49 Z2682 49),(R (R Z6773 u68 68) u75 75),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z357,Z3620,Z357,Z357⟩,⟨Z1360,Z4822,Z1360,Z1360⟩,⟨(R u109 Z2115 109),Z5554,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u127 (R u103 Z2833 103) 127),(R Z6922 u75 75),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3847,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1527 93),(R (R Z5098 u14 14) u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2322 109),Z5797,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2985,(R (R Z7180 u74 74) u75 75),Z2985,Z2985⟩⟩,⟨⟨(R Z1038 u68 68),(R (R Z4163 u14 14) u78 78),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1765,(R (R Z5184 u14 14) u78 78),Z1765,Z1765⟩,⟨(R u49 Z2531 49),(R Z6446 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3201,(R Z7517 u92 92),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3296 127),(R Z7568 u24 24),(R u1 Z18 1)⟩,⟨Z1114,Z4194,Z1114,Z1114⟩,⟨Z1831,Z5229,Z1831,Z1831⟩,⟨(R u49 Z2588 49),(R Z6566 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z259,Z3493,(R (R Z7726 u64 64) u92 92),Z259⟩,⟨Z1242,Z4616,Z1242,Z1242⟩,⟨(R u103 Z2016 103),Z5401,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2762,(R (R Z6823 u24 24) u68 68),Z2762,Z2762⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z3689,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R Z1412 u75 75),Z4872,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2205,Z5620,Z2205,Z2205⟩,⟨Z2878,(R Z6987 u92 92),Z2878,Z2878⟩⟩,⟨⟨Z932,Z3881,Z932,Z932⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5122 u14 14) u78 78),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2395 45),(R Z5958 u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u127 Z3030 127),(R (R Z7333 u24 24) u75 75),(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3319,Z7625,(R u1 Z36 1)⟩,⟨Z1136,Z4300,Z1136,Z1136⟩,⟨(R Z1867 u68 68),Z5272,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2633,Z6674,Z2633,Z2633⟩⟩,⟨⟨Z296,Z3534,(R Z7758 u64 64),Z296⟩,⟨(R u29 Z1267 29),(R (R Z4761 u14 14) u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2048,Z5452,Z2048,Z2048⟩,⟨Z2781,(R Z6845 u68 68),Z2781,Z2781⟩⟩,⟨⟨(R Z536 u12 12),Z3760,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1469 29),(R (R Z5066 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5698,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u49 Z2895 49),(R Z7063 u75 75),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z979,(R (R Z4124 u14 14) u78 78),Z979,Z979⟩,⟨(R Z1654 u92 92),(R (R Z5142 u14 14) u78 78),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2492 49),(R Z6054 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3067,(R Z7365 u75 75),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3355,(R Z7652 u24 24),(R u1 Z91 1)⟩,⟨(R Z1170 u24 24),Z4388,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1943,Z5322,Z1943,Z1943⟩,⟨Z2670,(R (R Z6736 u24 24) u68 68),Z2670,Z2670⟩⟩,⟨⟨(R u103 Z335 103),Z3589,Z7810,(R u103 Z335 103)⟩,⟨Z1327,Z4796,Z1327,Z1327⟩,⟨(R u103 Z2065 103),Z5522,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2817,(R (R Z6873 u64 64) u68 68),Z2817,Z2817⟩⟩,⟨⟨(R u80 Z811 80),Z3803,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1491 93),(R (R Z5084 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2300 45),Z5741,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2964,(R Z7115 u24 24),Z2964,Z2964⟩⟩,⟨⟨Z1005,(R (R Z4144 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1750,(R (R Z5162 u14 14) u78 78),Z1750,Z1750⟩,⟨(R u113 Z2516 113),(R (R Z6246 u24 24) u75 75),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7501 u24 24) u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3418,(R Z7685 u24 24),(R Z163 u12 12)⟩,⟨Z1199,Z4516,Z1199,Z1199⟩,⟨Z1967,Z5358,Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R Z6796 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3637,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1370,Z4831,Z1370,Z1370⟩,⟨(R u109 Z2128 109),Z5574,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2846,Z6953,Z2846,Z2846⟩⟩,⟨⟨Z900,Z3857,Z900,Z900⟩,⟨(R u93 Z1533 93),(R (R Z5103 u14 14) u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2329,Z5807,Z2329,Z2329⟩,⟨Z2990,(R (R (R Z7237 u24 24) u64 64) u74 74),Z2990,Z2990⟩⟩,⟨⟨Z1042,(R (R Z4167 u14 14) u78 78),Z1042,Z1042⟩,⟨(R Z1791 u39 39),(R (R Z5190 u14 14) u78 78),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2551 113),(R Z6454 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3208 u125 125),Z7526,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3300 127),(R Z7576 u24 24),(R u65 Z22 65)⟩,⟨(R Z1119 u24 24),Z4210,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1840 u44 44),Z5237,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2602 113),Z6582,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3500,(R (R Z7732 u64 64) u92 92),(R Z268 u14 14)⟩,⟨Z1246,Z4697,Z1246,Z1246⟩,⟨(R (R u103 Z2025 103) u111 111),Z5419,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2769,(R (R Z6829 u68 68) u92 92),Z2769,Z2769⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z3710,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1418,Z4887,Z1418,Z1418⟩,⟨(R Z2211 u44 44),Z5645,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2882,Z7013,Z2882,Z2882⟩⟩,⟨⟨Z941,Z3986,Z941,Z941⟩,⟨Z1606,(R (R Z5127 u14 14) u78 78),Z1606,Z1606⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z5986 u68 68) u92 92),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3035,(R (R (R Z7342 u24 24) u64 64) u75 75),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3325,(R (R Z7635 u24 24) u92 92),(R u1 Z41 1)⟩,⟨Z1140,Z4328,Z1140,Z1140⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5282,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2647,(R Z6717 u68 68),Z2647,Z2647⟩⟩,⟨⟨Z300,Z3542,Z7770,Z300⟩,⟨(R u93 Z1292 93),(R (R Z4765 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2053 u39 39),Z5476,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2785,(R Z6850 u68 68),Z2785,Z2785⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3764,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1473 29),(R (R Z5070 u14 14) u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2280 108),Z5708,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u113 Z2933 113),(R (R Z7067 u64 64) u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z985,(R (R Z4130 u14 14) u78 78),Z985,Z985⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5146 u14 14) u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2502 49),Z6078,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R Z7369 u64 64) u75 75),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3373,(R Z7661 u24 24),(R u1 Z101 1)⟩,⟨Z1177,Z4422,Z1177,Z1177⟩,⟨Z1948,Z5333,Z1948,Z1948⟩,⟨Z2674,(R (R Z6747 u64 64) u68 68),Z2674,Z2674⟩⟩,⟨⟨(R u103 Z342 103),Z3596,(R Z7817 u64 64),(R u103 Z342 103)⟩,⟨Z1342,Z4801,Z1342,Z1342⟩,⟨Z2071,Z5533,Z2071,Z2071⟩,⟨(R u127 (R u103 Z2821 103) 127),(R Z6889 u24 24),(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z3820,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5089 u14 14) u78 78),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2304 45),Z5757,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2973,(R Z7122 u92 92),Z2973,Z2973⟩⟩,⟨⟨(R Z1014 u24 24),(R (R Z4148 u14 14) u78 78),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1756,(R (R Z5174 u14 14) u78 78),Z1756,Z1756⟩,⟨(R u113 Z2521 113),(R Z6358 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3179 u64 64),(R Z7506 u24 24),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3427,(R Z7692 u92 92),(R Z167 u12 12)⟩,⟨Z1230,Z4538,Z1230,Z1230⟩,⟨Z1971,Z5367,Z1971,Z1971⟩,⟨Z2737,(R Z6802 u68 68),Z2737,Z2737⟩⟩,⟨⟨(R u80 Z381 80),Z3644,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1382,Z4838,Z1382,Z1382⟩,⟨(R Z2157 u44 44),Z5588,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6959 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z907,Z3861,Z907,Z907⟩,⟨(R u29 Z1554 29),(R (R Z5108 u14 14) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2334 45),Z5843,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2994,(R (R Z7271 u64 64) u74 74),Z2994,Z2994⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z4171 u14 14) u78 78),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z1808 103),Z5198,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2555 113),(R Z6474 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u127 Z3246 127),Z7540,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R Z7545 u64 64),(R u1 Z5 1)⟩,⟨(R u93 Z1082 93),(R (R Z4176 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1819,Z5205,Z1819,Z1819⟩,⟨Z2575,(R Z6510 u92 92),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z232 65),Z3463,(R Z7709 u92 92),(R u65 Z232 65)⟩,⟨Z1235,Z4548,Z1235,Z1235⟩,⟨Z1976,Z5378,Z1976,Z1976⟩,⟨Z2747,(R Z6812 u68 68),Z2747,Z2747⟩⟩,⟨⟨(R u80 Z393 80),Z3652,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1401,Z4852,Z1401,Z1401⟩,⟨Z2170,Z5603,Z2170,Z2170⟩,⟨Z2870,(R Z6976 u24 24),Z2870,Z2870⟩⟩,⟨⟨Z923,Z3873,Z923,Z923⟩,⟨(R u29 Z1567 29),(R (R Z5113 u14 14) u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2358 109),Z5855,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z2999,(R Z7312 u75 75),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3305,(R (R Z7587 u64 64) u92 92),(R u65 Z27 65)⟩,⟨Z1127,Z4234,Z1127,Z1127⟩,⟨(R u108 Z1849 108),Z5244,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2613 113),Z6622,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z283,Z3510,(R Z7740 u64 64),Z283⟩,⟨Z1251,(R (R Z4753 u14 14) u78 78),Z1251,Z1251⟩,⟨Z2041,Z5432,Z2041,Z2041⟩,⟨Z2774,(R (R Z6836 u68 68) u92 92),Z2774,Z2774⟩⟩,⟨⟨Z529,Z3733,Z529,Z529⟩,⟨Z1428,(R (R Z5058 u14 14) u78 78),Z1428,Z1428⟩,⟨Z2229,Z5659,Z2229,Z2229⟩,⟨Z2887,(R Z7055 u75 75),Z2887,Z2887⟩⟩,⟨⟨Z960,Z4012,Z960,Z960⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5133 u14 14) u78 78),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u108 Z2473 108),(R Z6006 u68 68),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨(R u127 Z3043 127),(R Z7353 u75 75),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3335,(R (R Z7641 u24 24) u92 92),(R u65 Z67 65)⟩,⟨Z1146,Z4364,Z1146,Z1146⟩,⟨Z1924,Z5300,Z1924,Z1924⟩,⟨Z2660,(R Z6723 u68 68),Z2660,Z2660⟩⟩,⟨⟨Z317,Z3574,Z7785,Z317⟩,⟨Z1309,Z4782,Z1309,Z1309⟩,⟨(R u103 Z2058 103),Z5500,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R (R Z2808 u39 39) u63 63),(R Z6858 u68 68),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨(R Z747 u16 16),Z3774,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1483 29),(R (R Z5076 u14 14) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5720,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z2950,Z7089,Z2950,Z2950⟩⟩,⟨⟨Z992,(R (R Z4136 u14 14) u78 78),Z992,Z992⟩,⟨Z1712,(R (R Z5153 u14 14) u78 78),Z1712,Z1712⟩,⟨(R u113 Z2509 113),(R Z6122 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3083,(R Z7390 u75 75),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3393,(R (R Z7666 u24 24) u64 64),(R u65 Z127 65)⟩,⟨Z1186,Z4458,Z1186,Z1186⟩,⟨Z1957,Z5340,Z1957,Z1957⟩,⟨Z2679,(R (R Z6769 u68 68) u75 75),Z2679,Z2679⟩⟩,⟨⟨Z347,Z3617,Z7846,Z347⟩,⟨(R (R Z1357 u74 74) u92 92),Z4815,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u45 Z2084 45),Z5539,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2829 103),(R Z6912 u74 74),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3827,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1505 29),(R (R Z5095 u14 14) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2314 109),Z5780,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2982,(R Z7162 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z1028,(R (R Z4155 u14 14) u78 78),Z1028,Z1028⟩,⟨Z1761,(R (R Z5180 u14 14) u78 78),Z1761,Z1761⟩,⟨(R u49 Z2528 49),(R Z6406 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3195,(R (R Z7511 u24 24) u64 64),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u127 Z3293 127),(R Z7560 u64 64),(R u1 Z11 1)⟩,⟨Z1101,(R (R Z4182 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1825,Z5217,Z1825,Z1825⟩,⟨(R u49 Z2579 49),Z6538,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z250,Z3488,(R (R Z7722 u64 64) u92 92),Z250⟩,⟨Z1239,Z4584,Z1239,Z1239⟩,⟨(R u103 Z2010 103),Z5386,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2754,(R (R Z6819 u24 24) u68 68),Z2754,Z2754⟩⟩,⟨⟨(R Z402 u68 68),Z3674,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨(R (R Z1409 u75 75) u92 92),Z4859,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨Z2179,Z5611,Z2179,Z2179⟩,⟨Z2875,(R Z6982 u92 92),Z2875,Z2875⟩⟩,⟨⟨Z928,Z3877,Z928,Z928⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5118 u14 14) u78 78),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R Z2381 u78 78),(R Z5907 u24 24),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3023,(R Z7323 u75 75),Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3316,(R Z7611 u64 64),(R u65 Z31 65)⟩,⟨Z1133,Z4254,Z1133,Z1133⟩,⟨Z1856,Z5255,Z1856,Z1856⟩,⟨(R u113 Z2617 113),Z6666,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z292,Z3530,(R Z7747 u64 64),Z292⟩,⟨(R u29 Z1255 29),(R (R Z4757 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2045,Z5441,Z2045,Z2045⟩,⟨Z2778,(R Z6842 u68 68),Z2778,Z2778⟩⟩,⟨⟨(R Z533 u12 12),Z3756,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R Z1438 u12 12),(R (R Z5062 u14 14) u78 78),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u108 Z2271 108),Z5669,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2891,(R Z7059 u75 75),Z2891,Z2891⟩⟩,⟨⟨Z970,Z4036,Z970,Z970⟩,⟨(R u80 Z1646 80),(R (R Z5138 u14 14) u78 78),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z6030,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3054,(R Z7358 u75 75),Z3054,Z3054⟩⟩⟩,⟨⟨⟨Z88,Z3351,(R Z7646 u24 24),Z88⟩,⟨Z1164,Z4382,Z1164,Z1164⟩,⟨Z1936,Z5305,Z1936,Z1936⟩,⟨Z2666,(R (R Z6730 u64 64) u68 68),Z2666,Z2666⟩⟩,⟨⟨(R u103 Z330 103),Z3582,Z7805,(R u103 Z330 103)⟩,⟨Z1321,Z4790,Z1321,Z1321⟩,⟨(R u103 Z2062 103),Z5516,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R (R Z2813 u39 39) u63 63),(R Z6869 u68 68),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z3799,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1487 93),(R (R Z5081 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2297 45),Z5736,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2959,(R (R Z7107 u24 24) u92 92),Z2959,Z2959⟩⟩,⟨⟨Z999,(R (R Z4140 u14 14) u78 78),Z999,Z999⟩,⟨Z1735,(R (R Z5159 u14 14) u78 78),Z1735,Z1735⟩,⟨(R u113 Z2513 113),(R Z6166 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u108 Z3090 108),Z7495,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨Z148,Z3412,(R Z7680 u24 24),Z148⟩,⟨Z1196,Z4502,Z1196,Z1196⟩,⟨Z1964,Z5352,Z1964,Z1964⟩,⟨Z2705,(R Z6793 u68 68),Z2705,Z2705⟩⟩,⟨⟨Z360,Z3632,Z360,Z360⟩,⟨Z1362,Z4823,Z1362,Z1362⟩,⟨(R u109 Z2116 109),Z5567,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2840,Z6946,Z2840,Z2840⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3852,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1528 93),(R (R Z5099 u14 14) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2324 109),Z5800,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2987,(R (R Z7203 u24 24) u74 74),Z2987,Z2987⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R (R Z4164 u14 14) u78 78),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R Z1787 u39 39),(R (R Z5185 u14 14) u78 78),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2532 49),(R (R Z6449 u24 24) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3205 u125 125),(R (R Z7521 u64 64) u92 92),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3297 127),(R Z7570 u24 24),(R u65 Z19 65)⟩,⟨(R Z1116 u24 24),Z4196,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1834,Z5230,Z1834,Z1834⟩,⟨(R u49 Z2589 49),(R Z6567 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z260,Z3495,(R Z7727 u92 92),Z260⟩,⟨Z1243,Z4656,Z1243,Z1243⟩,⟨(R u103 Z2019 103),Z5408,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2763,(R (R Z6825 u24 24) u68 68),Z2763,Z2763⟩⟩,⟨⟨Z469,Z3690,Z469,Z469⟩,⟨Z1414,Z4873,Z1414,Z1414⟩,⟨Z2208,Z5633,Z2208,Z2208⟩,⟨Z2879,(R (R Z6991 u64 64) u92 92),Z2879,Z2879⟩⟩,⟨⟨Z933,(R (R Z3978 u14 14) u78 78),Z933,Z933⟩,⟨(R u93 Z1593 93),(R (R Z5123 u14 14) u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,(R Z5974 u68 68),Z2435,Z2435⟩,⟨(R u127 Z3031 127),(R (R Z7334 u24 24) u75 75),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3320,(R Z7626 u64 64),(R u1 Z37 1)⟩,⟨Z1137,Z4314,Z1137,Z1137⟩,⟨Z1871,Z5278,Z1871,Z1871⟩,⟨Z2639,Z6682,Z2639,Z2639⟩⟩,⟨⟨(R Z297 u78 78),Z3536,Z7759,(R Z297 u78 78)⟩,⟨(R u93 Z1281 93),(R (R Z4762 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2049,Z5458,Z2049,Z2049⟩,⟨Z2782,(R Z6846 u68 68),Z2782,Z2782⟩⟩,⟨⟨(R Z537 u12 12),Z3761,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1470 29),(R (R Z5067 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5699,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u113 Z2921 113),(R Z7064 u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z980,(R (R Z4126 u14 14) u78 78),Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5143 u14 14) u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2495 49),(R Z6055 u24 24),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z7366 u75 75),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3357,(R Z7654 u24 24),(R u1 Z92 1)⟩,⟨(R Z1171 u24 24),Z4400,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1945,Z5327,Z1945,Z1945⟩,⟨Z2671,(R (R Z6737 u68 68) u92 92),Z2671,Z2671⟩⟩,⟨⟨(R u103 Z336 103),Z3591,(R Z7811 u64 64),(R u103 Z336 103)⟩,⟨Z1328,Z4797,Z1328,Z1328⟩,⟨(R u103 Z2066 103),Z5523,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u127 Z2818 127),(R Z6876 u68 68),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u80 Z812 80),Z3806,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1493 93),(R (R Z5085 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2301 45),Z5744,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2965,(R Z7116 u24 24),Z2965,Z2965⟩⟩,⟨⟨Z1009,(R (R Z4145 u14 14) u78 78),Z1009,Z1009⟩,⟨Z1751,(R (R Z5163 u14 14) u78 78),Z1751,Z1751⟩,⟨(R u113 Z2517 113),(R Z6274 u75 75),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7502 u24 24),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨Z164,Z3420,(R (R Z7686 u24 24) u64 64),Z164⟩,⟨Z1200,Z4518,Z1200,Z1200⟩,⟨Z1968,Z5360,Z1968,Z1968⟩,⟨(R u113 Z2720 113),(R Z6798 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3639,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1374,Z4834,Z1374,Z1374⟩,⟨Z2133,Z5577,Z2133,Z2133⟩,⟨Z2852,Z6954,Z2852,Z2852⟩⟩,⟨⟨Z901,Z3858,Z901,Z901⟩,⟨(R u93 Z1535 93),(R (R Z5104 u14 14) u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2330 45),Z5808,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2991,(R (R Z7240 u74 74) u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4168 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1796 103),Z5193,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2552 113),(R Z6458 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3209 u125 125),Z7527,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3301,(R (R Z7577 u24 24) u64 64),(R u65 Z23 65)⟩,⟨(R Z1121 u24 24),Z4212,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1844 u44 44),Z5240,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2603 113),(R Z6598 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3501,Z7733,(R Z269 u14 14)⟩,⟨Z1247,Z4702,Z1247,Z1247⟩,⟨(R (R u103 Z2027 103) u111 111),Z5420,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2770,(R (R Z6831 u68 68) u92 92),Z2770,Z2770⟩⟩,⟨⟨(R Z483 u12 12),Z3713,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1420,Z4892,Z1420,Z1420⟩,⟨(R Z2212 u44 44),Z5653,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2883,(R Z7015 u64 64),Z2883,Z2883⟩⟩,⟨⟨Z953,Z3990,Z953,Z953⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5128 u14 14) u78 78),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5990 u68 68),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u127 Z3037 127),(R (R Z7344 u75 75) u92 92),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3326,(R (R Z7637 u24 24) u92 92),(R u1 Z42 1)⟩,⟨Z1142,Z4330,Z1142,Z1142⟩,⟨(R u109 Z1905 109),Z5283,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2648,(R Z6718 u68 68),Z2648,Z2648⟩⟩,⟨⟨Z302,Z3563,Z7773,Z302⟩,⟨(R u93 Z1293 93),(R (R Z4766 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2054 u39 39),Z5489,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2786,(R Z6853 u68 68),Z2786,Z2786⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3765,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1474 29),(R (R Z5071 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5713,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u113 Z2934 113),Z7082,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z986,(R (R Z4131 u14 14) u78 78),Z986,Z986⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5148 u14 14) u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2505 49),Z6082,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z7371 u75 75),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3375,(R Z7662 u24 24),(R u1 Z102 1)⟩,⟨Z1179,Z4426,Z1179,Z1179⟩,⟨Z1950,Z5335,Z1950,Z1950⟩,⟨Z2675,(R (R (R Z6753 u68 68) u74 74) u92 92),Z2675,Z2675⟩⟩,⟨⟨Z343,Z3613,Z7835,Z343⟩,⟨Z1351,Z4808,Z1351,Z1351⟩,⟨Z2072,Z5535,Z2072,Z2072⟩,⟨(R u127 Z2822 127),(R Z6890 u92 92),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u80 Z823 80),Z3821,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1500,(R (R Z5090 u14 14) u78 78),Z1500,Z1500⟩,⟨(R u45 Z2305 45),Z5759,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2975,(R (R Z7127 u64 64) u92 92),Z2975,Z2975⟩⟩,⟨⟨(R Z1015 u24 24),(R (R Z4150 u14 14) u78 78),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1757,(R (R Z5175 u14 14) u78 78),Z1757,Z1757⟩,⟨Z2522,Z6378,Z2522,Z2522⟩,⟨(R Z3180 u64 64),(R Z7507 u24 24),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3428,(R Z7694 u92 92),(R u1 Z195 1)⟩,⟨Z1231,Z4540,Z1231,Z1231⟩,⟨Z1972,Z5368,Z1972,Z1972⟩,⟨Z2738,(R (R Z6805 u64 64) u68 68),Z2738,Z2738⟩⟩,⟨⟨Z382,Z3645,Z382,Z382⟩,⟨Z1383,Z4842,Z1383,Z1383⟩,⟨(R Z2158 u44 44),Z5591,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6960 u92 92),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z908,Z3863,Z908,Z908⟩,⟨(R u29 Z1555 29),(R (R Z5109 u14 14) u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2335 45),Z5844,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2995,(R Z7285 u74 74),Z2995,Z2995⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z4172 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z1809 103),Z5199,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2556 113),(R Z6478 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u127 Z3255 127),Z7541,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7552,(R u1 Z8 1)⟩,⟨(R u93 Z1083 93),(R (R Z4178 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,Z5206,Z1821,Z1821⟩,⟨(R u49 Z2576 49),(R Z6514 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3464,(R (R Z7711 u64 64) u92 92),(R u65 Z233 65)⟩,⟨Z1236,Z4554,Z1236,Z1236⟩,⟨(R u103 Z2004 103),Z5379,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2748,(R Z6813 u68 68),Z2748,Z2748⟩⟩,⟨⟨(R u80 Z394 80),Z3654,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1404,Z4855,Z1404,Z1404⟩,⟨(R u108 Z2173 108),Z5605,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2871,(R Z6978 u24 24),Z2871,Z2871⟩⟩,⟨⟨Z924,Z3874,Z924,Z924⟩,⟨(R u93 Z1580 93),(R (R Z5115 u14 14) u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2360 109),Z5863,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3003,(R Z7314 u75 75),Z3003,Z3003⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3306,Z7606,(R u65 Z28 65)⟩,⟨Z1128,Z4236,Z1128,Z1128⟩,⟨Z1850,Z5245,Z1850,Z1850⟩,⟨(R u113 Z2614 113),(R Z6626 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z285,Z3512,Z7742,Z285⟩,⟨Z1252,(R (R Z4754 u14 14) u78 78),Z1252,Z1252⟩,⟨Z2042,Z5434,Z2042,Z2042⟩,⟨Z2775,(R (R (R Z6838 u64 64) u68 68) u92 92),Z2775,Z2775⟩⟩,⟨⟨Z530,Z3735,Z530,Z530⟩,⟨Z1431,(R (R Z5059 u14 14) u78 78),Z1431,Z1431⟩,⟨(R (R Z2241 u75 75) u111 111),Z5660,(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨Z2888,(R (R Z7056 u24 24) u75 75),Z2888,Z2888⟩⟩,⟨⟨Z967,Z4016,Z967,Z967⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5134 u14 14) u78 78),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z6010 u68 68),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R u127 Z3044 127),(R Z7354 u75 75),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3337,(R (R (R Z7642 u24 24) u64 64) u92 92),(R u65 Z68 65)⟩,⟨Z1147,Z4376,Z1147,Z1147⟩,⟨Z1925,Z5301,Z1925,Z1925⟩,⟨Z2661,(R Z6725 u68 68),Z2661,Z2661⟩⟩,⟨⟨(R Z322 u39 39),Z3575,(R Z7786 u64 64),(R Z322 u39 39)⟩,⟨Z1311,Z4785,Z1311,Z1311⟩,⟨(R u103 Z2059 103),Z5501,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2810 u39 39),(R Z6860 u68 68),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z748 u16 16),Z3793,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z5077 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5721,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z2953,(R Z7094 u64 64),Z2953,Z2953⟩⟩,⟨⟨Z993,(R (R Z4137 u14 14) u78 78),Z993,Z993⟩,⟨Z1723,(R (R Z5154 u14 14) u78 78),Z1723,Z1723⟩,⟨(R u113 Z2510 113),Z6138,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u108 Z3084 108),(R Z7489 u24 24),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3395,(R Z7674 u24 24),(R u65 Z130 65)⟩,⟨Z1190,Z4470,Z1190,Z1190⟩,⟨Z1961,Z5341,Z1961,Z1961⟩,⟨Z2680,(R (R Z6770 u68 68) u75 75),Z2680,Z2680⟩⟩,⟨⟨Z353,Z3618,(R Z7847 u64 64),Z353⟩,⟨(R Z1358 u74 74),Z4817,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u45 Z2090 45),Z5552,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u127 (R u103 Z2830 103) 127),(R Z6918 u75 75),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3829,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1507 29),(R (R Z5096 u14 14) u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2315 109),Z5783,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2983,Z7165,Z2983,Z2983⟩⟩,⟨⟨(R (R Z1036 u68 68) u92 92),(R (R Z4156 u14 14) u78 78),(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨Z1762,(R (R Z5181 u14 14) u78 78),Z1762,Z1762⟩,⟨(R u49 Z2529 49),Z6426,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3196,(R Z7514 u92 92),Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 Z3294 127),(R Z7563 u64 64),(R u1 Z15 1)⟩,⟨Z1102,(R (R Z4183 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1828,Z5219,Z1828,Z1828⟩,⟨(R u49 Z2586 49),Z6546,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z251,Z3489,(R Z7724 u92 92),Z251⟩,⟨Z1240,Z4606,Z1240,Z1240⟩,⟨(R u103 Z2013 103),Z5398,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2755,(R (R Z6820 u24 24) u68 68),Z2755,Z2755⟩⟩,⟨⟨Z406,Z3677,Z406,Z406⟩,⟨(R (R Z1410 u75 75) u92 92),Z4864,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R Z2187 u74 74),Z5613,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2876,(R Z6984 u92 92),Z2876,Z2876⟩⟩,⟨⟨Z930,Z3878,Z930,Z930⟩,⟨(R u93 Z1590 93),(R (R Z5120 u14 14) u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2383 45),Z5935,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u127 Z3026 127),(R Z7324 u75 75),(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3317,Z7618,(R u65 Z34 65)⟩,⟨Z1134,Z4294,Z1134,Z1134⟩,⟨(R u108 Z1858 108),Z5263,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2626,(R Z6670 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R Z294 u78 78),Z3531,Z7754,(R Z294 u78 78)⟩,⟨(R u29 Z1260 29),(R (R Z4758 u14 14) u78 78),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2046,Z5443,Z2046,Z2046⟩,⟨Z2779,(R Z6843 u68 68),Z2779,Z2779⟩⟩,⟨⟨(R Z534 u12 12),Z3758,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R Z1439 u12 12),(R (R Z5063 u14 14) u78 78),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5674,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z2892,(R Z7060 u75 75),Z2892,Z2892⟩⟩,⟨⟨Z971,(R (R Z4122 u14 14) u78 78),Z971,Z971⟩,⟨(R u80 Z1648 80),(R (R Z5139 u14 14) u78 78),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u80 Z2481 80),Z6046,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3056,(R Z7362 u75 75),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3352,(R Z7649 u24 24),(R u1 Z89 1)⟩,⟨Z1167,Z4384,Z1167,Z1167⟩,⟨Z1937,Z5307,Z1937,Z1937⟩,⟨Z2667,(R Z6734 u68 68),Z2667,Z2667⟩⟩,⟨⟨Z332,Z3585,Z7806,Z332⟩,⟨Z1322,Z4792,Z1322,Z1322⟩,⟨(R u103 Z2063 103),Z5518,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u127 Z2815 127),(R Z6871 u68 68),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z3800,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1489 93),(R (R Z5082 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2298 45),Z5739,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2961,(R Z7110 u24 24),Z2961,Z2961⟩⟩,⟨⟨Z1003,(R (R Z4142 u14 14) u78 78),Z1003,Z1003⟩,⟨Z1736,(R (R Z5160 u14 14) u78 78),Z1736,Z1736⟩,⟨(R u113 Z2514 113),(R (R Z6186 u24 24) u74 74),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u108 Z3092 108),Z7496,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩,⟨⟨⟨Z160,Z3413,(R (R Z7681 u24 24) u64 64),Z160⟩,⟨Z1197,Z4508,Z1197,Z1197⟩,⟨Z1965,Z5353,Z1965,Z1965⟩,⟨(R u113 Z2708 113),(R (R Z6794 u24 24) u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z366,Z3633,Z366,Z366⟩,⟨Z1368,Z4826,Z1368,Z1368⟩,⟨(R u109 Z2121 109),Z5569,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2841,(R Z6947 u24 24),Z2841,Z2841⟩⟩,⟨⟨Z883,Z3854,Z883,Z883⟩,⟨(R u93 Z1530 93),(R (R Z5100 u14 14) u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2326 109),Z5802,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2988,(R Z7207 u74 74),Z2988,Z2988⟩⟩,⟨⟨(R (R Z1040 u68 68) u92 92),(R (R Z4165 u14 14) u78 78),(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨(R Z1788 u39 39),(R (R Z5187 u14 14) u78 78),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2549 113),(R (R Z6450 u24 24) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3206 u125 125),Z7523,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3298 127),(R Z7572 u24 24),(R u65 Z20 65)⟩,⟨(R Z1117 u24 24),Z4200,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1837,Z5233,Z1837,Z1837⟩,⟨(R u49 Z2590 49),Z6570,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z263,Z3496,(R Z7730 u92 92),Z263⟩,⟨Z1244,Z4676,Z1244,Z1244⟩,⟨(R u103 Z2022 103),Z5409,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2764,(R (R Z6826 u24 24) u68 68),Z2764,Z2764⟩⟩,⟨⟨Z479,Z3691,Z479,Z479⟩,⟨Z1415,Z4874,Z1415,Z1415⟩,⟨Z2209,Z5638,Z2209,Z2209⟩,⟨Z2880,Z6995,Z2880,Z2880⟩⟩,⟨⟨Z934,(R (R Z3979 u14 14) u78 78),Z934,Z934⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5124 u14 14) u78 78),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z5978 u68 68),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R u127 Z3032 127),(R (R Z7335 u24 24) u75 75),(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3321,(R Z7629 u64 64),(R u1 Z38 1)⟩,⟨Z1138,Z4316,Z1138,Z1138⟩,⟨(R u45 Z1879 45),Z5279,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2645,(R Z6686 u64 64),Z2645,Z2645⟩⟩,⟨⟨(R Z298 u78 78),Z3538,Z7761,(R Z298 u78 78)⟩,⟨(R u93 Z1286 93),(R (R Z4763 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2050,Z5459,Z2050,Z2050⟩,⟨Z2783,(R (R Z6847 u64 64) u68 68),Z2783,Z2783⟩⟩,⟨⟨Z618,Z3762,Z618,Z618⟩,⟨(R u29 Z1471 29),(R (R Z5068 u14 14) u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5700,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u113 Z2927 113),(R Z7065 u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z983,(R (R Z4127 u14 14) u78 78),Z983,Z983⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5144 u14 14) u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2497 49),(R Z6058 u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3074 u64 64),(R Z7367 u75 75),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3359,(R Z7657 u24 24),(R u1 Z99 1)⟩,⟨(R Z1172 u24 24),Z4404,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1946,Z5330,Z1946,Z1946⟩,⟨Z2672,(R Z6742 u68 68),Z2672,Z2672⟩⟩,⟨⟨Z340,Z3594,Z7812,Z340⟩,⟨Z1329,Z4799,Z1329,Z1329⟩,⟨Z2068,Z5527,Z2068,Z2068⟩,⟨(R u103 Z2819 103),(R (R Z6877 u64 64) u68 68),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z3813,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1494 93),(R (R Z5086 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2302 45),Z5745,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2966,(R (R Z7117 u24 24) u64 64),Z2966,Z2966⟩⟩,⟨⟨(R Z1010 u24 24),(R (R Z4146 u14 14) u78 78),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1752,(R (R Z5172 u14 14) u78 78),Z1752,Z1752⟩,⟨(R u113 Z2518 113),Z6350,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7503 u24 24),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3422,(R Z7689 u92 92),(R Z165 u12 12)⟩,⟨Z1228,Z4520,Z1228,Z1228⟩,⟨Z1969,Z5363,Z1969,Z1969⟩,⟨(R Z2731 u125 125),(R Z6800 u68 68),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3641,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1380,Z4835,Z1380,Z1380⟩,⟨Z2136,Z5578,Z2136,Z2136⟩,⟨(R Z2861 u64 64),Z6956,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z904,Z3859,Z904,Z904⟩,⟨(R Z1552 u78 78),(R (R Z5105 u14 14) u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2331 45),Z5809,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2992,(R (R Z7245 u74 74) u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z4169 u14 14) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z1797 103),Z5195,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2553 113),(R Z6462 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u127 Z3242 127),(R Z7530 u64 64),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3302,(R Z7582 u92 92),(R u65 Z24 65)⟩,⟨Z1122,Z4216,Z1122,Z1122⟩,⟨Z1845,Z5241,Z1845,Z1845⟩,⟨(R u113 Z2604 113),(R Z6599 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z270,Z3503,Z7735,Z270⟩,⟨Z1248,Z4716,Z1248,Z1248⟩,⟨(R (R u103 Z2028 103) u111 111),Z5426,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2771,(R (R Z6833 u68 68) u92 92),Z2771,Z2771⟩⟩,⟨⟨Z524,Z3716,Z524,Z524⟩,⟨Z1422,Z4894,Z1422,Z1422⟩,⟨(R u108 Z2217 108),Z5654,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2884,Z7029,Z2884,Z2884⟩⟩,⟨⟨Z954,Z3997,Z954,Z954⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5129 u14 14) u78 78),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5994 u68 68),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R u127 Z3038 127),(R (R Z7345 u75 75) u92 92),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3328,(R (R Z7638 u24 24) u92 92),(R u1 Z43 1)⟩,⟨Z1143,Z4334,Z1143,Z1143⟩,⟨(R u109 Z1906 109),Z5292,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2651,(R (R Z6719 u24 24) u68 68),Z2651,Z2651⟩⟩,⟨⟨Z305,Z3564,Z7774,Z305⟩,⟨(R u93 Z1299 93),Z4773,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2055 u39 39),Z5490,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2787,(R Z6854 u68 68),Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3767,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1475 29),(R (R Z5073 u14 14) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u108 Z2282 108),Z5714,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u113 Z2939 113),(R Z7083 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z988,(R (R Z4132 u14 14) u78 78),Z988,Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5150 u14 14) u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2506 113),(R Z6098 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3079,(R Z7374 u75 75),Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3382,(R Z7663 u24 24),(R u1 Z103 1)⟩,⟨Z1180,Z4428,Z1180,Z1180⟩,⟨Z1951,Z5336,Z1951,Z1951⟩,⟨Z2676,(R (R Z6754 u68 68) u74 74),Z2676,Z2676⟩⟩,⟨⟨(R u103 Z344 103),Z3614,(R Z7836 u64 64),(R u103 Z344 103)⟩,⟨(R (R Z1354 u74 74) u92 92),Z4810,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨Z2075,Z5536,Z2075,Z2075⟩,⟨(R u103 Z2823 103),Z6898,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z3823,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u29 Z1501 29),(R (R Z5091 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2306 45),Z5771,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2976,(R Z7136 u64 64),Z2976,Z2976⟩⟩,⟨⟨Z1016,(R (R Z4151 u14 14) u78 78),Z1016,Z1016⟩,⟨Z1758,(R (R Z5176 u14 14) u78 78),Z1758,Z1758⟩,⟨(R u49 Z2524 49),Z6382,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3181 u64 64),(R Z7508 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3430,(R Z7697 u92 92),(R u1 Z206 1)⟩,⟨Z1232,Z4542,Z1232,Z1232⟩,⟨Z1973,Z5371,Z1973,Z1973⟩,⟨Z2744,(R (R Z6806 u24 24) u68 68),Z2744,Z2744⟩⟩,⟨⟨(R u80 Z387 80),Z3647,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1384,Z4843,Z1384,Z1384⟩,⟨(R Z2159 u44 44),Z5593,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6970 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z920,Z3864,Z920,Z920⟩,⟨(R u29 Z1556 29),(R (R Z5110 u14 14) u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2337 45),Z5845,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2996,(R (R Z7308 u24 24) u75 75),Z2996,Z2996⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4173 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1810 103),Z5201,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2557 113),(R Z6482 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),Z7542,(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40684 ok40684)
