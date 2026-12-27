import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s42963 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113039213253971786519461942) (lf 134150821412944) (lf 57349)) (node (lf 123158188490896) (lf 3219847) (lf 123158188490896) (lf 123158188490896)) (node (lf 12685058221) (lf 117658213859356) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 9150666030031676768320) (lf 6241820749) (lf 6241820749))) (node (node (lf 1188989885118226438) (lf 139104664527037) (lf 8781316788803793485836) (lf 1188989885118226438)) (node (lf 15772016811) (lf 16912449603) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 12214845494) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 1130522262853320712) (lf 15906709733) (lf 15906709733))) (node (node (lf 10671480971) (lf 3375389) (lf 9076545771971115532324) (lf 10671480971)) (node (lf 11215908654132681342992) (lf 1135006073083625524) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62128917192721) (lf 9298077833243826683932) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722662957) (lf 1130494775867523092) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10256777031044682629126) (lf 3375437) (lf 9076870070726705397868) (lf 10256777031044682629126)) (node (lf 135801968320663) (lf 7084252365015470014480) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 7896071250339426730030) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 62129722499121) (lf 1130522264866586662) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1204363) (lf 2039929) (lf 1108013062084804712) (lf 1204363)) (node (lf 12148056197) (lf 711647910458277904) (lf 12148056197) (lf 12148056197)) (node (lf 8523341871) (lf 131951999451166) (lf 8523341871) (lf 8523341871)) (node (lf 9298167940976408625308) (lf 9298113888429124780108) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 7453250302387237781643) (lf 8523751489) (lf 9076861010750892507148) (lf 7453250302387237781643)) (node (lf 130303739125925) (lf 85770363232284) (lf 130303739125925) (lf 130303739125925)) (node (lf 14564270217) (lf 138551887888456) (lf 14564270217) (lf 14564270217)) (node (lf 7449927751) (lf 738675560435449868) (lf 7449927751) (lf 7449927751))) (node (node (lf 44533509398541) (lf 3309861) (lf 91264834207782) (lf 44533509398541)) (node (lf 8929043885775664726162) (lf 1080973872671359048) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308438262711230546) (lf 8855446048566051340318) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104396091621) (lf 1130538756333289492) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1269787) (lf 3539287) (lf 1269787) (lf 1269787)) (node (lf 1405189058732695604) (lf 8855211853688846254096) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 12691900403601495457864) (lf 8855301945472603127860) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16577896691) (lf 118757658394672) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11074117765) (lf 66528305946681) (lf 5239505895649074839560) (lf 11074117765)) (node (lf 12282290311) (lf 79173293465616) (lf 12282290311) (lf 12282290311)) (node (lf 614467) (lf 11543756844) (lf 614467) (lf 614467)) (node (lf 15101321433) (lf 1117010363788755030) (lf 15101321433) (lf 15101321433))) (node (node (lf 112711552835723) (lf 3219847) (lf 9076861011850404134926) (lf 112711552835723)) (node (lf 25841409253391) (lf 1134996726899245086) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947084) (lf 131955757547606) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 1130533258238197772) (lf 1908841) (lf 1908841))) (node (node (lf 14161191059) (lf 3178801) (lf 130849266335792) (lf 14161191059)) (node (lf 99517816152213) (lf 1117010366271782998) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443482325) (lf 864785694911365164) (lf 16443482325) (lf 16443482325)) (node (lf 1957999) (lf 1130534358420930582) (lf 1957999) (lf 1957999))) (node (node (lf 12684861581) (lf 3195235) (lf 12684861581) (lf 12684861581)) (node (lf 94905178124558540946620442) (lf 9150449830861283524624) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1117015867454570696) (lf 9150485880549023481910) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 112434528969722038816768052) (lf 972878684984377400) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 9597689991) (lf 1121531563521933528) (lf 972852292208951304) (lf 9597689991)) (node (lf 101166211170440) (lf 13423108168) (lf 101166211170440) (lf 101166211170440)) (node (lf 1630279) (lf 112162266251316) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 1130481580922486792) (lf 1990885) (lf 1990885))) (node (node (lf 17043571204107) (lf 3244301) (lf 9076770943156391444500) (lf 17043571204107)) (node (lf 855780147877691534) (lf 94568939765804) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16040845455) (lf 7895981168451274506268) (lf 16040845455) (lf 16040845455)) (node (lf 136905372803273) (lf 85221681266702) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 117110136283283) (lf 3473723) (lf 8560262136579375169606) (lf 117110136283283)) (node (lf 65424767508503) (lf 86871082516496) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748119) (lf 9150666019036560490540) (lf 119311441748119) (lf 119311441748119)) (node (lf 1080995317913796782) (lf 1062939682415673380) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 8191210140077751713934) (lf 3342703) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227824150015983770) (lf 1008885489824694288) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810587) (lf 900825487046672448) (lf 1810587) (lf 1810587)) (node (lf 9298276040563618513108) (lf 1130531063107223622) (lf 9298276040563618513108) (lf 9298276040563618513108))))) (node (node (node (node (lf 548869) (lf 136905775538359) (lf 1044953871208480856) (lf 548869)) (node (lf 1368227) (lf 3473789) (lf 1368227) (lf 1368227)) (node (lf 16980091053) (lf 138548935098396) (lf 16980091053) (lf 16980091053)) (node (lf 6241755165) (lf 1116998269160849472) (lf 6241755165) (lf 6241755165))) (node (node (lf 13490004103) (lf 1139548160517701820) (lf 9002749775282748817420) (lf 13490004103)) (node (lf 24741897609229) (lf 711654507528044572) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333810761) (lf 117660629778496) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443613413) (lf 1071941932593037320) (lf 16443613413) (lf 16443613413))) (node (node (lf 11745222791) (lf 3490077) (lf 1098968476816900132) (lf 11745222791)) (node (lf 11216124835161333661712) (lf 1080963977066709046) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 101553901350691461164236816) (lf 8855446047466539712540) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 68726792429645) (lf 1130504671472320532) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 100615985488019) (lf 3490125) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 9150287701274697891856) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 9150485876150976970798) (lf 1777753) (lf 1777753)) (node (lf 7583965233) (lf 1071947981182058534) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 1089541) (lf 66528440393785) (lf 1099008061853302892) (lf 1089541)) (node (lf 8412526040113556504708) (lf 810727101253836816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575583) (lf 95669054717996) (lf 12953575583) (lf 12953575583)) (node (lf 8523604055) (lf 8855446073854818779212) (lf 8523604055) (lf 8523604055))) (node (node (lf 42333143932939) (lf 8389599297) (lf 6789077437138304417806) (lf 42333143932939)) (node (lf 846771849111306380) (lf 819744752982736926) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663051) (lf 123158993305676) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 85221546786828) (lf 6912794663) (lf 6912794663))) (node (node (lf 10035389090457605750796) (lf 3260711) (lf 972868784883367974) (lf 10035389090457605750796)) (node (lf 29140480991253) (lf 109959619084355) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308438262509879316) (lf 1116979577463177246) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104396091565) (lf 85222217875478) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1302683) (lf 3342681) (lf 1302683) (lf 1302683)) (node (lf 12953526455) (lf 7084333429808762830864) (lf 12953526455) (lf 12953526455)) (node (lf 119311441764553) (lf 8855337974269622157364) (lf 119311441764553) (lf 119311441764553)) (node (lf 16577880243) (lf 129752774836272) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1351813) (lf 66527500640313) (lf 8781280757807751200776) (lf 1351813)) (node (lf 127005338427527) (lf 10603749406) (lf 127005338427527) (lf 127005338427527)) (node (lf 13758963845) (lf 109962840309806) (lf 13758963845) (lf 13758963845)) (node (lf 876645) (lf 9298276029010826690656) (lf 876645) (lf 876645))) (node (node (lf 112711552868493) (lf 3326211) (lf 9076473705580984451092) (lf 112711552868493)) (node (lf 91276186993368266130636814) (lf 783720904101576748) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13758980237) (lf 131956428636256) (lf 13758980237) (lf 13758980237)) (node (lf 13282196222757368004680) (lf 1130537656284774412) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7748434236364146507923) (lf 3391797) (lf 1071984262045827120) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 1117015863829921888) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 8855337969871575646252) (lf 1761367) (lf 1761367)) (node (lf 69826438291503) (lf 747687708499165220) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8117414155484147122316) (lf 3211625) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548443) (lf 7896107262643771342864) (lf 1548443) (lf 1548443)) (node (lf 761931) (lf 9150548930943806783542) (lf 761931) (lf 761931)) (node (lf 139104664576213) (lf 1062950677531951160) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 10134610055) (lf 1121531562716496056) (lf 8560262102494514708488) (lf 10134610055)) (node (lf 127555698213000) (lf 14227767363) (lf 127555698213000) (lf 127555698213000)) (node (lf 98531217821732469624815622) (lf 131953475846196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 738675560167014408) (lf 1892515) (lf 1892515))) (node (node (lf 25840603750407) (lf 3293455) (lf 9002749780780306956310) (lf 25840603750407)) (node (lf 1071961176664227982) (lf 918829992434565166) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130856783528078) (lf 8264925057125391384604) (lf 130856783528078) (lf 130856783528078)) (node (lf 9150666052579048063176) (lf 1130531059349127182) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 810733704834072708) (lf 3375425) (lf 1044953867785797712) (lf 810733704834072708)) (node (lf 93694038668630720082395158) (lf 100065222246416) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415303) (lf 7084360467899201519662) (lf 135804250415303) (lf 135804250415303)) (node (lf 62129856946225) (lf 1130537657895387172) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12953313425) (lf 3195253) (lf 12953313425) (lf 12953313425)) (node (lf 4362575901) (lf 9298275985030361579536) (lf 4362575901) (lf 4362575901)) (node (lf 1826971) (lf 918839885556187200) (lf 1826971) (lf 1826971)) (node (lf 9298262528114529304756) (lf 1098987171132375110) (lf 9298262528114529304756) (lf 9298262528114529304756))))) (node (node (node (node (lf 77978150488493595035746308) (lf 135805995245751) (lf 1130537661385048152) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 3383707) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592311) (lf 98966650126366) (lf 4362592311) (lf 4362592311)) (node (lf 16980386013) (lf 918844283602698312) (lf 16980386013) (lf 16980386013))) (node (node (lf 900799099506311300) (lf 8523849849) (lf 1062926485121531916) (lf 900799099506311300)) (node (lf 33538124849165) (lf 900805692213452828) (lf 33538124849165) (lf 33538124849165)) (node (lf 12101532535098593321030) (lf 138551351017536) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16443547813) (lf 1107970729612066824) (lf 16443547813) (lf 16443547813))) (node (node (lf 9346855575561) (lf 3440927) (lf 972867685371740196) (lf 9346855575561)) (node (lf 7717953587) (lf 900825483422752832) (lf 7717953587) (lf 7717953587)) (node (lf 16309199059) (lf 9150359766565317345310) (lf 16309199059) (lf 16309199059)) (node (lf 110016382146554406048989228) (lf 137998642053140) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118208171532423) (lf 3375445) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558581) (lf 7379409277394614468624) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 8855446057362144362542) (lf 53332287348809) (lf 53332287348809)) (node (lf 132507124990184) (lf 1107976778201088038) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 1409392645) (lf 66528440295513) (lf 1108015258960576620) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 954842291477438480) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 864796144030826654) (lf 109962706092076) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843423) (lf 1135019264740130892) (lf 1843423) (lf 1843423))) (node (node (lf 42334217805837) (lf 8121098337) (lf 747675608838094862) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 918821190502998046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1925323) (lf 13691240524) (lf 1925323) (lf 1925323)) (node (lf 15638257831) (lf 891797947766325260) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956873) (lf 3391789) (lf 101160438923312) (lf 9731956873)) (node (lf 64325255864357) (lf 1117004868713644108) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443416787) (lf 7084333445201925619756) (lf 16443416787) (lf 16443416787)) (node (lf 130307497500845) (lf 891797948437413910) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10478020865789331144716) (lf 3473755) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 136902151184565) (lf 9150395787665754980368) (lf 136902151184565) (lf 136902151184565)) (node (lf 136903762043081) (lf 1008905281033994292) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727329415221) (lf 134150821412912) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 2617319431) (lf 136905775554745) (lf 738665111048454152) (lf 2617319431)) (node (lf 15637733541) (lf 12080930868) (lf 15637733541) (lf 15637733541)) (node (lf 15369674957) (lf 123156980039726) (lf 15369674957) (lf 15369674957)) (node (lf 876647) (lf 1117024657439916144) (lf 876647) (lf 876647))) (node (node (lf 112711552966797) (lf 3547567) (lf 7969741118750436147220) (lf 112711552966797)) (node (lf 91277957943849737030778894) (lf 864785697394393132) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15906480269) (lf 136355548954736) (lf 15906480269) (lf 15906480269)) (node (lf 132506789404873) (lf 738675560569667598) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 46732801122323) (lf 3424567) (lf 972878680488017976) (lf 46732801122323)) (node (lf 9002857885867424759956) (lf 1135039058432458864) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254295) (lf 8855355984270085161004) (lf 65426915254295) (lf 65426915254295)) (node (lf 13503584177088541540398) (lf 828752501791981604) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 10551960982613777399830) (lf 3342697) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564827) (lf 900799098767605776) (lf 1564827) (lf 1564827)) (node (lf 1007711) (lf 9298167919530025418806) (lf 1007711) (lf 1007711)) (node (lf 139104933028053) (lf 1130537659237564472) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 13355901063) (lf 1007731) (lf 9076861008551869251592) (lf 13355901063)) (node (lf 3020251147) (lf 15033172035) (lf 3020251147) (lf 3020251147)) (node (lf 13490512007) (lf 105565330604086) (lf 13490512007) (lf 13490512007)) (node (lf 1089999768121016482) (lf 137997836484616) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 9961448981879698046982) (lf 3490065) (lf 828744798566744086) (lf 9961448981879698046982)) (node (lf 62125695688749) (lf 1135002774548742190) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843418185) (lf 7822284264148849655836) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906726091) (lf 1098963530759962638) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230220957683957892) (lf 3522881) (lf 1099005860212703312) (lf 7822230220957683957892)) (node (lf 93696104730989123407757334) (lf 116557896908816) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211661586583) (lf 7896026214343152943150) (lf 118211661586583) (lf 118211661586583)) (node (lf 7584211025) (lf 137999849750566) (lf 7584211025) (lf 7584211025))) (node (node (lf 15100780689) (lf 3211639) (lf 15100780689) (lf 15100780689)) (node (lf 8389107765) (lf 94568469331996) (lf 8389107765) (lf 8389107765)) (node (lf 2056395) (lf 954868682575216704) (lf 2056395) (lf 2056395)) (node (lf 69827109511223) (lf 118757658394704) (lf 69827109511223) (lf 69827109511223))))) (node (node (node (node (lf 1335429) (lf 1117028513516011702) (lf 1130533264412213352) (lf 1335429)) (node (lf 10773348927598900822020) (lf 3178881) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228309039) (lf 112160789856286) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 9298276015816687157320) (lf 14832803997) (lf 14832803997))) (node (node (lf 11476770955) (lf 8523817073) (lf 8707691942095406694412) (lf 11476770955)) (node (lf 90673421184014633310388236) (lf 1116982328255512604) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128107668906183) (lf 117661166649416) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986815079) (lf 698139315498287116) (lf 7986815079) (lf 7986815079))) (node (node (lf 44531361898505) (lf 3178789) (lf 1098968476817162276) (lf 44531361898505)) (node (lf 16308936883) (lf 1116998268757762112) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 8264961087021922041886) (lf 16309182611) (lf 16309182611)) (node (lf 132507057873069) (lf 1062934734143586324) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 963870386419851410) (lf 3539285) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1405158271937331252) (lf 7084324422609508073488) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 66526963769429) (lf 1080959576537169966) (lf 66526963769429) (lf 66526963769429)) (node (lf 16175169768) (lf 108862053597232) (lf 16175169768) (lf 16175169768)))) (node (node (node (lf 10000343173) (lf 8121131097) (lf 1108016360619688046) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 1116982327450206224) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575609) (lf 123156845821996) (lf 12953575609) (lf 12953575609)) (node (lf 1826975) (lf 9150593984532266614870) (lf 1826975) (lf 1826975))) (node (node (lf 95117487743115) (lf 14167666970339222224960) (lf 972855590743572494) (lf 95117487743115)) (node (lf 61026184060971) (lf 1008895937332641822) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162573) (lf 136353669906516) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781959) (lf 972862741059141644) (lf 16577781959) (lf 16577781959))) (node (node (lf 1543675923) (lf 3359023) (lf 108857020432432) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 1008922875703066708) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510599237781) (lf 810742499382820908) (lf 121510599237781) (lf 121510599237781)) (node (lf 8855504637150434525356) (lf 1044920335768289302) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 85837127663780156267462668) (lf 3408225) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499763) (lf 7379562399781945344016) (lf 499763) (lf 499763)) (node (lf 136904298930377) (lf 8855301946572114755638) (lf 136904298930377) (lf 136904298930377)) (node (lf 68727329300533) (lf 138005219033136) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 4764852231) (lf 136905641238745) (lf 7969885227341442498568) (lf 4764852231)) (node (lf 12416491657) (lf 12885426211) (lf 12416491657) (lf 12416491657)) (node (lf 116561924391044) (lf 11677974574) (lf 116561924391044) (lf 116561924391044)) (node (lf 876579) (lf 129752774959212) (lf 876579) (lf 876579))) (node (node (lf 7527046286980976582794) (lf 3260681) (lf 972858889278455828) (lf 7527046286980976582794)) (node (lf 105015105872015) (lf 1008900885470511148) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040681615) (lf 16644030584) (lf 16040681615) (lf 16040681615)) (node (lf 136905372803301) (lf 137998239137806) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10182981046450943836164) (lf 3309881) (lf 972886377069412422) (lf 10182981046450943836164)) (node (lf 1499191) (lf 136350381621368) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 963864886713696300) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192058031) (lf 90170356006948) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12819095703) (lf 3244399) (lf 12819095703) (lf 12819095703)) (node (lf 2056371) (lf 9150539902853831098384) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 7822320312737077985344) (lf 1827037) (lf 1827037)) (node (lf 136905641074869) (lf 138001997496390) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 1188959098322862084) (lf 2072701) (lf 6051198665889813790732) (lf 1188959098322862084)) (node (lf 11745468587) (lf 16644333688) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575462789254) (lf 123157516910646) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7047258149) (lf 1130512367248523272) (lf 7047258149) (lf 7047258149))) (node (node (lf 96217938927759) (lf 3326229) (lf 9076770944255903072278) (lf 96217938927759)) (node (lf 35737416605713) (lf 954862087988478004) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843418129) (lf 8265042150715703230492) (lf 62127843418129) (lf 62127843418129)) (node (lf 15772246187) (lf 1130485979774369812) (lf 15772246187) (lf 15772246187))) (node (node (lf 47830836371475) (lf 3260743) (lf 9076843038133824847960) (lf 47830836371475)) (node (lf 135802102669479) (lf 136349106503696) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068439) (lf 819750798149206062) (lf 135804653068439) (lf 135804653068439)) (node (lf 62129722695761) (lf 1130512369261789222) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 123155906789520) (lf 3342711) (lf 123155906789520) (lf 123155906789520)) (node (lf 12953559221) (lf 105563585773596) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 8855446067257749012544) (lf 6510321749) (lf 6510321749)) (node (lf 69826975162455) (lf 129752774836304) (lf 69826975162455) (lf 69826975162455)))))) (node (node (node (node (node (lf 90117) (lf 113038991888536552793096246) (lf 138005084799056) (lf 90117)) (node (lf 303139) (lf 3391869) (lf 303139) (lf 303139)) (node (lf 12685058205) (lf 123155772080156) (lf 12685058205) (lf 12685058205)) (node (lf 8389369941) (lf 9298239982621621616704) (lf 8389369941) (lf 8389369941))) (node (node (lf 1188989885118226436) (lf 1139548161054703836) (lf 675616913140924428) (lf 1188989885118226436)) (node (lf 8633859947400709554314) (lf 1335422) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745223) (lf 109964048269376) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443580645) (lf 1044920334828765192) (lf 16443580645) (lf 16443580645))) (node (node (lf 11745222795) (lf 3391773) (lf 828752495148138532) (lf 11745222795)) (node (lf 11216124835161333678124) (lf 98966986276916) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12396644407632368042000) (lf 7896161312436369653788) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 68727060930637) (lf 85222083657748) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10256777044239291965458) (lf 3391821) (lf 9076897092324469669996) (lf 10256777044239291965458)) (node (lf 7010591510958326464662) (lf 7526974222785304559632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 8855301942174068244526) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7584161873) (lf 1044926383417786406) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 1335435) (lf 8121147509) (lf 1130538761970434152) (lf 1335435)) (node (lf 15369412773) (lf 774708755769425936) (lf 15369412773) (lf 15369412773)) (node (lf 8523341855) (lf 136350046027806) (lf 8523341855) (lf 8523341855)) (node (lf 6510338135) (lf 954875279644983372) (lf 6510338135) (lf 6510338135))) (node (node (lf 1155085) (lf 8523620417) (lf 6789068429939049660430) (lf 1155085)) (node (lf 130303739125901) (lf 774706001822973982) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638012041) (lf 13422805064) (lf 15638012041) (lf 15638012041)) (node (lf 7449927719) (lf 1130493675819008012) (lf 7449927719) (lf 7449927719))) (node (node (lf 44533509398537) (lf 3162407) (lf 972868784883105830) (lf 44533509398537)) (node (lf 1482805) (lf 1117002669690388552) (lf 1482805) (lf 1482805)) (node (lf 12544200349672429731860) (lf 9150593953745941037086) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 132507057823949) (lf 738675561106538518) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 237595) (lf 3178841) (lf 237595) (lf 237595)) (node (lf 106115288719541) (lf 9150359758868735950864) (lf 106115288719541) (lf 106115288719541)) (node (lf 12691900407449987498056) (lf 9150449850652492824628) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16443662547) (lf 138003205521456) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1155205) (lf 8121032793) (lf 630578717843881992) (lf 1155205)) (node (lf 15503646887) (lf 10940022812) (lf 15503646887) (lf 15503646887)) (node (lf 680003) (lf 98967723868206) (lf 680003) (lf 680003)) (node (lf 15101305049) (lf 1135024762298269782) (lf 15101305049) (lf 15101305049))) (node (node (lf 95117487743109) (lf 3227907) (lf 6051207677487115059220) (lf 95117487743109)) (node (lf 61026049810471) (lf 1134993975838007326) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249124504285601153036) (lf 136353804124246) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 66528037642313) (lf 1071941932861472780) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12013723795) (lf 3211569) (lf 135247849717808) (lf 12013723795)) (node (lf 101716973625493) (lf 1135024764781297750) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832803989) (lf 7527172396562072010796) (lf 14832803989) (lf 14832803989)) (node (lf 69826572574823) (lf 1130537656955863062) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14832345229) (lf 3309923) (lf 14832345229) (lf 14832345229)) (node (lf 1564861) (lf 9298023783451228373008) (lf 1564861) (lf 1564861)) (node (lf 1117015867454554312) (lf 900819989488533558) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 139104933028083) (lf 1130522266074546232) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 10134560903) (lf 1121531563521933496) (lf 1044909887320621064) (lf 10134560903)) (node (lf 127555698213028) (lf 13422362691) (lf 127555698213028) (lf 127555698213028)) (node (lf 12027736550504451858498) (lf 116560312827956) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876131) (lf 698139315229851656) (lf 1876131) (lf 1876131))) (node (node (lf 17043571204103) (lf 3162383) (lf 9076861015148939018260) (lf 17043571204103)) (node (lf 1071961176664260774) (lf 819750800632234030) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130856783528134) (lf 8264916049926136627228) (lf 130856783528134) (lf 130856783528134)) (node (lf 16712081641) (lf 137998239399950) (lf 16712081641) (lf 16712081641))) (node (node (lf 99516339626117) (lf 3506491) (lf 9003056051943247773766) (lf 99516339626117)) (node (lf 30239992635415) (lf 94567664025616) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881991) (lf 1080958477025542188) (lf 122610110881991) (lf 122610110881991)) (node (lf 1974385) (lf 1130533259848810532) (lf 1974385) (lf 1974385))) (node (node (lf 10671595665) (lf 3408241) (lf 10671595665) (lf 10671595665)) (node (lf 1548349) (lf 9150666003643397701648) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 7822338327135587500096) (lf 1827027) (lf 1827027)) (node (lf 9298276040563618513076) (lf 1062958374113345606) (lf 9298276040563618513076) (lf 9298276040563618513076))))) (node (node (node (node (lf 90119) (lf 136905775440087) (lf 1062968269717995608) (lf 90119)) (node (lf 1400995) (lf 3506557) (lf 1400995) (lf 1400995)) (node (lf 16980091037) (lf 10470015004) (lf 16980091037) (lf 16980091037)) (node (lf 8389369885) (lf 1135012667670364224) (lf 8389369885) (lf 8389369885))) (node (node (lf 9731907717) (lf 9335178535360133824700) (lf 828739301008605196) (lf 9731907717)) (node (lf 26941055082509) (lf 774708756574732316) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933703852041) (lf 123158187999296) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941733) (lf 1130534357481406472) (lf 1941733) (lf 1941733))) (node (node (lf 11745353871) (lf 3522845) (lf 828752496758816804) (lf 11745353871)) (node (lf 1466419) (lf 1116992774085738550) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 9150593952646429409308) (lf 1728595) (lf 1728595)) (node (lf 59930162339885) (lf 891797948303196180) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 118208171532435) (lf 3539277) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 9297861653864642740240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 918829989951537198) (lf 53332287348821) (lf 53332287348821)) (node (lf 111225344864161882050265136) (lf 1130534359494672422) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 872488965) (lf 8121147497) (lf 1130537662727225452) (lf 872488965)) (node (lf 1368103) (lf 900809545336029200) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 98967589650476) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 9150593979034708475980) (lf 6376054815) (lf 6376054815))) (node (node (lf 24740957921293) (lf 8389533793) (lf 738668409583337486) (lf 24740957921293)) (node (lf 1062952877763674276) (lf 864777994370547742) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1679563) (lf 131955086458956) (lf 1679563) (lf 1679563)) (node (lf 16040927463) (lf 76974068727820) (lf 16040927463) (lf 16040927463))) (node (node (lf 10035389090457605734408) (lf 3309863) (lf 8781623047872106397734) (lf 10035389090457605734408)) (node (lf 64324987412517) (lf 954875282128011340) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262711230484) (lf 1134993975972691998) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 132507057627309) (lf 137998776008726) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1269907) (lf 3359067) (lf 1269907) (lf 1269907)) (node (lf 136902151184567) (lf 7379481334988652527632) (lf 136902151184567) (lf 136902151184567)) (node (lf 136903762043093) (lf 7896125296833490157620) (lf 136903762043093) (lf 136903762043093)) (node (lf 16309182643) (lf 138004547862576) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1105927) (lf 113643491687329514818043960) (lf 639585917098639368) (lf 1105927)) (node (lf 8486322024707295297670) (lf 11544059948) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15369674953) (lf 112161863598126) (lf 15369674953) (lf 15369674953)) (node (lf 942181) (lf 1117015861346893920) (lf 942181) (lf 942181))) (node (node (lf 95118293049477) (lf 3449251) (lf 6125057704176870785044) (lf 95118293049477)) (node (lf 91277957943850287122169894) (lf 810742501865848876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886871693) (lf 136354475212896) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282196226605860044872) (lf 1107970729880502284) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1220629) (lf 3424565) (lf 1071986461069115440) (lf 1220629)) (node (lf 134702322458773) (lf 1135030262339436640) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106587207) (lf 900814491930394668) (lf 48934106587207) (lf 48934106587207)) (node (lf 13503584177088541573222) (lf 1130494776941264932) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1302559) (lf 3228009) (lf 1302559) (lf 1302559)) (node (lf 2056381) (lf 8855337954478412857360) (lf 2056381) (lf 2056381)) (node (lf 1007709) (lf 9298122883533751631926) (lf 1007709) (lf 1007709)) (node (lf 139104664576181) (lf 1071957876786708536) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11208351879) (lf 1121530463204868280) (lf 9076770936559321677832) (lf 11208351879)) (node (lf 127555698196616) (lf 14362001475) (lf 127555698196616) (lf 127555698196616)) (node (lf 12027736550504384708614) (lf 136351522422836) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990891) (lf 747682759421771784) (lf 1990891) (lf 1990891))) (node (node (lf 81604190059559036492267526) (lf 3375377) (lf 9076536757075279380502) (lf 81604190059559036492267526)) (node (lf 8781505959233624260750) (lf 954858789453594670) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130856783495310) (lf 7896017197248293535772) (lf 130856783495310) (lf 130856783495310)) (node (lf 1925227) (lf 1062934733740933134) (lf 1925227) (lf 1925227))) (node (node (lf 954848892909928580) (lf 3408193) (lf 1108004263508508752) (lf 954848892909928580)) (node (lf 93696104730989123407855654) (lf 105562780467216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 8264952088618760306734) (lf 119311441649815) (lf 119311441649815)) (node (lf 7584211049) (lf 1107975678689460260) (lf 7584211049) (lf 7584211049))) (node (node (lf 15100797073) (lf 3277173) (lf 15100797073) (lf 15100797073)) (node (lf 8389140541) (lf 1116971880881782800) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 8265096213702441074752) (lf 1728715) (lf 1728715)) (node (lf 9298276040562678857908) (lf 1130537660177088582) (lf 9298276040562678857908) (lf 9298276040562678857908))))) (node (node (node (node (lf 1106053) (lf 135805189939383) (lf 1108004265991782488) (lf 1106053)) (node (lf 55528894341157) (lf 3408255) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592303) (lf 100066161770526) (lf 4362592303) (lf 4362592303)) (node (lf 15101304989) (lf 8265105225299742343240) (lf 15101304989) (lf 15101304989))) (node (node (lf 1138699) (lf 8523849841) (lf 1071933684510490636) (lf 1138699)) (node (lf 59926403915789) (lf 918820090991370268) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564270279) (lf 12885934144) (lf 14564270279) (lf 14564270279)) (node (lf 1876133) (lf 1130538755527983112) (lf 1876133) (lf 1876133))) (node (node (lf 26939175854093) (lf 3473695) (lf 1044925280483409956) (lf 26939175854093)) (node (lf 3691405331) (lf 963875879145463872) (lf 3691405331) (lf 3691405331)) (node (lf 14295916691) (lf 8264925058224903012382) (lf 14295916691) (lf 14295916691)) (node (lf 110016824881924623227781164) (lf 972862741596012564) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 118209782210711) (lf 3391829) (lf 118209782210711) (lf 118209782210711)) (node (lf 66524279136309) (lf 711647914417700880) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769431) (lf 9150593962542034059310) (lf 66526963769431) (lf 66526963769431)) (node (lf 132507124990184) (lf 1130538757541249062) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 2483134469) (lf 66528440295481) (lf 1130538762238869612) (lf 2483134469)) (node (lf 10847144912193109418018) (lf 963849490866397200) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1581121) (lf 112161729380396) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 9298276022413756923988) (lf 15101321375) (lf 15101321375))) (node (node (lf 81000833945388945089052676) (lf 8121098305) (lf 7969741115451901263886) (lf 81000833945388945089052676)) (node (lf 1062952877763625100) (lf 954852741804097566) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1663115) (lf 117661971955796) (lf 1663115) (lf 1663115)) (node (lf 16577847527) (lf 1130512367516958732) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731940489) (lf 3457325) (lf 1062950674377408560) (lf 9731940489)) (node (lf 64325255864341) (lf 1117004865827602499) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295916693) (lf 7895990184446622285868) (lf 14295916693) (lf 14295916693)) (node (lf 139104127393965) (lf 1130512368188047382) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10478164980977407000588) (lf 3539291) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16711622837) (lf 810727106220032016) (lf 16711622837) (lf 16711622837)) (node (lf 123709622493385) (lf 1080962875072053300) (lf 123709622493385) (lf 123709622493385)) (node (lf 68727597867093) (lf 138005084799024) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 4764803079) (lf 136905775456473) (lf 74772159791112) (lf 4764803079)) (node (lf 12416508041) (lf 12080144436) (lf 12416508041) (lf 12416508041)) (node (lf 14295867525) (lf 131953073193006) (lf 14295867525) (lf 14295867525)) (node (lf 942183) (lf 1135039055949430896) (lf 942183) (lf 942183))) (node (node (lf 6346382602072256233604) (lf 3178761) (lf 9002758786880050085908) (lf 6346382602072256233604)) (node (lf 96218744414351) (lf 900814494413422636) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097464460) (lf 138554572243056) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175145191) (lf 747682759824424974) (lf 16175145191) (lf 16175145191))) (node (node (lf 29139004465157) (lf 3178809) (lf 1044936275599687736) (lf 29139004465157)) (node (lf 9002839869819446395028) (lf 131952335110256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 9150503889449974857772) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175194347) (lf 1130504672546062372) (lf 16175194347) (lf 16175194347))) (node (node (lf 10551960982613777399822) (lf 3195245) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056383) (lf 8855355968876922372112) (lf 2056383) (lf 2056383)) (node (lf 680011) (lf 1008906380545622070) (lf 680011) (lf 680011)) (node (lf 139104933028021) (lf 1107986673805738040) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 13356032135) (lf 2072827) (lf 639588116121894924) (lf 13356032135)) (node (lf 7181017131) (lf 16107044899) (lf 7181017131) (lf 7181017131)) (node (lf 15503909063) (lf 109963377180726) (lf 15503909063) (lf 15503909063)) (node (lf 1876069) (lf 828747552714588168) (lf 1876069) (lf 1876069))) (node (node (lf 9731956875) (lf 3522833) (lf 82468741185558) (lf 9731956875)) (node (lf 35737416622097) (lf 95668451393582) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535388905489) (lf 8855301932278463594524) (lf 44535388905489) (lf 44535388905489)) (node (lf 15906726059) (lf 1107970730014720014) (lf 15906726059) (lf 15906726059))) (node (node (lf 954862087519248516) (lf 3547567) (lf 1108013059601662032) (lf 954862087519248516)) (node (lf 93696104730988573316399126) (lf 117657408552976) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116164759) (lf 8264961095818015064110) (lf 135804116164759) (lf 135804116164759)) (node (lf 7584210993) (lf 828753601303609382) (lf 7584210993) (lf 7584210993))) (node (node (lf 15101075613) (lf 3252619) (lf 15101075613) (lf 15101075613)) (node (lf 4094009373) (lf 95667980976156) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 8855401031261475225664) (lf 1663131) (lf 1663131)) (node (lf 66528440148023) (lf 138003205521488) (lf 66528440148023) (lf 66528440148023))))) (node (node (node (node (lf 1138823) (lf 9150697582724241866934) (lf 1071984265065775208) (lf 1138823)) (node (lf 12148121765) (lf 10939924496) (lf 12148121765) (lf 12148121765)) (node (lf 4228309023) (lf 116558836432926) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 1117002667207360584) (lf 16980353229) (lf 16980353229))) (node (node (lf 13624254603) (lf 8523817057) (lf 1062926485121794060) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 1116978477548462108) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119310502125705) (lf 123158724870216) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274567) (lf 666609718919331852) (lf 7047274567) (lf 7047274567))) (node (node (lf 44533509398543) (lf 3195173) (lf 1107975676206120996) (lf 44533509398543)) (node (lf 12282388627) (lf 1135012670153392192) (lf 12282388627) (lf 12282388627)) (node (lf 1089988771796639890) (lf 864777998329970718) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 139104127639757) (lf 1071941933398343700) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 963870385950048390) (lf 3408215) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11511308769138242404404) (lf 7379472327789397770256) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 66526426865737) (lf 7896026217641687826484) (lf 66526426865737) (lf 66526426865737)) (node (lf 1990771) (lf 138001997414448) (lf 1990771) (lf 1990771)))) (node (node (node (lf 11074084997) (lf 8121131065) (lf 1130538762373087342) (lf 11074084997)) (node (lf 12282355879) (lf 1116971880478695440) (lf 12282355879) (lf 12282355879)) (node (lf 12953559225) (lf 131952938975276) (lf 12953559225) (lf 12953559225)) (node (lf 1843297) (lf 9150666042126304673878) (lf 1843297) (lf 1843297))) (node (node (lf 112709673787531) (lf 3162371) (lf 1107963581577953294) (lf 112709673787531)) (node (lf 26941189316623) (lf 1080950779504255006) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124504285802504266) (lf 138552693194836) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16577781927) (lf 1044920335097200652) (lf 16577781927) (lf 16577781927))) (node (node (lf 82814444134824463330082835) (lf 3408175) (lf 118753162035248) (lf 82814444134824463330082835)) (node (lf 93091568025196665124454420) (lf 1117009266760155220) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16443449557) (lf 8264961094718503436332) (lf 16443449557) (lf 16443449557)) (node (lf 9298240007368015970476) (lf 1130531059885998102) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10537312397) (lf 3473761) (lf 10537312397) (lf 10537312397)) (node (lf 499755) (lf 7822284257551779889168) (lf 499755) (lf 499755)) (node (lf 1008925627905638600) (lf 9150449851752004452406) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 68727329169461) (lf 1130512370469748792) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 2617434119) (lf 136905641238713) (lf 8560181037701221892104) (lf 2617434119)) (node (lf 15637880997) (lf 12886237248) (lf 15637880997) (lf 15637880997)) (node (lf 125358017413252) (lf 100067638165556) (lf 125358017413252) (lf 125358017413252)) (node (lf 106994141370981130044981282) (lf 630578716434595848) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7527046286980775231620) (lf 3293449) (lf 1071938082557001748) (lf 7527046286980775231620)) (node (lf 131404458746023) (lf 1080958479508570156) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040845511) (lf 16912466044) (lf 16040845511) (lf 16040845511)) (node (lf 16175145189) (lf 1130504671069667342) (lf 16175145189) (lf 16175145189))) (node (node (lf 10182981059645083369476) (lf 3359035) (lf 1044943972181082182) (lf 10182981059645083369476)) (node (lf 31339772796967) (lf 138549404876924) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215052822) (lf 8855446056262632734764) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16175194287) (lf 137999715794980) (lf 16175194287) (lf 16175194287))) (node (node (lf 14966579351) (lf 3260783) (lf 14966579351) (lf 14966579351)) (node (lf 1400987) (lf 954842294296150032) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 8855337980866691924032) (lf 1810643) (lf 1810643)) (node (lf 139104664461525) (lf 972886381565771846) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 9740205138888510980100) (lf 8389566573) (lf 666609713886167052) (lf 9740205138888510980100)) (node (lf 11611234443) (lf 16643981379) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 131953610063926) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 85221278613512) (lf 7852630117) (lf 7852630117))) (node (node (lf 10671497359) (lf 3162391) (lf 9076861016248450646038) (lf 10671497359)) (node (lf 62126769446957) (lf 1008905283517022260) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192777) (lf 7822338307344378200092) (lf 62128917192777) (lf 62128917192777)) (node (lf 9224444023324234301610) (lf 738675560972320788) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 47832446984211) (lf 3293511) (lf 9076861052532334362712) (lf 47832446984211)) (node (lf 135802102669463) (lf 138548129792016) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 7379562416274619760686) (lf 135804116066455) (lf 135804116066455)) (node (lf 62129722695729) (lf 91269867634726) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 123158188507292) (lf 3424633) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953559213) (lf 109961632350236) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 9150593972437638709312) (lf 6510321741) (lf 6510321741)) (node (lf 69826975162423) (lf 138004547862608) (lf 69826975162423) (lf 69826975162423)))))) (node (node (node (node (node (lf 155653) (lf 113039213253971785714155574) (lf 135250333057104) (lf 155653)) (node (lf 319523) (lf 3416479) (lf 319523) (lf 319523)) (node (lf 16980091061) (lf 131951865233436) (lf 16980091061) (lf 16980091061)) (node (lf 6241820701) (lf 1080969472141819968) (lf 6241820701) (lf 6241820701))) (node (node (lf 9731907719) (lf 1139548161054703804) (lf 6789140486433576091660) (lf 9731907719)) (node (lf 1417261) (lf 1032259) (lf 1417261) (lf 1417261)) (node (lf 48933166964745) (lf 112163071557696) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908965) (lf 1130531058946473992) (lf 1908965) (lf 1908965))) (node (node (lf 96217938911367) (lf 3440925) (lf 90165322580004) (lf 96217938911367)) (node (lf 11216124826914795126800) (lf 918834390481076278) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396716465226405969936) (lf 9150548916650155622428) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 68727060930605) (lf 137998641790996) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10256777044238822162438) (lf 3440973) (lf 9076897093423981297774) (lf 10256777044238822162438)) (node (lf 9076653869361651925158) (lf 7822122127965194256400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 9298023799943902789678) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7584161841) (lf 1130531060959739942) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 1335443) (lf 66528440393833) (lf 1071986464089030764) (lf 1335443)) (node (lf 15369281669) (lf 774698305241579536) (lf 15369281669) (lf 15369281669)) (node (lf 12953575607) (lf 138549069316126) (lf 12953575607) (lf 12953575607)) (node (lf 8523620447) (lf 9150548943038434689100) (lf 8523620447) (lf 8523620447))) (node (node (lf 15944059559947) (lf 8389599345) (lf 7969660050658608447502) (lf 15944059559947)) (node (lf 130304812884133) (lf 783715955963707422) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906121) (lf 116561923440716) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798663) (lf 747682759690207244) (lf 7986798663) (lf 7986798663))) (node (node (lf 10035244958226898321416) (lf 3211559) (lf 1098969576328527910) (lf 10035244958226898321416)) (node (lf 31339638579237) (lf 1117002666804314179) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632852) (lf 1008893186406088734) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057823917) (lf 747682760361295894) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 253979) (lf 3277145) (lf 253979) (lf 253979)) (node (lf 12416639157) (lf 774698309201002512) (lf 12416639157) (lf 12416639157)) (node (lf 12691900407449987481672) (lf 9298023803242437673012) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 16443662515) (lf 127553751547952) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11074183301) (lf 8121032761) (lf 630578719991365640) (lf 11074183301)) (node (lf 15503515783) (lf 10469531676) (lf 15503515783) (lf 15503515783)) (node (lf 14295867593) (lf 100067235512366) (lf 14295867593) (lf 14295867593)) (node (lf 123709958095064) (lf 9150666047623862812768) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 112709673787525) (lf 3285391) (lf 6124994653782087483412) (lf 112709673787525)) (node (lf 34637770711055) (lf 89620801896478) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124504285802504204) (lf 138552827412566) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 13282196226605860044900) (lf 1130534357749841932) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 14161207443) (lf 3244337) (lf 1071975465952673840) (lf 14161207443)) (node (lf 134702591025317) (lf 117656200593475) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443416725) (lf 7822320301741961707564) (lf 16443416725) (lf 16443416725)) (node (lf 69826572574767) (lf 1107970730551590934) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14832607389) (lf 3342691) (lf 14832607389) (lf 14832607389)) (node (lf 1548467) (lf 864770301748576272) (lf 1548467) (lf 1548467)) (node (lf 778333) (lf 8265060179407863906358) (lf 778333) (lf 778333)) (node (lf 136905641320661) (lf 1044936279022436408) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 11208302727) (lf 1121531563521802424) (lf 1071931485487497224) (lf 11208302727)) (node (lf 127554490237064) (lf 13690830915) (lf 127554490237064) (lf 127554490237064)) (node (lf 12027664485213765386246) (lf 117659824472116) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925351) (lf 698140414741495816) (lf 1925351) (lf 1925351))) (node (node (lf 25840603766799) (lf 3211535) (lf 6125057705276382412822) (lf 25840603766799)) (node (lf 1071952929991475342) (lf 864786796906020910) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122059348295822) (lf 9150359765465805717532) (lf 122059348295822) (lf 122059348295822)) (node (lf 16175145161) (lf 972862741193359374) (lf 16175145161) (lf 16175145161))) (node (node (lf 117108525670533) (lf 3522875) (lf 9076843028238220197958) (lf 117108525670533)) (node (lf 65424633258007) (lf 95667175669776) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804653084887) (lf 9298276000423524368428) (lf 135804653084887) (lf 135804653084887)) (node (lf 62129856946281) (lf 1071946881670430756) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12953313437) (lf 3482023) (lf 12953313437) (lf 12953313437)) (node (lf 4362575925) (lf 9298239956233342550032) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 8855355995265201438784) (lf 1827019) (lf 1827019)) (node (lf 9298276040563618382004) (lf 1071965573368102982) (lf 9298276040563618382004) (lf 9298276040563618382004))))) (node (node (node (node (lf 155655) (lf 136905775440055) (lf 1071975468972752984) (lf 155655)) (node (lf 1466531) (lf 3539325) (lf 1466531) (lf 1466531)) (node (lf 9298023808193998979228) (lf 94568603549726) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101305045) (lf 8855355999663247949896) (lf 15101305045) (lf 15101305045))) (node (node (lf 13490004101) (lf 8523800687) (lf 76971183046668) (lf 13490004101)) (node (lf 59926672416805) (lf 783715955829489692) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874249) (lf 131954281152576) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 1098963530357309448) (lf 15906676901) (lf 15906676901))) (node (node (lf 6420178585566483398790) (lf 3359007) (lf 8707691955289546227748) (lf 6420178585566483398790)) (node (lf 3691421747) (lf 1135007172595253302) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 1008892086894460956) (lf 5839167571) (lf 5839167571)) (node (lf 68726792233005) (lf 1130512368053829652) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782145171) (lf 3178833) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 702640715162943504) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 7896161322331974303790) (lf 48934106603593) (lf 48934106603593)) (node (lf 132507192107241) (lf 1098969578946330662) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1409359877) (lf 8121147481) (lf 1108015258624950299) (lf 1409359877)) (node (lf 30239724199943) (lf 900799095143686160) (lf 30239724199943) (lf 30239724199943)) (node (lf 12819292319) (lf 100067101294636) (lf 12819292319) (lf 12819292319)) (node (lf 8523603999) (lf 1008918475173527628) (lf 8523603999) (lf 8523603999))) (node (node (lf 42333143965709) (lf 8389533761) (lf 747675606690611214) (lf 42333143965709)) (node (lf 1062944631225090188) (lf 900806791725080606) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772262603) (lf 136353133035596) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 137998104920076) (lf 16577798375) (lf 16577798375))) (node (node (lf 79724190736521) (lf 3326247) (lf 9076861025044543668262) (lf 79724190736521)) (node (lf 64324987412501) (lf 1008918477656555596) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564368595) (lf 6641611587432091074604) (lf 14564368595) (lf 14564368595)) (node (lf 139104127590605) (lf 828747553654112278) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1269899) (lf 3391835) (lf 1269899) (lf 1269899)) (node (lf 16711622839) (lf 8855220860888101011472) (lf 16711622839) (lf 16711622839)) (node (lf 123709622509769) (lf 8855446060660679245876) (lf 123709622509769) (lf 123709622509769)) (node (lf 9224480056519836713138) (lf 130852286480432) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1006706695) (lf 136905775554793) (lf 639585919246123016) (lf 1006706695)) (node (lf 12416508069) (lf 11543273516) (lf 12416508069) (lf 12416508069)) (node (lf 14295834757) (lf 116559910174766) (lf 14295834757) (lf 14295834757)) (node (lf 827459) (lf 1135030259856408672) (lf 827459) (lf 827459))) (node (node (lf 112710479093893) (lf 3482023) (lf 738671708118220820) (lf 112710479093893)) (node (lf 91277957943850287122169870) (lf 810742495423397932) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15906611405) (lf 138553498501216) (lf 15906611405) (lf 15906611405)) (node (lf 13282196226605860028488) (lf 698140415144149006) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 29139004465171) (lf 3359031) (lf 1108015258624950320) (lf 29139004465171)) (node (lf 6936804533563976614036) (lf 123156242088032) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254343) (lf 7896125292435443646508) (lf 65426915254343) (lf 65426915254343)) (node (lf 13503521126143666995246) (lf 90170355744804) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10551816850382935736334) (lf 3260777) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564851) (lf 9150485859658302554128) (lf 1564851) (lf 1564851)) (node (lf 778323) (lf 8855446061760190873654) (lf 778323) (lf 778323)) (node (lf 134706483601589) (lf 1130534360702631992) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 13355835527) (lf 1024123) (lf 9003056017858387312648) (lf 13355835527)) (node (lf 1400875) (lf 15033172003) (lf 1400875) (lf 1400875)) (node (lf 14430052551) (lf 138550545711156) (lf 14430052551) (lf 14430052551)) (node (lf 1925283) (lf 1130494775062216712) (lf 1925283) (lf 1925283))) (node (node (lf 9961448974183116652550) (lf 3408145) (lf 747680004737122326) (lf 9961448974183116652550)) (node (lf 35737416622125) (lf 1080959579020197934) (lf 35737416622125) (lf 35737416622125)) (node (lf 1071978770662473870) (lf 8264952078723155656732) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7449976939) (lf 1071941932995690510) (lf 7449976939) (lf 7449976939))) (node (node (lf 954862087519248530) (lf 3473729) (lf 1062977062656868432) (lf 954862087519248530)) (node (lf 93696104730989123407855638) (lf 109960827043856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 7084369475098456277038) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129856913489) (lf 1130538757407031332) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15101075615) (lf 3342709) (lf 15101075615) (lf 15101075615)) (node (lf 4094074925) (lf 1134986279391297552) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 9150539929242110165056) (lf 2056403) (lf 2056403)) (node (lf 2023543) (lf 1107994370387132486) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1138821) (lf 1117028513516142806) (lf 1130538760896692312) (lf 1138821)) (node (lf 10773132750418740527108) (lf 3506559) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362592287) (lf 105563719991326) (lf 4362592287) (lf 4362592287)) (node (lf 14832804045) (lf 9150666034429723279432) (lf 14832804045) (lf 14832804045))) (node (node (lf 1006739467) (lf 8523849825) (lf 1098955282677366796) (lf 1006739467)) (node (lf 90671650296583557193433100) (lf 954852741669879836) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638012103) (lf 112163608428616) (lf 15638012103) (lf 15638012103)) (node (lf 1892455) (lf 639588114712608780) (lf 1892455) (lf 1892455))) (node (node (lf 44531361898509) (lf 3490079) (lf 1062939679261327396) (lf 44531361898509)) (node (lf 12282405043) (lf 1008911880586788928) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 783713205037154334) (lf 16309215443) (lf 16309215443)) (node (lf 139104396091627) (lf 1044920335634071572) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 819742003734659206) (lf 3424597) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 66524816023607) (lf 6420241635954756255760) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426882121) (lf 9298167915131978907694) (lf 66526426882121) (lf 66526426882121)) (node (lf 16175186156) (lf 101165472088112) (lf 16175186156) (lf 16175186156)))) (node (node (node (lf 2483200005) (lf 66528440164409) (lf 1099009161364930670) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 1008895936393117712) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362543153) (lf 116559775957036) (lf 4362543153) (lf 4362543153)) (node (lf 1827031) (lf 1117009264277127252) (lf 1827031) (lf 1827031))) (node (node (lf 81000834017446539126980612) (lf 8120967233) (lf 828740400520232974) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 954849988058832926) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 123159530176596) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 85221547048972) (lf 16040911047) (lf 16040911047))) (node (node (lf 79724123619464) (lf 3506477) (lf 1071957873766367280) (lf 79724123619464)) (node (lf 64324987297813) (lf 1135019264605519939) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832836821) (lf 7527082324569524437036) (lf 14832836821) (lf 14832836821)) (node (lf 9298240007368016167116) (lf 85222218137622) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10478164998020038606868) (lf 3318163) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16711688377) (lf 7379517363785671557136) (lf 16711688377) (lf 16711688377)) (node (lf 136904298930389) (lf 9298276004821570879540) (lf 136904298930389) (lf 136904298930389)) (node (lf 68727597867061) (lf 135247849455643) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 1543626759) (lf 136905775456441) (lf 972852292208689160) (lf 1543626759)) (node (lf 15637880999) (lf 12215148598) (lf 15637880999) (lf 15637880999)) (node (lf 15369609349) (lf 136351119769646) (lf 15369609349) (lf 15369609349)) (node (lf 843843) (lf 1135043453995942008) (lf 843843) (lf 843843))) (node (node (lf 7526974222789667537028) (lf 3211529) (lf 9076545763175022510100) (lf 7526974222789667537028)) (node (lf 131403384971431) (lf 900814488306475052) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040681671) (lf 16107159664) (lf 16040681671) (lf 16040681671)) (node (lf 16712016103) (lf 1130494775464869902) (lf 16712016103) (lf 16712016103))) (node (node (lf 46732801187861) (lf 3211577) (lf 1107986671322398776) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 1135043456478969976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 9298077842039919706156) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192090799) (lf 891802896575283236) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 86441664369572064459407374) (lf 3244397) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1466539) (lf 9150503874056812068880) (lf 1466539) (lf 1466539)) (node (lf 614427) (lf 9298276005921082507318) (lf 614427) (lf 614427)) (node (lf 136905641205973) (lf 1130538758749208632) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 1122313) (lf 2056435) (lf 639588118269378572) (lf 1122313)) (node (lf 3154468875) (lf 16107462768) (lf 3154468875) (lf 3154468875)) (node (lf 14430036103) (lf 112162400469046) (lf 14430036103) (lf 14430036103)) (node (lf 7315726437) (lf 1130504670667014152) (lf 7315726437) (lf 7315726437))) (node (node (lf 96216999387271) (lf 3424531) (lf 1098960780235505686) (lf 96216999387271)) (node (lf 62126769446959) (lf 819754099167117364) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192781) (lf 9150449837458353291292) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943819) (lf 1130538755930636302) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237015) (lf 3162439) (lf 1071986461069115472) (lf 1237015)) (node (lf 105015777091735) (lf 123154966773776) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068487) (lf 8855256906177794457646) (lf 135804653068487) (lf 135804653068487)) (node (lf 62129856716849) (lf 1130504672680280102) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 15101075601) (lf 3277175) (lf 15101075601) (lf 15101075601)) (node (lf 8389107757) (lf 98966515908636) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956932425629850) (lf 9150548936441364922432) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69826975260759) (lf 127553751547984) (lf 69826975260759) (lf 69826975260759))))) (node (node (node (node (lf 1204359) (lf 1117028512710705334) (lf 1130534363923857512) (lf 1204359)) (node (lf 11611185285) (lf 9664225296) (lf 11611185285) (lf 11611185285)) (node (lf 8523341879) (lf 117658348077086) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 1135017065716875336) (lf 14832738461) (lf 14832738461))) (node (node (lf 11476787339) (lf 8523817025) (lf 1071933684510752780) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 1134992876326379548) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595147913) (lf 131954818023496) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 1130484879725854732) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175837705) (lf 3227941) (lf 9076861023945032040484) (lf 26939175837705)) (node (lf 16308953267) (lf 105564056043584) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 8265060166213724373022) (lf 1744981) (lf 1744981)) (node (lf 139104127639725) (lf 1130534358286712852) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 963870386419851398) (lf 3424599) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1405189058262908980) (lf 7527046280379342618640) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 66526963769417) (lf 8855256909476329340980) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986913395) (lf 10402529328) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1122437) (lf 66528306077785) (lf 1108019659154571380) (lf 1122437)) (node (lf 11745419399) (lf 79173293203472) (lf 11745419399) (lf 11745419399)) (node (lf 106115624304824) (lf 136350985551916) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510288977) (lf 1080981566769725526) (lf 6510288977) (lf 6510288977))) (node (node (lf 95118293049483) (lf 3187075) (lf 972855590743834638) (lf 95118293049483)) (node (lf 61026184060967) (lf 1116982328389730334) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249052440094493458444) (lf 14228111444) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15503777959) (lf 1130531059214909452) (lf 15503777959) (lf 15503777959))) (node (node (lf 10134659219) (lf 3457327) (lf 127550328799280) (lf 10134659219)) (node (lf 101716973740197) (lf 1135023665269669972) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564368533) (lf 7896071249239915102252) (lf 14564368533) (lf 14564368533)) (node (lf 9298226494919463764140) (lf 1062934734277804054) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12684861589) (lf 3514795) (lf 12684861589) (lf 12684861589)) (node (lf 516147) (lf 8265006115321614434320) (lf 516147) (lf 516147)) (node (lf 1117015867454570708) (lf 864791192469504054) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 112434676557187077582389332) (lf 101165472284728) (lf 112434676557187077582389332) (lf 112434676557187077582389332)))) (node (node (node (lf 4764917767) (lf 136905641107641) (lf 9002902895471056437256) (lf 4764917767)) (node (lf 15637717129) (lf 12885450816) (lf 15637717129) (lf 15637717129)) (node (lf 125358554284164) (lf 105565196386356) (lf 125358554284164) (lf 125358554284164)) (node (lf 1892581) (lf 698134917183275016) (lf 1892581) (lf 1892581))) (node (node (lf 7527046286980976582788) (lf 3326217) (lf 1098959680723877908) (lf 7527046286980976582788)) (node (lf 131403384938639) (lf 1116987276527599660) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966907023) (lf 8264852999531353325596) (lf 14966907023) (lf 14966907023)) (node (lf 16712016101) (lf 891797947900542990) (lf 16712016101) (lf 16712016101))) (node (node (lf 99516339626131) (lf 3391803) (lf 1071965570347958342) (lf 99516339626131)) (node (lf 31339772698647) (lf 138546921832515) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 9150593961442522431532) (lf 119311441748167) (lf 119311441748167)) (node (lf 16040943791) (lf 972867689868099620) (lf 16040943791) (lf 16040943791))) (node (node (lf 12819095695) (lf 3285391) (lf 12819095695) (lf 12819095695)) (node (lf 2056363) (lf 8855401004873196158992) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 9150485886046581620800) (lf 1810635) (lf 1810635)) (node (lf 139104664461493) (lf 1130522267014070342) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 9740205138888510980100) (lf 114852565098911132447113276) (lf 6789068428839538032652) (lf 9740205138888510980100)) (node (lf 15772000427) (lf 16912449571) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852103) (lf 136351656640566) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693605) (lf 137997836746760) (lf 7315693605) (lf 7315693605))) (node (node (lf 11745239183) (lf 3277079) (lf 747687703466000420) (lf 11745239183)) (node (lf 62125695672337) (lf 1080962877555081268) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750363153) (lf 7896125283639350624284) (lf 53331750363153) (lf 53331750363153)) (node (lf 1941613) (lf 1130493676355878932) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 3342663) (lf 8781713156148537688168) (lf 47832447049751)) (node (lf 100617327796375) (lf 9664708624) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 7527136368864564609070) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7584194641) (lf 137999850012710) (lf 7584194641) (lf 7584194641))) (node (node (lf 1008911880251736208) (lf 3449251) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 12953559197) (lf 112160655638556) (lf 12953559197) (lf 12953559197)) (node (lf 8389402717) (lf 9298167925027583557696) (lf 8389402717) (lf 8389402717)) (node (lf 69826975031351) (lf 130852286480464) (lf 69826975031351) (lf 69826975031351)))))) (node (node (node (node (node (lf 286725) (lf 136905775538391) (lf 138005219033168) (lf 286725)) (node (lf 1351843) (lf 3441021) (lf 1351843) (lf 1351843)) (node (lf 12684992669) (lf 136349911810076) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 9298276011418640646208) (lf 8389369933) (lf 8389369933))) (node (node (lf 110510650499207) (lf 1139548161054572732) (lf 738667310071709708) (lf 110510650499207)) (node (lf 26941055131685) (lf 734173611149213724) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259986953) (lf 116561118134336) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 1062934733338279944) (lf 15638241445) (lf 15638241445))) (node (node (lf 10671480967) (lf 3473693) (lf 1071946878650023972) (lf 10671480967)) (node (lf 11216124835161333678096) (lf 954863187500105782) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12396716473473078722576) (lf 963856090620674076) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129722466349) (lf 828747553519894548) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10256777044239291965446) (lf 3457357) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653869361651925142) (lf 8855139796094808195088) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 864786794422992942) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 62129454063665) (lf 1062940781927301158) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 729663413244969092) (lf 66528440393817) (lf 1130534364192292972) (lf 729663413244969092)) (node (lf 125906229502117) (lf 783715955024183312) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 10604232734) (lf 12953575599) (lf 12953575599)) (node (lf 6510338079) (lf 963882478899740748) (lf 6510338079) (lf 6510338079))) (node (node (lf 24740957888523) (lf 8389599329) (lf 675618012652552206) (lf 24740957888523)) (node (lf 130303739076749) (lf 810737553727979550) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874296258696) (lf 117661435084876) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7986798631) (lf 76969035390988) (lf 7986798631) (lf 7986798631))) (node (node (lf 10035389073414974177288) (lf 3227943) (lf 1107976775717486630) (lf 10035389073414974177288)) (node (lf 31339638579221) (lf 1135017065582231619) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308436063486623764) (lf 9298275992726942973982) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 139104396091597) (lf 1130494776001740822) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1286299) (lf 3293529) (lf 1286299) (lf 1286299)) (node (lf 136901614297269) (lf 6715398548333900709904) (lf 136901614297269) (lf 136901614297269)) (node (lf 123709622509781) (lf 864790092957876276) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577880275) (lf 138004279394352) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1220741) (lf 8120901689) (lf 7969624018563054534664) (lf 1220741)) (node (lf 127005875364007) (lf 10940039198) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369609417) (lf 105564793733166) (lf 15369609417) (lf 15369609417)) (node (lf 843877) (lf 1080987064327864416) (lf 843877) (lf 843877))) (node (node (lf 112710479126669) (lf 3293443) (lf 9002686729286012026900) (lf 112710479126669)) (node (lf 61026049777679) (lf 86869874860062) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480331) (lf 14362329174) (lf 15906480331) (lf 15906480331)) (node (lf 13282160193960349040712) (lf 1098963530625744908) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 14161436819) (lf 3309873) (lf 1062977062656868400) (lf 14161436819)) (node (lf 134702591025301) (lf 1080987066810892384) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406036) (lf 8265042159511796252716) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826438324271) (lf 1130538756467507222) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 121506572181645) (lf 3178857) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548459) (lf 7527172381168909221904) (lf 1548459) (lf 1548459)) (node (lf 761939) (lf 8855401025763917086774) (lf 761939) (lf 761939)) (node (lf 136905641320629) (lf 1130531062167699512) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 13355786375) (lf 9187586568371679461560) (lf 1107960283043332104) (lf 13355786375)) (node (lf 1044936279761125512) (lf 14228414548) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12027736542807803314182) (lf 123157382692916) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990887) (lf 1130485978969063432) (lf 1990887) (lf 1990887))) (node (node (lf 25840603750411) (lf 3244303) (lf 738672807629848598) (lf 25840603750411)) (node (lf 1071961176664260750) (lf 900815593925050414) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130855441318030) (lf 7895990175650529263644) (lf 130855441318030) (lf 130855441318030)) (node (lf 16712016073) (lf 1044920335231418382) (lf 16712016073) (lf 16712016073))) (node (node (lf 117110136348821) (lf 3350935) (lf 9076861042636729712710) (lf 117110136348821)) (node (lf 65424633159703) (lf 98965710602256) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881943) (lf 1116987274044571692) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129856946257) (lf 1098968479434702884) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 15100797085) (lf 3424627) (lf 15100797085) (lf 15100797085)) (node (lf 4362575917) (lf 1080943083862753296) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 9298077853035035983936) (lf 2056415) (lf 2056415)) (node (lf 9150688575524852891828) (lf 1130534361642156102) (lf 9150688575524852891828) (lf 9150688575524852891828))))) (node (node (node (node (lf 155659) (lf 136905775308983) (lf 1130534362850115672) (lf 155659)) (node (lf 1351717) (lf 3359103) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 95668115193886) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 9150503904843137646664) (lf 15101305037) (lf 15101305037))) (node (node (lf 13490069641) (lf 115457101795695841518534718) (lf 972854491231944716) (lf 13490069641)) (node (lf 59926672416781) (lf 819744752848519196) (lf 59926672416781) (lf 59926672416781)) (node (lf 57730333745161) (lf 136352327729216) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007269) (lf 1130537656016338952) (lf 2007269) (lf 2007269))) (node (node (lf 1187857) (lf 3408159) (lf 891802891542118436) (lf 1187857)) (node (lf 3557187603) (lf 100066497904694) (lf 3557187603) (lf 3557187603)) (node (lf 14430150867) (lf 8264916051025648255006) (lf 14430150867) (lf 14430150867)) (node (lf 110016824881924623630630988) (lf 85222083919892) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 100615985488007) (lf 3244369) (lf 100615985488007) (lf 100615985488007)) (node (lf 1515577) (lf 7084261372214724771856) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 963865986225324078) (lf 66526426882133) (lf 66526426882133)) (node (lf 132507124990184) (lf 1130537658029604902) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 2483101701) (lf 8121147449) (lf 1108015261108060268) (lf 2483101701)) (node (lf 56628540203047) (lf 954842291477176336) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819226783) (lf 105564659515436) (lf 12819226783) (lf 12819226783)) (node (lf 15101321431) (lf 1117004866230616140) (lf 15101321431) (lf 15101321431))) (node (node (lf 42334217707533) (lf 8389402689) (lf 6789149494732342476814) (lf 42334217707533)) (node (lf 1062952877763674252) (lf 918823944785068062) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 13758980235) (lf 138552156323916) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 828747552983023628) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731956877) (lf 3375405) (lf 9076897053841562697766) (lf 9731956877)) (node (lf 31339638464533) (lf 1080976071694614604) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771155) (lf 6715398563727063498796) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104127590573) (lf 1130504671606538262) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1286173) (lf 3440987) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 7379508356586416799760) (lf 12953526453) (lf 12953526453)) (node (lf 136904298930391) (lf 9150593965840568942644) (lf 136904298930391) (lf 136904298930391)) (node (lf 2007157) (lf 138004682096688) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1543577607) (lf 136905775554777) (lf 7969633025762309292040) (lf 1543577607)) (node (lf 11208532105) (lf 11678277678) (lf 11208532105) (lf 11208532105)) (node (lf 15369576581) (lf 117659421818926) (lf 15369576581) (lf 15369576581)) (node (lf 827427) (lf 9298276037806919712880) (lf 827427) (lf 827427))) (node (node (lf 112711552835717) (lf 3514795) (lf 6789149498030877360148) (lf 112711552835717)) (node (lf 91277957943850287122137102) (lf 819749701120606252) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832738445) (lf 15033417824) (lf 14832738445) (lf 14832738445)) (node (lf 136905372803303) (lf 1130485979371716622) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 46731190509587) (lf 3408183) (lf 1108019656671526960) (lf 46731190509587)) (node (lf 9002857885867424759972) (lf 1117024659922944112) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 8265060173910305767468) (lf 48934106488855) (lf 48934106488855)) (node (lf 13503584177088541573166) (lf 137999715532836) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 10551960965571011592206) (lf 3309929) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564843) (lf 9298059812248247402512) (lf 1564843) (lf 1564843)) (node (lf 778315) (lf 9150593966940080570422) (lf 778315) (lf 778315)) (node (lf 139104933028069) (lf 1098979474550980664) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 11208417415) (lf 1040507) (lf 9076842994153359736840) (lf 11208417415)) (node (lf 3154485291) (lf 15033720928) (lf 3154485291) (lf 3154485291)) (node (lf 15503794375) (lf 12080627764) (lf 15503794375) (lf 15503794375)) (node (lf 1990819) (lf 85221278351368) (lf 1990819) (lf 1990819))) (node (node (lf 9961448981879765196806) (lf 3457297) (lf 9076545764274534137878) (lf 9961448981879765196806)) (node (lf 26941189365777) (lf 1116988376039227438) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750395977) (lf 8264961085922410414108) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040960235) (lf 1130534357884059662) (lf 16040960235) (lf 16040960235))) (node (node (lf 954862087049461892) (lf 3506497) (lf 1071984262045827152) (lf 954862087049461892)) (node (lf 93696104703966975552176150) (lf 112159850332176) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116164807) (lf 7379517380278345973806) (lf 135804116164807) (lf 135804116164807)) (node (lf 62129856913457) (lf 91269867372582) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12953297041) (lf 3162487) (lf 12953297041) (lf 12953297041)) (node (lf 4094074909) (lf 86871887822876) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 9298113881832055013440) (lf 1728667) (lf 1728667)) (node (lf 69827109511255) (lf 1130538759688732742) (lf 69827109511255) (lf 69827109511255))))) (node (node (node (node (lf 1204357) (lf 1117028513516142774) (lf 1062977065811017832) (lf 1204357)) (node (lf 10773348923200854310916) (lf 3539327) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8523358271) (lf 109961766567966) (lf 8523358271) (lf 8523358271)) (node (lf 16980353237) (lf 1080973870188331080) (lf 16980353237) (lf 16980353237))) (node (node (lf 9597722763) (lf 8523849793) (lf 1107962482066325516) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 1008895937198424092) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13490512009) (lf 116561655005256) (lf 13490512009) (lf 13490512009)) (node (lf 7449944167) (lf 698136016963354636) (lf 7449944167) (lf 7449944167))) (node (node (lf 26939175854089) (lf 3522847) (lf 1071946878650286116) (lf 26939175854089)) (node (lf 12148170899) (lf 1080969474624847936) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 9150395795362336374814) (lf 14430134419) (lf 14430134419)) (node (lf 132507057873101) (lf 1130531059751780372) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 963857191810515078) (lf 3473749) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 66524816023605) (lf 6715389541134645952528) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332287332425) (lf 1008901982499110958) (lf 53332287332425) (lf 53332287332425)) (node (lf 16175186152) (lf 138001057775664) (lf 16175186152) (lf 16175186152)))) (node (node (node (lf 9463472261) (lf 8121131113) (lf 1130537662861443182) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 1080953530431176720) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 11806208975238779568176) (lf 117659287601196) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14967038111) (lf 1135023662786642004) (lf 14967038111) (lf 14967038111))) (node (node (lf 81000834017453136398098436) (lf 7584096321) (lf 78070694674446) (lf 81000834017453136398098436)) (node (lf 26941189349391) (lf 963857187447791646) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388921869) (lf 131955623329876) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911015) (lf 137998105182220) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 3522861) (lf 1107986671322202160) (lf 1204243)) (node (lf 93089501971846011145191444) (lf 112161125810252) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134705007239381) (lf 8264952087519248678956) (lf 134705007239381) (lf 134705007239381)) (node (lf 9298240007368016167084) (lf 1130522263792844822) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10478164998020038606860) (lf 3375457) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1116998273120780468) (lf 819734305474789392) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136903762026697) (lf 1116991672091082804) (lf 136903762026697) (lf 136903762026697)) (node (lf 66528305913909) (lf 135250333057072) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 2617368583) (lf 136905775325369) (lf 891787498379329544) (lf 2617368583)) (node (lf 15637733513) (lf 12214362166) (lf 15637733513) (lf 15637733513)) (node (lf 125358554317000) (lf 138550143057966) (lf 125358554317000) (lf 125358554317000)) (node (lf 942187) (lf 10402881584) (lf 942187) (lf 942187))) (node (node (lf 7527046280383705464964) (lf 3227913) (lf 828743699055116308) (lf 7527046280383705464964)) (node (lf 131403384971407) (lf 918828892922937388) (lf 131403384971407) (lf 131403384971407)) (node (lf 13624729743) (lf 138555109113976) (lf 13624729743) (lf 13624729743)) (node (lf 15638257865) (lf 85221681004558) (lf 15638257865) (lf 15638257865))) (node (node (lf 46732801122309) (lf 3277113) (lf 9076861034940148318264) (lf 46732801122309)) (node (lf 9002857885867424645268) (lf 1135043453861691459) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103366625961301253300994070) (lf 9150548925446248644652) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16175194343) (lf 1130512369127571492) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671546511) (lf 3162479) (lf 10671546511) (lf 10671546511)) (node (lf 1466523) (lf 918813497277120528) (lf 1466523) (lf 1466523)) (node (lf 104576584825608356753915930) (lf 1116992771602710582) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905641205941) (lf 108862053679174) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 40133315338247) (lf 2056427) (lf 7969633027961332547596) (lf 40133315338247)) (node (lf 7181033515) (lf 16107044931) (lf 7181033515) (lf 7181033515)) (node (lf 127008023044231) (lf 117659958689846) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852597349) (lf 891797947497889800) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731956871) (lf 3195157) (lf 1107967979624464406) (lf 9731956871)) (node (lf 62125695688721) (lf 918833290969448500) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750395921) (lf 864776898818342940) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040943787) (lf 698140415546802196) (lf 16040943787) (lf 16040943787))) (node (node (lf 30238650327059) (lf 3227975) (lf 1108015258624950352) (lf 30238650327059)) (node (lf 101717107859607) (lf 131951059927056) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 9150404811357684154414) (lf 122609976533143) (lf 122609976533143)) (node (lf 7584194665) (lf 891803996086911014) (lf 7584194665) (lf 7584194665))) (node (node (lf 105563720745104) (lf 3309943) (lf 105563720745104) (lf 105563720745104)) (node (lf 8389107741) (lf 100066027552796) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 963875881829974080) (lf 1810525) (lf 1810525)) (node (lf 69826975260727) (lf 138004279394384) (lf 69826975260727) (lf 69826975260727))))) (node (node (node (node (lf 1335431) (lf 1112522164304265398) (lf 1099005862830047336) (lf 1335431)) (node (lf 15369347237) (lf 702640711203520528) (lf 15369347237) (lf 15369347237)) (node (lf 4228243487) (lf 123155906297886) (lf 4228243487) (lf 4228243487)) (node (lf 16980353181) (lf 7896161338824648720460) (lf 16980353181) (lf 16980353181))) (node (node (lf 13624500363) (lf 8523751521) (lf 1107962482066587660) (lf 13624500363)) (node (lf 90673421238059478307602444) (lf 89620667678748) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638143177) (lf 136352864600136) (lf 15638143177) (lf 15638143177)) (node (lf 7986864231) (lf 698140415009931276) (lf 7986864231) (lf 7986864231))) (node (node (lf 44531361882121) (lf 3260709) (lf 828753594659766310) (lf 44531361882121)) (node (lf 16308920467) (lf 963880277192015939) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610133) (lf 8265105202209998159902) (lf 64327403610133) (lf 64327403610133)) (node (lf 130307900154029) (lf 1130537656821645332) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7896026205551422750854) (lf 3490135) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1405189058732695606) (lf 7822194185559232315408) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 12691900407449987498068) (lf 8265006135112823734324) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 111830139851395719213236274) (lf 16844980272) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 10000375941) (lf 66528306077753) (lf 1130538762775740532) (lf 10000375941)) (node (lf 15503581351) (lf 89619862372368) (lf 15503581351) (lf 15503581351)) (node (lf 581699) (lf 138550008840236) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 9298276023513268551766) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112710479093899) (lf 3195139) (lf 8781623034677966864398) (lf 112710479093899)) (node (lf 61026184060943) (lf 1116979577060089886) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249124497688531386380) (lf 123159664394326) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9076870068535266164902) (lf 1062934733606715404) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013707411) (lf 3506479) (lf 129749620490288) (lf 12013707411)) (node (lf 134702591025331) (lf 116559172321364) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704738771093) (lf 8855301941074556616748) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298240007367613317292) (lf 1071941933532561430) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14832345237) (lf 3162467) (lf 14832345237) (lf 14832345237)) (node (lf 417835) (lf 8855301925681393827856) (lf 417835) (lf 417835)) (node (lf 1117012018962530504) (lf 8855337975369133785142) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 112434676557187077582389300) (lf 138001057972280) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 4765048839) (lf 136904835801273) (lf 9076689871766028861448) (lf 4765048839)) (node (lf 15637880969) (lf 13422362659) (lf 15637880969) (lf 15637880969)) (node (lf 125358554316932) (lf 109963242962996) (lf 125358554316932) (lf 125358554316932)) (node (lf 1925349) (lf 698136016694919176) (lf 1925349) (lf 1925349))) (node (node (lf 1171471) (lf 3195149) (lf 7969822183543728963604) (lf 1171471)) (node (lf 131404458745999) (lf 1135001675037114412) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040648847) (lf 7379472334386467536924) (lf 16040648847) (lf 16040648847)) (node (lf 15638241481) (lf 1130512367651176462) (lf 15638241481) (lf 15638241481))) (node (node (lf 117108525670547) (lf 3440955) (lf 1107994367903793222) (lf 117108525670547)) (node (lf 65424767508519) (lf 85771570872336) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415315) (lf 1008900882987483180) (lf 135804250415315) (lf 135804250415315)) (node (lf 16040911023) (lf 1044925283906158628) (lf 16040911023) (lf 16040911023))) (node (node (lf 14966579343) (lf 3309935) (lf 14966579343) (lf 14966579343)) (node (lf 2056347) (lf 9150593946049359642640) (lf 2056347) (lf 2056347)) (node (lf 2056413) (lf 9298059838636526469184) (lf 2056413) (lf 2056413)) (node (lf 139104664330421) (lf 1044943975603830854) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1188989884648439812) (lf 139104664527069) (lf 666609716033650700) (lf 1188989884648439812)) (node (lf 11745452171) (lf 16912769148) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 138550679928886) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564517) (lf 972862740790706184) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938911371) (lf 3326231) (lf 9002758795676143108132) (lf 96217938911371)) (node (lf 62126769446929) (lf 1116991674574110772) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843385361) (lf 8265060165114212745244) (lf 62127843385361) (lf 62127843385361)) (node (lf 59930564993069) (lf 747682760227078164) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10256632915856606773254) (lf 3457353) (lf 9076861061328427384936) (lf 10256632915856606773254)) (node (lf 135801968418967) (lf 6346382602065745772560) (lf 135801968418967) (lf 135801968418967)) (node (lf 8191327264458147414166) (lf 7822284274044454305838) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7584194609) (lf 972868789379727398) (lf 7584194609) (lf 7584194609))) (node (node (lf 123158188507280) (lf 3187075) (lf 123158188507280) (lf 123158188507280)) (node (lf 16980123837) (lf 116558702215196) (lf 16980123837) (lf 16980123837)) (node (lf 6510321693) (lf 1008911878103760960) (lf 6510321693) (lf 6510321693)) (node (lf 113039213253971786519593046) (lf 138004682096720) (lf 113039213253971786519593046) (lf 113039213253971786519593046)))))))
set_option maxRecDepth 524288 in
private def p42963 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11c0de87e4a60310fc2325257a20a043c08b90ab25220b7416992b109a2132415584e307f618c40fe4585892e495a2c1c5830bc6161297fc50f0b014bf63d092fb8d1e19c297cc5c308da16f297bc68f0a76496297ac1bb25214bce1b392daa5e3259c4e886c4a5df00bc0159086a5db10fc234818106ae25e2975c54f19314ba6352855308d14b9e95e8053139e01fc972c9b511b50e2e35c806708f10e261c483cd07154b8e01b812d22794b8602a80950021490e1019242a5bf019c35a856308f14b763f083190e7d4b6e10292c4a5b3066c0cc801701f6024296bc20506be08dc93486caa5ab081415d823501d64b4e49392d193e6239a967c56b08f14b3600b801303294b2e0098196a59308d4963d27500fd4b1634e805b046d4b0e3d0885110354b06102813906ba08dc95fc18512520d5e4ee88fc86a70d5c1e28352833b18d4236857c8333067400e81988fd712ac27247e5827a05a239fc7eb0cc21f9239dc73f0cbe1cea504ca0912672794499493792e624da95ec69b0d914aee4ba9280a57309bc16652b78d2608a295ac5330be94ace3778760a563025c06952af885a10bc12552ad88560e0a955c13d032d4aa632e865f0ec14a9e44f8c26a41b48341d04cff815e33fa952c96713a14a8e4ff92a192ea49fa10bc20300660a4c10b529f827a05ba94ec16706a1450604b810ca27b025c06b481d8f421f9a40cc8190cce20723b2d13f22821d9489e529b84124a6635d824aa52f285c4b2c3c112e625924a8c9fd12a14a563f987ef19014a4e15582b304f60352948c09701a94a3e0d681a701a94a3628887aca517082c13d8026a51349fc943d26101014a160299264a5070d7c11b52818d5249fe21f8466a4fb011c2a3527b887e017c23449eb93ba27aa93cc2090d6e19c293bc23724eb25c44695273828a158428d525f8902497a938c63109c949be03e891b9236280446a526d93e62512935c6c7046a49a64b889c6a4cf27fc4a0525fa4a6497c03e498da49a2632932c43f08ce498e03e926192ea497e4ff88d2a4bb123423f8e78a4b73f441978f1e940f1484503899593fa265292cc4a124af00f422e52558ce221d43d385f4a4a710fc102892312ea08dc3f98468a4a3127c37449fb808e1172465c8cb13f5493e21f8462a49b27fc4ba524b8406085a924c0630121491e5b98b6902fa2d82922c8750f4617d2921c32f0cf200d410c5241873a248c4ff8952a47f09e404e810ca47b1f7c44340dd827a05aa06cc0d9002a037291dc4f7025148e63708798898b1f6c3e48670897f12fc2e484c48ab315648e18910a46f48dc72288911c8d48de4528ccaa46b33246668893199d48ce6648ccd115a322a444c61b111105ce439888711121e84344867082db05b400b8172a463011c22c48c18022230445f522f8d0a115a916c76f0d2e1b2a903c679042d07160e2811d023e481a915c3870b020c54287816ea27315a423c41c5823a047c02981c5227148a62a085f4a44f1a5c3b586caa44b0274169810c918b0ff40fc48bd92a6255c45e88c513de2734911c8030c961b220e2c11d023e01440e29120a44307fc30981f6a43f0c741f0521d8fb2219a90dc315070948662b59217892611e2909c1d7242604328aac04702dd454e90b915122a620c48aa5217a42e45a441a9172a42f2124419916aa42b0ccc88c52138042065a0e2c11f009a047485b81d700ee043c02581c523a604341c084df0042450c8a0819708da223465141c584760712908c4990f2d47ae0d391eaa41f04f40cd520d939a482e4ee8956a41322346eb5207809e43ca902c2070092009a901c50f0be9480634584cd08ad47fe34584cd08bd325630a85f4838b047408f8077009a012c0878f9f216e3e740eb82d305b206748f091e509ae13742b883e1192a17d40e283fb03ed3256051857108da30c405580af17f632540d3861d23d547f650088f693af27fc4eb4eed9dde3bb42fa51fba3ea27228fcc6930092116a8fbc1d7032a008408651f59402246a8f9c5490b4147c63d0881aa3df04fc1f051ed835a02828f5c5f5079607228ecc6b50d7a0b8a486d1d9121947a6104824aa3cf0fe421e51e5828606528f1c7a90ce1478609e8194a3bf30540f38bf8a3bb12ac27451db82160b9a8ecca11136d475e0b2815f004d47560f681f317dd474e10486bd049547468e08c26a39f0fec21e48e193e623828e6c3b519b127564f989d4a39710148e4c8731111471e47889b8a38b26e4498ca051261267e4de899ea387232c4ce51c183ca302a8d8c3fb236146fe4a589fd120946f61da86e710d146ee3778736a37309e417151b7a31e282a8dac6b3102d46ce105820d07c146c613c82ae97372e6c5e582f91a91233646688ef0251240e4b588f1940a240a467c8cf11e146be10d8401055125265028948945728ac01351ad8f421f928d5c58f0a1a14928d4c33d2349469e382829aa34b09e420083e0a347068c30581b497370bec17f8b9aa343146c2fa519f861a0db28cec68f08b925c64ff892291a323444b849bf917a26fc32d493d93ca24f249cca111271466e09e8026a33308841334a03940a280a8cbc969232b28444865193942a24564de8914941f2844507519188020aaa8c7c8cf121146360d180ab036e462e0948903140a23b28c4c6fb07b617d28c3c4b109c5) (q (ReplayFast.packedGroup 6 0x439c496854f12ce4e0a9c7d10f0d52014c21f935521ce4d8401690cd027a020446e88db12ce26d44be892b08d24ddc9c6c54926eb0d640cd53718f7a444c9ba93430d62082488780530d023d6c9b891110102237446d8967136a25f44a3933f2236213499b824b0dc61b9c15a9105086a0c0418382850ee6445c37787390e6e186c44383ff19054dc6887935910a64dc29bad1132686444c3588209221e014c3de868100ea4dd4888808111ba236c4b389b512fa251c99b824b05b60ad4882937b0dd14cde99f911b087e4cda9bad1130d6208243de910f00a61a049ac807d11b626d44a3937506b2092c15a910524a24dee3b1935aa6eb443c029935900fa236c4da895923e24d9463e53738f42205a9b2c39f04764d9488251f1a21e1a048f8910b04aa43f49b08029005a4bbc9ac90cd2222134422f854527194d863549284a3e3014c423911126b201f446e896712fa4dd4029884722224d6403e88db136a251c4ac88210d020824358839906b20e5412582b5220a0c1c3b1925093f71bbc3b9911687330e649b9480590360e0487347bda22644548f893612222201487e805126f6442c04088d5140227a49c7938b10aa216c88d91190f3a21ec3de851d0a3e27ec866538ba71e236c4da892b11ba259c4d4938b06b2125402882050d5e11e4882939322361a9c11a9387a70e0af488b53938a921abc34285a10a3a117440b80470f42433428f9118a71f236c4da892b27160d6402882050d5e4e3c88d86a7272308d49c39117057a44129c7c821102e1e849c6c83922314e2e028820511b626d44959389846e08c43519117270f137c85582bb22094dee028936122221abc04088d511b628044da89e912562564423938727120d741af90e7223615ec9bd5389840a08dc1ce86530d4e446c426911910f60ccc3de90cd0a3a27ee24a868513f54e1e9b09379a222211c9bc53858af6439a402d343100a44529c1c9a90b414e0628f89fb21994dfe478890ea6c70a041f04805a6c6125464f86e3220a1dfc64e4801900a194c400537d8d5e203c9bdc49508f14de624a8c9ea6c74d844239110a6c31abc24c84790ad615a4873911b009e020446d89b5125625649b090fd040a1a9c1b38236a6c31abc24c84790ad2446c2b590e726c20d849a153618d5e126423c856922364d849b69342a6c320bc9a1c255221547c688a9113221e10fc02991f126b201f446e88db12ce26d44be892b26c60d649bb90fd2686442c1bc837722364ba48735343a226014c9ac807d11b626d49b183592686256446e896712fa10fc9b090e725d2446c1ccc39922094d5e02393568733208441d843522320e6434187a1064614ec3f3536180a64d6403e88db136a24ac9b1835926ee43f44a3936126e14dde10286a9046d4d8e029935900fa236c4da894711ba259c4be936326eb4a0487e5373905e446a9a1d35926864dc688d936f8d4a4a129a1d34321fa014c9ac807d11b626d44a3895926c60d641bc910b26db0e7c9b5c43522094da69ac9284a6cf26e431f5365993e315437282f519a14d8e35882090496095415a910526ba442a9b0c6b1041209541c0910b04964d7e15a910526bb1dfc9adc435060d4d0e0299359268601f29acc029005a433429e868526af127c22e5355840a0d7493bd27701014d460eb90aaa3e344448f8884722164d449a9c25521f94d469a3910ea69f0aec11a533787024cdc873534d887e0814354823708d20d642a4881aa50f4a1c234534ba21e4444029911b250e4cfa9a4c97b263a08d28f8d10f222a47c487e934780a64d16040934391ba4cf64b3897d250147c612a91f0a6770b7488b51f1a21e014c888910b010223744b3897d267e446c46d89b5128e1ac4104807523e242ac99c90e70702092c15a82dd220a445c99e8769025e0c141479086a3e3443c02991112216020446e896712fa4cfc88d89a90d62082403a80df2676439c1c0824b05b6441499e91f102694d060dd803f01b947c61c086b104121a14021845d08b6147430a80bb0b42009c2a4813d028a151c42691f0a67f10fc352854d08d14cf635882090702092c16d8bcd0dc61dfc5e5533ba21e014c888808111ba259c4be9339887e4cde2a78464a5e34bc411a5335827205fa999c8430d911dde3bb92f1a5e224b2998c35d107e0ccc92092daa65f004c347853b08b94cb6983807ea65725d44ff88d300fd4ca629e816aa64f20dc88c532590420dec2b68818a647259c4be53218a7e0d1c0b7531f8272433298ec9b512554c6e415911aa63319ac3b053178cea1b2298ac5670ac217d2989c6c9262349fc987d24d138d001e03790fd00e2443c35480692156000c000800700120aec96a8235039624b44b3897d08d215242a68199261b0dec88d46598cb21944984c2bd04690b6e11f823b094e1b9c828847b092a127c887911105b6445c88786a100a610fc882930908d225d44ff88d300fe02040148005005a4bbc08b90cd037642ac92b81cb03ae4c2e97690e6a613443c02991050a9e439c984807f010200a401692ef022e43340dd90ab03ae495a984c6a100a64c1e46e930592ce25f493f53038666056a16dd0512222014c8828f5b1eb20b7416a82db2156045c04088dd11b6259c4da897d12b24c042a7854d21ce446c40b87a10f5244641f08841086a0e841918333219a) (ReplayFast.packedGroup 6 0xb6e46e896712fa0b6a9a1c2db12f626d44959377046a0d641b382b523ee439a92bc17f2236077e104805308c2043c7ad8f59220a045c08e90ab210e025c16d897513fe234c9a18029005a433432c81bb004e133c26481410bea077c92b9140a687014c03f42db8d4a49fa0bfc17f220a047484382db221e4cde3408043092a4c16268845a85b705fc1cc82db26090e6608e9087005a4334268865885b74d0c104805308c204748438117215605fc34086ad021e01d47ad8f590732444403f88dd12ce25f499b824b05b611921ccc05300fe0824029843f0d5a23744b3897d0732092c16e91170d42119a1ccc8db136a25641ac839926c94e3e26784c90be94c2e342938e82ff4c2c88786ad1eb63d648828117023a42ac843817f005a433424a865908f2133c26484dd271715bc2fa417fa616443c4fd911102fe43f4028938b00fd4d2e0eb8198a65701d413053238c6a17d2985c17f220a4c1687e86a9087e0144102810f00ea045c08e82612156421c982911126464cac002802d219a4e4c234897b136a24ac11a82b5228247dc0e5930aa67b4cf4496532b80a24a0a991c6a9087e0d641bd937721ce24b42a7896712fa11a2982c05125eb4d64941d32b250149de01f90cca4a71a1424f804308b6117426784c90a5a17d42b291398c8217020bfc17f221e043c7ad8f59220a045c08e90ab210e1a1424a846493f71ab424c91388dbf1a8493f4659807e043c08b92f5215505fe0878f5b1eb2441408b811d2156421c32c817f0db61b94232c0970412010c22d845d004e133c26485130dbd05fe02980752222025c12a910b08c210fc10486ad0d0a010c374802705b604dc125914106b20e040e590e702fe153c47f932308c919667ad8f590cb21b6c372804308b6117426784c90a5a1b7e2fa863503be450411d88188cb3441412a910b222a196434186df223220ec3bf8e148cb31ab4928464fa226193c32c4805a60a24b2327c64f0c96191c4028821250644544fd911b24a643f402892772216217c9a586af0102237446d8967136a12544fc892b08f208d42a482b50ffe223488b939f8f1a4aca93bc05106be49da929d3430d6227ec9419115100a494c887939f22224de446e88db12ce26d44d489f912b2251c88d91050d620824410864b0c8e4e841ac824b0dce0ad423c85490b461ffc21a889f060d4e8641089dea73f3d6c7ac849908f218d42ae85ab245e48049cdc4c70be9494e4fd911b24a644449c891f3a4c24de24fdc805104219cc3568853109a444488c937911ba259c4d489fb23e6443a4fdc80526f2191c941911513f643f4028930693f72154885937911ba259c4be89fb221e014c93f5283900a2084327864b0c8e19ec88c8859109a216c888911b22164de446e88db12ce26d44be89f91256251c9c8910f092a4d7c87e805125054d7e35884790a92200c1ac935f23a54e46029933ea6d70ad41ac824aa5131e941f049df886a0e7a402c6472512193c40290fd00a24e6c0404805a20a4d0c32486470ce6201494489df22224de446d89b5128e256410486af27224dac9bd82b5108e092c1ac839ea72319cc94486af271d277e357849908f21ba42b4856b0ec61e3488d90e7222e013c040888d11b6277c3a553698c8e4a12944d10f00a6191c94452538c8e4da2402c6730c9e191c88a867b2232201424a925322224e7c88d939100a24e8487e53a391b24de29c8c08111b626d449593a1272243f29d0c255221620d464f539f8d5e125423c86e90f4215ec873804f0102236c4da892b269a43f411b8359102d4d3610492fd0ea61e52929c4950a76117491780430956134c30785c2900b191c8878053100a1ac435690fd22364d2c9ac849f00fa234c4ff9253193d201602991150cf644643268647273e44449bc88dd12ce25f499f911b0f42193432388dd11b6259c4da897d125611a49a685490a9e201487e539f80a64d6424f853b00fa23744b3897d08d24e762a485bea6fb259c4fc49c19402270432d5287936a27da8f8c84716f127a600180ec93bf26d44ef47bf8a8a0d1c3f347bd93d21efa32cd1130f7a1a048f8928722221964410937d2216216c88c825521fa014404088dd12ce26a49ce537d8cb2208494391110d024de446e88db12ce26d44d4892b26fa43f41028051273a4464426939522354e7635791f3892a11e49c091f2a6fb4a1c888937911b626d44a388dd12ce26a432c88210d5e4df48e982b50dce441423c85490b4610d4183889f19454e0628e9380a6fb19649bc88db136a2564410835926d927ee104937911b626d44a386af0d024df494c82b50dce441423c8435100e0c1c4fd8670a737236c4da892b27214e6615d9397a22e137c85553958d4e4a0a9bcc0810002020a32cc6af0d024de487e80510102237446d8967136a278449584950dd21d8c3c69117220a1a8c32c82bd0e994de69a1928726f14e3e24a86e8a70710d41d052878d5e126423c856b0ad2439c88d804f0102237446d8967136a27844958959250e208442f910b06c24db29b8c38918e54a1e88d86810dd21d8c3c69117220a223434f8e1b0e9620bc32c9353221547c63de911326e243f488786a923e2014c21f8681271e442c9b08029005a4bbc9ac90cd22224d2c268845f0a3a4e0c94393938a92153c90790e6a707014c1ac837b26ee))) (q (ReplayFast.packedGroup 6 0x414402592f483030954043d10f087e012c885818100c6019487390fd0d52021c52f91110a9e4e9a52fd0fd21ce214c9c9911a810f019487e86a9040a442c03190e706ba0184855843f00964a0c888854f14be11a4043897b12f226d44ee892b11fa08e40c380e523e14a0e032806100c6129452fd0fd2216439c1ae90ab18e6441415d93bf18910606885910f0096004c82881812222297c87e934521ce01a4855928310424a1c08781112576421c4ff88d312a601fc01690cd03764d0c3f2843306460e82943d10f250e4142941c04b221641440c0911121fa4d14873801300364c340879283005a4bbc86693410376151406a9119088a210464f53458a9e4f12986d05121fa4a1e02593449647259c47f4a5fa0a22c8c88790510302444403790e70a9e442c009801d14be00b497790cd037605ac28e8545223221049d14a5fa21e41440c0911100de439c2a7804b14be01ea0c0c04b030201bc97a90fc83034d64885843f0096439c9e390fd03022084429885922364464352855306c24ba43ce92868303439c009801d03022c8c29e816b093e4c329e5c68127931bbc3c68738a61b2db40f885c283034d640258181164601ea0c0c43f0096235446e88d31402259c4ff88bf12fa23ec974911b093e060252fc8dd12ce25f49804181a19a04e403590ab0d62012c52f930d00221e84120823d103631242a480e703014f1621f93c4a78f01fc93a817ea74716844d289dd27454f1635493a7a76a05fa591c06b274d05fe1ae93768063444c0bf905100622c8c24e810f03194f0612b90fd00b61a9c9604d8980720242591c03102fe4144889825f221e442c59190e7021e095c87e91051b124dc62518090a63b1e8440a4d898d52017c102810f002a005c01b9087022642ac0eb810d032a4a0415a8359263a25ea591c05d087e043c12b90fd0d520d749bb892d12ce25f4234854f222212940c6c03d012100c60bf9051222600c412f910b16461abc24e84790dba095c87e910503be36242bd911b0d4e063401c8091040a04cc09890872156025415d8057047248a696980ec831b15c431a8f5b1eb22db4530930d18e6022c0c680270b0a12cc9144d8984ae362463951e1a6761e74401937d12593626407838896472c8c12f910a96471abc24e847923c215ec88d92cf222220d45e6849d0d5e11e42bd911b259e444441a8b231eb2095c04590fd220a0d7c6e0818d026604c401390ab09660aec050827f1b11478612f849d221647848888847193d478624e89fb21ce442c88d836104ae4dc2018c17f20a2444c018825f0dce443c9e0825721fa442c9e291110dc61b7436a938522362134882910b086a2db45308c9d261a1dcc3bf8c83222e44540f486ef23c22024338538580be4e129e2c8532236095c87e933d80be4cf499d53c18dce4f029e1c3fb05514f06873910b221e095c87e835d18e60e24429880f25d64442986d0cd221644641a9833318bd00c6889817f20a2097c018454d8a921534986819aa7770a3c88a53b5a6ca11a2018d10f276a4eec01890e6a63b4c7411c53b78bd617942be4031a216095c87e93b7210e2db48828031026242aa018c6a900be081421f82bb012a08d496a8925125a072c5008967117e25f423485492556065c8668137006200429ddd3bb221d4efe956842b07aa0b829dec27905594eee02e910b087e095c87e82050d520d7411b892d12ce25f423485490a9e44442528b6d220a442c2e081f5086a320a9dcc235060e499e9338922a76b442c9da93b7894a023c8f89110a76b04cc5b653b3806e4ec609980908c9f27fc47d417fa22605fc327530586ba08da326c0432609192e326864b0c8e154c9748361250f25ec9438802a75f0ebc0fb53a98ada0dec0cc5395868e14fc3f35385a67e4d9499d5343807e06ec06e81f7040218340ed8644a67708149ca5277911a20026d4d3b125dd077e1af835d270a446a0bfd105022e42ac0bf810f0dc61b9c0ef885504aa446c87e8051268649da0efc17f0dce1b8c882811d210e045c855810f00ea442c130933b1b52446c0ef9277a21e137c88b8773111a385a6d4c07504c2082436a86e70dc6214c4269111223236a412593a9101e11e48874da9a216025c88282d905ba10f488b81c107f20fec3b98da901a60ccc93b53a98412092c407838125d6439a99dc4351bb60bdc3b9933b1af54e860dd80d4a593433416dc139030905fe7ad8f5905b6443c0bf8051009a071487e90ab210e08249d7417f82fe446c08793a921fa4b2484392ef022242ac9d990e7258e1a9c1028235274208da964d3a705b6443c9d8817f22364ea487e86a7040a043c9da90e703ae450415a92c8a59f1abc96753b5a7624ece353820506ce4b1c11b45398c8614e42e153b18d5e3d6c7ac8029005a4334342849508b6117426784c908f214cc99153a9a7524e9a967c499259d4ea616d910f2752421c1048f5b1eb24ebe04b84d709ba4eb63428043092a116c22e84cf004e4eae28985f4a753047488253a7a156045c88253a58e561e5292bc5170b01209e334802685b7014c0bf911b24ae43f49c990e705b600a401692ef26b2433488881bb267e153406e89750a3a15144ff91191346209c2d053a186b20ad48fb5393887e0d9c974937726cb4c744bd42db82fe446c02982db00fd4d0e10286a52685) (q (ReplayFast.packedGroup 6 0x21342758533027a441421a8f5b1eb21c3c1ac819b0af21f9625585f48e1f017c41093770d4b248c4ff8953073d13ae882910b086a446402f90cd0a8e0ccc28785130742255c4ee892926ea4dda1cdd10b010e2084887911310a62164387905107364412273c4e70bca13aa1cdd11310b24464429911b1042001c23d839b242a43f21cdc4350f3a1a9402f835f267624b4491896713fe27e44a98803073615242a983230666439c86680391b124aac0f187e4a42b095c889470fa232446c885800708f6444c02993590d0a4c2c86683330e1e44124aac35f24824cea387c435074225544ab8a0113ba23dc49488d9267601e487e8117023a08248559215210d021e88780072226021c387939da22212149b5c25f20a14d5e4ee897908d54d0607692bf93fe238a4ecc9f313b11c3e889825f20a2444c003930b219a1c3c35890fd0d5a446c88291e321ce1a5402982050d56445c15e8235124e27cc473868508f64dac0219087023a4afc0e581d72156025407552bf800e11ec882905122261a1438786b121fa1aac88b930b219a1ab488d91e321ce4dac00b869500a6081415e8235125a259c4be9340a3c7014c09c91e28e1f444c00390510d0a441423d8f5b1eb21c3c9ab811d210e010c95f5357a20a41443879113000e11ec342825521fa1aa4374876326b2014c9b580170086421c9ab90ab026a0aec8f88095269e249496a84331402072c0ff88df032e07dc2d381af245e12d40595357802e43f4354843f03ae4b340cb83590a924d5c9bb536b9eb63d6495fc45b08ba185429684ab2271499e9338304a2734c5489c85f48e1f444c12a90fd261643340298f5b1eb2439c09c91e322361c3c08e9253a4a6421a8f1c3670aa64afc9bb470f80a6001c889847b0d0a1ba412a90fd0d52439c98590cd027208143b19359087e01e446a88dd11b628044b389b513a622fc47b897d1256251c0089377046a024c1ac8367057a446c88b878d222a1c3c0219087051e0c2421983b70646056c28e930d0b7d1c3e88a8f5b1eb2116c22e84b50c2a14b429d9119110621ec33d8a7f0e1e009c37591e302914d5e496896712fa11aa9a7c20527714d1628e86a900be0d742a7817f25822494496892312524334500896713fe27742a288df1352254c47e9119030a061c4208005001e072c2cf839f0c7610cc0ff81fb021e04cc0d780b3210d021e043910ea68714ec2df530b8d0a4c2a981d0cd2606442a90ac043012e1174013851d0a7604dc90a815a93db24b43e0896713d925660eb8196810f021c995905121fa4414354805f040a001c23d8959215628a615d8235124e27cc47392c701da02545145341887e065c986c54908d54bd60988090a5db446c2a9846aa58f044c5144a2f851e28a69d9908692b3001c23d808726564144098818c810f444c4ac9111010e014c47c4959800e444c24288f8810f442c8899105010e42ac514895922261ac4003847b0ada0e0440d82570cc241443749359022e4bb2514d1052226442c87392c721ce021c88988f9010342ac88291130d620824885843f000e11ec03a9359022e01e4342925111aa280445f88df11ee020422e922f26ae010c25a90cd210e04d409c809525c202d40598a2f051e055488a8a290e2e4bf41a94087a20a444c885808725ea256688d868512b14c2e29e935692b3444c003847b0d62095c82893590dd21d8c104910b261611740219087023a01e446d89b512b2251c21a830726d620bc1cf495b9422256c1e0530ba21614f429d90cd26070d4c88c8333105231aa232c46512ad4bd688986b1000e11ec2b683811036198412b86e920a24d6401892ed80f21ac4104838104960ad446d89b5128e4dea043d1052226442c8738087258f446c11c88f984ae414211cc3610aa61a94003847b22264d64342823908ba4d5c02190cd210e04e408e818500f2169647e846593ba236211cc3610a76020488c88f90f3a20a44b389f91005021e882911304ae439c88986b10412442c003847b20a24d643429251006201e446a88db11a628044da89ff11ee251c47d808126ae021c1ac824b056a4dea043d0e7219a04e4003847b273a0612040c51d0a7a14ec866911902724c0a018cf5b1eb2043c08e8465210d001e88980310096001c039807100ce01b487e90e720a242ac10280870102208442f885510b6444488d911906ce1a9c2a8879d100627d44fc89dd12ce24a446c88ff047206140c3800501ca01ea040c06d2156019c828807321fa012c00991050102444408b82bb0d0a4de446a88dd11b628044b389b513a626a4495894723e2194432386a3222e125422d8a5f08ba12d43b1878d0a3a0c1c88a870f115222bc2d24081a20a081408b82bb0102236c4da892b23e208c4353835922364aee2b48818810f01cc87e806d2156019c828807121ce012c885835d010e4412943c45b08ba185495a4a5f8d5e4c2a043c205022e0aec9bc92750461001e0189113010e097c00341818a7a4962003d1130062297c887818121fa1aa4828808700964a1c888910500d242ac0258117000e4b1c8f85287a5ea443a8f8c205269d297e0c090e7221e43f43549051010e012c009801d14be44442a791f0a50718c432251f1887e11a44ba89ff11a601fc9bc8005005a4bbc08792ed219a072c0dd93af02d1297e887818121fa) (ReplayFast.packedGroup 6 0x20403989fb22364b3c873836122321e74357800708f611e42a4804f014a445c34f880313f2259c98588ff25910296889808100e636a426f8239220900c688982570061021e1998c6a8063020488986af000e11ec03984790412442c7ad9051010e1a1452f80310ea613543ad927904961454408831d09d61eb2018d11320a2001c04391110d0a020423d86af00e611e431a8209221602941ac824b0062446c1b0883521ce15c41698465010e44440409113000e1a1423d911927024414357807308f218d4104910b1eb63d6426b810301fa17d49d69087023a2f642a190cd06a60ccc5d842d3a2260204357820900e60d6412582b5220a297c3b1868520a236a4003847b08f218d416990ab09d2013408b84ab096201e422d922f0ce2236c02187cd136a04d45d8894707220c1a169d11301024414003847b0d5e01cc23c863504123d6c7ac84d705a6040c07e85f5275a15048439201023a4454156828f174500c688980810d5e0824039910b20a2021c05283590496001c52f868508f611e431a8f5b1eb215bc1cd846520a2021c88880812226001c342847b1eb23d6c357807308f218d452f856f073644648858841220a00c407e8b78814b445c889808120a2001c888868500e611ec35784790c6a15247ad8f59014a446c41a869f0aca13ac88c879d100627bc4ff8953073a0ccc866804708ba150c9014565a20a444c82880070d0a020423d84d7095642ac22d8117008604d45bc44eba222446c41a91130102001c52f847b0d5e11e431a8f5b1eb213ac2fa8541245e183c665855f8b2e32e2275c6850bb6143c3d187e108ba48bc021872709a502968898081000e444452f868508f61abc03984790c6a3d6c7ac856f07360294232c4e90bba12ac22d927d245d02960409113000e1a1423d8f591eb61abc03984790c6a297c2b7839b223221042bd90e7009e44146d4803101490e6e104934d25fa1bc438b85f50a8248ba043d10522261a140434239a156045c0524087a216444c0408073259e439c02789fb22360d846d480870d3e445c26f90ab022e20bc052c43500f211941cf4087800e11ec88980810d5e1ba48858073259e439c02789fb22360d846d484790a92021c855811700f2237446d88d312ce26d44ff89f9128e238c47d8185001e03b415f91170ea61e3493c91150f3620bc9af4087800e11ec88980810d5e1ba43b1910b00e64b3c87389fb22360d8423c855d1b5218d42a48f5b1eb2135c26f85f5222e029404391190f3a20a440189f513ba276c4468750810f445c88590e722360d84043882f2411029688590e7009e446c1b08209056a092c04391190f3a20a440189f513de27744ff88d912a601e4179839e810f14dc88b911b22161e544178435111a21fc70492dd084a0e1a040d113221e10fc043804b01022084052905100c6019487390fd0d520e6c885885f10aa216c888911b2232153c1b382388737029482884eb07364442275c087014a414403290fd00c6439c1ae910f0d520204410804b087e444c4298859223644642a982398f3a200c9ab89f4814b0204043804b0026443c003847b22261214888885f10a62164342930b08ba442c88d9119219a0d4c2d58333014a319487e855300de439a040d1130102414412f910f010e0204828806521fa1aa403190e7009610fc889910b02fe24b44b3897d0736444411c86ad25d90e6e043806521fa018c8738013221e001c23d91130d0a116c22e84b5268908e611c9104860710cc0fb4239810e0204828806521fa018c873910b221e1aa4025843f02fe24b44b3897d25da021c025910f0102414403190e700ca43f40bf892d12ce25f435482390cc210fc98688148473021c0409051010a012c887806321ce019487e817f124627fc4a98941125a259c4f0806121560aec1ae86a9003e004c00d800708f6444c37482390f42446441d89de84731d8c7ad8f590ce21bac3a691170f1a1bd488a8815086a4d742b2855f0606044c2fa8285210e070e0e180d28103021c0258013221e001c23d91131eb63d6424291110d0a4c2c22d845d219a185429680810d2a1ac435586ad21fa445c88d8205220a0af48f1823521ce249c03489f32156239c08b80ed012a421c2649138814b0ccc41489548103443c00384852222021c00991130d0a11ec22e852d08b6185498590cd00963d6c7ac86e90ec6020412a910521fa1aa4052911b23c6439c03490ab0576045c8f8892313fe250418291390992131c9dd9086814b021c0258007221e1214888911308f61a143748081220a095487e86a900261174296851d08b6185499791191eb63d6405290e700d215b49d490ab0b82072c08b863325aa17d404a84c9210d029635482050ec612d49ac843f1eb63d640529377046a0d6415e91170f1a445433d887b0472421c26485f50aca206211cc11d051e01e438988d502b328044e940a5a616433409c93591eb63d644928923140227fc45f88f711a600440ac8079014a494a040d10b000e443c2429111010e012c882932b00de01ac87382390102446a043d10f000e444c043839b10be4e721cdc087221e0e6c88280072222444c24290512216208412b90fd00be13ac88d835f26761c3e49189ff12a6277a275d10b2226001c888868508f61214828803d08b612d422e825721fa4d1487386151042)))) (q (q (ReplayFast.packedGroup 6 0x4b0c88c867707324334016883725cd0e6629e85be814b0014243869b12f625d44da89ff139e234c03f93790732024e88a80818cea1dec3634007809e3d6c7ac8081219a00b409c8007221e01cc35e84790c6a15242ae818511fa277446c8079022e42ac26b85f50a6a1a92040c007221e01cc35e8f5b1eb211e431a855d006314f491885c30c1e1f92003c04f000a10fc2438c7306f20ea411d911b1906312497482f323e50016889803126d6444c018800510be4444003847b01021abc04990e700e211e42b886350d0a216c88c93811b520294028854910aa446c3ce86a710421b8c1da91050e1e01e446e8967135227e42cf87ff11460b4e44f8c8c812700c4889800510b6446442a911b0f3a0294353885f22222084102805b0aa20d9c40189f513ba24a411b4005a22600c49b580a500a2081488980810d5e001c23d800521ce01c434f84791b52446c31a85710d4e4414414870f0aca08d2002c00506b2029402891130102001c23d8f5b1eb20d9c88d868514be1d8c8828093002601b422e845b2156185408b82bb05a620642ba938a85a71324263908725de445403c828f11b60c144da89468127444c0408007000a02941b3911b220a1a141ac8051040a1abc23d8f5b1eb211e46d486350ade1194866813910521c3c03c88d511b628044da88bf125608d432a86a30022445c04984df09aa42ac40b92e10cde0b4a387d1130d0a0204003847b1eb63d643874829814a4e1c040481180e24b3a002d113220a1a140024565924627fc11cc8d300f100160528051040a444c04086af000e11ec7ad8f590aca446c3538237124627fc469823922220014873807108f236a431a857100f21c3e08b811d2156421c26b80430bea14ce267845a800b001c052820500a21a9c11b892913ba23f449189ff11a6020423d8f5b1eb215440c28005027201e48668117023a011c855908708ba116c26485430a6619ee26e85f48473029410280510aca446c3538237124627fc469911301024d6411c80a5040a01442b2911b0d4e19ec11b46a58c86170a33dd11301024b3c87386af000e11ec23c855d0c6a15249ac892913ba23f449189ff11a602940288f5b1eb201e40c38185021e045c08e81cb027242ac84390cd09ae19640dd85f50c1e07e22b2c00708f6444c04086af014a0144102869f21ce159403690ab057608c44918927125227fc4f989dd11a6239c47e867a8acb001c23d808122261abc34f90e7014a08142b288fd13ba24a49c4469f80e215ec23c467b814a0144040856500da42ac08b82bb0caf27a403c4565a2260204357800708f63d6c7ac84790a9218d42b7818508ca4c7a11cc06d2156077e08b8078814b00c49a991128063444c32b86dd006243f411c911b0d4e0204003847b22261abc052806708f2442c0ef82050d3e195c410910b006243f404091130d5e001c23d80a500ce11e40ef8564873f016c960423984724444040800708f6195c889884d22324e0488586af014a019c23c857b21ce00c487e805b101e20840ef8549040a0e7c351911709be42ac88282bb086a1a94118439f80b6081411b892d1246259c4ff89a912a6167c1cf88a31901195e33d911b221600c487e808122261abc003847b014a019c23c81df0a921a9c11c91110cae4464420879d100627d44ee8929040a1a7e11b8233220a015c15e93968cf7444c342867a801f016c10282bb0462249c49489f313ba239c47e8185258e003c076467ba21608e488886572232210401890fd0102444c357800708f60294033847903be1ba4882867b0d46445c26f875b0ea642ac15d8d7715de2044338467b814a444c003847b01021abc882910b0472444403384790af6439c01890fd00b6195c88c884103be081438782368caf08e4888910b006243f404091130d5e001c23d80a500ce11e40ef8549040a1a0c3748763220a19ec88d86a7106a1a7c02b90ab09be445c15e8233125a259c4f089f90e9a195c401469f8102444c357800708f602940338479221600c487e81df047219ec88d933b124627fc4a99111106a4db233dc0a52226001c23d80810d5e441411c9111221600c487e806708f2077c102857b21ce016c4238435073e255c4ee8929046e08c435193988473442c01890fd0102444c357800708f60294033847903be15244fd92cf2236439c353805b0472208442c91e1223108e601890fd222602040528067259e439c02d89fb22361a9c88586af000e11ec23c81df0a9219ec11c91188cf700c487e91130102029403392cf21ce016c4fd911b0d5e001c23d84790a92442c34186e927824cec88290cd124636244ff810f12824dec09882bb2155159649189ff12a64db2275c3530666316a232c04708ba116c2a187e487370144353823990524782052c2610063444c12b82390062414405288652226001c8288685010201cc018847b0d5e11e431a82091eb6201c4078671049612c414086e30eba13a437d9105222e03f499b8773210e04745bb40a5a226001c342808100e636a48858031104211ec35784790c6a08247ad8f59109a446c1cd84df09aa4414855804d022e029403c835906c2236c12590e7136a0ad43ae8571128e49e42fa935d0f8a480488a439b8062444c426911b222e223437191050ee63352169d3ad210d08e601888212226442c42c88f92226) (q (ReplayFast.packedGroup 6 0xaf43b7926a8ae715cc888857921fa23e488749798dde461a402c69b100923e600388f921ce4e4c88d88570942327a47cd105040a001434d843f0ffe446433b92bd138e27fc4918975046e08d42348359057615248f947ffa5ee001a2bcc57304a6001a2b9d10f241a444488590cd000a1a6c47c90fd0ae6439c2a792c08ae7444400380050d36120c885884911f243f401e938522363d6c7ac897913fe268c4e386c901264c5c3399119222a119c2a485790ae6168428e905088cf1e84002869b087e119c0038063000a1a6c0cc819b03ae009485587ff222e1acc377867092f3001434d92a091f3001488588490906433434d843f000e0824032925322361aec93490e70a9e11a44bd8979136a27744e788fd05b60d6494c88f9220949a6885925322361aec10480051092120c34d843f0732441416c88f8a4a700144248483267e25ec4da89cf000a1a6c920c0050d961e148825225830a200c9be88fea41b4334885800725ee446419980052216001c88792f7223220fc33b869b220a1e1421a920d0d894866419933b242b49a43645209a61e1b1a901c64f138d480625584e2a3e74d440cc51e18ad6236a89cc9b9132728144c951138d7211e216ac85105a9414622f91ff273536a6481843691cf10fc4734c738d760de49614bd9899e117a5dad2450bea051428d4bb18a864ad24f4c0050d924c5c33b911522324bf437789dba44e445a041c6990105274e3b586c692ab1af423c48fb840a08da45fc2050d3a4c12233c35908ce4dda40dc40507c1001e00391048fff081436f82c72691167e34d930688cf24b44b384668997044403e446792fa119a1ccc06f04120e0494c41c7800a208441f881b0f424462052c69b24fd020e4e889f92445001e47d9051000e020c2a480a5221e001436082650732439c2bd8005223620c434c80a5221e01cc1bb91d3091e132c4b388dd038d132e3ff800487330014247804f07324de44ce84cb21990e66002848f11ba259c4e889550a9202948878073000a123c46e89670732474c4e886bd0412167c47c8647117d167e4218004873327e44e8800506b20de488d86991062488a0e1c04f133a169416d40a5800a123c21f869b00a60292049c677107a4af2041c8fb012600148288007091e1b0413280730d7a0e6487383770b3e259c46e920f219a00b40e18082933b00b403f459f8b3e00121ccc0730d7a0824002848f009e274c866899d0731274e0278005091e00b403f899d91ba259c2cfc9d10b3e255688d869910621efa2cfc9d1000a0de42cf92c31042446433b88be91f70014360826a8207040c0134399808e4de403f811725de42ac04b84dd004e05041cc48f9800a48b436491170cee1d7497e911891ef0d644ef48e78a9e11a2003c0072221238e102930891b701c423c48bf8f0a1b320e1c0711eb63d640878117023a42ac84381d72426025c0cc819708560ddc00b814509ae137c26e82e30bea09e40e1487f8aaa175c4ce89fd135d210634e91f0906b211400247ff93a21efe3c286ca8e1f047403e46598cee20dc95e46578d364c4216cc9c713fe25d42334093a21e024c82842d58f421a3c3df40a5814a11a2049c053000a121c34d843f014a119a003d051000a1b04132826b000e208442b885d075a446c88c87850d3219dc3ce86c5138e273c4ff89b511c625d44f788db0126443c03986bd23a60ad416a847b08f215242b587ff21ce2234027911709be42ac08b865685ab01cc8e9800522361a6433b88210f0a1b144e789b511b6071e002878522361b049bc811721560b7488b8797111a3352049c0050d3210fc243805308d24ba42a490e700de066c09e82d92199001e00286c104ca001c873806f0126070635e921881270014360826b000e439c132806f041241447ad8f59221e10fc34d848700a6024c0e085490b5211a44ba89ff11a60b64866813d008e132c06e802700fa4bbc0e3809b262907060498053000a121c1bb806f04123d6c7ac819b0332008400b813d0286072c86682d911ba234c0ec81d712ce27fc855897d11c6045c36f91170d6e092c15a82d501d60f8404a843b210e0edc0e091a501a6036c0f584450b7914e615183e08127014c00284870d3610fc1bb806f041219642a4846912ea27fc46982d9219a04f40298f5b1eb214e498a809300524bbc04d802685b3014c002848706ee01bc7ad8f59005a01f40878117023a42ac84381d723ee479491282d907c2070421d81f68cb317040cc81eb03ae42ac08b8bc9179a2ed43f993252235132e02382091eb63d6408b811d2156421c03580970cb2009c26784c902824c8a1cccf5b1eb20474843938f0cb1024e002869b087e121c1cc854908d225d44ff88d312f626d44e7807d023a421c32c84cb0125001e0038493000e11ec828804f000a1b041358265221e10fc34d80a525d211a488d85490b3f0de440c403191ba4a943634007a0a2013c00286c104d609947ad8f59000e0d642cf910f00e61af48e984790c6a15a42ae911b00624334016870f0b8620a441a8b79022e42ac26b86430be920d607e81350086190c3f28458905320ac002470f800a1a647ad8f590a6a14ec2fa911909ae135433b88252156445c08b876f00f21b14352d2a511b900c67ad8f590061167e0278005087e1a6c24380a525d211a488d85490d76) (ReplayFast.packedGroup 6 0x2862ba910b000e003c03290e7000a06041ce86bd08f611e42a4863501424444125854d0aba446c34c836110664bdc88c879d220a200c2d089f50b461b12050c181001e1af400380650aea0e7423d84790c6a442c10480050d823d647ad8589109200f429880910ae6147c3ff81330566160443385eb0a2e31f4013922b079e0282159d087220a18d47ac8f5b0ade11943459115051e0ab4616880f18790ab615683c705651ffe88c910b000a1b048668353066631ac62d880f10cd147e2b9800f000e01942ba839d08f6001401e91051eb63d640c086bd08f218d429891190122442c87386c106b20d848e9911b0ade168428f90cd08ca1a2c88a87ff0266421c14793bd1875147e2c4814b0a3e0ccc1a98c6318d2151c3ad87e58bba13a22b9c00f000e01942ba839d08f6001401e91051eb63d640c086bd08f218d429891190cee024488588490a92082487384df01fa03cc88b91d3004e1a5c3b78359026e15cc3624531807a1a3c2c2845b0a8214c43f247ff8eb61e4a2d0c007007a3d640028f5b0ef61dbc88a91170d1613542c28c9508b515d60038253001d15ce9018184801f439c87e805b0302001c24b85a12222001c02d8181000a1a741028f591eb6003c1b3911b071615d42b791050ae642ac26b84df0bea445c3b782bd046a24b44b389d113c21d3432486ed0d8a445441e9119007a15048ff4573800a001c02d818100ce1a741028a28801f016c0c085a1222215cc0038067000a4b6c882892913ba23f416d8185219a04dc01c8091001e42ac26f80f301fa445c01382bd149d1686003805b0302001434e854d22360d9c88292db125a259c4e8882b049647cc00245738ffe001a1cec5732222439c0c08007000a442c424839d21fa081434e835d258a24b44b389a913a21b2433984970b0a14742d087ff8a9215441c5911a8b4727744e6439d800a442c2b9911121ce212400385a30d3215441b088bd01060e744b3832311fe0b6c0c290cd026e00e40b7851d0b4226944d389dd136a27344fb92228b47442c0c086bd0ae6444400380672236168c3ff8479101e20a48e948f7812a03b2414d105000a1b043c28829193920d60c6800690531d6c3cb47ff83021ef624b80068c9b06ec0b4864b8042034a2d1c0051092001c24b8c9e8ae7439c0038181000a153488d85731056001c0c0854d2236092c00285a30d32485497945a3800e094c87e4573800a001c0c0854d22361a6412590e72216486487e9105000e126c03386bd08f215242a6911b06c200144198699117a001c002854d22360d8441989de8a9b126c2b4838a838f001442481c72221119e345864c870324241e089bd12c5092e00380050cee4bdc88c4181800a060412588432221092e2b981811042001441a910b1052446c125932685b3259c496424b800e00e429f83470f424c840b691ad272a0094205861f0cba197c0b941c79066446c35d856d0702071a0c0c005221e060488884830ae61a6c21f824b08ce29e416c90e70a9e11a4661897b0b0626d44e785a285b30b640028483000e1a6c21f8063027a153492942d994f20014241869b087e442c9c2911b05b2168e00284830d3627a435989da88cf001488781812222120c34d843f08ce439c2a7846912f626d44e7924088cf119c002910f0302444424180070ae600e434d843f00c604f42a6846912ea27fc4d185a10a3a0ecc0b744678496001488781812222120c34d843f2216119c873854f276a22fa233d10b221e060488880050906092c9c2911b000e15cc34d8063027a192c4ff89531346271c95e8093262e1b2c3399119222a15148aa832308ce0e842a488b70b45192e102843f124625d411b938d08d1092e0c08005221e4444241864b21fa082434d843f0496439c2a78469198625ec2c189b50d76273c4f4424b8302443c88890fd0ae6441409e824b12f626d44e7800509061a6c3df464b800e43f4129910f030244442b9910b0f7a439c88280050d3610fc241854f08d225ec4da89cf041248b495e91170c961adc4f4911a8f7b4444887813d049625ec4da89cf220a0014241869b257a024c98b922d0ce6446488a91170a8a1bbc8aa87778f8e49e2125c00700ca0014241869b087e11a499f854922360e040cd4181800e15cc887853d24b21a2c0c09115000a1b04882877b0f3233420c0c0070ffe11ec002853d24624964331868b11ee439c88a865d25ee44640c0869b049643f43bb910b10ae446c43d855306ce1e742bc8803026e27c48aa8a0106461ef23bbc0050d361ffc23d853d2462001c92c86630cba1a2c12590fd11ee439c88a81810eee22fa47bc03900c649a4048424ba22a06040038039000a01940488253021e442c882877b0d8a272c4e689f313ba25144ab8a2f056a23dc1254a2f800a1dec0038a2f060949a609e80dd004e031c30e84af09a51ffe0c080050d364c4a0c0c0070ce606022b9c0050ae6210c3ff525388d225ec4da9105139e24ac64f82050d9608d404782f716f11ffe8878573220a0014241869b087e0b643df4573a2221ffc2b952258956134a2bcc79d0aa60d9c9124573800a001c888910f0ae64bdc88c867708f615e487e82050d36441482890ab057608d4906c92d12ce27448f9c7850d894146003803d00c2024409880068ae744442b987ff800a1ffc99348f9840a))) (q (ReplayFast.packedGroup 6 0x49f68a6811301be028c8bd927d2502160c033809100764a6688e82ad251b0a2c5b15281a1f62db45b992470a9e16548b38b7900ce25541d68388a4fb453488c83c3079e10bc21482af16ca2dac1768b62a4ef0f3c157401191c20042935c18d117e018c87d52698c6a477292fc47f22ed495e2c4817508c2160c2a7912d22ae0e241ae8c76a4a70184048525189be4602920c47b091a263c8bf523d80a22672915c6a900be0af44d252298e561e4a4f8c69b08fe49fc4bb924d1176271c4f8522385ba486635b91e8a42b10b41c35213864605b2473c05d11cd48263e18670a40f1e242825203896a1cd28fbc4250879477e49987fe8e9b19243a651d388c2139a8d6c31d0ae5469e2f185eb09d115de2bb9118931b263493f518d8bd217cc272474d857e1d328c4c54508bd446e3328734a23318e40f0409981320a0a88bc69d13ed445631d81faa22318ec0fc510f8c220aca885c987250544160d78200a1fb016c45f50eb8a9e2dca873c787210e1b2a366c8410f0e25c4366417982f22302866d27f0eda4822855c3610aa231da843c9c720a349342b74f5b8dde4bf24c6c98d0a0905860b081489eb319dc41f86c89eaf25c447d4a2f8a7a1172514c6770f061b1a4f8c5050d8e12d44f84a118c7210b40f04a0587860e32500c03d13ff1a1422d49fd8eb6139a4fbc2bb135527d6914823093e7212436549f18ce6116a04dc09b01a927be356884d263927a610480268d9b271c365c6cd0c8e1b2a4f3c68b244927962a2919c92f720cc4bd49df80ce263a4eec4af23d9276e7aa8f570be927461ae835f21d5273621a833318b927162c98c989083015c42049c38d3a08d24dec6b508f103be02b82bb046a4b4c07749b58ade4d942d149b3886a4d3a4d8c86b0f4221a24d4c059135126964d2856e935f1a2c22d46dd8dba214c42c84630ce126b62f185eb09c926ae07692d3046926a62b786a9134f0aec4d2c97d05b208d24c3c5d9130d268e31887ea931f1abc23c498981ce23024c3c5dd09c9260e353925e92ff01a496c497b8d3a4b5a4bac3f32319193601f864c91f31a7447c47bf8d3a1efa4b9c48525d5259e03491f692c701a4909496190ee46224afc3f5234d024e241809292bb0134420439b86be0e6a4abc05123e1254e42e9394929b017c9c9494b887e4ba20bfc05f02fd25161019206925b21cc91e49238d0a494248bd1d523bd06d60d181b4839b06940e641d3834a074a43ec86d10f9085610182148433080c10c41b7834606da0dcc1a3037106c60d181b08367068c0d941d5834a07520e8c1a503a1073e0d281ce846308141184469887e11a211ac205046908ce1028232911f21bc447446b887e11aa485c973122d24264b9890a91e725cc47948ff937a262236fc9670dbd23764b388dc8df726d437d48fd936a25ea474c9b511d123d64f2898691df27944bf48df93ca23ba3cfc9fd0f3d04ee4fe813a919327f44a54835940a20d23deca050f79231e50289829107284444148c39422253245ec9dd13e922ee4f9898e9117280446f47ad93fe1eb23cfc9e70f3d196e4e2865a9113270c32d45d79366175a443c9af0bad22164d885d6910726ac2eb4835935a175a1e0c963078120a64af83c08fff25841e047bd92ba0f0209dc8f50275004646180108f5b22ec00846fb918e004236fc8c900211a7e02c86de8b47017c9bb45a1890a4e422bbc209255d15d610392b68ae721d494642178cfa085a2b7c05f250114c64398888829306ac0a4446390ea1eb2141c20b050507260d381c88453081c114438b90ee1bea1bac873110d0c864398884856721cc441424b841a0c820f0c1a903c108de439888a838f1ae434f418180e6474a007c3d5079e0e12002c24b08f608dc887843f000a1a6c159854908c625ec4da89cf0302017c87e800f000e094c882910b038e1efa159c24b046e443c0c0805f21fa01648558007001e018c04781d7242608ec0cc424b846e443c0c0805920a242aa11bc007000a092c11b91110a9a4c6a125c24b0f7a003c35e869f2236001c03184790aee15c42b58253041200143608f591eb600f4298809110ce4c0c09e8465004e1a2c2598bb124d21162125d0fd001e0acc2b88577049642ac26f91171eb63d6426b85f5000e003c3de8063000a1b0401e809101fa44142d082bd18a61e4c34584cd08b5092e3de80570496001434e8205220a0aec2d092f085671ef4003800f00c611e435a91170cba0e2c88d800521fa1a7401e845b09560acc85584e900ae0b1c31c837522164cec496896713a227843b5851f8d8a0e76324874c86eb06641ba83ad05d23152159c007001e018c23c865d007a116c25585850c2a19a47ac8f5b09ba17d40a2856e84973d6400380051eb619dc2989118846f003c0028849106220f4885911b223215ec35c837b2585028634e8205242a08da007c5752216001c007806521ce0014050805d00aa443c85586bd220a0e7423c854909be445c34b876f0a3e0acc888824b0a9a446c41986c5138e27fc4f792768567147c87380a100aa42ac02e910f001e1af40038065073a11e431a8575221608247ac80051eb61624424803d0a6202443ff80f3025a009c15992568adf024407980268a3f439c050805d221e003c0038065073a0154855835923a603f441a439da1ce028402e87bd221d) (q (ReplayFast.packedGroup 6 0x1f446b88bb008e141425a868509d519ee26b867a91c71a8c471474fa29a460402a907121821d3c8ab90eb12e22e5c12a912ca4bf22ec46b50eb8e9e455c875805520e2453408b804d047143ae02a9071005e096c88e474f80aa41c48a6811723021d3c001802d21c64c2c8bd90eb11a64de48aac48b22ed43ae02a9071022e0afc0269340972f1a8c4ab475186622e5a3a7d14d23020afc02a9071022e013487388d724da1dcc9ad46518e9e19443a850e780aa01e48384b978cfe08624fbc4ad0715247e18a83868ca71a8c0288119058e01f493a823489d7125422d44a58d4204fe029802b023e499209bc05520e212048bb412d8c76080202ac137027e01548b3806709364eca02ac05522ae04b434d84a4825b01548ab812d094b097c8bf412da29a247c096806500c244b4860884112e2271c252412d827e00dc02a9157229a4b1c0488253025a44b48bb90c108fe26a2252d17706af1e1c23f86c6827f04fc850418d9176141209fc05522ae453412c825f04a644748bf912d0cf20a2c34e9251123224748fa897124da272442090c122ee1e1c09086c7060a11fc1ab4055826e0154252813f031a43ec01e9248831b05d48a69177031a4284090813f00aa0e3c12e8257223a0ab4896838905160d745cb418d827e04dc02a84a5071e00dc12b912d04ba492487d838906ba4bdc985918309d6438a09fc05504ae44b495b810f027e453402b89f7012a439a02ac18d00a904fe02a813f031b21148bf413fa2ee04dc8a6813f04ae44b435486a322ce460440884df21f6430402d835d057608c209fc92725a243ac09b84a5229a1aa435191672302019c40884df21f6430402d82bb0236063202ac137229a0154896865322fe129409f86a90d46459c8c080671022137c87d90c100b60d748bb82bb023608c449392d1031b03b49d9818c827f04fc8aa525180660a2c925413f826e494488e867f027d4946329825d22fd4556329917f00aa44b48aa90fb0f8224948fa92c10ca645fc09b92f72616460c871833324a14556329917f229a015489681371022459c02f9155218247c449291f50ca645fc09b92f72616460c871825d06664474928c03504314556329917f026e20448b384a500aa44b4098805f00c645340488029007600dc88e90a10516492c48c8971249a168c1ac897f13d7152423547c180b60d7447d4653a29a015489681370d3a194c8b3849b2532247c36289c712e221043e090c100b6137c87d91810ad60af4119835912fd247e09b8677027d1f0634e8841046a430415e92508ca7497c09b92f7230619dc2508055225a017c34e914d0d92271c4b892c524d5015609b84a1049e447402a8137066204fe97b918280ab095c8bf824f223a19e409f8065026e40cc817805521c64aac29e915522ce05b4918814112aa187425585630be9015609b824f223a453412b917f25ee460c01e867904060194819902f006a490c48c891f23ea27ac4e491770f0e1b1432986550d2e1a6c3e0918122ce147496f89bd09be11642ae856b2182135487d80550bea04e43d684cf031904fe09b92f7064601941c78137229a460c127911d0cfe095c8bf92c72556459c35e929912aa15742b1856b00ca04dc1a98d89021e00e48c1911d0cfe0c8c8a69033205e14f491884ab0bea133c30e90a102d600cc145813f04320d3c48e83c324da0e1c18282b523d14aae88e825722fe497c34d92bd1392271c8fa924d25554b1e2508136a54b17642c04137a54a44748bd825d22fe04dc2449176826f453409b92a5223a09748bf929922f609648ab8849049e44b436589c712e24b1642092b6a583097488e52b78262430295ad1f513921b1a957c50f26454a9609b8133041e45ec8a690a1055a0a2c952808f026d4a968bb8c31091211f48bf91670d0a28042c2927d8c2a4892873c133214104de01e917b026e49f48b390e7254a45fc0319370a54b447434d84830cf200f4952915710921b244e489c723ea493492190e3027a4aac191833102de15148c152ab8432000493f52a58cf2120c34d914d04a644b48bb92a18f0e421c36350e7a4fa459c8bd825d22fe439c12c9156a1cf439c127912ca1cf2124241914d21ce45da93ec03d026e125c92449a780ae0aec34e934e831b02548504137831a428401b89a722ce019c09b917f093a024209bc1370d8243048a691770f0e046c3cc8b76a4af06ec0fc49a7a1f604dc860805522f6153c4d3912d04ae45fc129824f0d36120c8ab911d08d2212433c927c934f01548a686a9134e22fc8bb50eb84ae44b209bc18d214243ec8bd8137223a43ac23d9257225a094c12b915722fe212433c849722ce01742a7869b08d249f698792bca4af11ec92b849722cd495e1158137223a1aa492b905104be271c8bf86790d8e1e0c8bb50eb831a42840308037012122fe2a7847d08d10d5e15e925122cd04de04b8061206640bc12c824f04ba455c896917f00b622fc1ae892906ae1a4c9028137030a153c8b384970b0a135c26e91f90c2a4eaa0c6d0eb218249f40c65281807602420c6c061031949f68a6927d024245da93ec47b21f6453493e912d2502455c12c825f223a45fc019828b0cf21a744a291f513921b1c94cc78722ed4a061c7835d07122da293ec0a3229a093c94c50eba4fa453408990fb22f6125c8b3858321d5) (ReplayFast.packedGroup 6 0xe86469864f12e2235410287c106ba04e432a823113124cd2180c30122fe015483890e3005a133c89690c1009a45dc08c807911a649342b79167092a2db2180c05520e2438c01684cf225a0c1c8ab90c1009a45dc08c807911b2482c469924d11aa47d4180884708661234921856f223a459c34980490aea0c8c1d0883f1092460c8bd853b25810c068bb8285108e10cc871805520e2133c896802d2182013408c807911ae49b48a682bb0601455603c88d312e2439e8f8914c975f0cbc10a4847a2ee438c02a9071060e455c01690c1009a046403c88d724da211c8a68763099e44b486082bb26b5211e02a907121c600b4267912d060e455c860804d023201e44698971108e45fc8a682bb23e208c4354835d22ce43ec408917b091612545dc826107222e6c10d8bae908f211c8714307a1c60c1c8bf8847908e45325ecc69324d5211e267912d00aa41c401690c1009a045c2b28840860f0154838802d2182013418380790e9b045c8a64307899e44b402a907104b6447401690c1009a235446988d723ea25c493688bb229a045c15d91f10ac608c432386a923060d64928821922ce1a0c42d90a106460c1c8bd91550e990c1e00186ab09321ba43b1830708660eda3a6ca5f00861d8c8bb84eb096a142631e8508899f133c8bf874d24c9158e33f83350ac51d36267917f0e9a43048a680030d6e4b1488e8847257a43ea423c06f099e45fc02a9071229a4b1488e802f2182013408b90e711aa47d43a891830d061d3400186b70412211c191832f21c604f45ec90a1055a0a2c09a8b62a58b133c128917ea57b01548388685022e01340178847065e439c19890e311a6460c9858545008e49348bd845d08f6125499c9166a56f0f8494cc7a504952f6601f8545004e117c05f8170908f0154838802f022e013403c88d523ea1d448c1868311b2482c469924d0432191c37b86e910424e0a37bc05520e2013424a847b17b1158e10c892125ca01e229ac99b0aa9133e001884722ce01cc2b1874d00aa41c4860914d022e0134819902f25321bdc8bd849312aa2f2c26a84dd026a133c29a92b58086116237bc56300aa41c437b807d25ca273c94c88430d951bde2b1805520e200a4017802d223a438c126869322ae45dc3c386f7145f124c517484780aa41c4243869b218201348a68117260e4aaa3a6d0c1229a211c3a646f7a2f61bdc955c05526f241c28c0c67924a1274e349804908bd211e36087988e9b1d8c02a9071022e01348bf86e50db6094412a911d22ae00bc21a90e711aa235c46c91f524da482c3a8830923060a2c850804313ca1174871853b065e45ec42383a08def212497289cf0d95197e34d8487005e19e4018413f8dee0a0a09bc66b0cbe1f9a001c13722fe46043a6813f223a19e434b89d30e9a000c850805520e2273c97292aa8ed719e434b876f256a4942265c02b009a132a09fd181026e45fc3b592bd22f64adc97289cf0e9a000c8509181026e45fc34b805520e21b1c339867722ee01248c1813f0a76459c960c49308b94af695b88d312e2460402a9071257a44b402888e322994af695b92e5139e1d3409b917f230209348ab88490d961db48bb52b78e9a000c850805520e24aae95581c5838a4de2955c74d00aa41c400190a1005601f408f9176a4d7012422e4bd9a4fe459a4c6c02b0d2e047c3b68031806201f23a6c13722fe158e02a814120e113762b1855d0be9000e09b917f00aa41c40018141891a45da001c00300aa41c40a090c1009a01fc0a090c1230204dc8bf869711a64b944eb89cf229a1dbc3a686c6828304bc4c69167229a460409b917f22ee1db402a907102461e4c5e5846d17ba0504249917a8283048c3b6937911ae4b9445d89cf0a0e164c9164003931a459c02a9071206640bc0008029000600bc016911d21c645dc93581412182460402a9071229a0afc07692d111ae4de20a0c693012e01b4902814109ae137433d8bb117b149ae02a90712483048c8a651d3939e4b949bc50cd868605a24c6d181026e45fc34b805520e21184029898d021e49fc9428977005200bc01688bb223a438c34991770eda1a8428289f10cee12d425391830a7e117a4c6c043131a474a5cbc54522f6024c8c1498d812e01548388053230204dc8bf8697172e00b487193a1096a45dc8a6876d024626325cbc05520e2014c8c0813722fe1a5c99646a18d2e433209bc05520e2453409b812322ed15069518918826f15048b38137230215048b3914d0d4248ac89646a1a30215048b386a100aa41c4128911d005e4a12442c04713c91d3e47a88848a831d3c8a6918100aa41c48bb8775172e013c87d881122f6122c2a09378972f45348c0874f22ee1dd403686af00aa41c4819902f172e438c016807911a6235c4b8864f24da238c896926b08f64904245854922f620442ae868521f619ec09c81850a6a0d6422e91e90086012415a90a1223a0a2c182526ba302453402a9071172e438c01680790e9e45dc3ba8540a4cb09548ab454191ae22ec46a91f522ee01b4819902f0d0a12544c784d70a0a12d491791f909d64abc88e80430a8242848c1867f24a12e5e3a7917700da01548389033205e43ac5cb8029005e00ac88e90a10d0e125422e91f9131e150c26492aea1d70154838848b261645ea5cbd14d230245dc3ba805520e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5c3918670a64318dc40781930b014c7e205861f25da47243e1931493fb11b408589fc8deb21dc37a85f4a63b082c10482e0a637062c0c88026a633160c2c3850f0b850d2e1a585d2a62f09fc17353158e421c5433853138f961f7433853118c4618946fb530f8cce19743f3530d8bfe4c12984c88503914c1e347888508ba03340e4429f8bd617942c04299853e0eec14c530587e602ac0db53038c321f44976530184760b92978c4dd09c94bb62058374a5d70bc43a2914aa4df187c93752e787ce0bb497345d38d2208a2174c5d30a450b9617483cf05c94ba607e875b05cd4b9e137829aa5c308ec1c452df8c22472296ec7bb06714b6e23a87eaa5b30ffc8e441d58c5a108c3fe81d4a5af071c4aa8384a5ab12cc8f652d381460a52967c3f313ca1eec4848a0d252d4b263339318a58f0a1c19b519389ba16fa0eac17d111e464c0ea42cda58a0b3270ec86f10da3872414c95110514b1648a893ea57b1a443468236a55709bc178829aa52f1c34943c60710f949be20591c8a4d71d6c07e84e8a4cb1b8c13552618296148a920c7d306e948ee05182e305d209b4971829d041e0992079c4b301e647b2909c6fb1111455e39287190ce1030e20491568173030c05c8026a417086c130519b862a0d428c1c5e509a545fe345845c848309041c1517b881245de3088374a2cf254448851578c2244b24ccc90913314556287857ea29b11cc33847518cc21d42896c7292391447639580c9055d428643787fd061a428287dd2450fcd43ae05186fd055d439e1e782aaa1c7173c26050c1932a1482816c0b12059428694b888ea0e314bc2fa432b8656256a819c30d12b540c6195829ca05b27944c4c989097d2e5e4c484bc93cb0fb430080b113bf05540dc499f81f20b9a4c4c8f5120d23664cf8a14908f0aa413e87349037011c4d747518cd61cd2180c23b05c1077e05780e505de074c91d814191be244a059c051090a1aa403f926108d1015624e89de807f01340ef400390360c04059800300aa41c4819902f09c2136401f8029005e00b488e90e30d0e4a1a01fc03f000602cc26f916700aa41c48bb84810282211a01fc0030166206c26f916700aa41c48bb848102820c0446a88d323ea49342b7927f225a191c1288255229a44748ab9251005e1d4410c90a123060cbc871803f13c9206e0a0830101660154838847b092a127c8b3917b1036235446991f5249a15bc93f9301225a191c2a7820900d6094412a90fb229a44748ab9251005e0864850832f012e010c8cd90e2908f490403e481ba2ee11ec02a9071229a1ffe09193788fc301a42a5c13d24090c4e3f387e1062a206a183d251023a49ba0a0c003016601540a09070860302cc001805520e20c040a0c05302810c060598003028245fc34d805520e2121c2a58029005a438c01590a124fe0c0488e869300aa41c48bf84870d3623f44e7831306860c1c29e8b9686270c0488e869322fe455c7ac83128a970154838917f090e1a6c983854a8e9b208436546f780d6488a2a5c05500fe41c226dc679005e235446991f512e2251410c89c307da09bc162430180aa41c48bf830122ce121c34d8053005e4cb2267c02f023a49bc8c043018166137c00141c5838a01fa162c69d00a2270c47d830d08320b3449e87fe85831a7433c87870d8d050626f91668277334466b889319b102ce18084cf225a015483890c1009a40b481880b3027645ec985917f09b6447401782c1028201543a69070858319e4017869d009a235446991f512e2251410c895d138623ec18683ed05820b142a1c95b0a6724bc14d44db899e44b41808047027645ec985917f0a7a015483890c10d26274c517845d096a459c23d91770ade04644bb88bb0f06141209dc3012182015483884db22fe45dc08c90eb0275136e02a90712182123c3a6813b82764aaa189d18306961514183c22908be03440b6413b899e44b402a90712182234c4b8813b22fe25748a6413b91a6493405990a10602011c267912d000640cc817868522ee43ac2b79167092a13ac22e84c909b62ec2059c301008e133c89690c100aa41c409d917f0d3a0c1c4f291830cee02cc8bd848f107a132c35286c8816704ec8bf8301008e0c1c4f291830cee015483890c102220254015804d0a7a117422c8693096a447405988d50283050403e40b380aa41c4015888b23ea02cc10c81af24250c1e23d84cf225a015483890c1027645fc34e84cb11a625c44ab914c8277430402a9071022200ac18084cf225a0134985917b060e459c35484850276498c37b413b86024c2c8bd805520e20c1c8b38485099e44b4354843f0d0a430408880950056011c0a58205009a40b4818845b096a132c46a88d3111623044b8924d016a02cc11a85a311ce11a41f982c1058a0c4c2a5813b10510c1e3428301008e13ac25583010d0a011c24a845d0a8613ac05184d28603133c896805520e243040268003206640bc871802d060e455c180810f00f20e8487d88470d521a748b3917f00e21a1424a89bd09b613542b885f5026a010c2994847a1c6133c896805520e200b48608301009a043c8aa4301a1c6015483884cf225a00b4860804d22ee046403c88d312e2439c860805520e20134267912d21c600b4183915722ee046403c83a121f61aa434e916722fe20448bd848b0601) (q (ReplayFast.packedGroup 6 0x3dbc7cc8fb700a2478c794844d0a924b341ac85a3125623f4235444d835606a40cb4225844a00f4737868108f6112424a8f9d1f3212949e48fac844b00f47378fa11f3a047c245937911ae22ec7ce8fa1034e17a42f0863d0c8a33e46a380b10a0500c611280311f523aa422680491e9a0a4c01e8e6f0052085c48e892111c24b944df8fa51f3a12e408f848d016a002c03e49bf8092011c24f8ea91f523d341498f0307920f6c15785f30bc20f5c2698f9d245e12e429d8fb106aa0cd469a444d807a39bc7d0844d089f122c7ce444d807a39bc0248f4d00524cd410b42db8bd21392018c03107920f6c15782251d7e00a4024803d008e4c9c7b08e871e32047416d844d089e402c33e8f3d137e405c0e28079090e01447f181c11f0d26fe014867d1e7a204469c8fe28cfb013c03c444f838a122c7fc444d9d7e235446991f512e2492c10a9181175e191c339867f0646405c7e4902910b6113c805844d1fc609547c3805123e2238c77584df2049113e1e4853b08ae14c439f444d890a30c216dc03d1d0e04740248f61008e3c64014844f089a0b6c46a88d323ea4934925821523022ebc33f8323202e3f248148495093e3f8c42d900b0b421f9c3d0902e85b711ec9bc4031844a00f416d8225006219f46964713812a044c05a467d9cfe0a3c1e483db055e17cc2f485e109a639ec25c86450c7a353a16dc3c907b60abc11282db006234b414785f30bc200f42698e7b0f0212e40908b9d026a2b3433e89bf1a86137c10b8e77123a11fc4ea8e830e2648bc29d887b1d1926fe33e849f09263a0c73b869b06ae47ec10b477f8d0621643744031835606b4902877f1d6a048c3c080311d6201d416d82250052069c0d493271d4219f44df891d24da0c2421984df026a07da018c77f044a00a43c980311d763ad4240805300fa4a1446a86470d5247d47528251137f4c9c9258ea08f27048c75a403180a61dec33a84870d3600c23bfc77f05b6089401489bf0f2612e47fa8fd7009200149a0d18112424b9426f803f1dc11e4e4df85f30bc2134c3bf811d051e01d416d822507920f6c1578b9d026a1e4c9a0934d891a137c7ef5341809200a426f8f551fbe460499ac92125ca07124dfc5f30bc2134c3bf811d051e08941e483db055e26fc99a8781267f1e646a8533580a606ac0d68ff50ef6197c9028004937f014c08e84b91fea01243bd865f00091dfe08e82db044a00a43bf867d24a224849728d390cfa494449092e5123a238408e828f005201e4005804d016a12e44df4d3980a601e256bcad71fae122c7ed4ad7890212147f849bf9dc21e4e26f8fd68eff0b6c0d581ad240a0474147807507920f6c15785f30bc226fc26980050efe1e046a886e509be350c2408f548eff0f241ed82af0be617842698135000a12e45ce42db85b60ad4112877f0f2600f472e81211cf51e4e3c98ad71a5b00f472e4ad78ed20a3c182894323ea085c566c049007a39a23c9c03d1d111dfe16d82b5044a00a49a493270f2619f4925891d24da27a43bf830493d3048c08e8eb4928f0ddc966479380524c9c7508f65023a1da41828943128e222c9728079001626fc05a42dba6921e4c16d83c907b60abc4f44a8ba4da10d418449e9a64e17cc2f084d3000a12e461949bf897200123c9c67d05b62a2c112934913d21da43769327042e24744ea8711097239ec16d8225269227a437693270ed219f410b891d13aa1c4425c926d023a0c1415e8f7b264e08941e483db055e011c61d8f0f07920f5c3c9896184aa3ef41a6879b865e30aa16dca8b07920f6c1578225269227a499385e10bd217cc2f7896100523a8472e867d249624644b882db1d4a014447142db8dda1da4750867d0052492c8fa89c91232193c16d8ebb0d6209547578ea1040600641e483d7008e1a1474c834d0ce20cbc3cd8acd1a5a26fc3a48d3885b71a5c363847b090e123c7588eb9008e07044aa81811d323a7c2a48359009e0b6a545c03d044927a69938f651d8600a410b891d12422384972803d1d1204747fe84b9016a002c03c4225835606b4902822507920f6c15781ab07a206b4545934115ae27a41714ad7a64e06ac0d6932b266a2b5c81282bd13d23e1a56bd32b15ae06ac0d684b91ffa0af44f48f7aa66b4cac0d581ad1d860af44f48ea4a64f4cd49938ebea66b0a2c1478f60a5474a8c15f82bb1f114a8e2f985e90bc217bc76982bd1dd92a2e1e483db055e17cc2f08fa915163aa2112c3c907b60abc2f985e1044a3ea475493491517134c7a6829315ae12e47ce4225835606b490281ab035a009c11293350cc617cc2f4933f09c9089654583c907b60abc99a85f30bc2134c26f81ab035a08941478ad7097248147bd8fd7004e0014354805f0cc6085c22d891908f64a8a112c1ab035a06a475a878126923a8414680270cde198c334866d15b6116c3ad8225011e04329a4c1ab035a48129a2d27500f92b5e0d581ad15ae009a545c3c907b60abc99a81ab035a3e1c01382070cc64cfc7f186a91d7e081c7b0828b034e2a2c019866326822b5c22d80ad08f6288c942808f1d0d4d062f985e109a54cfe2f985e12672134c22d5339892e12541325335835606b44f4532d8d364a12995c1ab035a2b240135327851a3a82496c617080a24b2992c0b1036d08963728265040e009c11286708e2f) (ReplayFast.packedGroup 6 0x2e01885a50dde002c23d808307b606ac1e483d70bde06b4345920505521dac72e8e691cf60a2c019918108fe1224090891d1cee39fc47086b509be26f472f81350ad21c4c51184b50ce2115c39e87c908c51dae0d681ab001648142d28083091a121c75a92ef000a4d047eb45a5835606b4902800b08f6020c2d28e5d1d1239a473d876f0d2e0a2c33c918108fe1224090891d23ea39dc73f926d13920c1436282bd1cd625542b4882b1d211696247848d090e27a47f88eb525de3ff40028fd70ede0a2c8c0891d124249b49728305057a3dec0e0867d1e69002e04185a5001627a43b58eb91d6a1e1c422476b835a06ac90280830b4a27a400589730ed620745ce8850903b020c2d289e912e61dac40e800b1eba00143c384931939207604185a5001627a4530802b103a4d24996876b8d8217cc2f485e10bde276c267876b00a201340278fe51eee3b74798922306ee09aa40ec5a50106002c53081ab035a207442892051eb92146267876b009a403426f8ee4903b020c00585a514c21b043cb876313d206ac0d686b5103a4b944e786cb240a20ac4288569242d207601584cb00fa013c40e8b2c973b133c3b5804d009e207479f8b2d89be3b32530c9e90ec63ae4422c84526923a8433c802f14c24b944e786c70d2e1a642498ec310a215a44de4a6180fa013c40e8e9e908b06ac0d69205108925ce015932c908b3a84758865f80a6197a421c5f30bd2138a3c9c05f11f116960058e7f1cba020c01883db03560f240d69205055239a4145867923021dac8fa8e8913921bbc2d287930ec61b1c34c869b0d3a20dc4228e911cee39ac7468e730ad231ca3c9c68b035606b439c8e7b0f0e352456d8449004d002e04181ab035a002c72e92051cd246048fa89c910861692005c843010600c41ed81ab079206b490282a900163a840178793139e4b9414847938d961e1c75a400b8d16002c0d681ab240a071497289cf0d961e1c00241c580560712005c11d00560a2c8c084cf0ed6247449091f50016014c47092e5139202d436584b50ec61e1c39c87930dde3f92428cecb1ed6133c3b58053009a40e47f684df1de5209e41386b70d663e42413d0390d763e223c9ceb51ffa132c26f8ee08b4b1b2c3c38e7a85234de40e28792844b1bbc93c40839d5208947d2829101063e542d28e6f0056123c0e288d525ca47d44e78849035606b49028b2d1e9a009c33c82090d921a747b745a5844a020c10c837b840e08241314219807a02860d581ad004d020e14882251f4a06ac0d48219032e06541ac837706f63dbc7db808310a22a5c41880a100a2209a041cfb710621a742a481ab035a06a42d28027040e3d3433c80a10106014402b82d91cde3b5c11982b511bb04c40864219835606b410c88dd004e08247b748dd844a3e9411582910432169475483db03560f240d381ad240a009c1548a611496290c0558265011e286a2d2c4891f39086614882251f4a3aa410c8f6f0b4a21462478827807a39ba2d2c69d152e3aa49998029139e4b9401e81c51cdd086612985a51f321af47d28f291cde013c2478a97005201240238f4d1e06267446a92e523ea273c10c83351f62209c7db88510f420de440b48278d3220c436445a580523ca42c48fa5034e17a42f784610d36120c2a788e700ba15fc4be88dd007a39bc4b98c0100f611240568ca6852308947d282910b4a00f4737848d1f3920760d581a90ad6065a2d2c291007a08947d28291152e16940148fa11d5239bc4138cf9173a20747ca4cf9858a01f254bc67900923d3240ec8d523ea33e47db8857152e00a402480471e9a3c0c10c8323066a20747d84a97a3ea00a40248f4d152e086267cd2e5139e1a6441586c8973b23548fa8b2d8092011c7a692431e05209e0298051009e3e647b781c11e5116963458030858b047c7ce42919f4208947d28e571d5200c40d581a1035a3e7401382070412198c7a68f6f006619e434e88270b4a1b1c4e489c7139e47d44b892e5249608641488289152e45fc92c84931cde3e6425284cb05892a5e29e853b1e060cd47d845a5840e3d3433185a507920f5c23d848d08fe11747378f990a7a14ec2a684791e060d547d88fb70b560cd44128afe904f08947d287831f3908960d581ad044a209c01349bf8efe0dd2413c8271f4208940188681040e3d341e483d72616127c781845d0a763ec41aa833514a1209e75482071e9a00cc10482250b4a00c44df847b1f3a4ce42518f991cde014c413811f11a601f24dfc20707920f6c154866d0d023aa42f089bf0e6e1ba422e89d58fa20dd24dfcf9d0b12069c2f485e10dc6191431e8a9715b22d345a480b111222cb43938b4a904f08247b7805f0d5206ac0d48971249a239c2348f290a92067c1ac85a28b4b06ac0d68826889b17cc2f486ab0d5e138a112c02900621a0475483db07920f441eb8049007a011c1548f4d1cde3c0c112849f089a3e7408f85a51ede26fc4ea86e304aa3e541a6843d065e2e7429d873f0e4e48ba5cec3c90bc23ec41ba883b1b4636d444b8db693ab3eb47818f4d07920f5c3bf86e91f620d5442983351f6e1dc44468db2937f006434083d70bde1b763c686ef0dba1ba22d2c5a51f321aa424092848b4b0144408898f13f63ca42a48fb7027219f41b385a5030911367818e6f03521a5435886af0d5a))) (q (ReplayFast.packedGroup 6 0xa2c5ca401188c2210a005c0791cf600447eb8053016e020c4f48eb50016013c2f985e909c6053c9b08f7b04a200cc002414f802201e473d80830016013c01883db03560f240d6847b15ae16940e040b7835606b4902881c80f301e425a80830016004402780310be60f6c0d583c90bd206b490282a9016d01e60d581ad00f2053c9028e68840703f409a414f80f200442f985e909c60f241ed820f05523974041828b0062002c008804f0d0206ac0d686ef0f1a1aac9e58737029e070c22481c5004d070e1e485e10dd2214413041c18d02070a03cc0310106002c008804f0d020f6c0d583c9035a01e423d848115ae481415481c11fca070e377878d0d56211439b41c18be617a43a084e280f3020c4f4800b0022013c03c8eb1035606b40e092051d41070602980310d02020c1ed83c9041e00bc154807d11a6235c92688bb00f63b0c377878d27961cdc0a7856f1d4901e603c81c107920f6c10782a918660f241ed820f0552020c0058011009e06ac0d681c3004e2b4c37281c58f122b6a0e1c3c907b6083c1548083005627a400881a7008e11242298cdf1a8a070c785815526f2246c10a41c38056014c01941c18106002c008804f006217cc1ed83c90bd217842f793490552276c029802b13d21a04252807d1eca234c377878d279649340e0407b8eea141203cc07911a64934041828b050a00c40058011009e1a0403d84a526923d94377878d2796070639b814f0ade3d220a7c6ab03560f242f081ad041249e401384490e961ba205bd3cb09c501ee14581ab035a48147aa4079810627a49bc404f9d763a0c7fa8fdf13d2014c240802b035606b49028f5f00674da418340118016020c01883db03560f240d680330412009c01480791d763a0c7fa89e90022406c3ba868b240a011c1548f5f1e2a0a2c027807b016e402414888d511ae47d49368baf060a3f1415a818106b20ddc1bc8f39204215440e140b7892630c203dc4b5035a06ac1048027008e3c549028f5f07920f5c23d848b09de255422b90090a76169c80f8355066a34da027cebb035a06ac9028f5f0516082401380471e2a27a47fa802900f6122c80481c11e72013c33e856311aa407c44591f50a7602dc10a8155186901ee75d81ad035648147af828b0412009c0238f1513d23fd401481a900f63ce414888d523ea2ebc4a38fc4802300c4377800b00f23aec0d681ab0066082401386bd01060f6c1e485e10d16481493c82a91ebe080c14580110e7a05cc7fa85e90bc20f5c2f7902108c613143e1845709264024322863d105a3572008c0471e2a3a0c4f48ebb0052069c25a845309be04d47738b9f16fe289402680950e26053c0084079835a06ac0198209004e00c41ed83c907ae17bc34080790dde1e3493c825105521ce439b844914be255440387c308c501ee027850524be01ea0c2d26d26b501e60d681ab00660824013808307b60f240d39205092a011c154807913d2061412a839d18620a2c00281c51eca235c3ba88bb17f602c4282439d87920f5c1a68ea11d323abc1978c5e830b020c01983c907b606b40d59205055201e44f4849512aa15241048027008e00a41ce8eb51d32122c75c89fb10223b2c74f804f027219f4469864f030a09541b08eae873b17a42f984e9035a06ac1048027008e48141e483d7073a0014787828b12c10e760d681ab0412009c023920507920f5c245839d030209541a686491eba3c4c7e0828b0f3519261e883d713f620441c3439d835a06ac90280fd073a4a347b2439d856a06b40d58209004e011c9028029034e1dd41ce828b1eba3bec4fd88111ed63c8c0278139111a29043288b8d147a278405386de873b2e845d283c907a20954371843d174622745cc4079835a06ac1048027008e00a472e8e7b1d122b3409087750516398c12a8e73175e2a2c48e4033810606ac0d680791cba39ec73581210c923a2415e86a30eea4814734803305160c144a1894123ea275c1ce924a8c9301e472e80831cf604844df456580fa49d4471407980f23a9404189e9035606b490289bf103a15947614079810627a453086af00621a040d581ad0056192423d920500f23dec7a4848b05163dfc98588111dfe3c94027867d0ac623547c691f50efe216429d821508ae0c8c393873e80f3020c4f4864914c226fc015805111823ff4245900d13f6204403c90391e7e234c35383671ead26fe1e483db035a06ac90282a914c2020c01883d10f1a137c52f813505c209841da88e0918300ac04189e90acb01442b288e28b4b0aa410385a48e971f0c1ba4649810627a453086af00620f6c0d583c9035a481424a82a9137e1924028804f1f123d24792828b038e3e444468d4a8c9306b40d5920500561a0403e88d311ae275c93688bb11823dec7c48f490eea0a2c18385070612192432388a30e952306015807d11ae22ec469897111aa47d40d681ab240a069c10288e31eca0a2c183821515aa2b4c66f867f004e098481a804710b63c6c374814d0ec6230405485051ff926fe24a878d09be297c09a8261076a26fa530c1ab035a2982596c1ab034e01148664a61a40a09924dfcb9b17712386470897317320bc45df497385da0bd45d048e1972a2eb417d8ba890a3216c1ba4845879217844df481d805e00ac750434b808a0d2a3b5c05324c616822d2c21d004d) (q (ReplayFast.packedGroup 6 0x7f210bc1ab034e4ca20e1c1a7035207da076c06709c902ce7c38f3d1fc63f247fc86a909024d5203cc03300160f6c1e48e6f00f2397c036806b00d239dc7358e65016603b4157821704b639cc0bf892724da0b6c37181c285b739bc07683c907b60abc16d4217801639bc03c8e5f00d602cc1e483db01da0abc0198e871cba01b473b8e6b00d239947348261042e246448e897124da168c1b38e9110aa070c16dce5d1d0e0a3c2f985e11cf6134c3c084b91aa1070e72e8e87051e17cc1e485e10ec60c2473d84d3239212e46a988a91aa903b673780ed03861dcc74441c38dde02cc35580ed0ec61a0400580791cbe01a4732806b1cd601b473b801f07b60f242f082db04b60aa439b81c308f625340b98e9085b701a4732806b1cd601b473b8e7306ba05fc49588fd0d52012c4da846b08f6153c1608e7e81db02cc00580791cbe01b473b806b1cd61aa40348e651cba39bc019804b0bd20f441eb85ef05b60a2c734825b1ce60e0c1ae83070f1a03b473f857f0a9e371a183ce6b1cde3a2415e89b285b702cc00580791cbe01a4732806b1cd601b473b8e6f0066012c2f485ef058a3a243c680ed1cfe15fc2a780f717b903b6059800b058211ec07642c5857a499c47142c18d02007c1eb85ef0d561b72076c0b3001601e472f80691cca01ac735806d1cee39bc4a6922b1d223a2435688530f1a248a059c00b00f2397c0368e7700d639ac35480691cca39747378033003e3a0c05982bd1d1239ec23f894d1d221acc07686ef25fa3a3433b92a081db3a0c73d8e6f0f0e39742f983db079217841578e8709a60a3c25c933e8167397c0358e6b1cde3a0c0368e770d5201a4025801f046a249c4b8926d138e02cc743826901da03d416082c51cf61aa41ab922b0cee3a2474686ef0d664bf2162ce7708fe39ea160ce651cd639dc2f483d107ae17bc748838d0b0e154c1b38d7081db397c0358e6b009601b473b86a9046a249c93680b31d0e24948fa91811cd21a3400981a7035203b40e2c285275e08a2076ce5f00d639ac025806d1cee1aa411a892724da1e1418240799cde002c03c8e7700e639ac15d83d101be0f6c1708e5d00660f2407682af1d0e0a3c09a8b9481db03b406f85f30bd207143c684e8838b01e473b800b08e20714076868100f239dc3578e6f001601cc73582bb00e239941e880df07b60b8472e80950066012c1e486e9058239cc12d8855075a0aa474883671a5d0b0615d8e6506ba27d20e2c0ed00f239dc737800b00e639ac15d80711cca0f4406f83db05c2397401983d7051639a412d8e7307060d7409a8ba681db002c03c8e771cde01cc7358e5d012a00cc02591171d0502ce147877b060901e606f8290809f069c0d481f88067013c019807913d23972053c54f0165020e0d581a7005a20748668e9880f3013c0198121023a39ea027c033001601840278e9702423b82027c11302363ad2019c00b1d5200cc76b81151f3900ce03082c51cdd002e005803304120862019c00b07b60f440d681a9009e00cc17188dc8067013c16083c907b601e41548033010606b40d480ed042a043475880a70eb604845d082db0f0e3f7a076c04f0262002a053c5f30bd217842f78eb10516276a027c3c907b601e415480330016020c018804f014e4a8c076830705160ddc8c0891d24da0484345803d0432288c047845b024208640e287630e4e2b8456f889706110dde77382bb1f050c1e7a482bb1da103b637785f3079217a42f086810f1a1cdc272858513aa297a053c0330106013c09083d107b60b8416083c900f20aa400580310be6069c2f485e1060e198c3368ac9151a0a2c0538f551e923b4402b858509d203b4474892b06ee3d244208f5e860f0864005404f801606ac0d6804f006217a42f9800b00660f441ed82e105823ac403c80831d4a3a5c08d82bb09d21bbc1e482a90bc2198c513808f137a2b9c2c283071d760dde3c68a5f13aa1cda183c11b034e06a42448787134e3ae421985a703f50b062f985e908c2139423083c907b601e415480330016020c01882c110860b6c09081ab035a00f4013830706ee0e74145808f14450e7609081ad03523d7c3c38131021a1d6c51b4377835606b40988a2a860f0f241eb847b08fe11f48bf8f5f201214ec29e828b203e3c541aa833515950b6e01886ef07920f6c03c82a900161784340844d0f1a1cdc01e84a322fe275437442c188c217cc0d585e9035a3a94750803d004e0b0475d84a305b611f475c81c109c50b6e0d581ad24562b4c761878d02622c8417e8a2a858311fc84382c0852317cc23082da80f3002c0d581ad00f100ce00581ab035a00cc03cc2070076009a019c0331ef63ad4005808307b60f241e882a9000a0a2c09882e11dc20aec045932a806701e47eb8eb5010608547708113006508561ed83d1035a06a4086814f89be0b8a03ccf7b1d6a002c04180310be60f6c1e485e9035a06a4230805f0d5201e408781131dc20434271875f0eb60ad437793490552001411a8925125647d447e918124a215bc7fa86730cfe11ec374803d22fe1cdc3e8900080f301e4230800b0be617a405bc13109c901e60d581ad240a3ad4005808307b606ac1e481ad055200141458a23009f00f401340339ef63ad4005808307b606ac1e483d1035a0b8477082bb144e009c01d82a9000a) (ReplayFast.packedGroup 6 0x3a7c1d08ec31d321e4c9aa86771d5e0b5476340a78d3a002c025803300fa234c4b889c3014e0af49428f98814f002c025869d006601f4469897111f60d64926806b00d23f9479f80a7129a11a49aa90390a923f2c42b8818838b002c02580331f4a3aec7c1901b00561592041c00b06ee01ac05a8033038a020c7ef8ebb1f0600ac9b04083816a0ddc0e2800b00d2012c0098033010624ac97288fd00fa00ac0168eb11d3e3a6410b869b11ce3ae2041c0b506ee020c0e280310dde002c034806b0096007c01983c90bc212e434d928524fe00ac4bb868b1d523ad41d088bb0f0e1acc0b992030a0912e605a8377038a00c4377800b00d201ac025801f006617cc2f485e10bde3e647588f771e623f5c26792f30f0e276c7f6868d0d66132c33841c589723fd42438fd6810700c4377800b06ee01a403580b5009600cc0e2808300160ddc035801f00ea00c4338868d04c907163b186b3038a3f7c7588f771e623f5c7f6802b091a4d1497941c5874200ac26d81c51f063ce44a6902089b71a54243865f00fa234c972924d139e1b2c36388210cee136c7928f3513063d1226dc6951296239c7b58f91202640f49aa853b1fa60d1498743a19d763a7c7528ecb090e2532041c76300160ddc034806b016a012c009803309960e840158ebb1d3e3a94243869b26aa020c75743a18066002c02580b506ee01ac034876309960e840e293611f05132e7ef8eb11eee3cc47eb802b091a01f446992e512e2273c97986cb1fda20dc3d08fe887431a6c243803325090dde05a918c84333d6c80f417b82f6121c0e2c4811fe905ee7ef848d1fad02d6005807500e602d413240eb8d46238c11a82c71dad02d603a800b00e609a40368071009600cc09a83a1016a03ac773848d1dc103ae075848d1e6a3ad47bd802b012a0862075cebb1e723e0c1bb802b012a03aa05ac06d00e201cc02580b51d763ce47738f8306ee05ea05ac013009601cc038806d02b617cc2f480b509d1056e7708f351d6a3dec265802b012a0aec0ad40b5803e00c4377868d0d6a19c4036807100e6012c3c380b51da63b3474b869d005601f446992e512e2273c97986c71de619dc3d08ef0816b01cc025801309962354469888b12e22104752802b012a00c43468013034e06a40e280b5096a11c48fc44cb80fa132c04143a1801601b40398071003e00c47b78ed71f4a3aa47948f9d0d3a00ac246865309963eb446992e50dde1ad44b889cf25e63edc97e8a291f6108e6099800a84630f242f0873b0e721a241ba40ed8be617a403080ec806300c47fc4219857603ae075823882f700ac265809502b703ac469403f85760d7401f9275046102861ed83c9034e06b406a80d900820aaa018c15b00623afc05083db07920aac09980b282b73a1c0bd815b1dd6013408c80a11ec200bc0188ebf008611ec240848d09163f8c80b900b0d0a28bc22e8f190a76158c81441a1835606b41048073004d05ee0508f61005e3ea40ad8eeb0232013403e88d7117606b40188ebf0086069c1ed83c90556036c25a920682b702840188ebf07b60f24155812f0167069c0d6804301a502860d581ad240a056c2f985e909ca3ea40308e8701423e1c0ad8fe30166048c9a3415b80e201b40338e8700963bac08c8f3d016602847c380311d7e01040ad90170d3a4d547e48fa9057625743c38927125649b4972830500fa0a14016857506863c620adcf3d1dd63e1c1ed83d107ae125412d8fa905c23f241c182bb06ba35ba059c0a11f0e4d2402580b31d0e1204246848b0caa3f8c80b900b1e7a01b49858eeb1e320464016825b0cfa0e847e440b3a692019c7f1847f04ba405a050c5f30bd20284035879a814300c475f8041040e0282018c0a304323bac38987ad03421694743811f04323bac051815b202e00c4028822b00da01a412d80b282b71694743811f0056014403e88d3249a25c446a91fd0456068410c8eeb0be6178405184d303560f240d681a90d821a7447d920523f2274c03680690a3a3f8c2538f3d016611a4596853b0b6e05f40bd8f19205208dc6128c230f6a056a0d0c5a51d0e00ac08f82191cb206847b086dd202e123433c881d1f0e01444c6807d099e136a40ec2191dd6028c03580308dbb086477580a30dba1eb67c3806b00151b7636e87138b4a3a1c05187128dbb169474380510d0a00ac08f85f30bc2028c269807d11a649343d686dd08b51eb624a856f1fc5193e028807c8b4b086477580a30b4908663278e8701be17cc2f080a309a617a42728067007a086424b866308b5193e06f85f3014617a4327800b0f3701cc272464f8146193c389c5f30bc2134c240848d1fc6405c34284eb0dbb004c018464f812a04540268f870c9e3cf401584cb11a603ac15d8fa88c9f3e1c02686550996234c926856f1fc61b744b888fb06b2193a36ec69d0d4e405c8178495038d1956240848d09163f8c80b88112015193e469924d035606a42b78fe300e206520bbc2c70d4626aa075c205257e25c411a823101d619540bb87ac8c9318b40e945a580c200c225cc481269911ae33a86c6889b11345de8bdf113a2f82226c44d178a22d45f5444d9146226c5e040a79fca3cfc7c480a720190e764b58436860f24cc4b642db85b60c1c08881151cf50c1e72e81191d690b6e72f8e97023e3b820fec1a70352)))) (q (q (ReplayFast.packedGroup 6 0x39fc0348e650a9e01ac73586a90bd217bc2bf804b1cde178473d847d245622fc4a68e8912fa23f474882d9139e1acc2d1817f06b239cc96186451d1a18f404988391c263a0c3738e38807f00bc00080351cfe01e40d4803f22820ad473d807b1cd6085473b847d005101ee01f8179006a000403c85f30bd2029c271403f800200d40978078806b00d40428238806b00fc0188035001613449474035811200fc0768090805f00d40178067093601ea01ac02f0926000403f402f806a0004017807f8062119c03c4035805e17cc2f4803500f74ecc005402f894200ba01fc013006e002a01ac06109c900a602f8028805f11ec0178001006201e47378e77006a010c2688e6b251e26a40978e5e806b3a0c73b869b041211ec01881ab034e06b4345804309a2009c22f80db009614f414282a71cc639a401a81c4805f127c00083c907a20f5c017803f0d620944422877f04ae09541a78e6f1d1a39a4739843d066210d46d08da71126369201fc02f00621a0442186ab01060704374800b054e217c9d98260805f00c43c6884280231cac06a4001806217cc2f48001002200bc271847b0106119c005402f805e000401885f307b617a41e881a100f6002c03682e1007e13a2008c07f002200bc05a803080ff004403dc001266e00c201fc6af273d004601f807f0022002c019804b00620004758802b00fa234c4b8918d00d63ddc47180831fc900fe017807f0022002c019803f00f600c4000868109d500fe0258fd71d6a0684038806d00563dec79a815b1dc200fc7de407b896a002c019807f005e00c4000807507b60f44075807b0d5e068403682e1026a2eac9cf92a280f7002c0258033002201fc00080311d62020c015807d11ae22ec03d40eb896a002c0258033002201fc0008495093e3ac47ed802b00fa235c45d87890a1101ee03d8fe4816b17cc2f484d105824a3a008c011016a00c400086810dde1e3407584d10e6905e60d681a905ba01ac08640eb805e02d401880eb08c217cc2f482c081d7069c0d680d50e66034a05ac00b08c20004018801101071bbc3c686ab0be617a40bc876080ff0004018807f1f32020c7ce817b016a08c47d680eb0016086410b42c1825e1392118c03102f63e7403f8f99010612942338ea884331ab400f8f9d0d020f242f483d10bc21bbc3c682c10dd23e840b9864510aa18f421e9232816b00ac05a8ea882f7000424f817a842f3edc10b81191dae01ac0348f6f129a3ca210bd36f1f6d05ee7ce803100fe3e64041805300021a041e485e11f4203ac00580331d52007c01584a500fa1dac7d688d71f6e1bbc3c686ab117605cc31e8735096a140a0bcc10909c903ae018802f00fe3e640418053034e06b405a84d101b64a3c14282a7021e3d3403e88d523ea4da4925408389023e7203fc07f0106113c7d0408380fe11ec041806d1dae00bc0d08f6f00a2000401882c11f5a03ac163892725a24cdc01988f71d5101fe041806d1dae00bc0d080711e523dbc028820500ea06a403f80331d524de4015809511aa04d423a847117922e44516817880ff020c1e8802f03420f6c03682e11ede014400086af006202d403f88d312e203ac9cf8fac810700040189337001500be0098043001500a635489a4800f1e343b0400596ce05545af40018062020c000847b08cd000600080831f4a00c40d581a7035a1a2c02184d108ce117c06d928f050a0a9c0878f5f005e00147c182090342009c7ef804b00d601bc03e8ee71e72235446991f5249a492c34f894b0cfe406c810882704310016017810f00ea014403e88d511a647d44b8924b11c6191c33f901b12ae407c773853b09be129a000c08300ea00c40d381ad00020014014802f09a2001a002c001042e020c00280a7046100160418217000a029e02181a0800b085c000817b035606b490280051ffa3e747bd8679014d05ee025807300da3e740bd8f7a84633dec0288f9d09be05ee7708117268a2572053c05111f100060418043010600c426882170342000404181a7035a036c9478285021e029c4a2892125ca01f4028804d025e3b4a053d28f021e00c40d681a701b60a9c14281a11e9a3d243c38051058a01f47b288d312e225740bd4001842e020c01881a7035a0004014802f005a02d40d081230f0e1a2c268846708be036c2498285054e3d7477d8f490a8a0b147b380a7107a1b340bdc4df02f5085e04180750062210c3778231042e00a4017802d09a2069c0d680db054e3bec345846708be14f4253400781b60a9c00342178062069c0d6804305aa043c10b42d585aa4cb47eb42d58086048c1bb88d500fa012c029804d05aa04bc76e4377a3ea048c03a80310be6069c2f485e10bde06b434584d108ce117c06d84a70a760a14153894513b63d9c029869b0cee01f4352835685ab06b40d4805300a201347bb8edd05ba0432118c031034e06b47cc80530d360b5405a807d11aa4b948fa89cf06ee134406d8a970d8e1d8c118437780620a1415389451e9902d60d381ad01690b560878031034e06b4021821789a203520e2c5411289029e0d381ad014e3d920bdc1a7035a029c76840b5805200bc7a680a789a20a9c06d4083801602d41bb806b010605ec0538ea51eee3e242528f7a814f002c1bb806b010602d40bd81c500d2012c019869d014e00ac0168ea91d62) (q (ReplayFast.packedGroup 6 0x88c1a7422f845e08b49094df980d206526e3d2251b6f010c9584d378c6e07824abc9571a6d36ce6d989be9b6b450400992b094131f5c3e3857489470fd42518a090bd136ce5cc842923cd36a62f08c389b4b10642108dd29a13343468488991a1517468ca85d10ed6374a6c9c6e30f31357645f829495cf24245734d55883e10846924d5383460e026a5c4e90eae4bea56ac26f070128ae4808421232a1daa2f0cad51a960dc456a85e10fa6354c4abca2b12fa255a515c97d1c9517862f08d531bf22b543e98a2b1bf5354e56a87a71a95354637e926e9a9717844df4d498fe6351e28682158c5608526a2d14100264a426a1c371040134e603384e69a6f37ec6fc8a2b913237fa2f0c401075e043c21e821b075e10041e683cf085228aa29cc729068f439c21e433d90e6100419e82ab0bc20d1411b433f90e6100430f837124de0d1c19f8539039134d6213843c9a5f28bc4314d2d999e33e66648cdf9132332a639c7d306e207e25f0c42908792f7e35b876097932f246e94bdd88021f7439783209793373444c8dce977b22646c94bb19132348a5d7c7290f212eb605681b2975310bc5004ba587ee024a5d1c3f723452e86370886a973711bc2734ad5946e2b5421c8b9a973f365c4488d9297372b5421483cf079a10040878b9a973b1ac4135481d8a2a201c3e3881c8717455c1c586709737086c5154b99821e07e25cac06f04712e4618a838295ab27846458ad516ff33345a3c3b1165b332c590c891199d2b9e506887c802300441544ad593c22b546454ad7907a446256ac40108792b4e8259073023e42da566d04b208604548294a9780c60652545d23f22820aba530c63509c5290600a810c86830d041f04a3d912237ea51bc9e1191528be3f6888e859f03943b58745059e244a516d16706e528ae1a69257235d28a68479055022242e2513c26b04c6019494d4a2584d6098c511c065243109060c782409403043c0ff49fb84f2269a4fac1ff134f10bc4d349e981960aa24f0c9c51999276e4078193070d1a6630c8698938b225c66740d181a2187491249c3935a15fa4dfc10f040126ce97389ab9266244a166c7450599269e3ad91da934b10144aa498d926a23e627988f893071ca40bc497d913a228472249778d66207a4b9c7ed0e82223a4b0c89d1c91257637084a692b31f4c1b8430785820c1c97347a78e5249ba2e8d19501ca1e9c2e881d292af22cc72349558e4e14c24a5c72b0555251e1f48092928b1b9c435494388da139a4a0c4f3097d248631c875b1241249637187909243042c8ee491d8bb2460a48dc3cd0699246643b827d07c1089e20082270fae0d3a3d3c1a5232a24e43d3895a91f323fc25f476b8c5a1daa167c93d059d210e4218d90895f034425748cd919a244a445c88b1a7520f6083883c91ef1b8c10d826291d3107c0e941038212040a46ec1ab062e469246bc2c9077e0dca413c105104d2356072841f0cfd230697388bf9266241a445c65319dd21c68a080132279215649c890090a3100c94e48458dde0aaa421c0e51a4120f608080268a8316c42a04839997e05f460f482781fe009a40ec31908c51eb65a38670871712c41c547a785920d8c0e6479f8c06280c43e479ba32a074a257c61d039112b625684af050517ce2f085f30166134a025c1750456012a3c9c6e10f2d1e2618c83e08ed703940e9471382fa0732323c64706a90cf6200833c8dbb465c21b46cd8086117a364c7a70ce11a8613c8401000246a4154469f813a0a0a19ec2ab067a0f8234cc167039117a638685e88cff18ac0e9467d885a0f8233cc8a91c95197e0be86558c560742329c60b2609191e1ea82b08c2b202440686708bd302bc14d45c98536130447f89348b4b0a5c3de820f06160d3a2bac7530eae19c22b2c3152429158e10d826a8ab318d4274454f84f20aaa2a0c46d0b0514263aa87590ce1077e20f81de838b18c40e2417780ae05da235c69d08d50ba62e482e88a0b11fc35043578d360d5a148c68f052100be33b802e8a070bcc4b944eb891e48f226dc06912b1133e2ce89c4899b21c43cf44cb87e60c12263c63123b912e6318821682f310140bc415b87ee056a252c60f2449128e1fa9296889f011c51743a180ba252a11cc639047101fe346807e807f1a3c01f437787fe4b7a1b8c61f25d90dbe2518a0080e701cc4aa435b809215d2182c60926490c063048da926490b760b281c885b308ec95642d59012203438b42c187ce0be421b429188ae187498342578c0a4c12049c609012508e6217810b03c108c611f8759237108660c98a10842f183c32242158ab207420e2c4e90bba19120e0c2fd12e9068606f81d282f710ac18041798fa60c820adc60b036d03b627c812881d701ac94d4085810a13a205ac047176245fa053c7330a61024e05681b6810b450403684e281071044176826f086e0f041ad82c880ff0104153822880f7131c26685f480f31a24112404b86e20ef41b7403f808e462201ac61509564aba018c063241d00be34c88250d9100060008035005e01e4018803f266e39da01fc03f052100be01a8001005e01e4018804b094e119a025c001006a39ec7418e6f0f0e00fc72f811b00f200c40d381ad0096068473582bb1082249c268926d01b60a14182404b808601e201fc001006a00fc0368e77005e) (ReplayFast.packedGroup 6 0x371e30d87271b8d36be286852299ff1f441594be197c226fa14ac32f064e477c14a43bf87da0efa674c15519690c1695588bf06092f8661c82d707fe10a4092810f1b5e255467f80d917c233b46748d0d07da0bbc137886f084210f475383b5075233bc4e2830d212e150c37e92d90642185c746c7a1261e205a5f0c10f05ae0ffc6d7895501b22f84628812518ce33fc177826f1d560fcc0d183a9173e31e46548db1861a0e041824be197c20b5a6d7c2d717c20ed46964da59b5a35ae6d888991b5d2f861ff8be0973f36946b9841d1b2d2b4e1d4843c959b0ca414a495f884618b4213823b0752257c48a8a15087a0f141e3838512e725cc171495f8752108c316864903a2037c0ba888b82f60f5416c42d79732222c4df409d85ae0272445c88b19992326480890512b623249634287850e256a1dfc901120e256c49983be911739244458ad3159a257c60145d38076174a566c4291599257e61c8653120e24cc05583f5246a1b8c4af8c50877f0efc192829492bf0bbc1378eb50535003e11d800f12be4b82566c43d078a0f1c16c895f83ae05ea445cc391d6204941fa888b1ad633b4177826f0156194c483893312be0a6c6d686fd1b263aba445cacd1d622b4c5cf83f51ae633bc44582ef04de02ac483893312be0a6c14a8dcd0dfa083c3718a250f212e7e601830d1d623a346284acd98f20c347588b9f1b4a09bc56683f510da068c1c086529d73230c4ad826d0472042c0ba82e104560da275ac6fd0f313ac65698429087a0f1c4d392349b9f332c1c98c7895a704941da8eaf15a60ed41d48c39173e36941378acd07ea21b40d186531202256c1868ccf1122373a569c3b5075230e40928ad31d5f36c44488dae95a72b3466792370ca624040d183f510da22446e78ad3061a256c13689a686fb0df41704ea9863a1f142b94ea58d0e0ab2750c15525b93a7e1f7860502aa06d232fc41b0cbd0cde48288c9066d0db60be862b06da459c0e84e99824a319a746c26f07ea194c20c886d1aa53a0e1378c389cd746fc19c47d58faa19c22f0c60b07ee2b9c0ad42978046006406a4249a6fe132a110c8a1199d05761f38296824b1784092815d1cd63a3408781ff0442069c2028873085e46cc1b8926f0c3e24b43e587dd021618e47258e830e721bc4274422186e21f743e5840524de043c4aa81a7080a21cc21791b30c3e4c54284823f0da6092417281c925c644f411082649d2f0f9c14d4e8d9cd626fa744c01302d53a1e1a88045069d3a0e11c8639095613b42fa8571176939fe316842303a139ee20287df0c2e08da73bc0df1735192621186489cd70494213815d080a39761d7843c8b37332c65a859b1935342e966924897531d6c8ee4b9584da1d041734b7f882210da4e1c0a316fd058e31a89c282bb058c0ae8678904f042c413415d876605725bfc14b039127d6115874101be0b92413c75b05c9058e5bf815d82ba342c919415d82ba0f546858125021e27d20aecccd1a1619e45d48d0b1cba04945008e6b0eb6100c1a7820706a205740b18125104e4c5c1728b95004d39ae68581250fae1f1c73585091ce72c5444b8b4c9cd7397409284031752069c72b8e72849339ac0b182489ce739ac3e387d70ce239be367879684930574413931705ca09240134ba99a162ea40924e6b841608241714e6989624aba731d13322060a4c8454e5f847e0b9272ec10f1a16080272cc7fd111d395e43b93629c971d743af86709a9f199439b418f831e06240134d0b824a338e1fc8d3495a7392c20e8dce959b342c4488d0c8f1321d43c449c59a1633bc3f88d0c92c31014920413f99fe338c0568d4e813b027409f46798cf22582088cacd15a6044408c908c824b27140928e4d9916332c6fec89d199d27164e289591cad04961d7812499ff02ac67f4b4783ca322a4b0ce4d12c237f251ec6e50f2d19e633c8897147927166668e57168e07944e28c8a968f3334092810f168e07fa72bc125021e0ebc1004dff8a1e151c2d4846691b323642aa4db38a2e17d26d4c6e70121365627484e7096245324edc42d13b521463ec8850973f2e7c6ca4125999e36cc6d4812506e21f4c44e8cca9b53333c0928d4b912e3332092c125191519e633c8dfe8f3f12ac27487531a95090621682408cfb0c5433e44a38b4a1daa092c125094636cc1b887d31a5904966d9840303ca3144251926f0bc2255460f81e51872355437e80e504de0bbc6678ca90ed602bc48789131262237c49e8299024a0b24107807504560982166c0e5059a1daa251c4a32469169648a83c0894736cc0f28c1f1cae1bf46d48db3094607943cf81a51b66100c6668c51199e21b41fa826f1aaa1dac48789310b491e7e3cf8da89caf36a46d984a303ca1e7c6d98403199a31446678c1f10da0fd41378d550ed6069448789310f7a17a41858ca9069e187410792d324491e7e1778c508947128c37e8db318a207946d48d550f5e33346678c1f1c920fd43b587d9121e1e7c65a4a0984c609ac03291e8894739242f08db318a21ebc25187af1411128e30e8ccd187232a4177826f094539265968ccc941317846668a6f18720bbc13784a319521f642018a090f1e1b8498345d58536150c49a85d511fe1302723c43d085207e2722c90709f223d425f4e39917e0a6a709c22b070937ee34691ba8447))) (q (ReplayFast.packedGroup 6 0xc345a34d978d021a244314ad387fa2b4a41cc83918f135ce34091ba9abf1a443f143a987520ebc1254a4180c229040484d5b8d1a08a269dc6d510d127a66928df886ff08744f4414386fe050a692c021003a0432364c6c90be9348e39787cf0641050e0a18cdd8f52092a4efc30d06db106c1b643bf87de18144ef42958346069466e41b983460efc14a81b8895f101c25742dd8c32101c06582dc9a431d040c3c41d030d1dae210876a99d333a46014d1d8c6e4bfa689c80f032d343e1ff89d497930c3472d4bbd87fe20a25d8c10b03fd012e0258cce973f10bc75c49f586ce074218dc1a700690b3e18d82ce809727d40254ab980fe09aa4fac8a11991270e1ee85f48a67201c29948438a2a17d23d2c8070a2a15f22e8c8071016455a2a1c619255d14ce40587168773145c0a483d90be903b635c9254809703b4645812518ce012c1fe8ebb077207944e1895506e249bc34486fd0e5214cc69a838f10e6069c21391b30e2a1ebc30f8c1f034a2e6463c830d199e332c61c886f0fe20fb42a1893112921ef419c826d02960f840e487a50ce21424369823f2475150e3168a13121e253c447864913ea0daa299c12518ce150c2e88533061a21bc0d28b9f1086314461c8b47121d14ce5cf8d5f1b2e14cc71645d1973e34ec6b98dc50a6709bc17783ed015e17442994543973e043c55c8d251a2634646918d1d1a1e21bc18687f1015e09bc17783ed0a863ed4753881926e61e8443886350d6636525ccc41b0846374a4e1c9c300952d1e13783ed0f79270e72483b987fa3aec0928ed1076a1b8c1dc861f06e249bc3948b4703920d2c4e14b478dc601fc4e1c26b0777098c51187968773333c1fe8ebb1da21b8c1da83b910c61fb40f28b9f183e18b44218915142a223c3a087968773270c1da86e307fa079475d8ed1024a1ebc3cc86fd0e56307c421890f1292280c1dd8667141201fc1dc81c90bee319c6668a2587e221f21dcc20f0f5e0ee21ddc10f024a0ff475d8ed1076a1b8c76583cf0f5e1bf439583bb0fd21864512820f00fe07241dcc14b18ce0ee419d83f119990ee61dc830d1ba24a1c6e24a25855209ac1318a270196019471488689387333c1da83fd03ca3aec7688b9f0dc6049460f862d1086245450a89c310c61fb444787410f2228045138229002600ec94d8268940319743468a0893870ff475d8ed1076a07943718b9f183e210c48a8a150c5a04941dd8d9313861cf433586650fd2282430c8a0093870ff475d8ed1076a1b8c1dd861d13861fa43338a09140301fc1a581c89387187437183b507fa3b4475d87970e82223c3f688690a7e072403f8a2490872e7c3b58c50877719743488a0881db48d45a380ed14010b3e1d682d881db012c93783710f5e102c30f88731086029c38e8ebb059e03b434481a7084e09e48d983e10f4a19c411f8e4b237103b60928da5199e373c5e4830d173e33245de8bb117320394166876b0776243c489894911be0ce44e180ec859f012c20588431d76029c7688cc9199e2e7c60f862d18a20bdc3a2876b059e348448a8a15111e0d7c63c4d21876a32a427c9130908734b42058ed11ab6333c4218c511a42307a6c8c015004205ba421c1251b5a373418688429ab7102c4eac42513a935562d891bc9a433a0c166484390de04946ad8d91108636b469083ed04de355432481a50b492d1e5a3804a9d33087474c474b88121d2a36ec3910db93b9e20483e09dcb0eb41c24ee18d1e1f9a76ec21f04c5396e1f78e5b1d3d3b5e9bf88d49da7008c00f810c9d870e4421b4ea1883240ca74cc0cf05513a561f78e9f237e3a823d5c7ab0a2e092a739c31d07091f962ec87e49cd714642314e59885e042c98e4da99b520982715c7b50bc138a62db80909a1b21d418f83e099f3008400b80d481db0bdc0764b999c56226471442cd85ee0b320c3c6291cb1012e0258b9883071bf43d7887c801b061c006818299df1cac3cc40a78812029a481c9031d3d012e02589be99db39cc5a549d5875610f2414c61713a9012e74c8c0300960fec676842910523b2c6e78ccf07f633bc68683b519f21ca496c83210c2e1ebc1f78c79195232d418680931cb705547354d0d87f6029a684c21d019e0ab2677c429239d33b602583fb1d752f8601b80d4938b19743b0482980960fec214843d076a39222e9c7270565012e0258c3885af186c761422b8dca1e6209fc2630ba609a2025c9bf17c2109c16b83ff024a043c1158ced1da23aec0fc83ed087a33bc1c7830d1a12255468689c5027e0364437841d10520e3c085882700963a5412981171cb520a66778d0d083a21bc4e28ced061a3a9c025c9a7009609b4414422b821e07e416b8be104560ffc69a875b104e35ae12a8796809708e402588269187185c1ba422b9dae0b5c5f083ff024a08ac6d68ed11ad508ae08782d717c23b4c06c83ff01563aac75d8ed107e62f24115841d199d08ae0d184271da23aec21e838f179208e4085830d02ea08ac4808093195108ae461895b06d209b411582e09daf0bf46644ed387fe14c4396871b0c360dd42138873035246cc0d48639021612ac92286711c96397a768c4271d970ed421e4ec787fe0dd2761c72d0f9e0aca75fc61b0a620dd438d872d24113aee2128ad2859b107c1664be197c22e62758c6af0ce13abe30d87272449) (q (ReplayFast.packedGroup 6 0x3b6442082bd1b823bba76cced5057e3e2c6e0c6b51fc52e9e1198d6f1daa023c7be811b174d053e1ec83d3049e09641c283dd1b82053c7f68d6e9b83097412782590052015c6e08f93057a137c81d4dc1856a0f641e9824f04b20e147fa825d10ee21d41038ed91b823fb604789669db320cc4188fc29b83370443386910ce225fe239897e80af25c41e983d91ee23e5c34e90fd1e563fb41c28fb906be4cec2d1823300ae3e6c76c8ff11feb126c2b5897e9fe33e5c7dc883300761a4c24b858509be116c6e18dc11f5e1d1490e8dbf245208a27f6d24d0ade3e6c7efc6b91fc500a612c824f04ba081c4e380291f4e3dc47cb869d1eb23ecc7ef8fb91fda4bdc7d14fed8d3a3d647d9887710921b2c97e86b31fd33ebc3b68f9e9fbf1a747ac8fb310661b2c7f192f71f463e7c9c2897b8eda3e6c35a8fae8053271c12c824f04ba25ec7e38f851fbe3f8499e825d049e09644e3897b1f0a3f7c7f0802904ba408c1278f85057a40747f2c6b31fc721dc43a82070d2619c27efc25d049e09644f94fdb857a31124f9cf851f8e21dc1ee85f110ea0f7c2f383d30bbe0f641038693092e03b43389023070a1ad41af82e3203a0af46b7497b90ee17c443a83df0bce177c103897b0d2603b433886950d6a27cc7ac8fdb109220cc80a92f7207d3f6e365922d0f0e3ffa4f9cfd51fb600bc7e192f71fa102060408f59205525ee4bd89f28d371a6c34e8f7892f721dc43a82070d2619c434a86b312f63dd47c988330d961e1c7be497b92f63f6c42486cb0f0e401c9c28fd89fb73f5441886cb0f0e3efa4bdcfdb00be25ec7e18fd525ee00bc7e8497b9eb23f7c7f990150f0e25ea7efd2f7207e25ec3c390029fb73eec7ee8f5925ee3faa4f9c9f31f763de47f386a3245a3d644248feb25ee3f724f9c69b1fb63f347ac903725ee3ffc807878713e53f6e34d922d0ede1b1c33b922b1eea3e3c42492f71f013f5e1d88d349f971aac35b826486fb0f541be4fc9880a18449204c95895632527e2c3d707a20e0a7e0d27d08b91c3e015870e9f7b1aa493d4e0d87860f140e380730705240e481843697a7178c3224bcb9c1a2f2c2778bd29c1b13f427b8e0c9f6f0fe47ae843c9f6b32ac61d80b118092f1e65b8cc90b2e327227dc4fb0a022f1a744c01d1d110d1e1fd83469f5b0f3c21e4fa9a38e18fa5c4c3ff06412e1e30981c8970b2e8c9bf81d097071c9c67f4b8187fe255234cc5ff17061a645c28b8917021c9c4588b8697031a642ff8fa917020ffc2988b829f5317fc5c288b517112e162ff85f9170a1a645de8fa59702228c5c64e6b87de06d25d6c609175923de1d988f692fb228c4be4d238812348a389c41b0e250c7e18f8e6a927f0f6c00086fd07920aba041c93f01053e8631a92f08d2f1074850451f8d2e147a2bcc05f0af10c061f983009f3b01c496b4f999906165c6434f95883a35b2686c1ab1a193e4620b8413082235e2714c34f110b22141a64e219c4242cc85f82bd217138867148e2122453e361f981b69e9b1a147a64f899ed611727c3c68f08bd3e0e3128627172523a603984e6822f039447441138222045c089811b20893dfe2f385f109d13dee31a857e8243048c090904089db178c2764f778036004c0694f6f8d7a19c2716ce2d22753d9666c859d194528a65148f65209e047483b46cd89a21b32323c64708b10e2e338827d071538b671690bc9ed7197423c4f658226045c8234f61880a08da7afc2ef1a813d761e683c3069d3d6e0c0821900e53cf61038f3c9717187c11b46998bfa17fc5c54513830209a2201c4030d3105862898160970717fc2fd8b828f9b0c643e64f5788de1afa5e6cbcd11362f4233ec1a90cf93d562ff89749e9b010c22e4f3f87d206da79ec20b0555378e2fd85f91bc52f465eb84ef17a13ce637e80009e6347e422b92310d1e0d4a789c06b04d12f367898bcc9e531a1422e4f25990e162c6444f1b9976162c6624cfb8bfe17ec2fc8cfa8c8f01243234df98bb237e218bc31707b20c648d04399873215f278cc3f307ee30fa779c2071de53c4e2778bd49e1f116c00c86709e1703140134161862e0582781c6630cda1cf2680c5fd0bfe17ec68047cd8f9a15ca77dc0150026043229bc53720e13bce10482609de345648b4848720c13bae34584568d9b1a2c3664eb9921a0742753cea70b26166465946478802010c02386469d4f330c2c58cb89d0711e4333851a9c931a2c39e4d8185de3602716c11702364182714c2bf057644aa710c2c72289034639580d09bf317742714dd99bb237b42cb8ddc9bb316742cc8dd89ba717f42fd85f91c41374661e8593186d13b62f584ec899f133c6618591193d373e74f8dcda6fe197a3eac7c50fa9371627485f50a22392a67fc61719fd0c160588707060923260d1815511923a7a6d6c6890e7133a630b84c506e90cde0aa83371d3d337e3db8e5a856f333c15b8cc9076a337a15bcdc51b5a48d46338ccf03d207bc1ff843d084e332460f8dcd014e314414a889918f20c34316886f07fe10f420787451806332c65483ef105218240b68ce9036a24048ca8a0f12b619240e8888f056e0d8486b4dcd98f2314461c893b8e8a18b40d2830d083a21bc1788b4704de284c487893a9b8b3aec1ff923493eb08ec07e82e0927724ec44789f5059536b60258b749b4b) (ReplayFast.packedGroup 6 0xb8c745933b06be0af4495805711fa27aa234c87710ea3ac21cfc4df1d150c2629d8fea846b00a47f182351f76093e3578268846b3f8c0148e7508c206147e386d50da61ab436b86ab1f2e3f545ec8fcd061224ac47e85a11f8614ec7e88773111a208c728418580521b04134417f9fba370480741398ad2207a05bd24d0149021e1ee83d305c63e6c7bc8fe706be0af402bcd771ae21fbc6bc403186be21cc4178dbb1baa225c6eb4029849e09640148057006202dc7ef818508f615347f18bd925ee14f40438fbb1ef211a479940878a9a14f497b869b07b20f4c1c1847f00ba021c41088190a923efc41f8f8f1e3e0e7c7a140878d661a6c1ec83d3070604e440c8549010e3dc47cb8f05073e3caa043c69b241a0f2c1ec8351061205fc78080871f1d04e61e583d906a21acc34d83d30706202c21e8139138e25c411a8f9706133dd47e68ed911c508d60bf8f711e0227347c7417f80be05fc79588e31e8104e609c8fe90d8904e640c882123e502de0188057005211ec12c824f04ba02dc11a85e70bda161c5ec92f70a3a14f409c8fd51f263d1c7909331207d04e61e583d906a21a6c1e9838306123dd47978fbb1e123f4409c88250af10c2634d83091e4e3de47808f8f06c2154c1998d9a861320cc1af83091e863be4799867706661e744f685a2861320cc87e8929117a0c242a984699fd64cc4786430986be21cc1cf8dcb1b36200c3d88f1e846b179c2f685870d360f641e9838308f608d47ee8bd91f763de47998fef06120d742a8839f1b923c342a28866816f00c4014847b0076179c2f68067016e16044de92f51efd02de018802900ce11ec01d83dd0be20f642f682072766024409891ed004e0524349844e806300a423d8259049e0f4c1ec80630062071c1c280b70ad63fd44de8f7e816f093c12c802908f600c40e380571fc61a5435a80b71f023e8c7e19015201e0d7c419876f057a08cc493897113b2271c28f40b7849e00c47f186b5005211ec01d869308b6161412c81c700ae097424480b6861320c44248fd4816f0f741e982e307b20e148038f9f1efa3efc7ff915306be1dbc15e8d751aee48a490e82288063015c0148259049e061423d803b00622f64924856d0a7a0c22018c47b00760f4c1ec80b7070a00c40c2924906131a6c23d803b07ba0f2c1ec869317b2116c97b851d06a208a488e830908fe401c02e8fbf174e3df4788900306be20cc3ce88fb066627b2184c3cb07b20d441e983851f763e6c7bc8fef1e1a3fac7ec835f06661e1c6ce40b7816e06160c28235890611fc7f941859fba12247ec40b78d3611ec01d83dd07a6492408780b71f763e6c7bc8fe30d660b8c7f3876f057a08d440c83590466061449342359f363eec1e583d307b2213c406843d1fd600c421a8f0d06a208d205bc47b08fe3f8c01d9249021e0f2c1ec865d0d6602dc40685bf1f3e2e9c7be8fff0ede4bdc29e82c506a20a1411440b78d66197401d9249021e0f2c1ec803110322084427835104520a1402e8f9f0d361e1436289cb24da0c2421a8f751f9a3b64162405d8cee400a02bc02900ae02dc02e4235866635a205bc47b0076018c2f885e7016e024202ec25d1f4e09647e3843504ba093c7c282591f8e3cec1ae83d307ba00ec014847b07b20e0c02c82e11f4e3ba415d83cb087a35b202cc06125e9015e014806708f600ec97a8dc11efd00a612e8057005201647f0402980ae0974014824f20a23e1202cc25d049e096402b89f31f4d015e014924d12e20964127825d07a60f6402b80590706017434e8841046a11a402d87c111c63b6c7e68fc311ce137c7dd446990ea179c2f68f2f1d9e11a47a38fdf1e6615fc02f881f11c61acc7a044699e6e0d7c9c2856e846b210434e82351e5e3b3c2348f4706be168c2b7c2331e660af426f8f4088d315342b78f32846b1a743e092f31faa15342b78fba80bb093c02c8029249a3c9c11a869b1ef2017493f423580b2093c79382591eea0f641e9838304ba00a402b803b07ba179c2f68fe30d721ad47c982e31f160d8411a8f810b0242aa11ac067093635bc15f92f51da9016602c814f8d2a3f8a02cc25d049e0964014805712e221d402c814f108208d447d82b506b225fc234857b8d7215ec40f4469a49a25c447188fb06b208d415a88410be221d42f385df0bda11a440f86b3045a3bb2234c54908d208b476f497f86b209644bf822d1db525fe0148971267608b477a414f80b2093c014924d029e49fc7bc414f849e09641e983d91fbe0e147f184970d6a17c42f3897f09d101660a78fdf029e097412782590052015c4b8805900be3fe47f68ff1057a3f947f34ff184660d641164fed87ba0f4c7f64059849e053c014924d07ba0f4c02c8fed9fca0b8a02ccf7900b23b540988ff112c5053e12e824f04b200a402b924d12e2053c7f68ff91ef2016476a4ff99082017c76f4fed9db23fb415a8ff900be08cc1af8fee9ff30f641e983851ef2075c0cc8ff18a92493a7f6c3d907a60e141164ed99f76017c7ba4ba79efa017c7ec414f87b20f4c1278259070a0f740a784df05c608b60988966829f053c12e824f04b200a402b897107ba0f4c170822d174e210477a835f1db52e9e76a8f7d023631240478b64845b08b476c414f87b20f4c1278259070a0974014805712e20f740a782e1174e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fbc419805080a7002401780530dfa053c018802b001209341288fbb1fc2016c7cd4053829e00c40158009049a081c029869300ae3eec7cd8feb0246474c7ac405b8102048c8e9405790ee21d47b7405380560024128887710ea081c7f090190d7a1a343384051a3a61b2a018c02b001200a473c802f8d7a3f8a015c00908c221dc2f888750bce1a4c93c84e2801300a40048e6d00623dc402b802b1ef23df47f186b51f161dbc2f382070d26177c43b85f107be03b47c9848d024601447c0806909263e3c8fc802f096a06344e54051824612347f186b51f16179c10386930bbe21dc2f883df01da3e4c41891d3245900ae0248029001239b40188f7100ae096c23080530056129c7be8787024627c2015cf7d00d23e3c33b848700a63f8c024850506ae048c7c589c7139e1acc92692e51f260e8403e8f27005a3c041a1853d253d002602b802900120144015925d1cf900ae004802900ae00ac4e380511cf2017c05b4051801200a473880570056271c4b888411cc2137c01480570d3a0024738802b138e25c44208e6100a20d6443a8e8b11c6016c733805d0af63a4a02ec00900523a2c0188e71057a015c3b783dd07a60b8c12d888d0f2e3662028c2330b460af41cf8e78805700a4018800900ae00ac4108051106e3a3a028c87510e60612015c009005239c402b805100561b2a028c009005200c473880570d3a00ac36286771d1e01a473e84891d0100ae3c38e7c8013015c004802b090e0144402402b801225c44e3892b25ca015c34e803110ea21cc052805d068a357c0158821023e3fcc0bf848d245901767f1869310ee17c41ef85e70bbe081c04b867700ba3ecc7f59011091a1e1c07686cb106240fa08fc48f0f7d02960048971138e24ac97280570d3a00c410380690d263f8c04b80510cea19dc02e8fb31fd640ac246870f0926119c7644097812e1234363878712f5025e43b85f107be179c2ef8f9f1fb2400c07686b5200e3ffc412876f0d8900260288057001212342438f9f1082238c043cfff1fb2137c771406990ea21cc1a2885d1abd002602b803110ee17c443a83df0bce177c43982070d263f8c0348009010e1ad40768faf1f7200bc7d983451abe20849134087801201447cd86591f66167c015c69310ea21cc1a287e90a8a14ec78284eb1f4500267f18051138e49340048faf0d6a02947cd40099f3e1db44e792e51392056434980510d3a081443b85f107be179c2ef8207010e0d6c142809700fa0024015802d1d5a3c1403f8fab0cea1bb4282871113823e6c25a80ed007e3ee43ce8fb2812f0d6c1428fe3023e3ab403f8fab0cea1bb428287111f3612d423791f8810f0d0c4ce8f0480d3014402b869d0062096c47180691ffe1e1c0918087068a0d0c81b8f1d0cee00b436386a50c9d021e02888e30d261a7447d835910ee17c41ef85e70bbe081c043903b01da3f9c9bc88d325ca49344e78fbd0d9615244108818810f014447188411dde3f8c43a88730fda4bcc35f8f4100da021c762870f25ca273c01786cb206e20846af408780a201fc04b9027240a11ac09e89cf1e3a4b94016807c80d3015c7f18051006221d443986b300d2167c3878235058a021c017830908f601fc75b839b1d9111ee43a88731ff640ac1cdc7870e9a357a184c69310ee21cc1a2821b20563b24268873c858b015c01880510cae01a211ac7ff200d01a67f186b30d6a210443a88731dbe3fbc7ec92f30f0e048c799806925ca273c01786cb1fd620840c2c3451abd01a603480510e1e01f4759802d012e152c78640878ef611aa02bc057030a00c412d80291d0a3e140288fa710ea3fdc0918087046a407426f8fe1136a4d841ac802b005a46d475e8f172046025c1b387e11e7508d635182bd11c61dd49a789271176276428388a30ca1021e2f885e71efe3704272405788f600c412d80291d0a015c16291f917b23f8c0c2803104b63e140148e850bbe17b404386b506b60d141d283430a8e15ac0cc85c103ae131a02bcfe30d2600c412d8f851f4e21dc1ee85f107be179c1e985df07b2081c79d80571fc203b435a838d20460b8c80e83671fb5015e12d802900ae3a120c2c03104b63e140148e850766061479d823506b6021c162c0571fc108d61d9825b00523a147d3823500a23e9c7f1835b010e0a147f0894d20461acc162901c830b00c41d683b304b600a40c28e84858b1dcc162423582463fda0c2c35b1f0a021c7f080511f4e061475e8ff709021c3c4d488d31dd249347de8549269506160438fe10092081c7d38ff7024612044d48ee900d2025c013813d1e2e00b49b04087850a3f8c0288fa70d6a40740438ebd054e40647fb876902460b12043cfe30d6a407414280511f4e047416287751fed00c6018802904d1015e2408ff68063015c11a83d307b23f8c36a86d30d5a1b5c355838500620f2c1e9843d010e06146e188991b7d061643983951bb622946ef408790e6386470d88931c2900c61ec83d3070a081c34384690bce17b45ec80311ef23fbc04385490afa0e6c184403187b20f4c1c283cb090a10f40c2930b0a760d4428f882f00623dc47808f8f086a0ccc6d1451f9f723c8481f8435066620ec6d14185a02a00c47c04057830a08d401482071d0a1a1c2348e791fc639b4354805f1ce20f741e983d90daa1ab435583851d26) (q (ReplayFast.packedGroup 6 0xebc02e88fb040e3ec47b3828d149527464e88b5516021edc59e49d193be2be43d98afe939b00048d989cd13a10a2e8869133051642624efc7b50f762cea4e8c43b13a229fc4ef89eb93b229ba4efc1f514352766453889516b1274653f837b0dc6273e4818a6f115629d24e6c0012366272c4e6843b06f5273600c810f003e4dc24e5c43b1de52726105820d07f63cf479c83e0938f2bf45a787b516a127165a48afb0f6a2d2a4dac73308123cf239ac42907fe46ca14bc66d0cc6082c10382970e6a0ac2008c3fb0032082c103802300223cf24cec92b133a2d6a4d4cb1b162e224c58e491b8c264a0a481c9a91206246a4d4c8e314fd246e48d83b514b5267e00c802503e605a248dc91b12e126764508b5092ff1ff41b6497b839607da4b8c2090032007c1038da906f525361868e94923707d448d492b915a29d2494c60d012d249e30685b50c89246e4718a7f14b6240e44b8a8291c71ffc2dc80190b6a198c22e46a997a6151a352c0190046034c053829688631b8c1bd435f871e2bd419883ff06c10cc648d833114a10cd63de839c86630cd41af8a5b066246cc4398a83112e29fa198ca8306be296c521830d066210c4527842f112e29fc4148a671cb61ebc8bb81fa88630d7c15a843106be296c2088a4307de0cc444b8a7f10521a945338a1b05e6240a352c35f14b6228c0f58a6e86bf290c1f7830d0662009400c891b02d2082400f843d081e10a42138195149e2a0c1af86a514fe2ef45338155219e3bcc86b81310576428a352c89503ea29ba1afca470c5a293c1048a1b1da6128c08b80e5122a42bc8548a1505860d9c4474331804a006448d8169066a007c198819506c210a48d988e312521aa4493835f12561a92494c87312520d82471c87306c2009400c816911c624a65818b0103da225457d48e384123c041af8f2112561aa21b0ca510722296a198c91b11c62944012801902d208241038361218a430c1af8331219224ac86343618412081c1ae836121964354198892b21a5249e104820b041a081c1c8832f14b63d2c21483e091c7246c104820711c60d741b08a5106660cbc87f892b2201238e48d8209040e238c872832f14a1238e10388e306660cbc874892b13a1238e48d8a50866b006401281a7123605a44938a51004a007c0d488e3032a082410389291ee63d447968f0706ce0cd47e98fcf125721341bd49298412081c494832f1e460d747a449299dfe0d7477b492794aa238e1e881a90412007c012820d11c5246e00c8025041a081c1a7834d0fb205aa486c1a710e6102c8d948fd95ba2b2c3da8ade91f729e452887b514fd239e45188971695238e1c18d130709234e53a870514fd22f61c889de82430e445e4411d8476486a088c11102260484826811d20e922ee173822505c1219e00d801301a9212631a846d0fd51fce0be83930fe6106c8cf48418b1e352241fc86d0c0620d241bc6010a5520ce3138116906302ac71c930c904b11b47bd48058b16143431f91390a49200e30f926f06e21dcc6d647ff8c224a0a3f0c40506e91f0623684e4861318140aa8308854b0a8415283e08f7f32ec643889719791e761b0835d224d1e6e87b835f21d91e164d6819c8ee710243a58d2323921c74338474d8d66472437781728e231bbc35a86708e1f16e437088608ddb0f6443983cb00120d343f446d78c4e3ae431f46cd80861b3422f868f046d0e7e1fc839e8b0b00f4033849708f2161401a845a8d9707e40eb85868d8f00f422c46a58d4a3f52362c87710e61a0439a46a980121aa47a98f6906663bf2354d25b06620cd4784454d801215347a78ead05263eaa352c0091eda0cbc79046a3968e25aa34ec3351d391536004854d0d3a3d8a2a6c28d05163b021eec00907ba0f2c15484670a991a761478ea2899307242a380430d1e132422d40bb81763c2a34dcf2519151a5600b92ca8d27037c3cd4677932a261233ac42f133d1966407853c8caf109c8dc464fa30a44bc15e914e8be30fec76845e7876a49922e0c6e110d1168e1ff8eca8947069443784230945168607e82e48b3f1b8c3cb454d87ba15322bdc3b51c8d15e61d887d31f6d15be30f87d10adb05bc0e4455384b610f20e7c3f9039d1546097800a8a9b0024155430587e60c122a5c00907ba0f2c1554545919a074a29ec3ad25c111ee1fc847a8a3f3ea474f450782fa351a27dcbcb09ea13ea282c8f5137513ae486863e88f70ec421e446ba32a045a1d1c76109cd0e8621c83e0873f246c21e439b8fe2000a1abc72724dd0d4e30287b723550d16204872906410d0e204912c86133a7c4cc8524858b185c128c72925b108d6394854e8467102c0e441cf874647da0acc3f902b1063630d8960830b1f4c202835082ff0c341c987f306d9056618a83a306a1053e18a83a3084a0e0a09ec3b304360d4a09cc0df039d047e20a8300816f1fa443540a58c22025e3178644810301a45d2407d87f23f5a034c0ad172d017e48289950a45017642d87e280b71974332873880af1bbc4e2873480a718447634051901615f2018c5a913a500be4498ca08057217c2e14029870621d435c81388013002401780310056002412880291cf23f842468fd8806300c40158009040e1a4c02b8fd8806300c40158009049a094410380530d22015c7dd8fe11f36048c3c38fe30d76) (ReplayFast.packedGroup 6 0x44d40b487370e72186c1ba83c305c21d820b4c2072266398c3be8ada81b70dec77986e30dce009409880030cda198c104820d01b61cdc39c83710c360dd44b083c312060a1c1c181fb1dca203c70681db0fd5036e779813306f61b9c779866300323f041b740258266198c00c884d01b600943ec845c804b007c00580030cda19a4104820d040e240c0fd8e5900ba1d840b58873033e0f0c4408385004a0a1c731816918810a1e1b08a5482d3223489b4025804a00640b48207226a0a1c1af419f8cda19a472c8761004a00640b4820b041a081c1f0842d06622bd45718b09161e1d14143416b8cda3964001805d0cc61cdc2068293003e002c105820d040e398c2a6836107c210b452a40db826204cc00182090416007c012820d03c6036c1e182e1070a01740ca819f14a9036e06d816b05eb0064012856e82d7198c33787e90c324c2206dc20d040e221202ec05d15922b9417d8aec80bb017456882f515b5017617682f1162d000e02e83c3084a000c06d816b07621a740f7833082d72a0c00183af02d5067e0cf834d0f3643c21a6c3670f3a447a0cfd1370f3a43da0b5c0030032007c43d8ef302d6067c372809103ea0cac44d889116950cae5aa89d91691067e02e80030cc63bcc43d8427085219b4334801f00461d84374808f093a0434273416b9de6000c43d820700ba0f0c106834d069e19a421384290cda006400f802500461f7c0b581ef021a0244372849d0745036e02e842514a9000e06d887900ba109c212866d0cd2198c0018acf161e2b8c0cf832b0ec22c2441d873725d5067e02e842500062c3c06d88911615000e54180db00060cac4488a788007067c06d88790006017421384250cda19a4331866f0ec210c440b87e307362b8457982f116a50e6e336866310f21cdc3278ac915da2bbc382839a8c9f082432787f115ba0bc45a74431939e036a0cfc0db10f2000c02e84250852067c481832b08622d344558b528863240c33686690cc619bc44a88930f59067e33486630cde205c3f1819f229d0cae1da8430833f0824892801f004a0d9c0ca90f481b701742148a47150601740cf80db06561a761da89708657009402e8425003e10a40ca842700460434334866f102e29541048a1b01ca0cac1778a4a865742b485d8367214d036e02e80db033f109c52740db80ba109452a80db00ba103c5288a7f14962ef453381ef033d036e0fa80da850f441c86d832f2269036e53c889b14dd000e06d8a7f15062254001890314dd05c61c089e481b71ebc00183710032008c02e83c306ea186c06d8025177a05c421384250852103c525828716062c3c5628af3166e2a7c59f83ed061a069413789e5016205544808e9b12b50a1e012801902e2294443783ed050e2abc5598aa9154a2a1c4f2830d04de354a143c3ed10de06941438a9515d62c1c595826f1b610a1e0d283ed10de081c1438ae3160a2a3c13789e501620554480832b20f10a1e0d283ed10de081c186819f151a2ba474f81550162240483c828720f5067e18681a507da21bc137895b12023a7c52140038f5e000c029819f15c22b7444d8ad8833f000c02e8425084e10a4207819f15fe2d6455e8b0b15de0fb443781a5061a09bc5a3895b121e24043b58a3903de2a64265893b16622e045a7419f8f5e014c1e1819f06ea185c44d8b030f6e2cfa0cfc7af15f61edc4618b388007017421384250852103c47e89d100063c0c0cf8b5b16aa2c045608b0d15e221bc18681a5168e253c44d87f3138a1a745a1419f800610942138429033e1ed44e6419f91f606944f8886d13a219bc3348817081e082400f802515fe2d64577830d168e243c4ec89c50d3a067c5a0817d0ffa1c4c87782bb21ed1a761e983d10a1e18bc03d40038cde109433488170d3a271c48687050006277c4498b58921b2d6c44c8b548d3b10a4212842713a2103c1e983d10d3a24344f689d9138927c658587b515e927b625c84a50c6227ae296938e91f72af43da8aa68d3b1a7447d866d0cd2198c3378f0e8d3b274430689c513b21a7247dc9d1088a27443378669102e243447d870d0006277c5ac8b0b0ffa2d042d48895012e27124efc7b516061fc457a48fb91f62bda4e5c5b3250524365ad8b5516022b045868af110de0fb40d2862d061a1fc41378965142e223c21dc7410f29017621d890d13d601724cfc8911699017602e890d087621cc469cb5b16aa226c5a5469d96b6226c5aa443b8876234c02e890d0032008c4cf81f503e6034c2a686fd13961a7451f889114711a7634e8aff139b2244581469d840e273405585e10d3a3a8a4e6ca9911222a7a4e5c87314fd10ee02e8873087624361da805d079610f2469c05d0796397243dc3af06f510ee56f8add11222b82149cadf15b222ac56d405d8032082c00f820d004601741ff890d07c2000400586fd0a62036a02ec29300ba082c00f820d087621ea149ca4b00ba0a4c46948fb8f6a2cc2469c20b003e083443dc3e1034e272c005429387fa0fe402e89cd13960a4c1bd86e311a520ee586870516110a4e331866f040e1f8c47d829310f60a3441d908490f71bf4103883b1cc50a4e1038293051e440c41dc87b10762d5247dc8fb05260a3c88449cb8032008c09980d291f74224146909480bb272c4e686630412082c337820d040e0f8421e83b504ca))) (q (ReplayFast.packedGroup 6 0x15543ff49718c2219123cdc79b0c8915562aa85b914f62274542496f8f6e0c22486c90d144124ee52481e7148924ae47385549253079c54d490d83ce287a2aac55514b9221e30584430a421ecc53d455583da155452440698882251c30480688aab155430888869217255420581f68527110c220890314ee1824061888305262932481ca4503e228723a7c74f097923f60d284430882175c48581d08e1f1fb43d7870e822b069422184410bae242c48481d3022a06da46bc60b0c0e2a4a2aaca81150a1554941862d10da069422184410bee183c30985d714ca29144848ba5143a07d446b48fb8bb64a0a473c8971509235e44b8a5c910f1554941455782fa155c4d0890b0cbd15560d285890b7216b42d98a6b14f629a431585551502180c44345558c560694221843f11ce15544cd88d70c0218145328a4508162a1444c895514ed239e3f78a8491c71ecc3018520910f110c220886d0f66430444348d78882110c41f8a810c22264c29087af0f6e1f8452945c78c6e4552293c5270b8e14aa469c21f0db609aa33cc67911a622bc45a88a31ca9234e33c88d31c0e226c70548d3912a229c7044335882e21bc13783e70669025e2d78096919302b408b80e505ee2332461c297124923061fd8eca906b11042218834907b1c6c0134803872a0e4c62e47f398d60e4464747d580da263a3d6c60912e91e7e1d88bbd02d91dce31892008e9b04c4273471798be2fec0aa8c96859f1a2437880268007000c16740ff800603fa388c0030fe51bb600186ec8d93000c38846a580061d32338c0030ee519be00188028177000c05d4469800611a21c5c003071519b600186c88cd3000c67446638006371230ac0030fa903b600180ec831f000c0c74533800614ca2e8c0030ba117a60018ebe8aeb000c725450980061e7a262c0030bd10e6e001857486df000c56b41038006040a1b3c00310790b5600182d48657000c8ab429780061422119c0030c290836001931a8417000c98f420980064c52103c0030e2d07f6001931282e7000c8eb40b9800602e206bc003098902560018172804f000c33840258006009a011d28906e9007e2868a06803331c461682ed18890046370845c8007004448180030022035c01281fd0465000e00882090032007c1038003076a098c13086e72761004606b809500060fec79e8367004607d4352801109a20a5a011c0d707f63cf437e800100060824105820d040e008c195813306de10e4130436781ae07bc0f9802380460cae19588d28047008c0fe8a35073628e2001c20b040e4f0c00142338466238c1b3435f87ca0d7a119c66d0cd2198c3378233162a2d3445087ac910b02c446084ca8e6b18bc2d78216804b0094676432b865627644cf419f8c1a1cd2012c19f004a2c7243dc21f0a9d213628785ab0c6a11cc02848418c1a4a0a41dc23d02120b92167c3ff1d7d04163cb86ef0f3103fe08280ff004e063c16748178dc600ee134803b04c50c76404831d070d149630281550a491fce30b87d119fe1c8438a837510c20f1436785730ce11fa62888c948fc7176c23689fd130e259c2bf479da4424a0a3cdc63303ed1e162058b8a8efb1a0c34082b28e6b16cc322419b802e004c0cd46ed835602e449f45e591462254648440d8bca103236ec8750dd90a9600482a485c3106c170435382aa0d4a1bec3cd06f9044e06f81128d3b10ac4fa46978c1a272a327c78d1ae519361fd8d34845f0fcc46441b987e606e2102c205045d020e4b780828c8f106446b45e98c6a36522e9c6290d2d15be7758646871715d41c5431787ae0c5a2a6c68114010cfe0d3833e8a730fd42f4449d884a2b4a218c50f0b52209218dc87306350e8e31a8ba883fb10240fe436f90e63b9a1b3c99d13510d867d089bd0fd503be35380ee86bf105436e865e85631fb445e42358f5e04820fec7291e79017620482348047017408788730046102415891b3139207f2158c0230812017410382b106ce10e429c836f136a012c1b080a3074629d444f82f706be2b121d1c42715e6227c57642b18046102402e810f0416081c1d18729056249bc352440d8bd613542be43a38466012a1cdc8b111362d4a119c233163a227c58b41df8c4e077a1bdc3ef0125017602e837a870711b43c2437b86f607cc52d437b80ba043c352836f14b50176471805c86df082c10383ff0552000a1b3c1a910e61cd21b0c4f70a022cba1afc83301ca23321a6ced70ca50cc62868308823b0e9408e4289834625a44b5895b11e20a247c642f585da10da170c17d10810a4e48084ca82d7186c2e940d782d6035c02e428785da0c020edc5a71251036e16382bf2241035e0018a5b120629bc4518a828047000c0118a5a804b225458d4023821e036c001890304020064011802503b6102c30f81c901ae25540258233916e228c5a9419f915e228c5ad4025821e009406d80030766240c10081bd0c9a067c17a81da833f036c481819f03b7239c5a688af16b5067e08780db0006240c6a14177815606c20b5c00314b505a630f8232804b009406dc003012b296c02eca79113a2a0a012c97106f61b9c3718ef3000608241058131004a025402e82e1085e240c0fd83711352239c4958b5a812b0dec77986e30dce00940998131021e19b433486630412082c06d911f211644c485a809502ee) (q (ReplayFast.packedGroup 6 0x224c66048d7843646bc0dd839e910f32fc44a8cc490ff187c12844038dfa221219cc7af0dfa0ce420192e690931b8c7e4823b075a098c09f8817221e1c84114484187fe05e43e986fd069e083c14e48358c361ccc912481b802e146a2ebc5b5042d17062e086e10f3226c43cb86b30655169e2da884088cf1a3c22b406980d2169c542889b14f5110e1ff86688883185c06b82b280d301a42d38a85112a2a02034c46712122a1403485a70bfe068c221844110de18942eb446788ce2ef45348a850b4e227c53b80690b4e17fc22084430c4a068c437888313023a7c2338b81103618f453284bb0dfa05e4529481b970201a42d385ff0882110c31281a310de220c4c885210f5e0d14532806909962932409c61510c61b6475480268fff33fc2d587110e421c543efc80b100e009a366c27f031d19de37891c88aff0c341c98cde846f1cbc11b443f88da12ac53044038146052c0b440818c6e069c25588490bea112428b836680d301a40408a70863718dc10681e081032914040843f06362a14540840b0c3e15fc52481e5080515fe534859714c617e433b862510de16240d2842311fa20d40ba890f0c9218d423680df0afe1b3427646778cee29a214fc29f0ab11d3e1ab803e8d9b1a942c14593817e0334012453588ea3dea18dc31b087e4c0c540431b887e2a1418d889b16ad0c6e0408593150a1b34312886f0886110418d8b330bf6228c31e926f16321bf40f284bb157e14d44c046cd91362a122c9ca7b0b2629aa33bc58b14d5111e3d284470735020654285a7112a02020accb8103fd020654285a7148a119c54081e50cee020455a8bbd11362afa040c4330c4a110c2fc83710f5e14844c989b90c7e056427b80808cef19dc5c0889f14ed19de53281a50c4a21bc22184410bf6220c44d8991136e0dc431f87af09ee14840f78a31177a28ea063c0c71d5d119e54285a70807228c52e416782ce39ec23384028bc7204c06b45a780d229c22cac67b0b0d15560b4861f1bfe1e120b3c61f0a1e1f7c0b385a90a8d14d60d2888289231a3c960443f912a2a120accab1155607bc5c08a210a022aea01fc40b0c3e1b340b48047007e117c3458784822b21741ba408183ca07bc51040698e9e07cc0348115148901a6034851d010215542f18a62822b2a140348605034610fc3a780810886110443785d7110624244c88e9f0a4614840a587af14d6294c0ac8114887f020421f862d0c562d1221fc74f03da020455b8629158d045643781a3022a1ff452b406980d22a1208ac443087e14d2034c06914ba23bc3a7849114f629a45de85b5035e07b40fa81150972206a08ac7ff034621bc2218441022a18a42eb890915022e9450e44918e9e1244532889111322a045c08a768923068c30486770922169c0d1860903da19da248c555092216545314677810201a42aa8b111626165424845a783ea0452248c86f088610fc22086290fde21fa08ac86f0102155458f8ab7022a28ca040c081143a07d43a740818922299404085a714d2239c3a780810b5e162433b86011206265c0f988d7110e238a46bca9d11ae2a6a481c8e70e9e110447a84bd015a23be0f98a448cef18043a780810b12110c220837700a61bf43d7867691cf1554531849109e62992248c0810b4e124453446c38e561292248c0810b5e124453d88911509124604085af14f61b0c4718a81132e23bc3a780810b1215545c0843f14c629dc27f849091c718143a780810b12110c29087af00a62a02361c6c31489235e22188e28d8707cc3a744918d861242410d3b31b1205a23a7c06914b90206034808114b90456279862d0c121d3a040c7ff0c5e15540f980810c8a07d42fb861103da208450e84f3155a2c9c5948e1d0c5a108c1fb8114904324ac5484081810207d450e40818ffe18bc0f680808e9f110c22081a3015a1d3a040c4b512e2206c4108aa101022d72410c4b51036110c220886f148a068c05684bd1302262c44189090c5a056c56140818882020240dc8d7153a182459a47ff89722992034c0690ffe2992148c37108160a423ffc81b14ee12ac30786310ffe20842aa88a9042e240c2d38a8110e6239a481c55512062a02473c5bf1502255439383c90a6e0aca40dc8b30ffd155e31585568fff01a4532881b0ffe29ec2da88e70aaa240a473c8e71501240e30787271d5e0acc021919c903712e40348a648fff1ffc53b479b8c6208e408584c70fd61d7c8f084b88bc729a42c68a6a860748c495a8b868527183432285e30fa233fc40d854680d30a4c48684330aaa079c0f5806916521e6c3088897164d01a650e806914890a4e5428293121a246a149c303021e29243168903034621bc3ff8293112e2a02495c4f3143d24364868a848a6b20d429a406989e601a222cc45908ae004c7b5492988ae3bac34782b2921b267c44b889d125224ec4d085af135224340f5892a935321bc2218441034618242658a1d120207ac4418629156d26863ff8a81143a29dc06181eb154524ee4cf893b0aaa13cc531493b80d224ea494c555157e2c940f58a3b09e601a4494499f90de18b444e8897133e29a42da8a7a933f06942c487ff0886110430088831202264429087af14ee2a040618371149a132c522499d807a266e03380908cef12ec33b8520925707c454447ff91422a122aac92b1502) (ReplayFast.packedGroup 6 0xb4c3c88aa9915e2a9e4518cda954b2a9c55242d385a6029c55282d3014e2a9e45b8a31914622bc72942d3954e2a8c55382d314622a92553c8b5116e228c72888af114622dc1698a311ca52a965528895113e380a552ce051156382a169caa105a604b2551caa31136227c7004aa39c0a22c470442d385a63814455803f1c152a8645188b719a903763e980dd03092a7e01e84a6953b1e5c3ca86cf0655037674380dc953718d41c58a99873611cc9004a95806e4a4a549ca0102f115be22b868f0add2a46426838a8cef19dc04a4a8f8bfe17e46784a638812176c28a837514c64722343c6870dd12a360209290950f1ca467f44478b62111a3c8c7291a460d143e1838b07361b3c3c844478c6a11b4223843e8323064454349af807a26ba544c4d509b92a1e1b380c0950706ac6d9423788121f3c11b49dd89ee140465540c193ba03040124005800a2dc2040c61d01011e1623a8a06826f1c7409b87848e632a0c3988c7095071cc45414a8584364642541cc7d072e316a540c50109ee379253fc61f101619c2401c5db25491fce53f8b708e63200c3f9471f8e621c7c01349dd93ba009253fc59916f102d605a84d2868300241a04a7b88423e5253cc191041a4a2c8f64a7799020e446374a7586ce145c33d8f7a94e313f427b8e108adb176c28b856c94df11cc40585828b8f34742e386b90cd1277694589dc88ef032c01cc03902d1091623b82450d7d29ae0b78025017a05a2534c51508c50dfe203837e94cf13b47bd4a658a2a0672503c0bd140d298e39787e694c333642cc8cbc94af17e452b4a5d9136335a52dc2790551295e2fd8e2294ab309c44a8c2494a729445f588a717d9294644a889b17d1293e5278d29114e34aa527c8951136349a526cbd509ea2f8a525d28b07c129265248bed11562f9a524c895113e2f92523ca3f19aa22ac66d4a3f912a227c6694a3b9466221c380863b00fe27664ec81f8943f0e6c5d749d98852168a1a5c3af1c8d01fe380807f03e628ea03fc9d9110e1c044ac861f25b20d2c0b4807f143d0d2e4ec88870e020dc430f82510696287e1ff8ed1143d28ee65f8a339466330a51cc439075e4ada519c89b198d28ae00e801302dd287e1ff8ebb07770ed437183bb0bcd27663808b7303e6012c48dccc1113e331a477c8ef1c76227c72048ef9162226c71e4701910e287c3088a2b01861c043938357056617cc31892251b6e1422380ca390e0207da474c155132d1c0650f8631110e1844515864501862dcc38088ef104e042c3ad84e70f2e12640394701943e28ac44386310c2219140618a391912291c51d8a3f0e0247241e183c71236042c3ad8a4b11d1246e51f8a33123630dc1808d05113a341a380c887143e28ac5b980c3147218c430886451912291c51d86fd0e021a5c51989d91492042c3ad84e700e6209a380ca330e0227642df8a4b186e29246d58e1f1c4a0e7467e4a4b82161d6c90884e694931c0448d8c37086e0c044b58ce712624b9a51dca1f145628e45b988870186322452386310c2219144ec8405125a0dd48e485bf0fba1f2c37e8209073611bc5cd84e3021612a451d8a3f9c4e22747124a3b947628fc30084c31316242449b894725ce339a523c8870c62184432285a70b723bac8878a458f9e1f0c42c839b0f1d290e84e888d213d23a647482ea947f340c4428d8c9473322451c8cc7113a330a51dcd59113a355a51cc887146b4c0c01f43bd8e3608ca1cec39704ae337c47883bd073928ce661839718c928c620488289457330464488a1198d288600e847891871ca41a28d230f86230a50fca1d197d142625592450a11287664488a3198d14162fd85970c7e141425f4a1b92620f94209826f159a2d1a503c0cb00491c061f483e519d5084e380821305312806397871d004d240e48188b7114638f24fac0cf106923be4778d3305e634f24f9c3ef036d27c627c88ea9237105c48d49ed8df622224efca2b174927664ec80af015a33824eccd4d015633f24e4c8190ae5034e06989ca93831d6c2cf4887910e33121cfc3af04360e7a4dac75b13921e5a443c887112e331a4d0c6e310c5206e43a921e840b206c22e406980d2081236fc0690dbd2226034888891c701a44e0465b80d2196a37dc0690df5063e13d818e910f221c4d089d911c6273c4da49d9934232244438b73194e238c66389d91122330a4ecc1f31802331c0f68c1d174a108c3168901232a074c3ad80df09ce1e4c4e8c07305c92686644888711c626846618891198d26866278b7313a207b460e80e503e630046638649121e23c432989a1186d27465b98c4f03e6300465389d1174a24048ca876b198d238e4718cc693a307b460e49cf8eb612e490887728c97192c0cb49b58c6226d24e6c52d1929272e8bf84a49393193412a8656938f16e45d049c587f62752301c6030f7628924dac75b175226a63cb87d50ee526064c084a4934312e42dc86310bae1cac2528799019e1b6422e499f84de0bbc14d499789e641fa29cc2ef04de14e23ebc7c70fae0e6a0a0d18b02b5049e3248141024d23364668648932316e43ce49819df645fa49dc3ad111524ae2dc928291d7039409488eb11da465446390e3022d246e2098d8e921b228c72149039bee227c6f948fd998a225466348ef85f23602443c887198d239e3ad865691c7)))) (q (q (ReplayFast.packedGroup 6 0x2ebc16285db00563a342c0408995a20b4c032803107f610a421e863703c21e5c3ca84e70dca097c394856b09fa038c716406b85524a2c036806b263209943568ac70dd1018e44f889b19a1001e37786ab000d015e2c18a4e806300cc03184d909be18d406f874100ca0b4c1fd863b1d7600c40308089011a015c3ab86e50f321ca419588750a2a17d409b8d25032a032c218858704b21fb421e8a4f081e189c37d81d309ee245450a888f1c62229c71741378c6a079431087e2819748fc8a082a880af01841fd8ebb09b2137c31a92c9236a015c21e8e47045a0f3c1e9842911ae150c2c391410ad9015e1fd8ebb259246d426c84df0c6a09641d780cb0392015c3b08acb261e298c1b886ca819701841fd8a8b03ca2a52044c0630062018416983fb00ca29040488429006e087421e82ad01121ca403740898c76019431a806309be0b4c1fd8031148207943b793190d660184048821d03921d82018c06305a60fec75d86f700661364032863b006210f47238269079e0f4c46b85430d5602243728761026e291a044c96709be02242e185151ef500c603182d307f63aec37b84df019600c4355825b03921b943b04031894e00c413240cb80c60b4c1fd8ebb09be18d4032863b0196092c36d839b12ce4c643d0834500dd092e06586ab05a60fec03286e90d021a0c15040cb80c60b4c1fd8ebb0dee00cc26f863500ca18ec132821f01961e641cd843912ce0a943d49318819718ec964808989be18d48da8967263101be06588a71136336a031c63b05a60fec0318e4700de0224125878d04b6010c949425d94c2226c2af8c9e84970b4c1fd8ebb00c601bc04488670f32092c12e41c984fa2112044c06f05a6018c31d83fb1c8e0724355825b25661aac04482aa85430c8456641c98496219c1fd8ebb039209761538abe8497219c31a8be1006e12cc3e08090839333e443383fb06963aec72380330a9607240fc843925921dec125804112322f7c13241c9806e2ada071c9450b3a032e66b88952399022613e876080df0b4c031863b07f6391c08881f9087200f453c406381c6018c065806f0dca1b6c22d406f81c6018c03782a70f3101be16981e501c621fc032806307f63aec3ab8635006628241d7879906560a8c43a851500de022428a80cb0392007418f80910e7e16a41c141c98c6a281c54b84750b0d01be50483af04ca06048f48439003a01bc56140898f520e82031c2d301c60194031878d02220974156406383ca21fc52783fb0f321c9404482a10f0a4b5408886350df618640e4817300c6254e2c4858391a6160a044c3fb01121e1627b827b995e32c44488cac81130aa413d81110df60b7430c81c908b602240b946fb9ba60dfc2c1c4eb144d0dfe530833f912a2972071c0e30d561d843778ace81c74b2495482d300ca0fec75d91b501c6291c1fd8ebb03ca18d4439837124de187c15382250d92098c13283af0fce1e144d685a91a16161a071c63502224b241fd8ebb236a4aa40f28a2301c60dc493781690d920cfc10d87e70a7e160a19fc16906e20aa413183cf067e254c2c140e3a5520fec02b837f055e09647d640e181c6038437d4ad180ca2b2656488b111363352567d26f148d160e2c1857d259a143c2b64acd959a22c44538cd2959b335c4558cd0951b09e41fd8a8c8067000401980a18dfa0282565c8730c2e4aba564ccd9113e334253cd11903160c6c2598a78958f1a04752414987aa052494546218b521882343ccdb114e3362127c24f0d0e4c62562c0d103f12b0e1f08cdd0b0d1a1e07582690d5a1a1a031c06300ce4552127c181049d144e24c849b0a252b062368986849f093c343c2690d0e098255fc2651f9647a254ac259152a0ab255bc259252513f627b84fd14e2226c7074a8da3622a341554aab87f615ea032c2d307f62afc03240518a1e1e5c55586b500a12aae3cc81050ba2185443040658c7601947234a7f949621aa38fc8750e3e152a535c5db0bb20142525c4a7007a3e1a423c65d22351dee1fd84292232062c1258a4a8edf075c0fc47658eca1da48b6876f22e91da63b4877b22dd17ae0d591ee86ff211c156406585a6019453f8d5505a6019430f867106e21f0c53f926f1a4625645de87a703ca0fec555885d10b2193421e83cf0e3a187c43981a706fe17ac6928a411e2629aa2f5c6351f4211cc26285eb17be2adc2c34aab85a6019430f867114fe0ed469d48d38bfa17ec657406585a6291c2648065076211ec1e788d6899318d42d886e108da1e5c3cc87a50eae0caa032ca4701a20b4c0f283fb157e34d421e83cf07a601940d3850f0b56186495784c9037647e4154406581a2374c371837f11a602440328aab1581234e37188d3158302dc2c48a27128a13f452a84eb8c4e13ac41940b7936202da55fc3b505a52af663f88951901289e62c889518ad2516651889519411a462d883b51aaa25143738a270d221f7a55dc6f50ec11e1631a84c5081a2a0c3c284e48f5717b43d583e0956f49241344ab581963bec0884ab38f5615f42c0847523c92aae36d8edc85a72aac169872924de04b22e6cdd91566226c67b8df11b4e378418485cd0a3d2ace6d18cf51bda38246ee86250a3d2aae5558ab18c7619e2555c2d30f222aaa28fc5ff0b2e147a555caab15592abe6f388951bd12ab62f28c929557) (q (ReplayFast.packedGroup 6 0x13dc12c42a383460a8a150c40503fa0dd212ccc4719262dac641886f084203ec0f1821915822fe463881a3068630bc13784cb07e624044ad889b061a323c4b08c5c820f0034083863b154628d40fd424d82f2258453592b31bf1041e54082590c6e13bc27a8ddb1c0a2efc07d846d0112250c27286b3081a16c444d8e00801b041c4518c59001a041c45188af19b6228c61388a304fa22dc66a87ff14ae104c65e80ef0b12165c65186e108da1d3c53f8a4b071e0d1414340ef8ffe32f4313863f136e26e48ca88f103a6037c1268c6f1d3e03bc6054107801a041a0cec50f0c6a11b40ce87a508961f7c1cd918681df0dc4105875701dd093e31a846d128626b43528586820f2ab41308c93113e323488a810184161d5c737409187361312020c7a703f500360068aa9155a0036080800d11463162006c101039618ec45188b5020e093c018804106b2064c407820124de0dc434487c3001a0e6c10484730d9e090c048404180822df2127c8b7114603ec0f18219049e33541268a77050f104c6058cb1050e3102127c79119a9041e13e8100801b152428190f3228620044fc8b230019040662388730c6e06a412782a1054e102c93783710d120a9438a82d3085a064c10c8101020e1a7c18f881b06260e6c10487df08e61b3c12186be85a701045b542a5854e49bc1b886890816187c12782a110e618dc0d48aa30e724c0c4b084b10dde1bcc15285590bea075c0ee87ab101e15047cc91870aba44ec17788e0854f04b4150c24f01f6078c10c826105421ffc1268c85192630bc5fc8c71190e3174437842104de05c2150c259054e0a941828c8c84c30984649424f85a6102415080fb04320cfc3c88259060e093c649433f95461ca41a283430f2a2b043d786170eae1d4c0fe85cc863f187c439850f02e6032c2ca85e30aa90c1e6dc889f1b790b7661484cb17e50ab614d82a9a38a18fa153ccf3113e33da152cd3f113e3502151c3ef061a2b52150c1e305a5093e07d886f0832227c2f28c8d03c620a43c88bf9190e30bc137817118ba09360bc881d12c21c841cd87e482e30fcc0d1830d02e101061278041049a098644d8c8e849b093c64940458bf623b446f88c7137613042e7863e8083093c12680310c7609840208625112a0a841778d7d008a3614100820b260649bc3ab8d7f0dfa28f42828d7a854300c41278c2e84c3093c1508c9310de225453d863b1922441413042a1806230ba130cc8518e2311c5fc85fb015e09bc4ac926f18ba1bf4130424f849e09f645a88a319b1093e01888a3115e336c31d8cb1188202bc7c88c59040225649378a770dfa0c1a126caa1154600c4550824d0c762a9412c85fb049e21bc44f8a7b1a7e360c6dc80af04de080493783710dfa1f4c6d08261861a0fb42ea424f90e600c401986351c0a361c6a0830503be33dc68d926f06e2102c30f805b0fa61f0c33782cf0de61bbc2ac824f0be909666f2889f1bd1093e0ee87aa849b09346c182fd1a61093617b82ef1a7d011669880af1af901067af8d86806f00dc4cd4039845201140208168806f00dc01c424b8c6a2b2c87d4231a5521b22077c7c30f9e131205ec263250209a2018c0bd05a603bc31d89fb03f221fc01881c881430004050893e81c718d40c080e31ef503be11882d3017a03bc162803114a508c605e863b01de08f411881f8847b132442686350b56143c0d38619019618542a383dd08ca1a14028423185a602f401880ef058a294c1fd84291d9503be10e80ee845b2df444d8b78843b0b4c31d805681df18ec07781f9006202f4169887f03932dec44a8b7c81df0b4c1fd8ebb006218ec16980bd03ca05b40e487f3000a294c39483450456170c86c8a630c6e072c74690e10afa16040c0896721a203bc85241c985a60fec05e89d5085210f41c781e500621e440e4889516f507265f68bb717b62ecc4a68b8c832b00f422f406b949a226c0354137826e22c444f8bea826f2f9c44d8be281c706041cc40cb90ee39a202bc3fb00ae0d2a05ec03100c90226236918d0111024640586be811311b431a8943158226b455d406b97ce13d45eb406596ee227c5be403185a60fec015864d084e18ec568803103f2239c1188279049a08f452d854f140e34341954031805627ec568402b80ca00ac053806e805718ec01581f905a60fec0188057875e3eb446b40318062015c51e805705a60fec75d863b005607e4019806500d627a431a8431148e21cc30f837114c63a342ca406b80ae00c44a140578056022416983fb1d7627a403280310c7607e4035887f09fa1e5c3ca86d3065621d428a809109ae3dec2c48056812300cc2a1837f00ad022601582d30062019431d81f900d621fc52783fb1d7613f40448d0b017a11d404882dd0df50226044806a817b254c533408985a600c431d802b03f20fec75d87970f2a2ad408886d3065602f415382a309ce11d40c0802504c210e4686406b80ca0b4c1fd8ebb0c7600ac0fc8033159a21cc9378371011227a477d8d25148218d494c824f087228e415282a300d5022631d8031005607e406584770111032e31d806505a600c41fd8ebb005607e40888acd24de1cbc15384e708e606043748264811334e4048406f867e1a1a015c2d303ca18ec1fd834b1d7602240eb8ad1085210f431b803100ca28f40378251068a) (ReplayFast.packedGroup 6 0x72c5de81a1089618fa0d0c81d0b12335423b830510162a4c620419d886216c4236824c8113093c0778183005600340ce841f0c4e2ef466a8cbd18de13d428f8e9f194624042d8919503420222127cac901df00340c181e90056093c1538c27177a119420f80ef09de328a127c00d03d200ac1278c26857b0d8c168424f801a060c1ff802b083e093c25a82bd188112d643f84b51815093e313890111e246544dc81d303a2037c0ba824f19463d94277863e896b0b141a2872914c21ebc25a8c6f098b2f743e5845e896b32f474f8155120a2654293445f87361e520c1c183087300ac65841838306291a1c0c4cb016238e21a4c3f50e1a21b426580b11202241c2f0895b126640c20c1c00d030607a452a4183801a01bc0158cdb0306310425a870d194613bc0f78c0b099602c44c442bd899606720c1c00d0056060c4e28627039631bc2648051194632f4277851f033b07bc6054183876211ec1e682270285059e1fb8b8502b6052c051835103060aba0a1c81d15220242031c08b04c900ae44f802b19560674015800d00c6050c07182bd02ce0d240f28c1886930034015819d00c6050c07182bd069209bc210886f16de31d46308bfd061a0fb41224349806230ca0b3c031186606945b78c7518c2059c3b542bd801a018c687814285472254657424583460e04982419d8056227c655802b084221bc006806303d2050c5de8d0f01c61e446198c19194a31d4630826f034a0fb4186895b12023a7c2624167813e243a0a1c02b01b7226c6564063912a32bc015c00d005628fc06d84290b46018a06dc02b01b600c444f8b771842077c61d40db8056189444f800d01b6050c5de81670b6207a40f7846d049a32dc6108c0518d209644808e9e82cf003406d8143177a00ac2108625113e117c31a81e903de32dc64e8c21180a13bc36b863f0a3e05d44dc8c6911e220744b084cb0bb630ec21c8a92828700ac51f40db80c600ae006802b01b6050c018816724de0dc44ac820b0e2a1c8401c86cf076a127409f8691048a288c2f34181912a30fa0b1c19d02c5059e0a1800d01b6079444a8031187e2dec0ef8a54828700340f780db801a00ac06d86e3076a1e643cb81050e421f7c1cd87c310c5038e3e9881d02f20ec410486e31016218a06dc02b0842189444a886f001a036c0f4803101c60a9c0a18c09187e32ec4a284cb0b2e3ea20a1c4ef09ee2f3a071c1e9006210a428785ab264211ec6368c09187e2dec63f82a306f5036e0158625112a003460480db1976038c61f84b50996251447884ef0b2e4d9a071c8951976189404884c918da032c4a240db912a29540ce80db09de251206dc5ab0a1e068c210862510de050c0288c7f01c630fc78c826f099624048ca8a0f12b6192473f80df06ca036c447416388da16c437083b514fd050e2d5880f07561b8c43440cb89de147a048c4c90add014631a85ab00a100ae006802b03ca00ac44d800d0a92024443f81ef01962de461184f703be0af427540cba4de1bf443f887302ce0d242548b7909ee032c0ef8c3c8197344468b826f05de02bc1f685c88123225444d8091030207bc528409f884221bc6d2409183de0d2a015c89b0c4a2254006809109ee00ac0b18c0719ae30f413782ef0996077c1838f5511e2308c37e80df1372027c96c863f1582097204fc3ff10e610a40d4892d0c2e2b2c04f91c906ea032c25483e10dfa035c2608473118e26e431f85890b8e050c9db41819a4e077c6b24163815e02b467240918842226c3128895001a18ec6038b7919ae07a41ff8c230122060461e84cb1202096412e8c9f09de058a0c0ccb904a20d1439487950f321d5c3a9868303fa1f9c63587a11d3e0604480409187fe0b1430b8c3d06ea132c048869312010aee04e91870d3d027e30b8acb0196027a0c0d19504b239fc2e181751005058e21086250c7618fc36b89b702ea465412c86490b86037c0b1913b057644a475d8180898b07bc5fe44b58dc248e40828e4880a3014436c8a91103a201c3e28ab314d10af661e85991869036e06d90b7057a42c224bc7030e0e30fa23bc7d307622192122c20b10161b3c2f382451041119665185971979117e31d8bc6889718d44dc88f1136e46546138cbd1816189c20f84cb1d3e07446208c6f02ea20744b08a930bb610e6239880b0b0d10c627784f51c2d103e3688796881b0bbc17b8d6286c70d8c1e0410789ea13dc5bb400d820e00341dcc8a319610e865388bd0873306ac1dc438385f21eb218fc623063d003625a800c833b16ac0ce4231a59208c21bfc7810ed10d260d3854286830d241a0435990ea1fa2015c10f00550d2e0188a3a867f125c4ce411d88560472019c10f00650a261f9828881070f9c041431f8bf22012052c5b501490c4e105866e860f0fcc41842d38bfe18fa048c7c90fb60242006c00d09de041c4518ca305a60a9c083800d114613d466a42d384fa041a044c94301121acc1c142838826105c20a8d14813f027c14141958826105c6c54107820e2abc0068195020e13bc6ef88951bc1065616985b1032a041c55242d3820e2ac2153c5b1032b11b4370895d033a0654152c68b0f3109662118258820f041c51a8260820f041c88a425988da18d48ca8a0f03a6074406f8175128626b43a08a2f0b0d093e560824e820f3214006810709de))) (q (ReplayFast.packedGroup 6 0x15be24b81f5112607cc2b7457983da2d822b7c70316fa302c27c8ba5015a26222b6cc5916fa0bdc4f8449783e607d45bd8cd30ada30fc17e8caf015e125c39d80d9212115b60fa8b7b19b6334c657856d18ae15ac27c862d119207cc604456d99a6336c3268899076a335a2b5c1ed184915962c68d468abf0e5c621455983ce30622aac1eb1849153e2a18c9319aa151e4568cda8a87150c44988a11921150e646889719a515063eb878e85eb0f9c20982f489f71c341fa838089eb1b4c3cb44b581f61f9203cc6e3075a1e5c3cc81050e4208cc43187c300f204fa21dc7d302f20e9c390871504662682019ccff0b6e00ca207c23310c50ee65de89d30af10a761f983f91f6e0d44107814b0366241c499829c869f08fc41343418dfa28920c7c401035210b41d3831523363a1c1a78919044e0d04119818e874337dc44d8df484b7245450a818684a723c45018166833b1b3433e418f831e159207fc0a3087501ae1d6823b102e03fc0bd86cd111500ce38887210e2a08ca006c033001a0ee4642400d801a109c0198cb1112a226c65785a3195900ce035852700d6067427b84ef00660034129840f09ea228c1d04253801a01ac0ce863d09de00cc4e0842f01f234dc129863703c608643ad89fd24d64ba412d87e509ce12c41e3827f054215ac334873102da1c5c86f42538c76270433c406b833a13dc0198637001a07a412984fb021611b4560894300d629244d684e50ebe16c41ff86770af9094e006803303d2094a207c40f033b067425a85278a4e22dc44f8c928a4f33544518c8c896b06740068a4707fe3b4456442559876227c620419d8066003431d819d0216095428f8201050209fc105428184c2149c12ec8b519b10956019800d04a727f40858031085e18ec0f289a7104e03641e38281087a15ec03784b504aa170c12e82528a4f226c4518c8e84a7094c514451f8bca2aa46494255871e2d8c5be8b5f16e221bc44d80b116f2343c03e879f16d22d9c002841d061a08bc83d419d806618dc006842f01f2086469b81e913f61d6c4fe926b25d2209c2ee84b1078e1e5c4e0819d09ce08fc15082550ad619a4398825d22a10e864fe83a08327064c32c44f5854e2ee2207c4f7006600344fe8bcc85a30f144ed424b811e04d20cec9a70eb60a043cb87950db61cf2019c033033a07fe60a88a3184d0676019800d084e295461383ff11363b2c6114033801a00cc27a824b0c7607fc125800d0c76109c171824b006218ec03781f9007e01bc937871506e21a24207800c80670034451889f05a2092c31d81ff0496003431d842705c6003444d824b0062189c2fd863b00de2de461e83ff09ee00cc05781f91a6a0dc4937861f0d121bf438a819d0c7e162428f825d1d760ebc7468a650fcd147e037926f0e2a0dc4344840f925a00e4030419d936e26e48ca88c70c92130406f84a90339092e006824b081e13d65238ac919aa22dc1268c92881f189c006840f192622d44578cd919b613d421c8c0a89eb00344618c410ffe13d42fd84cb11e226e431f82a708c9103e00684f50c4e17ec21381ef1816149c62084cb11e226e431f851f00de29847b28617081e4b6438a84428a4f017432683b500dd092e00688a3113e092c168ca4715923234126c3ff1da1092e4518627001a092c16882610bca30bc29384ef049a320a293c00d0a4e10e45fc45278ffe17ec26588f1137218fc1538f9885a3003416884270a3f168c006844b05a30b440374503987a132c603424b9146092c13088c30bc913f661d84cb1809135631a85870b0211d426a92f90dda2b2a27ac4ef049a328a276cb9311462e3a171c8c51d9509fe3ac8e5e81df03bc44d889f1ac1018621380d7096a1d64369826505ca0b8c03092e304fe05cc0b444c98eb628f21bec8c513a904e611d92e1070a05d409c837c897b1a0439e44b5847e110a207c759081d112e31a875b24d61e5c3ca84b10db21cf221dd26102d110e610587591cdd10c637e843a86c71d6c3c9433d8c762a8c4be88b5116e3942168c3ff1a6a096e07e824f8eb635ac172405d87fe34d402e872904b61e6205cc8dd067a1bf439780010d421e2405c80f51175093607e875b1285092e213827925d106764398635049649142fa82a1073611cc27640e398fa0c34635402ba38e0b4a006c02b189600ac00680cb98b2227c629400d80563164006819d049a2ef4015863b0c4a032c01880e316ca30a462680af13b249bc10586fd101614146aa8c4881c713bc27b82a71755032e312800d033a09340718bbd00560a9c0f78c4917e6310c0658c4c849b00ac51341a1876217020cec02b0113315444d8c58805700ac2fc85fb001a02240ce8bbd1949067601585fb033a226c658419d8bf632b2044c8d3005700ac0448cb081df358c4588d66811303bc044802b001a06740d081df23a20674177826f07fe18ec0d783070dfa4b6430b857b099623c44dc890711ea13dc0578a610c7e173c25e41a1805602245be419d80623102077c02b19620224018802b001a03bc52a8cdb18822df438683f504de0bbc1c091c081df0224018802b1882077c5be4089887200ac006808901dd060e4b085d90bb60ec440e87d3177a0ffc549847b10160f3443180dd0d5e161a077c1e9184d02260068183049e03bc015808912b2067460589590c4e) (q (ReplayFast.packedGroup 6 0x348c3e1845e8443333c4378413087630e4633826f05da04e4601820b24de078c333865d0d9e203437e8b75015e3a5c49a839b11fe250464d82431ead04e630480b103720c02020c04d1c9a322c6548c1f008231e409c81939872260c3d38a87068a319c6018183846a32d209cc1a5199e02f408dcc6712b205e42018c02817b0bb41c8830d06690106726804d008210ec03c404d8236013465480bd0272060c62884270add060e0258b7503d2332460f82b712b2300c1828c39138a060c63c8cbf199e197c3a2825a8273013469640bd809a029666482211915013608d804d014a03840f980bd1956301409c8c5282af373c610413999aa18241bb80530f5e1bf430881ed03ea30845bb876b015a243c47888c713260dec634892d196e250464e92830b5a1624660850d0a4103c63b58580817b02f4308892b06ee02f45de8eea817b02f40fa81f3014a03841bb86fd03da03c46058b7d184e1824056856c81e3029407081f303ea07b407884f90272226461141398c5a226460388c918a903c644c8b7881c3014c1bb868907fe184443981f5084e09e40508023140215d411f8656814b0ddc37e80e1195630ec0528c5304de07cc60283f307020bbc0fa8b7681c30ddc02986890e721bbc0708fc9177a03c40f9816d027230cc6258cb117fa318465282f10e8a055486d41399f922ef40b681f501b2160c09c8c2918822fc46158c350e8a055484041398b062ef47e483770dfa184449585b702720c14621902d189904e65de83770dfa2fcc5ff91d516be0bc42be40f1849a038605e80a503e6038444c8c5918160c1462040e1987a165c62a40bd9962226465640a590e618441ff837700a61a2439c86f10dfa18c4213866b000210f472b85f5028e0ea2026c11b017a038461d8c8d19563354437841702ae3f246348139180a13f47da86091202241c47888df12d60134629826f05da06e417a404d941e46543048fc918d2105c4378611014a2ddc17c82c1071e06e41c8826d04e209cc63d823b046e30840c98cc10c52308421582f9056a105c539892b0216327417584f30e820e0c095888f009a1fb43fa87f901e239cc47285750ce6238a11bc23b085639fc324817501be14f416c82eb078a1a92052cfc918d2105c43781eb184239fc324817501be08dc052893b18f502967e48c690cbe0e441868cc1045e029465b42378c120c040dc839104da05ec63d41399f9231a461d8cab0c2221cc0d3930306e249bc65b87af0f861bf402d82cf027207c45bb41398c02105c1f380af05f218c449585f5193a142c27984bf130a262c4ca88d1126e14a409c843682af1754070c0e102ae30bc6428c47060a2fe41378c9303ce305416681f116d5055e2e7815711423102109cbf517ee2fbc1af8c0082af055c07088a118b20c1460541578b3a038430881e7260607c449582fb0e0e16dc45085a90b8231645be8601015e23aa070c237190a30bc38382ff16d613e405780e117f2262426540e1846e30bc17f8b6b05fa321405784f90e0e29643088873034e079c60a8c93119a18c42ce8fc926060dc44958c5d24de321c3d787cf0f86320c02d86010e720b3c25f86eb0bea26144c588c70a162654479893713c61484294812b0532084c0ab81510652123c070878b0e862234266888885ff08dc6428c2f0e0e18442ce8fc918ba07c45fc86311256320c32284f1205a16d464342378b9e08dc17f88a118821c1c450858318162df472284ca85ff08dc2ce88a105fe0bec62042ff914231040f585c111423f2420a82ff07ce10dc38388a1181629dc1c0826d0d390bfe4b588f10996302a11bc59d1f92184443981a703ce4c0c1b8926f0f5e1f0c37e805b059e07c409088a10b8216a46208b7d18de105430084f9015e18c42fa850b097e26144c5899511a224dc29482c102730cbc14c412185f60bfc5b140bd817a046c204861110e6115c6558c8d18a6104c2ea8fc9046e45ec3e88c69239219c43d78cb707ca1bf438e86d50c02048460281a703e2079c5bb8c2105e633543b5890f232a231c4b48437071e0e44318892b18f63274119824309e621a41c484bb0b5e12a45da41219d3e04844828c7b132a08cc1d688690b1216bc292850d198102f609c811b08ae32342f18cd10c2219c436a823f08121d2c2e38631125615d441d80bd022a19122f1c89d19a917562e68cd48273046c204861123921c741ba86890f5e07ac0f88457191a33546028c210c5a17347e4882918d232dc74f8121120231ec8ca823308560eb409c45cf914232c22e6cc8d0b93227466845c788121cbc43d45c1982a228461345b789e213e45b644578236102430891c906ea1a242ce882908ad16a664388a11979115e49584568b472fe4643815518b9157e623855f18a916762ce8c8f1132324a2cec8a10b3322cc66c457d8c0223aa08dc11b246915be23d82b6892f07bc601411b8a9e125c2be854f0ade1cec24b859903ea30ec3868b77015e07b461081f301b213f4480919519aa19242ce811b213516765bb80af0e1a42422ccc703112607d40f980d90b062df427c909a8b07160c05780ad17e1165e1828c068b072d7c0588b628adf125c2b7857c8b0307b460c457d9956224c658456f83e615bc2be81f50ade2ddc24b8c05174a24048ca83fb19aa22443b58cd11da2314a2bec1ed1841) (ReplayFast.packedGroup 6 0x1da00cc611012e3f2400c82dd189e24048ca865f00f2311200ccfc90c22006462e8c2b17ea221437e910f148a4a0a00cc611012e00646178bf9191218242658905132a169c9418c870b1205546d740198c22025c7e486e300f21e6437e802d05da00646208c370ffa22f2016c213110a00b41af8c2c8083008c026804102a33214656889d1961010602081510c2205c420291c906ea1f2c10487dd0da60e6c3cb417198ba31bc44e8c6a82a3324466b8127913a336a020c1f10082305408fcc23113a309a020c3230082157c20f811f024e30bc6478bf91926132c3168901232a283c324882f02870afc4474127872e0bb461e411f823e30bc5fc8c93016209bc304886f0371047e1cb8c3d19b2301c137807790de04e2020c0770082311c62c889d18a9010620f8041185e323c5fc8c93099618b44808905232a283c4ca8649057e223c411882d0fde32240ed8c8702aa20da020c2ed00820a1a03bc077034a107c08f8a59185e2fe464983ed04de132c1c0806b10de18b4480918f0dfa1c2c37f82110782465450789390f2a0c4418786490e8203a407382cb111e1b7c353865a823f107c1f28287086e25ac478889d0a0501de6238c29023e2fca028cc410083227461e402d991230dc4428c4e804701340208023005a017466683fb199e22447688cca805b01040118171199a00b40f48b2119960794555402d995205c4666860710da3144020804d00460fec5368c1f034a107c0288b75024a039463383f1199e18b43b5890f1226244448a88f11292280c46f8951142a2e94601889119960df463c830d0f7a09b413a8277028608f40b18cb519361eec2798a250dfa1c2415782ab0146083c094812706760ae403b802d02a2223c36f87fb0fee196a0a1cc79183e107c65f88390ffa0754161837280a3314460f841f195205c466686070082013401183fb00a2319c0e78b2119960ec40f7847b1806333c1e683cf0c5a089c0a18c79183e32fc41c865f04a6243a028cc51183e107c30383fb165a27140f78c03199e082c11f8051196a3a7c4848a0d0682364a11fc7bb00a232d2105cc1f0c5a31e418683f1034a21b465f88390cbe1ff45c2890f06da23c450187bd066627cc512826d21d505c6020804d00460fec43f82c518060d1465a87af02e210a40f4843d16ea0e3c0928c671cb60c3475d8c7882e321fc60f81f9068a1ca40b884c518cd05c61a287af058a32d412885f70bb621fc601872906463a7c0aa8901120a46544ca8ccf0f221e543cc8e7f19964c3c341817523560e2c65f87a109a9008e02081710046319c030c3f9075e34d2011c04d008205c461c8ca90046333403081e916ea082c66581e5134e0f1c2bd420b815e1c343da85e104150186666842700c22c841718cca80c330e4666870d03de300c05885e10f6a2704665402398720fb4020817119520ffc69a838f004607946678c0310de068c26589011d7631e4186841d173d008e0b8804107fe109c7658c1f034a05c4020804d07fe21cc61c83ed0646109c6548ccb049a2dd402781f9015e187c93783710dfa1c8438a8039047e31e420d830d00c2333c3f3886f0c5a1fc4011826d12ca285c4c5888f12821d0451e8c9a849b332c0d283ed084e07bc60184cb1202463c8ca8a0f032631e45cc830d199e21bc31686490fe20f0406f8b95111d05c60208171183e0934633812504b109360b88c1f18723144137804119520fb41268ccd0e1a0794601838105de09660f48b74849b30e4628826f02e2307c02081e916ea0bbc11f8c79061a106465480af07da079460180d90c123aac122423f83260102105c1e5180505c661c8c5104de010465481a5083e082c0b88c67076204945ba81ef039e11ec6018c79079a333c05884cb07e621bc3168901120e4654507895b126639fc324884106ca3334447870d057e0e020b8c1a5083e09bc0b88ccd0692300c0f78ccf16ea1dac4d5853882e30fb420f826f177a064c65a8c79061a333c43784a302e2125c5ba420b9872332c1058b211999082e6658c51083e010465483ff0416319c4968125196a2dd40e78c7905c232fc66787f10c5a18d40f78c03099624048ca8a0f04b239fc324888f0b86166c0ba80df0e820a7c71087e509d21aec33b420b98a2107c0d2819318f20e4c1868ccf0fe218b404f8a13121e253c4478649058e0daa0c9c3ff1d7501ae0588d5d099501060268c8b1c9a010403588c313c101ae0358c79008239346458ca9009a30e40c98ccf0416319c11f8d4a8417333c6a58391082209345ba82f90602300c1a7820a849b0c341c88ccf10de0f9c20881e31806068c2658301120208bc507895b196a09b43ff86751a4232fa0c9c0411c9a322c0268ccf112e33340c98c67047f04944b08b75044317642ee926a832701ac6458c39199e01047268ca9009a064c21c8c02832731e4186839110de307c20884cb060224041179195196a39fc3ff883880d70104726804d00d601347268041199e322c0c988c31a95064e6678c8b112e333461c8c1f00823934654804d199e10e460184cb1202465473f864902ea037c49d404198a2010451b411b88260e4418686a305e901067268c8b19520134020822118f2064c667886f02360bb413783e708260e44186813905ea300c4b5926f06e224c44a483388443322c3c88220846f))))) (q (q (q (ReplayFast.packedGroup 6 0x29dc04b40e38dc60ecc47b8a230ac5025e0618c8118de0c3474a85a70f7d007e30383ad0466218c43487af0b1216bc2da887d198e007c65e4051812e030c0284097803200ce4548cd88033030c66d400f8046013400c89c102a227040078c93191e00cc01fc891192100ce01980e30c221d6c9418797012e076c01f40e383ee18443ad810b04724a0c51e834f23c2139a05ec89716f5003e4e0800f006f00dc028c89d112e335a01bccd91152336a007c00f0eb628f43cb81db245d003e02880330e02184401b80bd12f622746118c0716f2140c17c8901141e18a40078c6b080a0dd48e487cb069e0822007c41706020e3c217886f064604e4398826d047625cc00740bd8c221d6c9418797012f49bc38a8371147a1b4c06b85be806f2df405782f9012e036401b908c812f0be405781e724de0dc46138715082a18ac01b854501be09fc06b875b147a16fc0e2403789e613246514033806e321465880ff006e054464281eb183218447e481f118c22ff404b8ca7017a32942da80330e220ac463a40bd9f9231846e7884918e900de0f58037185e324c60a80bd1922224464781f117f2132c48091950c92037c225875b0fca038a05ecc9303d6305430880bd03e22fe404b815c817b18440f58c151926323c0f88bf9099624044829195141e265432480df023e317405e8c890c5e076c3228c870b1205543db8836817b18b421187ef02fe0d4c4478c71190e1d04215879505ca0b9c38a8247017900de01b8c4102f6225c61f417b806e07c45f881eb181a18440288fc9012e30ac61b817b186a16d40198711056230b20bdc609188207ac606862d034a21bc2868e9f1202220c254863124d50106775922f0f3100de0f88041006e225c0f58c09184a22742658cd712024654324822101be025c071403783e201040f58611006e025c0bd8bef183a132c4808a0f1092167c6908c1282f718440bd815d8996057448040338b6a00cc149417b9f9207ac0bd84351092084a0bdcc011f922fd404a884917ed05768ca864901be038e3ad892b13a2139a04ac30d12fd00de3088041082e21bc0f5889d1846301c2818901232a39fc324817501be047c04a838f006d0256308811f18d605d40f58c230602025463e80e302fa08bc66181db1971025613f842b04764c040bd875507aa0f1c04a838c824f08248e440419816182426580b1120e23d4020411f880a0dd48e487dd0f960a5c10487970d620b9205ec3c70cd10106318875b24d61e5425486fd098500de44587308033008c0268019006e321465880ff006e30cc5b78c85189632c40ca804117fa02ac0d180d910de0bb4137889d195a3f242d38c61194a05b405e860502aa31d40dc83ad20f9010602080ff912e32ba020cb6f24de1bf42ac886f18660bb41f3826f034a03943b584a3121e465448a893112d2020c44e815d05ea31d465683250876318201bc037188e30a462c8b65015e225c62b86110082036444e8c551f92310c5f985a7125631340b688e9189101060208a3518a90106623889d18b100de01b8c2f19262dac13782ef008232441fa870d0a720e044978bf9232a079c3b58c1480832dac617863105de02bc210886f04de18443228589008203645fc860909960fcc1c0806b048a241437e899523920acc20287af18ba0ca407f819f0a7e265c64140ff97f218242958c86808330bc31882ef015e06bc48b80e5119a13cc641819f007d00de01b8041044e083a020c613041e0104386889716fa02bc29c8935125623fc4a08ca2806f00dc06c858301fe310461f8b6317e2184444e8c3d1f92169c4958c2b186a05b44748c3081ff00dc2c1841304de0bb407f811f19b630244378885060204e444e86fd071e31b466b85a71e62271c3708540823f18442c19283023e24ac09386fd148a0aca093c88525ce26345fd411f8c220bb41378413023e21bc44e8c07110a04e437e91cb18d5047e6058cd9050e22141cb86fd239631ba07fc2ed04de104c5bd8b5f16fa18443048885060221bc37e81b9239210145b3403783ce184c01b8c41187e30345b1876b24de243c37e88c713264a0c2c4889d187a4c0c49585af186a30c403f86011282143407f40378c2600dc057811f024e309493786fd25ce24ac49a88f9182d049e07280af05da184c2099283125616bc03f88d50c56243c2a2893109e64b9c6a88ca0823f184c08f9283015e049c66b8cd924de1dac37e89b2824f093437e926f024d093607280af05da4b9c44e892f126a465446788d502521c0427985ad194500de3098b7b16fa2d849378371034a1c8438a86310c8a22745bc8fc9062624ac42e884f10b22d9c01c8757017a2da41218267006e1afa105c6110541006600c820b190a08f644b8cb084170134011801903d6082a113c70d110a225c605420b847a082c11383f50e1a09bc1268c151926069420f862d03e22fe426580b107020d2448085e118ba465450787af0c921b8c1d982bf1a5d09363868885112e08fe0f88c0a847b311c44b8c58844f30bc107c8971881082e0208171991e01de4488c92808322a444b8cd88033008c0f58023009a010400c8c91187e315c65781f118122214016c6fd1b2500663088fc903e2025c00c8c851866312c60c8c61194e0bb41af807918e900667e48019182a30346138bef181e3044141826f05da) (q (ReplayFast.packedGroup 6 0x1dc0788113174a277c4808c45232a192473f865f01be05d444385af2506071440187530fbd044e07880c303e607d40f68061003e169c5b880ff138a2da42118887248e373c3fe85651a8e2d9c5b68589034103c606181f303ea01844e2801f0b4e2fcc5af8bff0ed6245450a80f101ff058c02040f197ee108c44380f102fa061c2b287410f262fea00fc0c316fa302c66d83f7003d01860fa81f300c103c65fb87fd1801024e63f87fd19890186061806101e2030c31680770126224462a8b79174a02c69bf811681272244603407796f6302462b8117121e23c41bd8bad18da052c1cf4061818631645be8c0b19b618245d289011212463c8ca8939141a302c0618cdb07ee21b40d18b7d19b20fec0f68c27083e039446a81cd110e076c65e87b310fa1bf43ca87411d7632042bf82bd18de09b4542402d801e008c0268061138200b2030c00f00460134030827b186600b40f98bfd03ea2dbc0558cb1195a03641ff861100a607b469a87af01263062030c00f0046013401681f303ea03640308c3d188201dc4488c3e80ef07cc5b18c410b060ffc308805303da34d43d78093181901860078023009a00b40f981f50b0603640308077016203c60f68c251122308a058c1f5005a07cc06c858300ee02c42658901232a192406f86310eb613a43cb8795096212f2058cc071122302203bc1f307fe184402981ed1a6a1ebc1c780b118462d845f784cb120a232c3ad92830f2e1624360825f00ed02c61ff8d350162132c48091950c92037c12740b187fe34d402987af0c2207cc5af8c0701270e3c3ad92830f2e162412f86c10226192448888cb00ef212c3f6888d1486024c8494061801e008c026802d03e607d42c180d90162018403b40b196fa0ad4219876310f20ffc69a875b0f2e097c45c8a1913ae1944849909d0127048c824407799b2336c6208c0b18de1c340588e2a805b07d40168c3318962dbc1378092805b07d403b81f3005a03c407f8143027a15e413782ef086607b448b84fb184903fe07881ed181a04e460740f18b0603c407f8c2918ae0b745f98b650e1a241c2f088f50f5e169c62692cf1282310c62483b1138d03fe211862d10de160c07f8bf116c6277c61f40ff834a09bc08f8b7b16be181c1fb870d02b617841a489010f5e2d9c1da895b06160a72078c37700a61f0c10486cf0e2a1c847e483b5027e49e42cf407780ee30cc625826f03ea2dbc049c2ef03e62ff46588093121e03c2049c3f3015623c44988653053632bc37e837680ef07d403b81f301b2024c07f814383da303207fc093086603fc09e813986ee1bf4219826f122e0fcc1c082ef0af103fe07f891702720fcc13782ef07021c342b5413d83da303a049c62d0846024c09e8c29187a2fc46168b63022e1fc44878915112223c450a8c3f06f6223c1bb8c2b0e821c5427a820a827b18b409e8093084618b42c1887307fe0ddc02986fd0e2a050c62a82dd17e631145b28901120e18243f89195141e23d4324865f111e037c3188c4f0e8213a44a184a9189213cc2604143884618b40e5858304de00040a180e505de045c839890f122634944b3869f11e224f451c908309960b24845835d17ed050e13784230c5a2de45af8b6909960fcc3f889010702465450781430c91024e316815118522fc45b18117121e23c404983e31d7505463168193027b03fc08f813998ae224462a411f822e243c4788931099614e460440ff96f622445bc407783ea00b60f98077188231645be8c0b19b60fcc386802c80ef0ddc6208c5916fa302c37e83f3005b09bc1778380803309bc20f8348801f008c026800f003200b44e0807681c705c464840bd885608ec1d682331ce5025e12d865e805b030c4e080368033008c026800f003200b201fc6d90e4a1e62016cc85018608f46574019804601340078019188e00fc03b8097182a2dac0618c9103ce2fe40568ba5120e23d405e8c83005a250205ecb6b0186324404b8c1503ce2fe45d28901141e02b464984210dc20a9c38086290f261e643a086fd111e1c3c2f0409783962dac0618c910c0e169c3ce8c93190e16242d7876b0e02243c28689930a4614840a587af0f7604f462e4077991e030c03b8c9080a31eec184403f9926030c6488607007e323c6c987250dfa1b8c082859f018632440f88bf907ee169c1cd8c8700a2038c62e8e9f0f762b9a028c3ad046626c443185890b5e1ebc3e38c890662317201fc0c3007d0066011804d001e0064028409583ce302a028c0c3023e025407f811f00a202f41798139082e1b8c0f38d930b3e041439288970186302404b83e9128e31fc07188f118da25ac76141398186225c61240ff823e014406180950396030c05e88970ed6243c478894701fe302205ec0c30179047e028811f16fa030c66d83eb184e079c00fc5a71b26167c00f8c0b197a1bf407180ad0bc21eec637411f839601440fb81cb01ff101c2d389910605007e3718d93020a1bf4392801e8033008c0268019001d025644b8c56803301440f88019012a225c0618554812b225c6c987190e4a167c37180c31812025c63f80e318da0e4404a8cc50b5e17440ed8861046a32ea04bc6e301860eb4119886910c616242d785b50f5e331465d850d061231b43bb88f6803301446c987190e4a1bf42cf86e300320fac11f801f01c6) (ReplayFast.packedGroup 6 0x24444a8b851815024632f89112386243c478817d0a92336c6048093012e06cc2ad87410146118427380f30121091655e865f232a26dc13186230c7e243c478817d034a091444a8cbd1816143441f8ba302b612dc0a58cb104a60d42027c63b04360ec41fc854908f6391c1e68851009e3c6c44a8208809f0ec41fc863b1c8e11ec1e688510a9209d410d8abd02fa013c12f9195136e107c31182450bfa225431f8b7d048e09c2122c54919b632ec0498d46829b089c5238d0f044e291c122814c830b31ec44f8c80829b2ef44ac83b108f60f340c28e8902f21f4c7ae868d0c7631cc4b08549029a016c39c92b30cd637e440f84790a2611da13ac21b14a9089e2a4806f125a3a9c136841f039e09cc65c8c7d044e3362139c89b197a0b8464041b184e2226c0d88b7884e332c427b8b7c84db308c44d8c2684c717f42ff8c0884bf197c4198b6884a71f1c3eb823c848f187425583b107f21b8c7658799020a1e5c1e683d30e461f5c3ab835110c621ac33681bb0b76138425081108327091c12988b5115e228c66c819319b5094e12381370056097c6478aad049326944c18959087632146178bf90492094a12fc89b1925096e43188650dc216ea123c24715490966373826a848f00ac31d824703f5094e60a865f18e1091e30f8961067904de123813711fa086c5194247826e00341238b8100de094640e824f847a0e6c36c87230f3109161228a46849b0bbc95c4247948e0034122c18d159108fe4fb8026847b1e543cb86cf040d04de1098137048a091c644823d049a300411f84050fa6260c1908403186d09364ac823e847b08f41228c891146389a123c245048e22d466142479912091611e800c847f22bc486423d826e2694554823d112a324a11ec9a5192104de19e8137198200340c68a31191904de481800d031a22dc09b42358c6a4b6a113c7fd0a0d088627785048427310c0448213144e086e0c683b88427022462388b7114622bc629819318ad082e0be90f880af471c986402b8056015c6218c591136082c62a41959702289a02bc02b032a311a015c02b03d2015c0ca8c5c805700ac02b821198d6226c637402b80ae00ac107cc6f113e31a2015c19500ae3174214802b07f610f41078d23068a1f0c42d8a1e8057065402b8c5d041e2ef45c0800d18c2079467d8c6516ce30ac5fa8c6309ee188c982858b005500ee131803b1ab5083e02b818398da225463741379156324202bc057026e10a41fc81e51816226c7658c06826f065402b8bf9192617944ac826081f718dc0c140ef839a480202bc1950c76015c077892d03d209844b0861b001a149c9888c890d36324c643850d087631c43fe80fb096a261c3a0846111b2061a077c1e90bca07a46494057832a03bc09b840500ae2df45b5889b08523b2c5bc4057826e101410782110c4a226c02b898302f21bf410981a1185d084e0d7863b0af5015e496800d0bfe06bc31d8c8f1d4e32b427b863f137223c402b8502842324b400685ff0c7632c46638c9309ee188c104863f137223c426580571881083e564820b0a4d04de037820f0416324a077c0ef1136227c10884050c36029c298895512c2358437e813703430bbc0d0421181de01bc107c20b0bc903be10784050c36029c298895512c21bf409b80ef081a0682107c1af0c76324c03783f90af5082e214847a8413162c65e41cd86b211441cd41c585da4ae20dcc38f05e906560ca827c836313dc65641a184de0c1a0cbc8091d51065645784330a4e228c5538c6f032725644c1818d02f231646208c0b080632c20c1c367030647743f587230d91060e30e863709560d9c91284e508ea164a0bdc72b1b2505c663c8ccf0ffa32fa035c62d10de107c13783ed099624048ca8a0f12b639fc324830b06220c3c0ba83870fda223c3a48747057e01aa0b3c3ad0dc6364c16a886282c70f14502415da0c63bc4241905682a301c40cb414d8812086c1d7843d1f6e0d1c1e787cb235e28040998b9d2415050e5ee8729068a1f2c14b8794814b029400780c7819220d2052c0a5018e10140a640e98eb61682008c7270c360acc3e18b8305ae3abc1cd80c500221e3a073c90f064e2d1a035c26f07da0e0403586490e16084407480e713d904f631a8a830175031e052814318ce322c063813d014a003c6018c790c361c9c6fe8ccb1706060c159414d92aa003a09ec0a5027a050e5c0800e827b029403c8e4c818f0294063800e814b0294664413982fa28b432f40bd817a009a052c0a5001e333c30d889912c2332a052c2b70149048e2fa85710fd5047e4788f8d0362172c50d4113a58a4ae207fc5d903c100e6205861f257a00e2078c3d5063222ea048c0f7004901de1df899906a501a61fb886d061a05343d883330f721ef41b4827700d101866e684ca809b14342c7896e807f1ff463e402d9126226466b40238fe231da00fc59d0b99003e0268023001e00b44da801f0186312c0f68c1903ea2dbc658876b04f6271463a890f140623c4316841f195e0fec0f985a717fa32943058e9f18c211ec1d88091079a0f3c443817d02cd007e03089c503ea07b406181f30b4e007c01f8bef16c230946098c1b034618245d2890101fe283c4378631110e18a4286818711061d0425487930f2e138c3ea84e8807f07d403089c503e6007c01f80c30c5a))) (q (ReplayFast.packedGroup 6 0xc1ff806910fe2d945b0800d16fa2d8c20f807f10de0fb413780e91d762da209ec003045904e60018f83026e18ec1ab8b810e4e05ac22684ed19fe1ebc3e787c3033204e409e805f1d3e1c04480919503a6037c0abc39b24d104f60018fa48273000c5dd88a317b504de00181c8824720cc072841f022503a60d2819280d3000c888404f861a106c09c40198b1613dc02b401187ca2dfa001c01100062b22008c011000600640278b81001a28ca027c06f000700440308069001a0ed40278003014e1b54074835b04d503a60348011001a013c00180a700c20ffc29883b50daa00ec35e86b70e99039e65b889f1979013e523801100c201a400686e3020a364c39183b502f600ec3cb853324f2145443a88690dfa00040278425063a159c03d404f802201a4006806102f6013c10440698032246c008801900d207a45de8d0f043630746598cc718ca31dc0d2812310de0c340f78c011d3e0fbc480895b0f2230dc13789c1189d01a600c88fc8023006431d8011049219e403488a3116a390405480691146004400c88b5001a3902034c0110c76092433c8019074201a4054c61b10e63abc2558235027901a600c8068802300442934069801a3222027c0fd07450046027800d0022147a027ca1d00330064564804f00d2109c23d80a8809b33440268cb6809f0064564804f01530064107806901520ffc75d80e900d202a4073889f18162ef400c8185197a07a46e78c2681cf01a40548d0f00d202a45de80e9003230140348185196e07a40ab40a98032291a034c0190a4d017e2c5833080bb0b1c1b9401981d2006402f80691702039c1ff81e900ba3aec13680610152226c640817f18dd039e00c805f0a92039c1fd81e900d23aec09b413f8a923a9c09f889b02a7302c1988cbc827f301c1988cb8826f0b140bc40e7809e017c03483ff1d76017c03481e91702006407480a9113631bc44d826d02fe3202054cc7d1846373409b406980de006602f801900fa013a00cc0190f22270402f80191a1e082200cc05f01d200644e281e902f6340403c89c103fe060c1f78abd14aa197c48788f1036e02a4735815312222544501817d0836068c3718d930f2e1bf43a0809719b63164034887c8033270400c40918302310200cc05f04ba0eac212822901d201e452a818300321b8c0b38d93020a1e5c3d7813f05aa1adc409886901221624198406b883e21b40d181d101ce2e1200cc1a303fe006444a8c5714fa01ac61f40198346336c620801918b1097602f8209876a1b8c6c9879700761adc104422983d2017a104ca0900761534114801323d107fe1518cb080f3302444a8c0a80bf018403c88a304ba01e4451851f01d2017c5c18a8719fe20a437e83c3078e32c46058c41110a4ba462c405f80f2228c28f80e918161e4400885ff041232c465e8c6f1882143402f407984c203a428f81ff17062fe46428a87185e324c43781a318ba20a41e383e30786132c48092e9188e1084137895b061a01e463841ff8a3e03a42a4863b0d361e440ff861b0e4e0acc3d78bf918ba0cc464341ff8a9218ec34d8a8f0c4632145fc8c9318ba321c2d18271034621bc28681e392022414441899505d1017e0aa805f13c90146286805081d307bc0744101a54e3082074c52703de09cc30f834301d2078c0278101114609f462c8c4118de0bb41af8079190104061398c931136040464741e383c607fa139c1ef0a3d03a62a4827301d203f43ad84e70f2e1b94039427383de149a06dc0db196109c66438bf913ca30ba015c04f00563042131c3ef066d097e22382a6820f041c0074249867a255a0ccc4150331091e1ff8d34846b03dc11a424591a6003a027c323009d089e0d48a74843b18d42ca421387d20e72105c26f094506ce0a58b8483632a0c2c941998846107c6c34193861a169432f418da34e08c44d641438c36213c16b83bd05650186191806081ff1bf4000807a81e312ac93540b98a5a01ea030c04f00c2037405c85270286147a05cc07d017201ba011ccc30046331a05ccce3084e100413c88730171037610e806181fe03c400680dd0646013c0c6807d0a3e256421d81ff143a09244518cb1188232040308c0a831b03c400680dd00de09f44968179039e09820bcca330c7616f4753826d10320664139803f041631f20a6c209198d03c60a6818d01e103fe07f8a468247108c20d8c8081ff2b24191804f0a4e10147eb40f987e638e47c640f581ea154206ec0dd125a048c078c323009e01f428f405780ae0b4a06ec1230646013c21780ff01f207a40c9851f080a05e439080f1076603720c9c1e90a4d03fe0918323009e10bc23d80ff12b2147a07fc1230646013c217847b025903764ac80dd01fe25820b0c48122c1048e091892d00dd048e13e8261039e07a4091814d007e152440c8ea70c7616f40d8916a829b2b244d2806e807f4a5401f8cd8826f140c6564107820e27745b7412394660c8c027812312420032091c123001a23ba091c8ef159a0c8c027810b0c3621cc31b8323009e10bc0d48d370956048a079cc071136302a027c137042600ac0c983f9044e275402740919976225465e404f844e053410d8275083e0ec41fc804f03de11ec1e683cf012216242c889450dc21e4c3eb886a81232af4131817d0a92066431182450fb2058474383510296) (q (ReplayFast.packedGroup 6 0x84624985be82bb0574778848f090a456a107cc9118ba1eec643420988ea11c42df41ff8ad2124c88941e389ba3a0a008c391061a098c302822f051200420efc50f0a2e05ba0eac6110fc1074e39a800e83a3036c44980e8839316e44b841b7895618c44d1823109d106be6db84a4834b3ddc4de89a2834319746a74113883e039408988d481eb06ac07a8103002606520ccc4b9001d0656005934901670f6c1e480010dfa0aac05941939702003a0c2c1af137d060e1fd894a83031a14152417f86fe1d943ba878722f905e6065889101d105de43984050cfa10b431981a91f92184418a866b0cca1bcc37c88151ec239ec5da83a5070d05c6072841f260a21541264003800605c2052c003014905a6001883882cf000c14a414d8006307a09fc003187104f60018c508273000c65a4137800637aa096c0031a3d04960018d188247000c64541218006319a083c0031b3d04060018cbe81e7000c63c40e98006333a073c003199103760018c0281b7000c66640cb8006332a064c003193502be0018b7480ff0fcc0bb407981fa07da037c07f00f201ba054c87510ee009a007c003001d027e1e1927681230a2c146828f2109017e26b84dc809f1ff420f80e9009e025a02ec09f00be174c4a7805c81130324252407f80fe022445688971ca1022670088931c1101fe7278e551142381a03cc8a9114a2244702406f80de226444e8e0280df382c4598e5280cb18c42fa40618006049202fc1a507e221b418685a50e25015e072841f034a0fc4436817d061a1ff438981d5121e244c48887bd127a254416186468097000c025403189564c8a015c115071100660548200801b04845bb82f91875000e03080031146006463740038032317400180dd001a0064107400d80c2019402f8b81003201bc5de803118220034630802b18c6022463284f7118607942c58c2b00ae2fd2037c01904210196030805f17020064018800d18de3184632889b084613dc2fd8c6b177a318c2c586d702fa343c62d405f80c200640c140318032000c5b34019803200c42934045875a103a018c04500be01e403780190006019405780db0bf200c405381e512360224083810100fe162c065863f0c9a26dc1d591950cbe0612022c06500be01e41ff806f015e079476880cb008a01fe2fc80190006003408381010122246a022c06500de01e41ff8ed101960bbc02f81e5076a02bc2fc926f06e21a245de80190e360114280889f184e048c275874108ca10fc0a6404599aa30843b592c50089017e037807907fe3b4431d80031556019400c807f015e036c06581a10dfa2e2429887af001a017c48d40cb8032032a06dc01904a902be0378079177a0064073407f8032301444f8c0a80cb0064001806480f30064523406f80322b22022c0e508420fb4177826f09460c2c1868c7b059210941198e128033006403780db008a0a04461807e808b036c0378019000601e41ab926f001a1bf438a81670502022418993030eb203cc45182f9196232f40a684f7015e08840228ca31cee04a2079c7590c76321464380af0442320c5d88b9a80f301e406dc06f0032091c1da806f01b60794937871506e21a245c0800d003212740bc87c908860a5c27a40db80de2e0406d85fb027a13dc0068089003203cc1bd88f1137218fc26484ce8113188c3128cc680df147c00c80030c7601bc76883c707fa0222056c3ab13aa0b441be4089934e07e2034c92103f100660018069069600644518089068a1ca41a187af24de185c605805f1979006600180690696006404483450e520d0c3d7926f0c2e2fe402f8c868123162c27540698122228c0348c5880230e44008409180d200646234069803201a403fcc2f11463102034c07f00d2006409b800305de09bc04888a301124c0c1ab926f14ae003465886fd0e02053427b80af0c460aa474b409184de04dc17783ed00fe01a400c808926060d5c9378de3001a321437e93111e4a13dc05782ac8113006428f407f803201e6001812c80d3006414040399b8e142200cc00300d200e400c82c510fe0d141a587af17e6017c6264019807201a409c8137000600641b8926f0f5e1bf4390871500f22ef418987c3001a30a462c8c4b189a01fc057862509ee088418f8c49029607940b4887107362e6a00cc03900d204e409b8079177a00345f98c2918b2312c6268c4f0c4a006203cc089007301a401c82c510fe0d1439487af046e000c09f834a807301a41ff8ebb027204dc191809103ca00e41dd800d00f102461ff8ebb000618ec06c800d1c8e0ed407980db03460fbc2c1837b1202024461e889b1881024640c82ef04de3aac84b8ea1007e31da03cc0db04da13dc2fd81df1ba213aa034ca27027204dc001806903ca127403c803103fe01bc1228a5509ee0ed437184eb0b1221a44d88977153901e60f281ff14aa077c0484069827204dc0018069085207fc03c806f09ee02b446080d901220bbc846413982fe034409c417f82720ff45c08ebb00de0c8c1044139970201e40ca8139026e000c31d8aab17021b8c0488eb50341013e161804e82732e040374137826e04e40bf8167000604f45de800d16fa2dc45b9886f0c4a162c28681e516e20c8c34c8b5f000a068c0f18e6a82ff04dc001863b06ae2e0410041398272059e0018b6b11462df209cc139026e) (ReplayFast.packedGroup 6 0x3a40f98c0b19b60504136802e813f054c5be82f701d207cc60583f3015609d466d837703da1bf4613899f117e027a13ac26f0c161c1407c415383ea03a208bc7af03fa035c0a940b5998e099c613862b01d207cc605800f014e09c466d8b7d184e1d8c074800f18b2045c48788f102b602d405184b919b212940db8efb007d09ce3af91d90ee509c600780a7016a4734326426d801e03a430780b512563362133c1ed01d1054e0a98c6e84c7003c11b861b097224ac2da829103ed08de0078377177a0ffc0f681f303ea3b44053861b02ba24ac12681b681c7079411b816c806f00dc071417f8206011c0bf877284c32f64135425fa0da45c410f916284bb41948b7822122b900fe2da85b922fd008e01f802284b306bc24989a284ab1a547bb864a813312b404c84d2849b36d44c0423f846e048211cc5ad08da442a118c5b9042d022639580888307091c0c1811e805f13fc017422f891600ba113c58d005d0886243802e843f1204017421d88fe00ba10dc48f005d084e246802e83231224017417782ee0642089c2ef022500e61ab8038811f0ed4047420d81521612040c081054107560ea819084033f240c841df85f2084a0ecc0a90cd9023e0478258816b226405a41d38306039a032c28506b601920e8c1ef046d06fe13c83fb084e0f820dec1ab008d05fe28c8574812305fc3b280910eca1db43bc914a80bf190c02f41bb8d5e06c602f8478834b1aac308877d0c8216cc374878d0566110429786f4831b06342ba91a6818f031c0074191814a08da040c0810c2208da0c5c68b24b1060e3b1804b015e02940e840f18c6203c20b9c723040e02a4421416f82de2fb45f4889d178505be0b78beb112e2f020b7c89111522f120b5c6e31572364a05fc4a7017e00ba064c18108b900be0c1802f1905027e1f980ab260a267c2e2846b125d00be04f8c5f194606c45b6818b17f605ac74f8c97001e03240178c9d170232840ad8653014630c4448872b193e2474493402f805e2ef40b9409f836205bc0b5809f03162fec0078c9716da029c12b8c30813f05bc65081911946062c5fd816b02b6028c0078c9716da095c6188893193a11ec395809e82df062c5fd816b02de052c5d1892d194105be064860d125a06443ec85b50d5101c602387eb00e206520b5cca3019205bc308816b12c2327c44c800f170232720b5c16b18bd05be0b78191834a32820b7c16b1202465462f80c903da305c0d88b6d19461dac03e8c4882d705ac0b78c9d1942224c651416f82de24048ca80c903da305c651864901be03241ff800f0bd2131c35a89a282df05ac6518173193905ae0b781910192328c448816a836307d4064416f832203241918905132a05bc0d8818b17f6182c64b8c990f76143429441b18192074c0c881a5993e22446514191832632820c5c0c903e6320c0c1c183194505ae2d38c9e8073030c39385f302d618443188038830b06bc91281a5098d060e4508c9d0306057444e8c9e8307225c65041739132327a0b7c1f30e2d05867ce89a282bb003c0ae872702c21e3a0b2cb811215058e4aa800e8057058c01541618d9e1b640ae816b12aa1f0c1e3823e82bf03740908155027105760ae816b001d05763e187cf073503ee9378b89221e03ea0abcbd91c51052674f91b70c05047e073811f01b6003c0a4835701b905260078b810309047e12280da81f7029410040eb876a00d40fc40cd83460f94055811e817f057410d81610442416205ac8a519b502468a387672291020630880a480cb024473140478c1e12ac032403587fa34d200ec87300dd00660078081003a006431b81a90956187401a85f5008e14540c18924806b006430e84ab010200d431b85ed10ea47ac05f80cd041a0e6407d404781021d5c3a980190c3a12ac31b81a9150617d428a802708aa03ea01ac0eb008e0f4c1178035145600640078637035212ac30e81b1016903ae00e824904be012a040c04b0491011e023822f006a3644515801d00320924087863703524a7c0b781df063608e40dd81bf037a02042d88d8901d617d42f5867b043a136415d880b10a6201c025832b0f1d03ae00481490b0e203c42b885301d6099a0a4c4730152279c0074081845e077c01a929f003a29bc41282270152279c9184035803a006431b81a90a1e18642d5816502be06ec1b38035063612cc4e192d4806b05940af83670376143c1e781d925aa14d40b9401d801e00640f281a9006a007404088730cf100d62558acb0cf1007600c81e5052219e200cc00f0492012c490801d027a052401a8019032208bc0ab816d10f204e43dd80dd02aa43746c9873e82af092408781570c6e06a40c1851500f5055e31b887502ae060e3918a99040d055e43a85df244a010c95881570d0a1e6201ac637035200d40e6920108e61144054414984920bbc09f801d849a10a411781a90e56152c684803503160dbc0b6801d0a2e05240c14191845e04820c1c3fb1a1a060c10f8a9a8317062c0c84019849208c400780db01ce2e0400c424d937e092612280db015e07a4123c123112e03a2122c0a5015d08be11b81e9024603a444b822e846f0184057423591322dda119c72d107908c63b1804a845f029406d422d8c6216bc4b842299c7e076c7194221843611fc834421b82ba0584244847d20b50586246848b02c1)))) (q (q (ReplayFast.packedGroup 6 0x4c146298901232a283c32480df1346131c11c84b908e61d743a085af111e3344019882b10e6014c0408a890efe31a40aa8f14811b07b4073408983b6039a028c00d001e029c307854307f600cc31884ab125612e42da8051076a10f41e78e9913960214041d2a908b9014600780a7006600342f8854280670034016813b1122334a006c0990106023406f808916fa03a40198c270c66027c649800f00a2336c0ae81e70392029c60583ad012a310400689750c0a32f42da819719fe1f44432880d046501460518c6f013203a40198c270c66003c39a82170bae079c6638589197a014460540a3813200cc6138083085a023404480e90c66027c649800f03ce08041d38cdb115a335410b81d7123e0b54427818f035d026604f8cd9006e02340198c270132042c62c4099813e324c0448b7d0066309c07481e71816003c17988b3014e335462089a501ee31bc17a80cd12d502560448b7d01d2003c017803919a9020e0468033184e042c640808d01be02245be809f1926316404c809519aa00bc0518c0b0106310404f8c93001e22b40538cda8107068c17980ab038204a42e588cf0105028e0198c2703ce03a204ac033184e03a404a80c119b621b462c8c81011a037c0448b7d013e324c00781a301460e5466c817b1882194c8c78082818303a400780890071026604f8c9301122df40748033184e18cc00780990462336406880c3134a0d5c620819f18de302c0ef8cbc8133039466a408d813e324c0788cd50a8e03a40078109019e0e3c0198c270c66027c6498873039233641ca8397190231bc2168219062a101412081e10312023404c89f50181023618a811d04760674743808d13de466204cc033184e027c64980cf0212003c0748633039233641ca8c81085a21cc1cb8c6f062a06a420283e1043203c43078177036e0262084c0f119aa02240748033184e027c64981e7021208644568cdb001e183c053879b036e0612084c09f192603c466a80cf190229dc1ca8cd90402151a078c0cf071e03a40198c270c66003c07b8cdb01e2042439a82170bae079c6638589197a302c0288c6f022607841e683c302ad044e0748033184e18cc0078109042e03c4067838f0352183c0898811038e14244314113801e268c074410981e2033c074800f071e00cc6138633013e324c66c8395072e3204637842d04320c540b081e081e3033c07b80e9001e00cc61386330462034604f8036819f03a40198c2703ce302c0678cd50147027c64983e901122df40198c2701d2003c01c892119b6316420982f3086e25ac478865302b6310405186c2819f003c074860f0066309c068809f1926033c3cd40d18ec600cc61380e90c6606a4007860f0c8a47743f581b7094a4aa435a8493008602a44e6845c811300cc61381eb01d100ce00780331882029c66d800f01d2027c0e580331882022466a88ad1925022604480d103ed00ce04f8c9301e2336c01988ad19a900ce01980f1013e00dc2d380e8806703c466d809f192622a466c803313823162019c09f0066003c07480f119b6324c5be88a919b21cd438081130e82167a019c0f119b6027c6498033197a03a4007860f0b3e364c37181f10dde1bf43918c0b000205246378253076618c4255875703b2218a07bc09f1926003c0ae89a519b20e5c63740f181ee3164074800f0212335407880388213027c64980e9021208b42cc410981ee3164074800f095618c40848b7d01fa13a43ae875f198e04bc08b80d702820d6428883d707920f6c23188290d3a20620a0c4510ae904be07b8c5901d2003c255863102122df407e84e90ebe027c64982fb07ce105448088f1232a25ac32a865f086e05d464088b3071e10ac05a8cd9063a08ca08bc00f01d207c46058cbd0c0a12ac318809f19260f9c3078e9f1e7e06d463780a3029607f4202831706aa092c5ec4109813e324c07481cb021e042207bc09f1926072c074800f01ee00e466a810984c6166207bc0e9001e03dc39380b481ef003c2558cd501d20ad4439860f097202d437e871b036e000407b812f008e14b407289cb17b2005c0f18773000e2f7c03140e5801e03a404f8c930c1e033e4958598816b12e4255863110e6183c25291c90566031409783c90a6e12443f540b181624c1204fc0e903e6003c04f80b319aa09c400780e903e6027c0598cd5188212e40fa8b7d05fa02d41bb825919b600bc382913e816b003c07481f3013e02cc66a84b90b12033c3af875d016a16b41368cc7022e014a05ac6fd019e000400780e903e6027c0598cd5188218c40fa8b7d05fa302c05584b90956183c017908d1f3e02d47bb8360819f3104074800f095618c4274877303e6027c0598cd503ea2df417e84b9016a00bc3b887830932452205ac09f01ea037c00780e903e602cc66a81f516fa0bf460580ab097207040a08f9f0c0a336c0238cbd0a5e014a059c6310c1e03c44da8ba90eb64a0c4e7810901ea06bc3cb92010e4611a40dd409f81d2003c0f98c0b18b2054c5be809f19aa00e40f68cdb184e182c0138c4104de02ac1778171086203e2013c60f250618c41fd872b274a33bc25287530eae1a1424f80cf004e11741ac83d10aa602ca04fcc5902a62df400780e90c1e1d8c17b809f1882029c05a8267184e039413a80a3094a279c0db8efb01d209b40ed845c84eb) (q (ReplayFast.packedGroup 6 0xea00cc0190005009e3b18247023d007e00f800c80471b8c4ea83cb07920f144e2815d084a203c31a8d93070e365c43481050ac2001603d873c8007003c002800307f6074c4aa872b01b6364c0bc4003800a008c0f4814d004e003421181010c56029406d800f03de03740e9800302420fe423d83b1039e094c1e6816903660d42001c005027e008c01381d3138204f413781e9029a003421181010c5607bc06e83f3014a036c0b3802b01e605a4001830d00b900ae19181d3138204f4006800f03de03740f4814d014a036c0b38425075600ac099816a80570c8c137842310da182c1f9802b02ea39fc0358b85121e019450187bd0dfa0cb443e402b863a093a013c005004602940bc80da8047001400780230196009c0164023800a074c0118005001e0114015814d0c720d640e6823c805704040e581f903960df4079813f177a036c1fa800d10de0744090830d12fe013c1c780350279008e00280af027e040409c802303ca0ff40a6802b005a27540798169000601840ae80db001a108c0578121005e04f41778056805f14341b18227042900b600281d28057001406581d3001e009e5c080e91122036a011c005027202bc08080dd0156008c0658077047d008e002813901ba181405780ab0096008c1b19239027a1bf413782ef01f1008e00280af0096040400686290272003c2dd8227004601a409e4023815e04e406e860505de02c40a6842901c611ec0af90d8800b003c30781f30c620014493892b03ea008c0f68027049a268c26389bd00263ddc4e54027801e07cc05980268043008400b80d2804f0044002800d046e003c31881f5110e18a40f980230c1e24ac0c281ed124e224c0158c25181230fc65d82fd005e108c05582570a8a241c06f88df1346131c09580730c9e37ec03a8264800b003c00284b9004e003c0fa81f30046183c0028697030a0134019863100590136333865d03420e6c4d484c6805b081c0228358804f14ec0294005800a008c0f681f503e60034007802d113222440088165110e2dec6128c0918ae30fc0138cba805b330c6118c0716f2315465c8c3d004f18a430280b08047003c0f681f5004e0142002c00f03da07d40f980b3001a004400288991986308c0be895f18f90016008802d001e12e431881f30c1e12ac026805306ee1c6c39680231346131c0db86b50aea035c04092450b7e05b477b8f351d9a126c00281191cc9008e00783770e5a014c43984b90c6212ac01181ab002e349429b821102fd008e00783770e5a0ffc02988730972183c026853b0b7e124c224877302061a9496482250fce146c0a7804700463d12026c00f03a6183c0268873046e014c31884ab097214ec2df8bb5092606ac26d89a2809b074c0fa81f3001e017c4b184db009a05140d781bd0d1621dc39b405f83a6003c31881f503da07cc30789a3098e054435a81ab028a011c37a80a90ec2279c12a804d801e109c13c804d04e61c7a026c1f5001e18c40f6804d008e05140a884db0fd5013631885ef0356136c03840459e7217ca015c02b16f2003411b889316f500ae44c800c8023039c00786310c1e12e4015801100f2011420583710d4a017a022c00f01ce00ac008860f0c6212e403c8045014e30ec006886f00fe323460281a3009a22746298cd10402050c634811b18f501e6439853105660f2420289cd109e1e8477040458e5a1c6c25586310c1e268c26380ed07921a92015c00d00fe150a008c00f01ce12e430780a7002249bc25280b505661a3c29d804304b21172008c00f014e30ec43980e709720034437863100fe3234307871b0e5a00ac1b8917703aa30141e48c69034600448ee8773009a01b4629811b113a31ec668892b03760112008c02b06e230140d181d518d2039c8bb83c907860f14007871b014e30ec25c807f191a003420b886f0e82004406f804d18a62f7c176811b257231ec49e838512da06e2026c10b00f10046007872d0e3621cc03f8c8d001a105c43780e7095618c430789a3036e198c7d086b5196e3304008804d017a31ea015c00f0e5a1bf407384ab0c62183c015805f0112268c36480012489022602f8881001e1bf4053887301ce12e404e80890002011a044c07f191a003407385ef0a5e1e8c1f081470a3616bc2e4405f801e1cb443980e7097212ac318807f0c1e47743b9806d011a011c922805f046611bc044408d8352069c2a881f68113039c00784b90a5e0812015c00f0e5a029c61d887301ce12e42c4800d095618c430783d1008e491429b850b24e608cc0c680df03ba30843248913127a02243b984610aba11bc0398cc10b7e155c0158c7a8113037c03f8c8d001a105c3a082df038a314a03fc0e7001e12e40738641011a308403f8cc101ce07cc602800f01121a5c1188cb7009a33441708c69039e31ea044c08d1842039c00781f516ee07cc0288c3b001a108c03f8cc1180a183c0c286fd0112334c1a686530066314c48089090b6a109c8ca8a0d196e19fc73f865f0c06037c0ba8c7b18d2268c1d5807317210226073807f046e4d0c029407f801a039c0f98c05001e07d4046808916ee0144610814b187601fc48091950ed6192462980df1346131c25c84730eba076c2d7816d010200ca044c089196e003407381f3180a1814007860f03ea2ddc0468c2100a218b42118c3b0162) (ReplayFast.packedGroup 6 0x134494403b92aa1c9c1e48795014e1e62016c0070a2a14442df40298cd6035c2b983c50cd1008603180ee802f003c03c8007800e215c035805f10be0084029803b005a005c0ae885d0096016410e802920b9016601080170076001c025885f00d6017c0298857005a057442e906d0053001c034806b0051012e003885700d6017c42f8053005a057442e80690426097c014c003001a0ecc1d68029041d00ee035805f000e217c010806900b245fc00989bd0f2d005e003885f00421e6402f800710be005c035802100a6003442b802d111a0974034800317b205748bf80130076099405b80971f9615da00bc00f00220034034800300d6017c003885f0042014c42b846100b245fc00b80131d0626f403f804b01be023433d888d010d0166010800710be1e62029c18b0f3100ee00380690165008603480bf001e004400080690006001c42e805f00d621cc08a807501f60dc41e481f70042011c048851b013a199c964806d011d00a644b8092800f003c014805f000e00f402c4007800e017c0358260800f017c0358f29008600ec371809100a6001c03b403b80d6017c0388029261601cc05c8f29008600fc047807712f203f4355803b0ec102e6794804303ee0a44257808f0c9e01da039c089005302e4014806b00be01cc014806900d6017c22c8011131e11e44de86670cba01fc102844f0cf61b7443140b980d201ac02f845900e202e44de808d00fd02e602f806b005201ce009932f1e52218a014c06900d6017c22c8073038e07fc35c801308ba45fc330802901723f1440f402987b20f4c014407180d2000a02dc07100ca016a002c7990f2e04140c086b701520012016c02d22e641bc10f9164813714b403085f513d6026a062c08f245d019e0338a891379030e11580008183010c4ff89eb1e5102fe001854e817b14b402340b980ee011c021845d0cc21974510851a805b00b482f821322bd025e01b83ad012e225c61280b91989025e60a8c89012e31c205cc09718fd027e05c8897113a027a05cce35115238da05bc26504d60eb437b40b58d56008a059c3ad033502c60c0845a815f018c02d406d80da06c202cc059011100be07d806e803300bc00c402180420062056c24d003102ae05a8018814f069400c403980720062052c8fb0031011e0238018814706bc00c409f8452006204ec1b7003102664b88018812b038400c40918f360062047c773003102264d180188103076c00c407f898e006203ec217003101e625c801880ef129400c4075a2f60062038c62f003101ae2da801880d316bc00c40658b5a0062031c63100310186306801880bf16e400c405d83da006202dc6450031013e3218018809b184400c40118c1e0062000c0010021012602d80c7108d00fe32080188003006400780010ee600fc24984b8807f00640078001098e013c3b9806d0aa2014404887630972006400784ab0c62183c01f80490b5e007426e4049809201cc031400180320004007876303ea02d42a740018032013c007860f0dfa000402e89e700be04d402884df017e01342dc859c809b0064007805d0dfa000430789e700be013c09a84df017e080c02886310ec600fc0248fcb256500fe00c803f003a013202fc01900be04c44d1405f8d6a083202ec4d1001d013e00c8199009e003c3b18019095603f426392710d56126401185af0b6a11e40098f28809f00640078763009e1aac02b89230b7216d400384a5018a3ca202bc1990031013e00c800f0972013c007876300a700643b984c70d5e1f542d7802280a307d400c404f801e006424a8772809b02e48bf404b803212ac318860f009a012c028902122e6408c117804f22f1014600c84ab0c62183c10d8213200a45ac803804f89ba27347c4404b80320134833906f1d223a4c0c88047009641ac29685af1f11013600c84ab0c1e005c229804d20ce41bc7488e930322011c0f1906a809b0064255860f009a40848b99023008e08bc0f19178809b0064255860f0436084c802916b200e078c023404b803212ac318860f1d223a4c83589cd232500ee00c86310462175c3c68f4d094900b610e822120cd00ae0288018804f07cc00c40238d0a1ba200cc1d3003210cc0c140198306012c01583b30ec6008c08f804d0dc6006405781ef07f201f423d80dd0a9a1e5c08283cd0e821f5c43183510fbe052c5d188f11426243c013816901d239fc0928187025900ae3b1811f009a1bf402586e3003202bc0c183b503de03741fb860b0056218c43487af10fa282c8c78ba302be16ac001402b80961b8c3cb804d0d6600ac103800e8057012c4038002804700ec011812300960eb402686e3138a00ac00740238076013c02583ad009a1bf43718019015e009c1228661032e014c21289c500460c7401686951ab6023a029c0dd0032091464881370292041a01dc04b0076014c027802707f207ea029c31500960eb4371879707361f5c111404f803202bc0f78122809b364c025c76302f2047a01dc3a710121f1c40e819704b500d63e6839a804f092400cc035029a0064013804a806b072c007804b021e03a401a80db02f2225c0918003015a03cc01d813d04a204841f8830d009a082c09f404d8096043c562403b821e03aa01ac1cb001e012c0878158804b06b40d58024805f1844093402d8b7602da015c2070486))) (q (ReplayFast.packedGroup 5 0x12ac0088a83020603d402384dd0a2a023c22a857480130024035800b0456000c032805b08da002c3728a9f0075002e00c80810036002c00b800d1976224465c40198006006200dc1930033006c3cc80190e4e041402b804b00ea26bc03440198032015c002800b0052008401140298a92020401440218042003a00dc6d30db602a400c8057000a01cc007401980c6000402b804f005e07dc002800b006a1b6c369881108d201b40f083c30032008c2a48163005100660008057009e00d436d8469000a1b4c036802f03ee005c040898f00aa006c009801902de00b406a8110806b00040318057009e00bc0fb8005002e1e5c3cc86b509be47840f083d3085a10bc024803f1eb609941348a890d1a0edc01a8022805b018c0e691dc8053005c04f802d1bd900660318099004621cc026801711b601b40f08a1107862064014801880170004031800b0da614749178f291e9a00440098039007a11e42559225008a05ca01ec0630002002c28e922f1e5200e436986db015201f402280728017002c28e806300021b1c19f803d24a61faa005c79700c614740288799008201f40318023009e2f648bf8eeb0026002c7e5817280a312ac00740498936019a003c007041100c600880308053199c014403f800e4aea01dc06123fd00e63958d08805f018c013800f00a60d5c01b402d9be222446f74023800e16fa004c0010072003a002c1c30003003c03880050e4e0002002c0c3001e000402b80050046018c3cb81810f3200b407f40058046018c02b80070bda21cc1ef800907ba0144037803b000a0992011c057000e1a14011803f0da602a4028800f00be02ac01b402380ae001c52f80b5018a014402b853b0a5a00fc0038023003a00bc07f80488077000403b808b019201c401d800080ef128402b40758a76119a039c007011e011c05a802d805a0e6a01dc01700ae00ec007407180a201ae00b8036803f001c00f4069a3f209941358797030202c493c875b00262afc1bc91ac80bf081c01680fe80b300ac0fb400b8356002c05d819480a7001c03e402b801e1344255805d004e014403180a300860164042805d00a2009c051804300b245042a5805307ae0fec0218079000e00ac342849f1e524cbc05a80811d7627241cd402b8f320174028802a80a7014401380a300860164031804700d2017c96480530f3101a6021802700a2029404d80c10f32020a02fc04700ba014401380a3008601646928011088a016c28d405981ea152c08181bf028e011a029c06300a6127c03e405380ba009c02880d919f2351402980a1012a2a3432686c50ea20ea40df4053804e03644da8d448097) (q (ReplayFast.packedGroup 3 0x1400b8001001e00a4255801100ca21cc399872d031645fc2688291002a004c003801b1f42137428a808f0aea008c02e8008800f06a4006800b0031000602b804f0002001400e800f095648940448fa10086001c012401d802e21cc0144001802e00042f683df0039000602b804f002e007c00784ab244a008402183670001007e013926f006d0076007801100624894015801c800b020400b800f00f2000c00e80050179000600080588013002400f402d801202fa014c0090065008e00080ac803b002400e402180c62a0a00dc06300f5003616d800c80330004086400d801a000400b8b790002002411a400b80c6) (ReplayFast.packedGroup 0 0x1000600140268009015d0016016800180ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42963 : (runProg 6 (evenMask 217) (s42963,get4 s42963 0) p42963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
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
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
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
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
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
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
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
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [12] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [12] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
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
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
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
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h88 h98 h103 h104 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s42963 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3022,(R Z6618 u104 104),(R u1 Z3 1)⟩,⟨(R u80 (R Z829 u76 76) 80),Z3868,(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u93 Z1531 93),(R (R Z4915 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2334 45),Z5747,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3202,Z6913,(R (R Z166 u12 12) u20 20)⟩,⟨(R u93 Z1083 93),(R (R Z4115 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,(R (R (R Z5001 u12 12) u76 76) u127 127),Z1825,Z1825⟩,⟨(R u113 Z2549 113),Z6004,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3451,Z7499,(R u103 Z341 103)⟩,⟨(R Z1222 u20 20),Z4462,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2050,Z5163,Z2050,Z2050⟩,⟨Z2747,Z6184,Z2747,Z2747⟩⟩,⟨⟨(R Z534 u12 12),Z3671,Z7844,(R Z534 u12 12)⟩,⟨Z1406,Z4757,Z1406,Z1406⟩,⟨Z2238,Z5536,Z2238,Z2238⟩,⟨Z2856,Z6424,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3052,Z6666,(R u65 Z28 65)⟩,⟨(R u84 Z923 84),Z3983,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1568 29),(R (R Z4933 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2381,Z5800,Z2381,Z2381⟩⟩,⟨⟨Z244,(R u64 Z3273 64),Z7029,Z244⟩,⟨Z1128,(R Z4187 u127 127),Z1128,Z1128⟩,⟨(R u98 Z1859 98),(R (R Z5019 u12 12) u76 76),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u49 Z2587 49),Z6046,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z369,Z3495,(R (R Z7570 u88 88) u104 104),Z369⟩,⟨Z1304,Z4574,Z1304,Z1304⟩,⟨(R Z2157 u34 34),Z5303,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2771,Z6228,Z2771,Z2771⟩⟩,⟨⟨Z618,Z3724,Z618,Z618⟩,⟨(R (R Z1439 u12 12) u20 20),Z4809,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R Z2266 u12 12),Z5604,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u113 Z2921 113),(R Z6466 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3068,Z6713,(R u65 Z67 65)⟩,⟨(R u84 Z970 84),(R Z4047 u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z4965 u12 12) u76 76) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2468 80),(R Z5861 u127 127),(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z283,Z3320,Z7165,Z283⟩,⟨Z1160,Z4246,Z1160,Z1160⟩,⟨Z1948,(R (R Z5043 u12 12) u76 76),Z1948,Z1948⟩,⟨Z2628,Z6084,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z441 65),Z3545,(R (R Z7663 u88 88) u104 104),(R u65 Z441 65)⟩,⟨Z1341,Z4682,Z1341,Z1341⟩,⟨(R u98 Z2179 98),(R Z5463 u127 127),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2787,Z6280,Z2787,Z2787⟩⟩,⟨⟨(R u80 Z711 80),Z3767,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1483 29),Z4856,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2293 u76 76),Z5669,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2970,Z6506,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3099 u128 128),(R Z6856 u104 104),(R u65 Z115 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z4082 u12 12) u76 76),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1765,(R (R Z4982 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u113 Z2508 113),Z5960,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z302,Z3375,Z7276,Z302⟩,⟨(R Z1195 u88 88),(R Z4366 u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2023 103),Z5096,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2671,(R Z6138 u104 104),Z2671,Z2671⟩⟩,⟨⟨Z495,Z3594,Z7776,Z495⟩,⟨Z1370,(R (R Z4734 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2219,Z5503,Z2219,Z2219⟩,⟨(R Z2835 u127 127),Z6382,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z776,Z3825,Z776,Z776⟩,⟨(R u93 Z1499 93),(R Z4897 u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),(R Z5716 u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2993,Z6580,Z2993,Z2993⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3029,Z6630,(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3877,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1535 93),(R (R Z4919 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2338 45),(R Z5751 u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u84 Z177 84),(R Z3208 u128 128),Z6956,(R u84 Z177 84)⟩,⟨Z1101,Z4123,Z1101,Z1101⟩,⟨Z1835,(R (R Z5006 u12 12) u76 76),Z1835,Z1835⟩,⟨(R u113 Z2553 113),Z6014,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3456,(R Z7509 u88 88),(R u103 Z345 103)⟩,⟨(R Z1227 u20 20),Z4498,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2056,Z5183,Z2056,Z2056⟩,⟨Z2751,Z6192,Z2751,Z2751⟩⟩,⟨⟨Z550,Z3677,Z550,Z550⟩,⟨Z1410,Z4765,Z1410,Z1410⟩,⟨Z2242,Z5548,Z2242,Z2242⟩,⟨(R u64 Z2860 64),Z6434,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩,⟨⟨⟨Z35,Z3056,Z6678,Z35⟩,⟨Z934,Z3997,Z934,Z934⟩,⟨(R u93 Z1582 93),(R (R Z4952 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2394 45),Z5807,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z256,(R u64 Z3277 64),Z7057,Z256⟩,⟨(R Z1142 u88 88),Z4206,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1871,(R (R Z5024 u12 12) u76 76),Z1871,Z1871⟩,⟨(R u49 Z2591 49),(R Z6054 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3503,(R Z7605 u104 104),(R Z377 u16 16)⟩,⟨Z1315,(R Z4587 u127 127),Z1315,Z1315⟩,⟨(R Z2161 u34 34),(R Z5311 u127 127),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2775,(R Z6246 u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3732,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u84 Z1444 84),Z4815,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2270,Z5613,Z2270,Z2270⟩,⟨(R u113 Z2934 113),(R Z6474 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3072,Z6727,(R u98 (R u65 Z71 65) 98)⟩,⟨Z981,(R (R Z4055 u12 12) u76 76),Z981,Z981⟩,⟨(R u98 Z1751 98),(R (R Z4969 u12 12) u76 76),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2491 49),Z5866,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z289,Z3327,Z7186,Z289⟩,⟨Z1169,Z4314,Z1169,Z1169⟩,⟨(R u98 Z1957 98),(R (R Z5047 u12 12) u76 76),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2652 u20 20),Z6092,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z455,Z3564,(R Z7674 u88 88),Z455⟩,⟨Z1350,Z4698,Z1350,Z1350⟩,⟨Z2189,Z5469,Z2189,Z2189⟩,⟨Z2805,Z6350,Z2805,Z2805⟩⟩,⟨⟨Z722,Z3794,Z722,Z722⟩,⟨(R u93 Z1487 93),Z4862,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),Z5695,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2978,Z6514,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3103 u128 128),Z6863,(R u65 Z125 65)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z4095 u12 12) u76 76),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1789,(R (R Z4987 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u113 Z2514 113),Z5974,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z317,Z3388,Z7317,Z317⟩,⟨(R Z1199 u88 88),Z4386,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5110,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2675,Z6148,Z2675,Z2675⟩⟩,⟨⟨(R Z506 u76 76),Z3614,(R Z7797 u104 104),(R Z506 u76 76)⟩,⟨Z1381,(R (R Z4739 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2223,Z5510,Z2223,Z2223⟩,⟨Z2844,Z6392,Z2844,Z2844⟩⟩,⟨⟨(R u80 Z811 80),Z3843,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u29 Z1503 29),Z4901,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2321 109),(R Z5724 u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2997,Z6590,Z2997,Z2997⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3041,Z6644,(R u1 Z18 1)⟩,⟨Z900,Z3881,Z900,Z900⟩,⟨(R u29 Z1554 29),(R (R Z4924 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2358 109),(R Z5760 u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z189 u76 76),(R u64 Z3265 64),(R Z6977 u88 88),(R Z189 u76 76)⟩,⟨Z1112,Z4151,Z1112,Z1112⟩,⟨(R Z1839 u34 34),(R (R Z5010 u12 12) u76 76),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u113 Z2557 113),Z6022,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z354,Z3463,(R Z7539 u104 104),Z354⟩,⟨(R u29 Z1261 29),Z4515,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2115 109),Z5219,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2757,(R Z6204 u104 104),Z2757,Z2757⟩⟩,⟨⟨Z556,Z3707,Z556,Z556⟩,⟨Z1414,Z4774,Z1414,Z1414⟩,⟨Z2247,Z5577,Z2247,Z2247⟩,⟨(R (R Z2888 u88 88) u128 128),Z6442,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3060,Z6683,(R u1 Z40 1)⟩,⟨(R Z957 u20 20),Z4023,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1604 u127 127),(R (R Z4956 u12 12) u76 76),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5816 u127 127),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z267,(R u64 Z3281 64),(R Z7099 u104 104),Z267⟩,⟨Z1146,Z4219,Z1146,Z1146⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z5028 u12 12) u76 76) u127 127),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2605 113),Z6066,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3528,(R (R Z7635 u88 88) u104 104),(R u80 Z384 80)⟩,⟨Z1322,Z4610,Z1322,Z1322⟩,⟨(R u98 Z2170 98),Z5420,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2779,Z6258,Z2779,Z2779⟩⟩,⟨⟨(R Z692 u16 16),Z3738,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1452,Z4835,Z1452,Z1452⟩,⟨Z2276,(R Z5646 u127 127),Z2276,Z2276⟩,⟨Z2953,(R Z6482 u88 88),Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3082,(R Z6798 u104 104),(R u1 Z91 1)⟩,⟨(R u84 Z1019 84),(R (R Z4070 u12 12) u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u98 Z1755 98),(R (R Z4974 u12 12) u76 76),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u49 Z2495 49),(R Z5870 u127 127),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z293,Z3339,Z7220,Z293⟩,⟨Z1174,Z4326,Z1174,Z1174⟩,⟨(R u98 Z1969 98),(R (R Z5051 u12 12) u76 76),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2660,Z6114,Z2660,Z2660⟩⟩,⟨⟨Z469,Z3575,(R Z7705 u104 104),Z469⟩,⟨Z1356,Z4714,Z1356,Z1356⟩,⟨Z2199,Z5477,Z2199,Z2199⟩,⟨(R Z2812 u39 39),Z6358,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R Z747 u16 16),Z3800,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1491 93),(R Z4867 u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2304 45),Z5700,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2984,Z6524,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u45 (R u29 Z3124 29) 45),Z6876,(R u65 Z129 65)⟩,⟨(R u29 Z1050 29),(R (R Z4103 u12 12) u76 76),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z1798 103),(R (R Z4991 u12 12) u76 76),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z5984 u88 88),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3397,(R Z7332 u88 88),(R Z326 u39 39)⟩,⟨Z1205,Z4414,Z1205,Z1205⟩,⟨Z2042,Z5141,Z2042,Z2042⟩,⟨(R u113 Z2713 113),Z6158,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z510,Z3619,(R Z7805 u104 104),Z510⟩,⟨Z1385,(R (R Z4744 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2230,Z5526,Z2230,Z2230⟩,⟨(R u64 Z2848 64),(R Z6404 u88 88),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u80 Z818 80),Z3852,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u29 Z1507 29),(R (R Z4906 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2325 109),(R Z5737 u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3006,(R Z6602 u104 104),Z3006,Z3006⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3048 u127 127),Z6656,(R u65 Z22 65)⟩,⟨(R Z907 u20 20),Z3887,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1564 29),(R (R Z4928 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2362 109),Z5786,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z226 65),(R u64 Z3269 64),Z6987,(R u65 Z226 65)⟩,⟨Z1118,Z4178,Z1118,Z1118⟩,⟨Z1852,(R (R Z5015 u12 12) u76 76),Z1852,Z1852⟩,⟨(R u49 Z2577 49),Z6034,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z360,Z3488,(R Z7543 u104 104),Z360⟩,⟨(R u93 Z1287 93),Z4543,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),Z5253,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2764,Z6214,Z2764,Z2764⟩⟩,⟨⟨(R Z561 u76 76),Z3715,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R Z1434 u12 12) u20 20),Z4802,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2254,(R Z5583 u127 127),Z2254,Z2254⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R Z6458 u88 88),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 Z3064 64),Z6694,(R u65 Z63 65)⟩,⟨Z962,Z4038,Z962,Z962⟩,⟨(R u80 Z1638 80),(R (R Z4961 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5854,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z276,(R u64 Z3288 64),(R Z7111 u88 88),Z276⟩,⟨Z1152,Z4234,Z1152,Z1152⟩,⟨Z1940,(R (R Z5039 u12 12) u76 76),Z1940,Z1940⟩,⟨(R u113 Z2615 113),Z6074,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3536,(R (R Z7652 u88 88) u104 104),(R u1 Z408 1)⟩,⟨Z1330,Z4654,Z1330,Z1330⟩,⟨Z2175,(R Z5442 u127 127),Z2175,Z2175⟩,⟨Z2783,Z6270,Z2783,Z2783⟩⟩,⟨⟨Z696,Z3759,Z696,Z696⟩,⟨(R u29 Z1469 29),Z4849,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2285,Z5659,Z2285,Z2285⟩,⟨Z2964,(R Z6488 u88 88),Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3092,Z6849,(R u1 Z101 1)⟩,⟨(R u84 Z1029 84),(R (R Z4077 u12 12) u76 76),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R (R (R Z4978 u12 12) u76 76) u127 127),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u49 Z2501 49),Z5935,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z297,Z3355,(R Z7231 u88 88),Z297⟩,⟨Z1191,Z4350,Z1191,Z1191⟩,⟨(R u103 Z2019 103),(R (R (R Z5055 u12 12) u76 76) u127 127),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2665,(R Z6124 u88 88),Z2665,Z2665⟩⟩,⟨⟨(R Z481 u12 12),Z3586,(R Z7769 u104 104),(R Z481 u12 12)⟩,⟨Z1360,(R Z4726 u127 127),Z1360,Z1360⟩,⟨Z2212,(R Z5498 u127 127),Z2212,Z2212⟩,⟨Z2820,(R Z6370 u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u80 Z756 80),Z3821,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1495 93),Z4886,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),Z5710,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2988,(R Z6572 u104 104),Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3158,Z6903,(R (R Z162 u12 12) u20 20)⟩,⟨(R u93 Z1070 93),(R (R Z4110 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1815 u97 97),(R (R Z4997 u12 12) u76 76),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2526 49),Z5996,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z334,Z3420,Z7381,Z334⟩,⟨Z1215,Z4442,Z1215,Z1215⟩,⟨Z2046,Z5152,Z2046,Z2046⟩,⟨(R u113 Z2726 113),Z6172,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z525,Z3647,Z7821,Z525⟩,⟨Z1395,(R (R Z4748 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2234,(R Z5531 u127 127),Z2234,Z2234⟩,⟨Z2852,Z6416,Z2852,Z2852⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z3857,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u93 Z1527 93),(R (R Z4910 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),Z5743,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3016,(R Z6610 u104 104),Z3016,Z3016⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3023,(R Z6620 u104 104),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3874,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1532 93),(R (R Z4916 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2335 45),Z5748,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),(R Z3205 u128 128),(R Z6920 u88 88),(R (R Z167 u12 12) u20 20)⟩,⟨Z1091,(R (R (R Z4118 u12 12) u76 76) u127 127),Z1091,Z1091⟩,⟨Z1826,(R (R Z5002 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u113 Z2550 113),Z6006,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3452,(R Z7501 u88 88),(R u103 Z342 103)⟩,⟨(R Z1223 u20 20),(R Z4466 u127 127),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R Z2052 u39 39),Z5172,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2748,(R Z6186 u88 88),Z2748,Z2748⟩⟩,⟨⟨(R Z535 u12 12),Z3672,Z7846,(R Z535 u12 12)⟩,⟨Z1407,Z4759,Z1407,Z1407⟩,⟨Z2239,Z5538,Z2239,Z2239⟩,⟨(R u64 Z2857 64),Z6426,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 Z3053 64),Z6668,(R u65 Z29 65)⟩,⟨(R u84 Z924 84),Z3990,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1569 29),(R (R Z4934 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2383 45),(R Z5801 u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z247,(R u64 Z3274 64),Z7042,Z247⟩,⟨Z1131,Z4195,Z1131,Z1131⟩,⟨(R u98 Z1860 98),(R (R (R Z5020 u12 12) u76 76) u127 127),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u49 Z2588 49),Z6048,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z372,Z3498,(R Z7571 u88 88),Z372⟩,⟨Z1307,Z4578,Z1307,Z1307⟩,⟨(R Z2158 u34 34),Z5304,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2772,Z6238,Z2772,Z2772⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3725,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1440,Z4810,Z1440,Z1440⟩,⟨(R Z2267 u12 12),Z5605,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u113 Z2927 113),(R Z6468 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R u64 Z3069 64),(R Z6719 u88 88),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u84 Z971 84),(R (R Z4050 u12 12) u76 76),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4966 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2474 80),(R Z5862 u127 127),(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z285,Z3321,Z7174,Z285⟩,⟨Z1161,Z4247,Z1161,Z1161⟩,⟨(R Z1949 u34 34),(R (R Z5044 u12 12) u76 76),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2645,Z6086,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z446 65),Z3546,(R (R Z7665 u88 88) u104 104),(R u65 Z446 65)⟩,⟨Z1347,Z4686,Z1347,Z1347⟩,⟨(R u98 Z2180 98),Z5464,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2792,Z6284,Z2792,Z2792⟩⟩,⟨⟨(R u80 Z712 80),Z3773,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1484 93),Z4857,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2294 u76 76),(R Z5671 u127 127),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2973,Z6508,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3100 u128 128),(R Z6857 u104 104),(R u65 Z116 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z4083 u12 12) u76 76),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z1786 u39 39),(R (R Z4984 u12 12) u76 76),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2510 113),Z5962,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z305,Z3382,Z7285,Z305⟩,⟨(R Z1196 u88 88),Z4374,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5097,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u84 Z2672 84),(R Z6140 u104 104),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z502,Z3595,Z7784,Z502⟩,⟨Z1374,(R (R Z4736 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2220,(R Z5505 u127 127),Z2220,Z2220⟩,⟨Z2840,Z6384,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z805 80),Z3827,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1500,Z4898,Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z5718,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2994,Z6582,Z2994,Z2994⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3033,Z6634,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z3878,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1536 93),(R (R (R Z4920 u12 12) u76 76) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2339 45),(R Z5752 u127 127),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u84 Z179 84),Z3209,(R Z6971 u88 88),(R u84 Z179 84)⟩,⟨Z1107,Z4130,Z1107,Z1107⟩,⟨Z1836,(R (R Z5007 u12 12) u76 76),Z1836,Z1836⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6016,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3458,(R Z7514 u104 104),(R u103 Z346 103)⟩,⟨Z1254,Z4502,Z1254,Z1254⟩,⟨Z2083,Z5184,Z2083,Z2083⟩,⟨Z2753,Z6198,Z2753,Z2753⟩⟩,⟨⟨Z551,Z3679,Z551,Z551⟩,⟨Z1411,Z4766,Z1411,Z1411⟩,⟨Z2243,(R Z5558 u127 127),Z2243,Z2243⟩,⟨Z2863,Z6436,Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 Z3057 64),Z6680,(R u1 Z36 1)⟩,⟨Z936,Z4010,Z936,Z936⟩,⟨(R u93 Z1590 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2395 45),Z5808,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z261,(R u64 Z3278 64),(R Z7087 u104 104),Z261⟩,⟨(R Z1143 u88 88),Z4211,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5025 u12 12) u76 76),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2602 113),(R Z6055 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3505,Z7614,(R Z379 u16 16)⟩,⟨Z1316,Z4594,Z1316,Z1316⟩,⟨(R Z2162 u34 34),(R Z5312 u127 127),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2776,(R Z6248 u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3733,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1446,Z4816,Z1446,Z1446⟩,⟨Z2271,Z5619,Z2271,Z2271⟩,⟨(R u113 Z2939 113),(R Z6476 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨Z88,Z3076,(R Z6736 u88 88),Z88⟩,⟨Z988,(R (R Z4062 u12 12) u76 76),Z988,Z988⟩,⟨(R u98 Z1752 98),(R (R Z4970 u12 12) u76 76),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u49 Z2492 49),(R Z5867 u127 127),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z290,Z3333,Z7202,Z290⟩,⟨Z1170,Z4318,Z1170,Z1170⟩,⟨Z1960,(R (R Z5048 u12 12) u76 76),Z1960,Z1960⟩,⟨(R Z2653 u20 20),Z6094,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z459,Z3566,(R Z7678 u88 88),Z459⟩,⟨Z1353,Z4702,Z1353,Z1353⟩,⟨Z2191,(R Z5472 u127 127),Z2191,Z2191⟩,⟨(R Z2808 u39 39),Z6352,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z724,Z3795,Z724,Z724⟩,⟨(R u93 Z1488 93),Z4864,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2300 45),Z5696,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2979,Z6518,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3104 u128 128),Z6867,(R u65 Z126 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z4099 u12 12) u76 76),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R Z1791 u39 39),(R (R Z4988 u12 12) u76 76),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2515 113),Z5978,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z321,Z3392,Z7318,Z321⟩,⟨Z1200,Z4394,Z1200,Z1200⟩,⟨(R (R u103 Z2028 103) u104 104),Z5121,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2681,Z6150,Z2681,Z2681⟩⟩,⟨⟨(R Z507 u76 76),Z3615,(R Z7801 u104 104),(R Z507 u76 76)⟩,⟨Z1382,(R (R Z4740 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2224,Z5516,Z2224,Z2224⟩,⟨(R u64 Z2845 64),Z6394,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u80 Z812 80),Z3847,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1504 29),(R Z4902 u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),Z5733,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2998,Z6592,Z2998,Z2998⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3045,Z6646,(R u65 Z19 65)⟩,⟨Z901,Z3882,Z901,Z901⟩,⟨(R u29 Z1555 29),(R (R Z4925 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2359 109),Z5774,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z194,(R u64 Z3266 64),(R Z6978 u88 88),Z194⟩,⟨Z1114,Z4155,Z1114,Z1114⟩,⟨(R u98 Z1846 98),(R (R (R Z5011 u12 12) u76 76) u127 127),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6024,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨Z356,Z3464,(R Z7540 u104 104),Z356⟩,⟨(R u29 Z1266 29),Z4531,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2116 109),Z5230,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2760,Z6206,Z2760,Z2760⟩⟩,⟨⟨Z557,Z3708,Z557,Z557⟩,⟨Z1417,(R Z4783 u127 127),Z1417,Z1417⟩,⟨Z2248,Z5578,Z2248,Z2248⟩,⟨(R (R Z2889 u88 88) u104 104),Z6444,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3061,Z6684,(R u1 Z41 1)⟩,⟨(R Z958 u20 20),Z4027,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1606,(R (R Z4957 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u109 Z2412 109),Z5850,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z269,(R u64 Z3282 64),Z7100,Z269⟩,⟨(R Z1147 u88 88),Z4226,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5036 u12 12) u76 76),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2612 113),Z6068,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u80 Z390 80),Z3531,(R Z7638 u88 88),(R u80 Z390 80)⟩,⟨Z1323,Z4611,Z1323,Z1323⟩,⟨(R u98 Z2171 98),Z5425,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2780,Z6260,Z2780,Z2780⟩⟩,⟨⟨(R Z693 u16 16),Z3741,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u84 Z1454 84),(R Z4837 u127 127),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2279,(R Z5649 u127 127),Z2279,Z2279⟩,⟨Z2958,(R Z6484 u88 88),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3086,(R (R Z6821 u88 88) u104 104),(R u1 Z92 1)⟩,⟨(R u84 Z1023 84),(R (R Z4071 u12 12) u76 76),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u98 Z1756 98),(R (R Z4975 u12 12) u76 76),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u49 Z2496 49),(R Z5871 u127 127),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z294,Z3351,Z7224,Z294⟩,⟨Z1186,Z4330,Z1186,Z1186⟩,⟨(R Z1974 u104 104),(R (R Z5052 u12 12) u76 76),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u84 Z2661 84),Z6118,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z476,Z3581,(R Z7706 u104 104),Z476⟩,⟨Z1357,(R Z4718 u127 127),Z1357,Z1357⟩,⟨Z2209,Z5478,Z2209,Z2209⟩,⟨(R u103 Z2816 103),Z6360,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z748 u16 16),Z3811,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1492 93),Z4872,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2306 45),(R Z5701 u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2985,Z6526,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u109 (R u93 Z3141 93) 109),(R Z6889 u88 88),(R u65 Z130 65)⟩,⟨(R u29 Z1051 29),(R (R Z4105 u12 12) u76 76),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 Z1808 103),(R (R Z4992 u12 12) u76 76),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2522,Z5986,Z2522,Z2522⟩⟩,⟨⟨(R u103 Z330 103),Z3399,(R (R Z7335 u88 88) u104 104),(R u103 Z330 103)⟩,⟨Z1209,(R Z4418 u127 127),Z1209,Z1209⟩,⟨Z2043,Z5144,Z2043,Z2043⟩,⟨(R u113 Z2714 113),Z6162,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z511 u76 76),Z3620,(R Z7806 u104 104),(R Z511 u76 76)⟩,⟨Z1386,(R (R Z4745 u12 12) u76 76),Z1386,Z1386⟩,⟨Z2231,Z5527,Z2231,Z2231⟩,⟨(R u64 Z2849 64),Z6406,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u80 Z819 80),Z3854,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1508 29),(R (R Z4907 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2326 109),Z5739,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3009,(R Z6604 u104 104),Z3009,Z3009⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3049,Z6658,(R u65 Z24 65)⟩,⟨(R u84 Z920 84),(R (R Z3974 u12 12) u76 76),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1565 29),(R (R Z4930 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2363 109),(R Z5787 u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z227 65),(R u64 Z3270 64),(R Z7011 u104 104),(R u65 Z227 65)⟩,⟨Z1119,Z4179,Z1119,Z1119⟩,⟨Z1853,(R (R Z5016 u12 12) u76 76),Z1853,Z1853⟩,⟨(R u49 Z2578 49),Z6035,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z363,Z3489,(R Z7544 u104 104),Z363⟩,⟨(R u93 Z1292 93),Z4546,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2133 u97 97),(R Z5267 u127 127),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2768,Z6218,Z2768,Z2768⟩⟩,⟨⟨(R Z562 u76 76),Z3718,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1435 u20 20),Z4803,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨Z2256,Z5592,Z2256,Z2256⟩,⟨Z2893,(R Z6460 u88 88),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u64 Z3065 64),Z6696,(R u65 Z64 65)⟩,⟨(R u84 Z967 84),Z4039,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u80 Z1644 80),(R (R Z4962 u12 12) u76 76),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2435,Z5857,Z2435,Z2435⟩⟩,⟨⟨Z277,Z3317,(R Z7116 u88 88),Z277⟩,⟨Z1154,Z4239,Z1154,Z1154⟩,⟨(R Z1945 u34 34),(R (R Z5040 u12 12) u76 76),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u113 Z2616 113),Z6078,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z429,Z3538,(R (R Z7660 u88 88) u104 104),Z429⟩,⟨Z1332,Z4662,Z1332,Z1332⟩,⟨(R u98 Z2176 98),Z5449,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2784,Z6272,Z2784,Z2784⟩⟩,⟨⟨(R u80 Z708 80),Z3761,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1470 29),Z4852,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2290 u76 76),Z5660,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2965,Z6500,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3093,Z6850,(R u1 Z102 1)⟩,⟨(R u84 Z1030 84),(R (R Z4078 u12 12) u76 76),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z4979 u12 12) u76 76),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 Z2505 49),Z5953,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z298,Z3357,(R Z7234 u88 88),Z298⟩,⟨Z1192,Z4354,Z1192,Z1192⟩,⟨(R u103 Z2020 103),(R (R (R Z5056 u12 12) u76 76) u127 127),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u84 Z2667 84),Z6128,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z483 u12 12),Z3589,(R Z7770 u104 104),(R Z483 u12 12)⟩,⟨Z1362,(R Z4730 u127 127),Z1362,Z1362⟩,⟨Z2214,Z5499,Z2214,Z2214⟩,⟨(R u103 Z2823 103),(R Z6372 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u80 Z757 80),Z3822,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1496 93),(R Z4888 u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),Z5713,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2989,Z6574,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R u64 Z3169 64),(R Z6905 u88 88),(R Z163 u12 12)⟩,⟨(R u93 Z1076 93),(R (R Z4111 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1818,(R (R Z4998 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u49 Z2527 49),(R Z5998 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3422,Z7390,(R u103 Z335 103)⟩,⟨Z1216,Z4450,Z1216,Z1216⟩,⟨Z2047,Z5158,Z2047,Z2047⟩,⟨Z2731,Z6178,Z2731,Z2731⟩⟩,⟨⟨Z528,Z3649,Z7825,Z528⟩,⟨Z1396,(R (R Z4749 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2235,Z5532,Z2235,Z2235⟩,⟨Z2853,(R Z6418 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z3860,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1528 93),(R (R Z4911 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),Z5744,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3017,(R Z6612 u104 104),Z3017,Z3017⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3024,(R Z6622 u104 104),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3875,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1533 93),(R (R Z4917 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2336 45),(R Z5749 u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u84 Z173 84),(R Z3206 u128 128),Z6948,(R u84 Z173 84)⟩,⟨Z1095,(R (R (R Z4119 u12 12) u76 76) u127 127),Z1095,Z1095⟩,⟨Z1827,(R (R Z5003 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6008,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨Z343,Z3454,(R (R Z7504 u88 88) u104 104),Z343⟩,⟨(R Z1224 u20 20),Z4478,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R Z2053 u39 39),Z5180,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2749,(R Z6188 u88 88),Z2749,Z2749⟩⟩,⟨⟨(R Z536 u12 12),Z3674,Z7849,(R Z536 u12 12)⟩,⟨Z1408,Z4761,Z1408,Z1408⟩,⟨Z2240,Z5540,Z2240,Z2240⟩,⟨(R u64 Z2858 64),Z6428,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3054,Z6674,(R u65 Z31 65)⟩,⟨(R u84 Z925 84),Z3991,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1580 93),(R (R Z4935 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2385 45),Z5804,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z249,(R u64 Z3275 64),Z7046,Z249⟩,⟨Z1139,Z4198,Z1139,Z1139⟩,⟨Z1864,(R (R Z5022 u12 12) u76 76),Z1864,Z1864⟩,⟨(R u49 Z2589 49),Z6050,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3500,(R Z7575 u88 88),(R Z374 u16 16)⟩,⟨Z1309,Z4579,Z1309,Z1309⟩,⟨Z2159,(R Z5306 u127 127),Z2159,Z2159⟩,⟨Z2773,Z6242,Z2773,Z2773⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3729,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1441 84),(R Z4812 u127 127),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2268 u12 12),Z5606,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u113 Z2928 113),(R Z6470 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 Z3070 64),(R Z6723 u104 104),(R u65 Z69 65)⟩,⟨(R u84 Z972 84),(R (R Z4051 u12 12) u76 76),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u98 Z1749 98),(R (R Z4967 u12 12) u76 76),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R (R Z2482 u104 104) u128 128),Z5863,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨Z286,Z3324,Z7175,Z286⟩,⟨Z1165,(R Z4250 u127 127),Z1165,Z1165⟩,⟨(R Z1950 u34 34),(R (R Z5045 u12 12) u76 76),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R Z2650 u20 20),Z6088,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u65 Z447 65),Z3547,(R Z7669 u88 88),(R u65 Z447 65)⟩,⟨Z1348,(R Z4691 u127 127),Z1348,Z1348⟩,⟨(R u98 Z2182 98),Z5466,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2796,Z6286,Z2796,Z2796⟩⟩,⟨⟨(R u80 Z713 80),Z3774,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u93 Z1485 93),(R Z4858 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2297 45),Z5675,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2975,Z6510,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3101 u128 128),(R Z6859 u104 104),(R u65 Z117 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z4087 u12 12) u76 76),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R Z1787 u39 39),(R (R Z4985 u12 12) u76 76),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2511 113),Z5966,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z308,Z3384,Z7307,Z308⟩,⟨(R Z1197 u88 88),Z4378,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5099,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u84 Z2673 84),Z6142,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z503,Z3596,Z7785,Z503⟩,⟨Z1376,(R (R Z4737 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2221,Z5506,Z2221,Z2221⟩,⟨Z2841,Z6386,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z806 80),Z3830,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1501 29),Z4899,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),Z5721,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2995,Z6586,Z2995,Z2995⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3034,Z6638,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3879,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1552,(R (R Z4922 u12 12) u76 76),Z1552,Z1552⟩,⟨(R u109 Z2356 109),Z5757,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u84 Z183 84),(R u64 Z3216 64),(R (R Z6974 u88 88) u104 104),(R u84 Z183 84)⟩,⟨Z1108,Z4134,Z1108,Z1108⟩,⟨Z1837,(R (R Z5008 u12 12) u76 76),Z1837,Z1837⟩,⟨(R u113 Z2555 113),Z6018,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z347,Z3460,Z7517,Z347⟩,⟨(R u29 Z1255 29),Z4506,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),(R Z5186 u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2754,Z6200,Z2754,Z2754⟩⟩,⟨⟨Z554,Z3689,Z554,Z554⟩,⟨Z1412,(R Z4767 u127 127),Z1412,Z1412⟩,⟨Z2244,Z5566,Z2244,Z2244⟩,⟨Z2867,Z6438,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 Z3058 64),Z6681,(R u1 Z37 1)⟩,⟨Z953,Z4011,Z953,Z953⟩,⟨(R u93 Z1591 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2398 45),(R Z5810 u127 127),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z262,(R u64 Z3279 64),(R Z7095 u88 88),Z262⟩,⟨(R Z1144 u88 88),Z4215,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1905 109),(R (R Z5026 u12 12) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2603 113),(R Z6056 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z380,Z3506,Z7625,Z380⟩,⟨Z1317,Z4602,Z1317,Z1317⟩,⟨(R u98 Z2164 98),Z5418,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2777,Z6250,Z2777,Z2777⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3735,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u84 Z1448 84),Z4822,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2273,Z5643,Z2273,Z2273⟩,⟨Z2942,(R Z6478 u88 88),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3080,(R Z6740 u104 104),(R u1 Z89 1)⟩,⟨(R u84 Z1017 84),(R (R Z4063 u12 12) u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u98 Z1753 98),(R (R Z4972 u12 12) u76 76),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u49 Z2493 49),(R Z5868 u127 127),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z291,Z3335,(R Z7207 u104 104),Z291⟩,⟨Z1172,Z4319,Z1172,Z1172⟩,⟨(R u98 Z1967 98),(R (R Z5049 u12 12) u76 76),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R Z2654 u20 20),Z6106,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z465,Z3572,(R Z7680 u88 88),Z465⟩,⟨Z1354,(R Z4706 u127 127),Z1354,Z1354⟩,⟨Z2197,Z5475,Z2197,Z2197⟩,⟨(R Z2810 u39 39),(R Z6354 u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z745 u16 16),Z3797,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1489 93),Z4865,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2302 45),Z5698,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2982,Z6520,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u45 (R u29 Z3115 29) 45),Z6871,(R u65 Z127 65)⟩,⟨Z1042,(R (R Z4101 u12 12) u76 76),Z1042,Z1042⟩,⟨(R u103 Z1796 103),(R (R Z4989 u12 12) u76 76),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2517 113),Z5980,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3393,(R Z7320 u88 88),(R Z323 u39 39)⟩,⟨Z1203,Z4406,Z1203,Z1203⟩,⟨(R u103 Z2029 103),Z5122,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u49 Z2682 49),Z6154,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z508 u76 76),Z3617,(R Z7803 u104 104),(R Z508 u76 76)⟩,⟨Z1383,(R (R Z4741 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2225,Z5521,Z2225,Z2225⟩,⟨Z2846,Z6396,Z2846,Z2846⟩⟩,⟨⟨(R u80 Z813 80),Z3849,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1505 29),(R Z4903 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),Z5735,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2999,Z6594,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3046 u127 127),Z6648,(R u65 Z20 65)⟩,⟨(R Z904 u20 20),Z3885,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1556 29),(R (R Z4926 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2360 109),Z5783,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z195 1),(R u64 Z3267 64),(R Z6979 u88 88),(R u1 Z195 1)⟩,⟨Z1116,Z4162,Z1116,Z1116⟩,⟨(R u98 Z1847 98),(R (R Z5012 u12 12) u76 76),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2575,Z6029,Z2575,Z2575⟩⟩,⟨⟨Z357,Z3465,(R Z7541 u104 104),Z357⟩,⟨(R u93 Z1281 93),Z4534,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),(R Z5234 u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2762,Z6210,Z2762,Z2762⟩⟩,⟨⟨(R Z559 u76 76),Z3710,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1420,Z4799,Z1420,Z1420⟩,⟨Z2250,Z5579,Z2250,Z2250⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z6450 u88 88),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3062,Z6690,(R u1 Z43 1)⟩,⟨(R Z959 u20 20),Z4030,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u64 Z1624 64),(R (R Z4959 u12 12) u76 76),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5851 u127 127),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z270,(R u64 Z3283 64),(R Z7107 u88 88),Z270⟩,⟨Z1148,Z4227,Z1148,Z1148⟩,⟨Z1924,(R (R Z5037 u12 12) u76 76),Z1924,Z1924⟩,⟨(R u113 Z2613 113),(R Z6070 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3533,(R Z7639 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1327,Z4615,Z1327,Z1327⟩,⟨(R u98 Z2173 98),Z5434,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨Z2781,(R Z6262 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R Z694 u16 16),Z3756,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u84 Z1457 84),Z4839,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2280,Z5650,Z2280,Z2280⟩,⟨Z2959,(R Z6485 u88 88),Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3087,(R Z6822 u88 88),(R u1 Z99 1)⟩,⟨(R u84 Z1024 84),(R (R Z4074 u12 12) u76 76),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u98 Z1757 98),(R (R Z4976 u12 12) u76 76),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u49 Z2497 49),(R Z5872 u127 127),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z295,Z3352,Z7225,Z295⟩,⟨Z1187,Z4331,Z1187,Z1187⟩,⟨(R u103 Z2015 103),(R (R (R Z5053 u12 12) u76 76) u127 127),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u84 Z2663 84),Z6120,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z478,Z3582,(R Z7710 u104 104),Z478⟩,⟨Z1358,Z4722,Z1358,Z1358⟩,⟨Z2210,Z5479,Z2210,Z2210⟩,⟨Z2817,Z6366,Z2817,Z2817⟩⟩,⟨⟨Z750,Z3813,Z750,Z750⟩,⟨(R u93 Z1493 93),Z4873,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2310 45),Z5705,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2986,Z6528,Z2986,Z2986⟩⟩⟩,⟨⟨⟨Z141,(R u109 (R u93 Z3150 93) 109),(R Z6893 u104 104),Z141⟩,⟨(R u29 Z1056 29),(R (R Z4106 u12 12) u76 76),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z1809 103),(R (R Z4993 u12 12) u76 76),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2523 49),Z5988,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z332,Z3405,(R Z7340 u88 88),Z332⟩,⟨Z1210,Z4422,Z1210,Z1210⟩,⟨Z2044,Z5145,Z2044,Z2044⟩,⟨(R u113 Z2719 113),Z6164,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z512,Z3642,(R Z7808 u104 104),Z512⟩,⟨Z1392,(R (R Z4746 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2232,Z5528,Z2232,Z2232⟩,⟨Z2850,Z6408,Z2850,Z2850⟩⟩,⟨⟨(R u80 Z823 80),Z3855,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u29 Z1509 29),(R (R Z4908 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2328 109),Z5740,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3011,(R Z6606 u104 104),Z3011,Z3011⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3050 u127 127),Z6660,(R u65 Z25 65)⟩,⟨(R u84 Z921 84),(R (R Z3975 u12 12) u76 76),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1566 29),(R (R Z4931 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2364 109),(R Z5788 u127 127),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z232 65),(R u64 Z3271 64),(R Z7012 u104 104),(R u65 Z232 65)⟩,⟨Z1120,Z4183,Z1120,Z1120⟩,⟨Z1854,(R (R Z5017 u12 12) u76 76),Z1854,Z1854⟩,⟨(R u49 Z2579 49),Z6036,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z365,Z3491,Z7559,Z365⟩,⟨(R u93 Z1293 93),(R Z4550 u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,Z5280,Z2136,Z2136⟩,⟨Z2769,Z6220,Z2769,Z2769⟩⟩,⟨⟨(R Z563 u76 76),Z3719,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R Z1437 u12 12) u20 20),Z4804,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2259,Z5594,Z2259,Z2259⟩,⟨(R u49 Z2895 49),(R (R Z6462 u88 88) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3066,Z6702,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u84 Z968 84),(R Z4045 u127 127),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z4963 u12 12) u76 76),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u64 Z2452 64),(R Z5859 u127 127),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z281,Z3318,(R Z7145 u104 104),Z281⟩,⟨Z1155,Z4242,Z1155,Z1155⟩,⟨(R Z1946 u34 34),(R (R (R Z5041 u12 12) u76 76) u127 127),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2617 113),Z6080,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3540,(R (R Z7661 u88 88) u104 104),(R u65 Z434 65)⟩,⟨Z1335,Z4666,Z1335,Z1335⟩,⟨(R u98 Z2177 98),Z5458,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z2785,Z6274,Z2785,Z2785⟩⟩,⟨⟨(R u80 Z709 80),Z3763,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1473 29),Z4854,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2291 u76 76),(R Z5662 u127 127),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2967,(R Z6502 u104 104),Z2967,Z2967⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3094,Z6853,(R u1 Z103 1)⟩,⟨(R u84 Z1031 84),(R (R Z4079 u12 12) u76 76),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z4980 u12 12) u76 76),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 Z2506 113),Z5954,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z299,Z3359,(R Z7235 u88 88),Z299⟩,⟨Z1193,Z4358,Z1193,Z1193⟩,⟨(R u103 Z2021 103),Z5068,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u84 Z2669 84),Z6134,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z491,Z3591,(R Z7772 u104 104),Z491⟩,⟨Z1368,(R Z4731 u127 127),Z1368,Z1368⟩,⟨Z2217,Z5500,Z2217,Z2217⟩,⟨(R u103 Z2829 103),Z6374,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 Z758 80),Z3823,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1497 93),Z4890,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),Z5714,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2990,Z6576,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3183,Z6906,(R Z164 u20 20)⟩,⟨(R u93 Z1077 93),(R (R Z4113 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1823,(R (R Z4999 u12 12) u76 76),Z1823,Z1823⟩,⟨(R u49 Z2529 49),(R Z6000 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3427,(R Z7493 u104 104),(R u103 Z336 103)⟩,⟨Z1217,Z4454,Z1217,Z1217⟩,⟨Z2048,Z5159,Z2048,Z2048⟩,⟨Z2734,Z6180,Z2734,Z2734⟩⟩,⟨⟨Z531,Z3651,Z7833,Z531⟩,⟨Z1400,(R (R (R Z4750 u12 12) u76 76) u127 127),Z1400,Z1400⟩,⟨Z2236,Z5533,Z2236,Z2236⟩,⟨(R u64 Z2854 64),(R Z6420 u104 104),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u80 Z827 80),Z3861,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u93 Z1529 93),(R (R Z4912 u12 12) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2332 45),Z5745,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3018,(R Z6614 u104 104),Z3018,Z3018⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3028,(R Z6624 u104 104),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3876,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1534 93),(R (R Z4918 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2337 45),Z5750,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z174,(R Z3207 u128 128),(R Z6951 u104 104),Z174⟩,⟨Z1096,Z4122,Z1096,Z1096⟩,⟨Z1828,(R (R Z5005 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u113 Z2552 113),Z6010,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3455,(R Z7508 u88 88),(R u103 Z344 103)⟩,⟨(R Z1226 u20 20),Z4486,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R Z2055 u39 39),(R Z5182 u127 127),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2750,Z6190,Z2750,Z2750⟩⟩,⟨⟨(R Z537 u12 12),Z3675,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1409,Z4764,Z1409,Z1409⟩,⟨Z2241,(R Z5541 u127 127),Z2241,Z2241⟩,⟨Z2859,Z6430,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3055,Z6676,(R (R u65 Z34 65) u97 97)⟩,⟨Z927,Z3994,Z927,Z927⟩,⟨(R u93 Z1581 93),(R (R (R Z4936 u12 12) u76 76) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2386 45),(R Z5806 u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z255,(R u64 Z3276 64),(R Z7056 u88 88),Z255⟩,⟨Z1140,Z4202,Z1140,Z1140⟩,⟨(R Z1869 u104 104),(R (R Z5023 u12 12) u76 76),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2590 49),(R Z6053 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3501,(R Z7576 u88 88),(R Z375 u16 16)⟩,⟨Z1310,Z4583,Z1310,Z1310⟩,⟨(R Z2160 u34 34),Z5310,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z2774,Z6244,Z2774,Z2774⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3730,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1443,Z4814,Z1443,Z1443⟩,⟨Z2269,(R Z5607 u127 127),Z2269,Z2269⟩,⟨(R u113 Z2933 113),(R Z6472 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R u64 Z3071 64),Z6724,(R u98 (R u65 Z70 65) 98)⟩,⟨Z980,(R (R Z4054 u12 12) u76 76),Z980,Z980⟩,⟨(R u98 Z1750 98),(R (R Z4968 u12 12) u76 76),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u49 Z2490 49),(R Z5865 u127 127),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z288,Z3325,Z7185,Z288⟩,⟨Z1167,(R Z4251 u127 127),Z1167,Z1167⟩,⟨(R u98 Z1956 98),(R (R (R Z5046 u12 12) u76 76) u127 127),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R Z2651 u20 20),Z6090,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z452 65),Z3550,(R Z7673 u88 88),(R u65 Z452 65)⟩,⟨Z1349,Z4694,Z1349,Z1349⟩,⟨Z2185,Z5468,Z2185,Z2185⟩,⟨Z2802,Z6288,Z2802,Z2802⟩⟩,⟨⟨Z715,Z3793,Z715,Z715⟩,⟨(R u93 Z1486 93),Z4859,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2298 45),Z5694,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2976,Z6512,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3102,(R Z6861 u104 104),(R u65 Z118 65)⟩,⟨(R u84 Z1039 84),(R (R Z4094 u12 12) u76 76),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1788 u39 39),(R (R Z4986 u12 12) u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2512 113),Z5968,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z314,Z3385,(R Z7312 u104 104),Z314⟩,⟨(R Z1198 u88 88),Z4382,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5109,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u84 Z2674 84),Z6146,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z504,Z3613,Z7789,Z504⟩,⟨Z1380,(R (R Z4738 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2222,(R Z5507 u127 127),Z2222,Z2222⟩,⟨Z2843,Z6390,Z2843,Z2843⟩⟩,⟨⟨(R u80 Z807 80),Z3837,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1502 29),(R Z4900 u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),Z5723,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2996,Z6588,Z2996,Z2996⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3035,Z6640,(R u1 Z12 1)⟩,⟨Z883,Z3880,Z883,Z883⟩,⟨Z1553,(R (R Z4923 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u109 Z2357 109),Z5758,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3237,(R Z6975 u88 88),(R u84 Z186 84)⟩,⟨Z1111,Z4142,Z1111,Z1111⟩,⟨Z1838,(R (R Z5009 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6020,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨Z353,Z3462,(R Z7531 u104 104),Z353⟩,⟨(R u29 Z1260 29),(R Z4510 u127 127),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2110 109),Z5217,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2755,(R Z6202 u104 104),Z2755,Z2755⟩⟩,⟨⟨Z555,Z3691,Z555,Z555⟩,⟨Z1413,Z4773,Z1413,Z1413⟩,⟨Z2245,(R Z5576 u127 127),Z2245,Z2245⟩,⟨(R (R Z2887 u104 104) u128 128),Z6440,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3059 64),Z6682,(R u1 Z38 1)⟩,⟨Z954,Z4021,Z954,Z954⟩,⟨(R u93 Z1593 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2409 109),(R Z5815 u127 127),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z263,(R u64 Z3280 64),Z7096,Z263⟩,⟨(R Z1145 u88 88),Z4218,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1906 109),(R (R Z5027 u12 12) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2604 113),Z6058,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3527,Z7630,(R u80 Z381 80)⟩,⟨Z1321,Z4606,Z1321,Z1321⟩,⟨Z2165,Z5419,Z2165,Z2165⟩,⟨Z2778,Z6252,Z2778,Z2778⟩⟩,⟨⟨Z671,Z3737,Z671,Z671⟩,⟨(R u84 Z1450 84),Z4828,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2274,Z5644,Z2274,Z2274⟩,⟨Z2946,(R Z6480 u88 88),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3081,Z6741,(R u1 Z90 1)⟩,⟨(R u84 Z1018 84),(R (R Z4066 u12 12) u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u98 Z1754 98),(R (R Z4973 u12 12) u76 76),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u49 Z2494 49),Z5869,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z292,Z3337,Z7216,Z292⟩,⟨Z1173,Z4322,Z1173,Z1173⟩,⟨(R u98 Z1968 98),(R (R (R Z5050 u12 12) u76 76) u127 127),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2659,Z6108,Z2659,Z2659⟩⟩,⟨⟨Z466,Z3574,(R Z7685 u88 88),Z466⟩,⟨Z1355,Z4710,Z1355,Z1355⟩,⟨Z2198,Z5476,Z2198,Z2198⟩,⟨(R Z2811 u39 39),(R Z6356 u88 88),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R Z746 u16 16),Z3799,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1490 93),Z4866,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2303 45),Z5699,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2983,Z6522,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u45 (R u29 Z3121 29) 45),Z6872,(R u65 Z128 65)⟩,⟨(R u29 Z1044 29),(R (R Z4102 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1797 103),(R (R (R Z4990 u12 12) u76 76) u127 127),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2519 113),(R Z5982 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3395,Z7330,(R Z325 u39 39)⟩,⟨Z1204,Z4410,Z1204,Z1204⟩,⟨Z2041,Z5133,Z2041,Z2041⟩,⟨(R u113 Z2708 113),Z6156,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3618,(R Z7804 u104 104),(R Z509 u76 76)⟩,⟨Z1384,(R (R Z4742 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2229,Z5522,Z2229,Z2229⟩,⟨Z2847,(R Z6402 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u80 Z817 80),Z3850,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u29 Z1506 29),(R (R Z4904 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),Z5736,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3005,Z6596,Z3005,Z3005⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3047 u127 127),Z6654,(R u65 Z21 65)⟩,⟨(R Z906 u20 20),Z3886,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1557 29),(R (R Z4927 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2361 109),(R Z5785 u127 127),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z221 65),(R u64 Z3268 64),(R Z6980 u88 88),(R u65 Z221 65)⟩,⟨Z1117,Z4170,Z1117,Z1117⟩,⟨(R u98 Z1848 98),(R (R Z5014 u12 12) u76 76),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u49 Z2576 49),Z6030,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z359,Z3467,(R Z7542 u104 104),Z359⟩,⟨(R u93 Z1286 93),Z4538,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z5244,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2763,Z6212,Z2763,Z2763⟩⟩,⟨⟨(R Z560 u76 76),Z3712,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1426,Z4801,Z1426,Z1426⟩,⟨Z2253,(R Z5580 u127 127),Z2253,Z2253⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z6452 u88 88),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 Z3063 64),Z6692,(R u65 Z62 65)⟩,⟨(R Z960 u20 20),Z4034,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1627 u16 16),(R (R Z4960 u12 12) u76 76),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2421 109),(R Z5852 u127 127),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z273,(R u64 Z3284 64),(R (R Z7110 u88 88) u104 104),Z273⟩,⟨Z1151,Z4231,Z1151,Z1151⟩,⟨Z1928,(R (R Z5038 u12 12) u76 76),Z1928,Z1928⟩,⟨(R u113 Z2614 113),(R Z6072 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,Z3534,(R Z7641 u88 88),Z406⟩,⟨Z1328,(R Z4618 u127 127),Z1328,Z1328⟩,⟨Z2174,Z5438,Z2174,Z2174⟩,⟨Z2782,Z6268,Z2782,Z2782⟩⟩,⟨⟨(R Z695 u16 16),Z3758,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1462 u76 76),(R Z4848 u127 127),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2282,(R Z5651 u127 127),Z2282,Z2282⟩,⟨Z2962,(R Z6486 u88 88),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3088,(R Z6848 u104 104),(R u1 Z100 1)⟩,⟨(R u84 Z1025 84),(R (R Z4075 u12 12) u76 76),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R Z4977 u12 12) u76 76),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u49 Z2499 49),(R Z5907 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z296,Z3353,(R Z7227 u88 88),Z296⟩,⟨Z1190,Z4334,Z1190,Z1190⟩,⟨(R u103 Z2016 103),(R (R Z5054 u12 12) u76 76),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u84 Z2664 84),(R Z6122 u88 88),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z479,Z3585,Z7725,Z479⟩,⟨Z1359,Z4723,Z1359,Z1359⟩,⟨Z2211,Z5496,Z2211,Z2211⟩,⟨(R u103 Z2819 103),Z6368,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u80 Z755 80),Z3818,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1494 93),(R Z4875 u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2312 45),(R Z5706 u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2987,(R Z6570 u104 104),Z2987,Z2987⟩⟩⟩,⟨⟨⟨Z148,(R u109 (R u93 Z3151 93) 109),Z6894,Z148⟩,⟨(R u29 Z1057 29),(R (R Z4107 u12 12) u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1811,(R (R Z4996 u12 12) u76 76),Z1811,Z1811⟩,⟨(R u49 Z2524 49),Z5994,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3413,(R Z7341 u88 88),(R u103 Z333 103)⟩,⟨Z1211,Z4434,Z1211,Z1211⟩,⟨Z2045,(R Z5147 u127 127),Z2045,Z2045⟩,⟨(R u113 Z2720 113),Z6170,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z524,Z3645,(R Z7810 u104 104),Z524⟩,⟨Z1394,(R (R Z4747 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2233,Z5529,Z2233,Z2233⟩,⟨(R u64 Z2851 64),Z6414,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z3856,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u29 Z1510 29),(R (R Z4909 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2329,(R Z5742 u127 127),Z2329,Z2329⟩,⟨Z3012,(R Z6608 u104 104),Z3012,Z3012⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3051 u127 127),Z6662,(R u65 Z26 65)⟩,⟨(R u84 Z922 84),Z3979,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1567 29),(R (R Z4932 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2365 109),Z5796,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u65 Z239 65),(R u64 Z3272 64),(R Z7014 u104 104),(R u65 Z239 65)⟩,⟨Z1121,(R Z4186 u127 127),Z1121,Z1121⟩,⟨(R u98 Z1858 98),(R (R Z5018 u12 12) u76 76),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u49 Z2586 49),Z6038,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z366,Z3493,(R Z7567 u88 88),Z366⟩,⟨(R u93 Z1299 93),Z4567,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2152,Z5298,Z2152,Z2152⟩,⟨Z2770,Z6224,Z2770,Z2770⟩⟩,⟨⟨Z564,Z3722,Z564,Z564⟩,⟨(R (R Z1438 u12 12) u20 20),Z4806,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R Z2265 u12 12),Z5603,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2916,(R (R Z6464 u88 88) u104 104),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3067,Z6704,(R u65 Z66 65)⟩,⟨(R u84 Z969 84),(R Z4046 u127 127),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4964 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2457 u16 16),Z5860,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z282,Z3319,Z7154,Z282⟩,⟨Z1158,Z4243,Z1158,Z1158⟩,⟨(R Z1947 u34 34),(R (R Z5042 u12 12) u76 76),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2626,Z6082,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z440 65),Z3542,(R (R Z7662 u88 88) u104 104),(R u65 Z440 65)⟩,⟨Z1337,(R Z4670 u127 127),Z1337,Z1337⟩,⟨Z2178,Z5460,Z2178,Z2178⟩,⟨Z2786,Z6278,Z2786,Z2786⟩⟩,⟨⟨(R u80 Z710 80),Z3765,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1477 29),Z4855,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2292 u76 76),Z5668,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2968,(R Z6504 u104 104),Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3098,Z6854,(R u1 Z104 1)⟩,⟨(R u84 Z1035 84),(R (R Z4081 u12 12) u76 76),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R (R Z4981 u12 12) u76 76),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 Z2507 113),Z5958,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z300,Z3373,Z7241,Z300⟩,⟨Z1194,Z4362,Z1194,Z1194⟩,⟨(R u103 Z2022 103),Z5092,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u84 Z2670 84),Z6136,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z492,Z3593,(R Z7774 u104 104),Z492⟩,⟨Z1369,(R (R Z4733 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2218,(R Z5502 u127 127),Z2218,Z2218⟩,⟨(R u103 Z2832 103),Z6378,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 Z759 80),Z3824,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1498 93),Z4895,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2316 109),Z5715,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2991,Z6578,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3201,(R Z6909 u104 104),(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1082 93),(R (R Z4114 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,(R (R Z5000 u12 12) u76 76),Z1824,Z1824⟩,⟨(R u49 Z2531 49),Z6002,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z340,Z3430,Z7498,Z340⟩,⟨Z1221,Z4458,Z1221,Z1221⟩,⟨Z2049,Z5160,Z2049,Z2049⟩,⟨Z2744,Z6182,Z2744,Z2744⟩⟩,⟨⟨(R Z533 u12 12),Z3656,Z7835,(R Z533 u12 12)⟩,⟨Z1402,Z4753,Z1402,Z1402⟩,⟨Z2237,Z5535,Z2237,Z2237⟩,⟨(R u64 Z2855 64),Z6422,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z3866,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u93 Z1530 93),(R (R Z4914 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2333 45),(R Z5746 u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3020,(R Z6616 u104 104),Z3020,Z3020⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42963 ok42963)
