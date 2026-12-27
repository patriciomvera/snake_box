import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s35651 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 1130537660177088582) (lf 57349)) (node (lf 990895282651873428) (lf 864790088998453300) (lf 9002902921859335503928) (lf 990895282651873428)) (node (lf 12685058221) (lf 1144000075715706908) (lf 12685058221) (lf 12685058221)) (node (lf 7315693637) (lf 963875879145537600) (lf 7315693637) (lf 7315693637))) (node (node (lf 13355901063) (lf 3178857) (lf 8560172030501967134728) (lf 13355901063)) (node (lf 11745468587) (lf 1144031966183538774) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 9371900839435329765406) (lf 1630279) (lf 1630279)) (node (lf 69826572574827) (lf 1130531058946473992) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1450125) (lf 963853888912908312) (lf 9445471638550141501462) (lf 1450125)) (node (lf 1369129474381430828) (lf 7895990173451506008088) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 134705007206597) (lf 6641611587432091074604) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310192311) (lf 1130504671472320532) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615985488019) (lf 107212987826206) (lf 6789194543922755797030) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 117658213859356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827019) (lf 95662612480046) (lf 1827019) (lf 1827019)) (node (lf 3187075) (lf 1071947981182058534) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335431) (lf 3522881) (lf 1071984265065775208) (lf 1335431)) (node (lf 6510092319) (lf 954863187500105782) (lf 9445624786226239815748) (lf 6510092319)) (node (lf 12953575583) (lf 7084324430306089467934) (lf 12953575583) (lf 12953575583)) (node (lf 7449944167) (lf 116555749425224) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 3342709) (lf 6493992581253686394892) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 702645109585575960) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933166948361) (lf 105564793733166) (lf 48933166948361) (lf 48933166948361)) (node (lf 70926084202605) (lf 1130494775330652172) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 29139004497941) (lf 878297595318222876) (lf 7969876227838769135638) (lf 29139004497941)) (node (lf 12282388627) (lf 819738701508034584) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038389123694614) (lf 819749696624312364) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443580601) (lf 738675561106538518) (lf 16443580601) (lf 16443580601))) (node (node (lf 31337759301653) (lf 1597512) (lf 8781713119864653971494) (lf 31337759301653)) (node (lf 101717107974297) (lf 6715398554930970476572) (lf 101717107974297) (lf 101717107974297)) (node (lf 6241820701) (lf 1144009971320356910) (lf 6241820701) (lf 6241820701)) (node (lf 3260681) (lf 1071953478740197424) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630683653) (lf 3457357) (lf 1153059509154873452) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 107215269396544) (lf 8707908146763358076998) (lf 10773132750418740527108)) (node (lf 141300197744817) (lf 9371729702649489375262) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040911015) (lf 963886876006727764) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537246853) (lf 3383707) (lf 9076861010750892507148) (lf 10537246853)) (node (lf 26941189349415) (lf 711652310450946072) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939107644646129676) (lf 105565330604086) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577896691) (lf 1098963530625744908) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190661) (lf 1144000075715338268) (lf 9445831926520331796502) (lf 99516071190661)) (node (lf 101716973740197) (lf 83570400526360) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106603593) (lf 954857685445673004) (lf 48934106603593) (lf 48934106603593)) (node (lf 1711438234930479196) (lf 747687708499165220) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 5973155865) (lf 810742501865848876) (lf 8707746005082144538672) (lf 5973155865)) (node (lf 417819) (lf 7084369465202851627036) (lf 417819) (lf 417819)) (node (lf 2089183) (lf 1144013269854945332) (lf 2089183) (lf 2089183)) (node (lf 3211543) (lf 1130531062167699512) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2617319431) (lf 3440987) (lf 9002749773083725561864) (lf 2617319431)) (node (lf 10847144912193109418018) (lf 7516815395) (lf 9445795942803289505896) (lf 10847144912193109418018)) (node (lf 1630403) (lf 864777994706092062) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 1130485978969063432) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171591) (lf 783715955561054232) (lf 6789077440436839301140) (lf 1171591)) (node (lf 131403519221927) (lf 6641602569237720039448) (lf 131403519221927) (lf 131403519221927)) (node (lf 1744981) (lf 786504) (lf 1744981) (lf 1744981)) (node (lf 69826975260759) (lf 972862741193359374) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 47830836387863) (lf 864780749256523806) (lf 8560172045895129923620) (lf 47830836387863)) (node (lf 65424767508531) (lf 7084261378811794538524) (lf 65424767508531) (lf 65424767508531)) (node (lf 14564368537) (lf 810743597954924590) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099197104318) (lf 1071946881670430756) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 972878684850651272) (lf 1144008874291871788) (lf 8781713125362212110384) (lf 972878684850651272)) (node (lf 2056347) (lf 85769423749148) (lf 2056347) (lf 2056347)) (node (lf 1876131) (lf 100063074910262) (lf 1876131) (lf 1876131)) (node (lf 3211559) (lf 1071964473856475204) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155655) (lf 3178809) (lf 1153059506604736582) (lf 155655)) (node (lf 2080563215) (lf 954862082686738484) (lf 9002983986652628320312) (lf 2080563215)) (node (lf 4362592311) (lf 100066161770526) (lf 4362592311) (lf 4362592311)) (node (lf 6778560549) (lf 7896161332227578953792) (lf 6778560549) (lf 6778560549))) (node (node (lf 40133852209159) (lf 3309929) (lf 8560181037701221892104) (lf 40133852209159)) (node (lf 15772016811) (lf 139648916504672) (lf 15772016811) (lf 15772016811)) (node (lf 12027736550504384708614) (lf 86868935573534) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 69826572574767) (lf 1130534357481406472) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1543675923) (lf 83570400452632) (lf 6789194535126662774806) (lf 1543675923)) (node (lf 106114751783085) (lf 6715425574329711493144) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002018649834406036) (lf 7895990184446622285868) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896665) (lf 891797948303196180) (lf 16577896665) (lf 16577896665))) (node (node (lf 118208171532423) (lf 11544059948) (lf 9445525690541763067942) (lf 118208171532423)) (node (lf 9076653869361651826838) (lf 6420241642551826022428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056403) (lf 963865983540887598) (lf 2056403) (lf 2056403)) (node (lf 3285391) (lf 828759098861748272) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 3227973) (lf 1108013062084804712) (lf 1335443)) (node (lf 6510092313) (lf 1144014371850010678) (lf 9076770969544670511172) (lf 6510092313)) (node (lf 17114325175) (lf 774706003769131038) (lf 17114325175) (lf 17114325175)) (node (lf 7986864231) (lf 139646433230920) (lf 7986864231) (lf 7986864231))) (node (node (lf 1155085) (lf 3342711) (lf 7305793435686459179020) (lf 1155085)) (node (lf 130304007577765) (lf 702645112269930520) (lf 130304007577765) (lf 130304007577765)) (node (lf 5167996939) (lf 11677728814) (lf 5167996939) (lf 5167996939)) (node (lf 70926084202545) (lf 882790748511567884) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 83417800140907063963435012) (lf 864776894858919964) (lf 7969885235038023893014) (lf 83417800140907063963435012)) (node (lf 31339638579237) (lf 864774696439644184) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415303) (lf 7822284272944942678060) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248755897) (lf 1130500273559961622) (lf 17248755897) (lf 17248755897))) (node (node (lf 5972893719) (lf 1335392) (lf 9445804913718660546598) (lf 5972893719)) (node (lf 12416639129) (lf 7822203199355556839452) (lf 12416639129) (lf 12416639129)) (node (lf 14832803997) (lf 864790089602433076) (lf 14832803997) (lf 14832803997)) (node (lf 3195149) (lf 1107982273275625499) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 3424597) (lf 1153059509289091182) (lf 11074084997)) (node (lf 88255274414894044026257412) (lf 1144019866924613667) (lf 9445795924111591833670) (lf 88255274414894044026257412)) (node (lf 869299194305118384) (lf 7822230222052832739358) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1908841) (lf 1144030862041284692) (lf 1908841) (lf 1908841))) (node (node (lf 774704907278172292) (lf 3506559) (lf 9076590795872761413646) (lf 774704907278172292)) (node (lf 61026184060967) (lf 95667712540696) (lf 61026184060967) (lf 61026184060967)) (node (lf 1827015) (lf 12214730806) (lf 1827015) (lf 1827015)) (node (lf 9224480056519836713138) (lf 1153059502712422412) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525670533) (lf 13087522846) (lf 6789194542823244169252) (lf 117108525670533)) (node (lf 134702591025317) (lf 9371900836136794882072) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106505241) (lf 963864885774172204) (lf 48934106505241) (lf 48934106505241)) (node (lf 1711431637323710524) (lf 828752501791981604) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 119307280507029) (lf 864785690951942188) (lf 7969885249331675054128) (lf 119307280507029)) (node (lf 1548459) (lf 7896026204447548293148) (lf 1548459) (lf 1548459)) (node (lf 8657838175) (lf 963869282746941492) (lf 8657838175) (lf 8657838175)) (node (lf 3522845) (lf 1130538758749208632) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764852231) (lf 3375457) (lf 7969786148149640167432) (lf 4764852231)) (node (lf 100617059360903) (lf 139651063988300) (lf 9445831973799331790956) (lf 100617059360903)) (node (lf 46734412161093) (lf 864777996316704798) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129722712141) (lf 1130494775062216712) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10671480971) (lf 819744752580083736) (lf 9445525680646158417940) (lf 10671480971)) (node (lf 131403384938639) (lf 774702703892070424) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 14362001484) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086116386390102) (lf 1062934733740933134) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 84022336846697872777953286) (lf 86866250981406) (lf 8560181053094384680996) (lf 84022336846697872777953286)) (node (lf 65424633258023) (lf 7895918118056491204636) (lf 65424633258023) (lf 65424633258023)) (node (lf 761883) (lf 819750794793762862) (lf 761883) (lf 761883)) (node (lf 8658083937) (lf 1153059504323035172) (lf 8658083937) (lf 8658083937))) (node (node (lf 221203) (lf 819750800632234030) (lf 9076870037741356564528) (lf 221203)) (node (lf 4362575917) (lf 85768350040092) (lf 4362575917) (lf 4362575917)) (node (lf 1892515) (lf 1144014369366573110) (lf 1892515) (lf 1892515)) (node (lf 3326247) (lf 1130538759554515012) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548883) (lf 3391803) (lf 1130533263338471512) (lf 548883)) (node (lf 999903581552459926) (lf 98963563241524) (lf 9003074058645175894072) (lf 999903581552459926)) (node (lf 4228309039) (lf 116558836432926) (lf 4228309039) (lf 4228309039)) (node (lf 15638241445) (lf 963875879816708160) (lf 15638241445) (lf 15638241445))) (node (node (lf 9740205143286557491204) (lf 3211631) (lf 8707836055084459556872) (lf 9740205143286557491204)) (node (lf 26941055082509) (lf 139651063988336) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575395639430) (lf 98967589650476) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13503584177088541540398) (lf 1153059502443986952) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 12013707411) (lf 1144021517937393688) (lf 9002803823975835500566) (lf 12013707411)) (node (lf 105564995961004) (lf 7822230218754297856024) (lf 105564995961004) (lf 105564995961004)) (node (lf 1761367) (lf 7084360466799689891884) (lf 1761367) (lf 1761367)) (node (lf 17249001657) (lf 1044920335634071572) (lf 17249001657) (lf 17249001657))) (node (node (lf 7895918115861830975622) (lf 13087653934) (lf 9445615762534310641702) (lf 7895918115861830975622)) (node (lf 31339772813337) (lf 774704902646890524) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956932425629850) (lf 954858784957300782) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3416479) (lf 1130512369932877872) (lf 3416479) (lf 3416479)))) (node (node (node (lf 872488965) (lf 3211591) (lf 1071986461069115419) (lf 872488965)) (node (lf 1297089473536032792) (lf 105558217089088) (lf 9003074065242245660740) (lf 1297089473536032792)) (node (lf 1581121) (lf 6715398556030482104350) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 1144030862041055308) (lf 7986798631) (lf 7986798631))) (node (node (lf 42334217674757) (lf 3375485) (lf 7969885229540465754124) (lf 42334217674757)) (node (lf 130303739076749) (lf 6420178589958019465240) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710789) (lf 105565196386356) (lf 59928551710789) (lf 59928551710789)) (node (lf 13577380161132323242088) (lf 972862741059141644) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 86321931657363) (lf 85767007789084) (lf 8781623039076013375510) (lf 86321931657363)) (node (lf 33538930286629) (lf 864774698855563288) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571270) (lf 94563100852268) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153056760913395896) (lf 891797948437413910) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1677893641) (lf 1597552) (lf 8707691961886615994416) (lf 1677893641)) (node (lf 12953526425) (lf 9371729701549977747484) (lf 12953526425) (lf 12953526425)) (node (lf 8523620447) (lf 864790092018352180) (lf 8523620447) (lf 8523620447)) (node (lf 3162383) (lf 1153059505128341552) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221601413) (lf 3408215) (lf 5534689829625983565832) (lf 13221601413)) (node (lf 125906229436549) (lf 117653516124227) (lf 9076861052532334362712) (lf 125906229436549)) (node (lf 1153027620231119024) (lf 9371756724247253647390) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1621353597059760200) (lf 139646433362016) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1215988393071165446) (lf 702645109250031640) (lf 7969885230639977381902) (lf 1215988393071165446)) (node (lf 34637770711055) (lf 10201137176) (lf 34637770711055) (lf 34637770711055)) (node (lf 1958031) (lf 116561118134336) (lf 1958031) (lf 1958031)) (node (lf 13724904574675183108148) (lf 1130493675953225742) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7822122132367603810436) (lf 783715955963707422) (lf 8560081973902582349860) (lf 7822122132367603810436)) (node (lf 6936804533563976614036) (lf 83570400690200) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287234073) (lf 1144008871808729132) (lf 53332287234073) (lf 53332287234073)) (node (lf 14093889002893308969022) (lf 891802896575283236) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 101715094446217) (lf 94568939356204) (lf 9076689893756261417008) (lf 101715094446217)) (node (lf 1564843) (lf 864776895462899740) (lf 1564843) (lf 1564843)) (node (lf 827459) (lf 864791189114060854) (lf 827459) (lf 827459)) (node (lf 3244321) (lf 1130512371275055172) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 7305739390291907379208) (lf 9597689991)) (node (lf 1035927981531652258) (lf 116561319559252) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926090784102505085681668) (lf 954849988058906654) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315497005) (lf 882790748243132424) (lf 7315497005) (lf 7315497005))) (node (node (lf 9597722761) (lf 89620398800920) (lf 8560172037099036901396) (lf 9597722761)) (node (lf 8781505959783715651726) (lf 774702706307989528) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762974726246480931749908) (lf 117661971955796) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783975) (lf 1153059502846640142) (lf 17114783975) (lf 17114783975))) (node (node (lf 100615582834835) (lf 954870333990141982) (lf 8707836070477622345764) (lf 100615582834835)) (node (lf 93696104730988573316399126) (lf 94568469331996) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 680011) (lf 9371765740242601426990) (lf 680011) (lf 680011)) (node (lf 70927023611969) (lf 882796796832153638) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1269899) (lf 95662612439086) (lf 7969876246530466807864) (lf 1269899)) (node (lf 4094074909) (lf 954848889352650780) (lf 4094074909) (lf 4094074909)) (node (lf 1990851) (lf 100063075106870) (lf 1990851) (lf 1990851)) (node (lf 3506477) (lf 1130522267014070342) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1130538760896692312) (lf 1335429)) (node (lf 4362330141) (lf 864791188510081078) (lf 9445831945212029468728) (lf 4362330141)) (node (lf 8523341871) (lf 139648580960286) (lf 8523341871) (lf 8523341871)) (node (lf 16443547845) (lf 1144019866924875840) (lf 16443547845) (lf 16443547845))) (node (node (lf 10268778629) (lf 3408241) (lf 9445777875628221857800) (lf 10268778629)) (node (lf 90673421238059478307651620) (lf 6420169582758764707864) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57730333745223) (lf 11543511084) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911023) (lf 698140415009931276) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 10940022812) (lf 7969822184643240591382) (lf 1220629)) (node (lf 7717969971) (lf 7084369463003828371480) (lf 7717969971) (lf 7717969971)) (node (lf 65426780905495) (lf 810742498443296812) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248985321) (lf 1071941933398343700) (lf 17248985321) (lf 17248985321))) (node (node (lf 7896026205551422750854) (lf 12886237248) (lf 8707836071577133973542) (lf 7896026205551422750854)) (node (lf 1405154423445291032) (lf 774704904257503260) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 794717) (lf 963865985285799982) (lf 794717) (lf 794717)) (node (lf 3547567) (lf 1130531061630828592) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 1130537662727225452) (lf 1409392645)) (node (lf 1368227) (lf 963875879145463872) (lf 8560262136579375169606) (lf 1368227)) (node (lf 70922862534705) (lf 7822203200455068467230) (lf 70922862534705) (lf 70922862534705)) (node (lf 15638257863) (lf 7516979276) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797121270128132100) (lf 3473789) (lf 9002983962463372509196) (lf 9887797121270128132100)) (node (lf 8707709976289488486540) (lf 711652308840333336) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124504285601153092) (lf 117659824472116) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13577380161132188991536) (lf 1062934733606715404) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 117108525670547) (lf 85768349966364) (lf 9003074039953478221846) (lf 117108525670547)) (node (lf 64324987297813) (lf 83570400493592) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061472918) (lf 963864884029259820) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089211) (lf 1130531059885998102) (lf 2089211) (lf 2089211))) (node (node (lf 48929945329673) (lf 783720896249823267) (lf 9445561724836340236336) (lf 48929945329673)) (node (lf 499739) (lf 7822230220953321111580) (lf 499739) (lf 499739)) (node (lf 8523603999) (lf 1144013269854912564) (lf 8523603999) (lf 8523603999)) (node (lf 3178773) (lf 1130512370469748792) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7231862348606289805445) (lf 3211609) (lf 6789077433839769534472) (lf 7231862348606289805445)) (node (lf 1026919682161262724) (lf 116561319460940) (lf 9445831962804215513176) (lf 1026919682161262724)) (node (lf 581699) (lf 7896026205547059920926) (lf 581699) (lf 581699)) (node (lf 13355938164705535279146) (lf 1130481580922486792) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 10671480971) (lf 10939990040) (lf 8707908115977032499214) (lf 10671480971)) (node (lf 91277957943850287122169870) (lf 10201333784) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430150867) (lf 139650862661696) (lf 14430150867) (lf 14430150867)) (node (lf 16443547829) (lf 882790748645785614) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230220957885309060) (lf 810734798842003486) (lf 9445525689442251440164) (lf 7822230220957885309060)) (node (lf 9002857884217955877012) (lf 6346391615862070296604) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691792317210304249880) (lf 810743595539005486) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 141304358887615) (lf 1044925283906158628) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 828746454143238280) (lf 94564442988588) (lf 9002983982254581809200) (lf 828746454143238280)) (node (lf 1466523) (lf 9371810766343270563868) (lf 1466523) (lf 1466523)) (node (lf 106994141370981130044981282) (lf 864791191529979958) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260709) (lf 1044942876092203076) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134610055) (lf 3195235) (lf 9002839845076273135624) (lf 10134610055)) (node (lf 1400875) (lf 117654187327555) (lf 1400875) (lf 1400875)) (node (lf 125358554259650) (lf 1144001175227039774) (lf 125358554259650) (lf 125358554259650)) (node (lf 15906717868) (lf 972852292208517128) (lf 15906717868) (lf 15906717868))) (node (node (lf 1171593) (lf 107212584878104) (lf 9076861015148939018260) (lf 1171593)) (node (lf 35737416622125) (lf 7084333434206809341976) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510599237829) (lf 14362214486) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577781943) (lf 1130494775867523092) (lf 16577781943) (lf 16577781943))) (node (node (lf 118208171548823) (lf 107212987695134) (lf 8781713118765142343716) (lf 118208171548823)) (node (lf 135802102669479) (lf 105563585773596) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810635) (lf 7896071250339426730030) (lf 1810635) (lf 1810635)) (node (lf 70926084087873) (lf 1130522264866586662) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 6241361933) (lf 95668451278894) (lf 9445615772429915291704) (lf 6241361933)) (node (lf 499741) (lf 963856089681149980) (lf 499741) (lf 499741)) (node (lf 7315726437) (lf 954868679756546112) (lf 7315726437) (lf 7315726437)) (node (lf 3211569) (lf 1130533262130511942) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90117) (lf 3408183) (lf 1107994367903711259) (lf 90117)) (node (lf 990895282651873420) (lf 878307492533633076) (lf 9445624779629170049080) (lf 990895282651873420)) (node (lf 12685058205) (lf 94568603549726) (lf 12685058205) (lf 12685058205)) (node (lf 7315693605) (lf 105559559340096) (lf 7315693605) (lf 7315693605))) (node (node (lf 13356032135) (lf 3211625) (lf 8707745983091911983112) (lf 13356032135)) (node (lf 11611234443) (lf 10939662432) (lf 11611234443) (lf 11611234443)) (node (lf 12027736550504451858498) (lf 963857188119035934) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 62129856929839) (lf 1062934733338279944) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1450121) (lf 963877532842246168) (lf 6494001593950499291158) (lf 1450121)) (node (lf 1369155862660497452) (lf 783709904489005080) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 134704470204565) (lf 6715398563727063498796) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372058511608756486326) (lf 882786895388696596) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118208171532435) (lf 1144003926154002462) (lf 8707655927592038826022) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 10469769244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056415) (lf 954858784151896110) (lf 2056415) (lf 2056415)) (node (lf 3195139) (lf 1130537658029604902) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3547567) (lf 1130534363923857512) (lf 1597575)) (node (lf 4362313753) (lf 954863182198366262) (lf 8560262135479863541828) (lf 4362313753)) (node (lf 17114341567) (lf 774706002426953758) (lf 17114341567) (lf 17114341567)) (node (lf 7986815079) (lf 1144030862041055304) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624254603) (lf 3211639) (lf 9445525676248111906828) (lf 13624254603)) (node (lf 97318390292621) (lf 702645109854011416) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259970569) (lf 11677532206) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856946225) (lf 792718755963994124) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46732801155093) (lf 810733699330375708) (lf 8560172038198548529174) (lf 46732801155093)) (node (lf 16308953267) (lf 819738702581776408) (lf 16308953267) (lf 16308953267)) (node (lf 119311441748167) (lf 819749697698054188) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443449529) (lf 1130493676490096662) (lf 16443449529) (lf 16443449529))) (node (node (lf 48929945346069) (lf 1335372) (lf 9003074048749571244070) (lf 48929945346069)) (node (lf 12416639157) (lf 7084333436405832597532) (lf 12416639157) (lf 12416639157)) (node (lf 761933) (lf 7822239241346715402292) (lf 761933) (lf 761933)) (node (lf 3293449) (lf 1130534360165761072) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3490125) (lf 1099009161364930670) (lf 4630814725)) (node (lf 10773348927599370608674) (lf 105564055928896) (lf 9445777909713082318918) (lf 10773348927599370608674)) (node (lf 141300197728441) (lf 7084360459103108497438) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577781959) (lf 9371909876321398472788) (lf 16577781959) (lf 16577781959))) (node (node (lf 11610988677) (lf 3408255) (lf 9445795892225754628108) (lf 11610988677)) (node (lf 26941189349391) (lf 711652311524687896) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124504285601103884) (lf 12214403126) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16577880275) (lf 1107970729880502284) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108257235077) (lf 1144021518205829148) (lf 6494001601647080685604) (lf 117108257235077)) (node (lf 101716973740181) (lf 1143997876692156440) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106603545) (lf 954857686519414828) (lf 48934106603545) (lf 48934106603545)) (node (lf 1711438234930479164) (lf 1130494776941264932) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 48932092846089) (lf 810742495423397932) (lf 8781532981377116962864) (lf 48932092846089)) (node (lf 11584834534455200006170) (lf 819740898920677404) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1826975) (lf 954862083492184116) (lf 1826975) (lf 1826975)) (node (lf 3277079) (lf 1062950677531951160) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764803079) (lf 3473755) (lf 9445471630853560107016) (lf 4764803079)) (node (lf 10847144907794593103878) (lf 10939662412) (lf 9076870070726705397868) (lf 10847144907794593103878)) (node (lf 1663171) (lf 864777994974527518) (lf 1663171) (lf 1663171)) (node (lf 9224444023324234301610) (lf 738675560167014408) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745353871) (lf 878297595049787416) (lf 6493992585651732906004) (lf 11745353871)) (node (lf 131403384971431) (lf 6715389545532692463640) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610181) (lf 917576) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826975162455) (lf 1130522263255973902) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 47832447000599) (lf 864777994370547742) (lf 8707745998485074772004) (lf 47832447000599)) (node (lf 31339772698647) (lf 711654507863588892) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311374647448) (lf 9371756733043346669614) (lf 119311374647448) (lf 119311374647448)) (node (lf 9408965512754617893054) (lf 1130534359360454692) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269787) (lf 1144008871808360492) (lf 9003074054247129382960) (lf 1269787)) (node (lf 9224227824150015983770) (lf 1144000075715379228) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925351) (lf 1144014369366540342) (lf 1925351) (lf 1925351)) (node (lf 3227943) (lf 1130534361507938372) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548871) (lf 3211577) (lf 1044953871208480856) (lf 548871)) (node (lf 86441664369572064459407374) (lf 963869282075697204) (lf 9445705844422462865464) (lf 86441664369572064459407374)) (node (lf 4362592303) (lf 105563719991326) (lf 4362592303) (lf 4362592303)) (node (lf 15906709733) (lf 954868680561950784) (lf 15906709733) (lf 15906709733))) (node (node (lf 1188963496369373188) (lf 3342697) (lf 8707754990291166740488) (lf 1188963496369373188)) (node (lf 8633859947400709554314) (lf 139646433230915) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15503909063) (lf 1144001175227203614) (lf 15503909063) (lf 15503909063)) (node (lf 69826438324271) (lf 1098963530357309448) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3422740499) (lf 107212585173016) (lf 7305703369191469744150) (lf 3422740499)) (node (lf 11879702701) (lf 7084360455804573614104) (lf 11879702701) (lf 11879702701)) (node (lf 9002984002601856041108) (lf 783720899605282860) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577896633) (lf 1130512368053829652) (lf 16577896633) (lf 16577896633))) (node (node (lf 118209782210711) (lf 13087637548) (lf 7305793449980110340134) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 6641602571436743295004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 95663954690094) (lf 1728667) (lf 1728667)) (node (lf 3293443) (lf 882802294390292528) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3293509) (lf 1130538761970434152) (lf 1597587)) (node (lf 1297071879068287000) (lf 1144014369366499382) (lf 9445705851019532632132) (lf 1297071879068287000)) (node (lf 12819226783) (lf 774706004842872862) (lf 12819226783) (lf 12819226783)) (node (lf 7449927751) (lf 139646433361992) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740957888523) (lf 3449251) (lf 7969876222341210996748) (lf 24740957888523)) (node (lf 103915728511117) (lf 9371648634557661675544) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925323) (lf 11677859886) (lf 1925323) (lf 1925323)) (node (lf 62129722695729) (lf 1130511268005314572) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 83418980732527781374738436) (lf 878307490923020316) (lf 8560181045397803286550) (lf 83418980732527781374738436)) (node (lf 64325255864371) (lf 7822284261949826400280) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311441649815) (lf 7896071249239915102252) (lf 119311441649815) (lf 119311441649815)) (node (lf 15638143161) (lf 1130504671606538262) (lf 15638143161) (lf 15638143161))) (node (node (lf 31337759301641) (lf 786499) (lf 7231952435987167510576) (lf 31337759301641)) (node (lf 106115288703129) (lf 7895990175650529263644) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832795804) (lf 7822284277342989189172) (lf 14832795804) (lf 14832795804)) (node (lf 3244301) (lf 1107982275759226928) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3473749) (lf 1130538762775740532) (lf 13221568645)) (node (lf 99517413499013) (lf 1144019866924638272) (lf 9445831952908610863174) (lf 99517413499013)) (node (lf 9445602264933595545776) (lf 7896017198347805163550) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13282160193960349040712) (lf 117655261151318) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1171471) (lf 3539327) (lf 7305793436785970806798) (lf 1171471)) (node (lf 61026184060943) (lf 98966247473176) (lf 61026184060943) (lf 61026184060943)) (node (lf 1958087) (lf 139650191573046) (lf 1958087) (lf 1958087)) (node (lf 2007157) (lf 698139315632504846) (lf 2007157) (lf 2007157))) (node (node (lf 117110136348821) (lf 774708756708950046) (lf 7231916400593078714404) (lf 117110136348821)) (node (lf 134702591025301) (lf 963853889584152600) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287332425) (lf 9371909854331165917228) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089087) (lf 1130504672546062372) (lf 2089087) (lf 2089087))) (node (node (lf 101715094462601) (lf 878307491996762156) (lf 8560181059691454447664) (lf 101715094462601)) (node (lf 1548443) (lf 819740900531290140) (lf 1548443) (lf 1548443)) (node (lf 8657838169) (lf 98963563479092) (lf 8657838169) (lf 8657838169)) (node (lf 3359007) (lf 1153059505665212472) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617434119) (lf 3408225) (lf 8707655911099364409352) (lf 2617434119)) (node (lf 127005875364007) (lf 963886874261880899) (lf 9445840980998586548332) (lf 127005875364007)) (node (lf 42336097181701) (lf 864777997390446622) (lf 42336097181701) (lf 42336097181701)) (node (lf 7584194637) (lf 792718755695558664) (lf 7584194637) (lf 7584194637))) (node (node (lf 11745222795) (lf 819738699561877528) (lf 7969822183543728963604) (lf 11745222795)) (node (lf 7010555477762724118670) (lf 7822194189957278826520) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 102762974726248130400632900) (lf 786508) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13798700558169410289718) (lf 1071941932995690510) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 84023517438318590189256710) (lf 86866519416862) (lf 8707755005684329529380) (lf 84023517438318590189256710)) (node (lf 65424633159703) (lf 711654509474201628) (lf 65424633159703) (lf 65424633159703)) (node (lf 778323) (lf 7896026214343152943150) (lf 778323) (lf 778323)) (node (lf 8658083905) (lf 792724804284579878) (lf 8658083905) (lf 8658083905))) (node (node (lf 1286299) (lf 864786790463569966) (lf 9445831940813982957616) (lf 1286299)) (node (lf 4362575901) (lf 85769423781916) (lf 4362575901) (lf 4362575901)) (node (lf 1990891) (lf 954863183003811894) (lf 1990891) (lf 1990891)) (node (lf 3375405) (lf 1153059506470518852) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 1071975468972752984) (lf 77978150488493595035746308)) (node (lf 999903581552459918) (lf 1144013272338382900) (lf 9076861034940148318264) (lf 999903581552459918)) (node (lf 4228309023) (lf 117658348077086) (lf 4228309023) (lf 4228309023)) (node (lf 16443613413) (lf 963875880890449984) (lf 16443613413) (lf 16443613413))) (node (node (lf 1188989885655097350) (lf 3285391) (lf 9002983960264349253640) (lf 1188989885655097350)) (node (lf 59926672416805) (lf 5829873772398985314328) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933166964805) (lf 105564659515436) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114718443) (lf 698136016963354636) (lf 17114718443) (lf 17114718443))) (node (node (lf 12013723795) (lf 734173611149213724) (lf 9076590800270807924758) (lf 12013723795)) (node (lf 1466419) (lf 810731502253277208) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 810742496027377708) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577798361) (lf 1130531059751780372) (lf 16577798361) (lf 16577798361))) (node (node (lf 7896026205551489900690) (lf 12080930868) (lf 7969885243834116915238) (lf 7896026205551489900690)) (node (lf 35737953558553) (lf 774704902915325980) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 954858786031042606) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 972874286937866288) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 1071986464089030764) (lf 1409359877)) (node (lf 303139) (lf 107215269232704) (lf 9076861041537218084932) (lf 303139)) (node (lf 4362592313) (lf 7084333437505344225310) (lf 4362592313) (lf 4362592313)) (node (lf 6912794663) (lf 117654187327564) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217805837) (lf 3391869) (lf 8560181039900245147660) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 6641539518842936737816) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 12080185396) (lf 42336231399437) (lf 42336231399437)) (node (lf 111225898279995991999184944) (lf 1130522263121756172) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 99516071190675) (lf 954848888547205148) (lf 9445705825730765193238) (lf 99516071190675)) (node (lf 31339638464533) (lf 9371810764144247308312) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 954857684640268332) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1108019664322756792) (lf 1130512368188047382) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 3825410069) (lf 17046986878) (lf 8781478938181588418608) (lf 3825410069)) (node (lf 864792845495992472) (lf 7084360458003596869660) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510338079) (lf 9371810779537410097204) (lf 6510338079) (lf 6510338079)) (node (lf 3244303) (lf 882806692436803640) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 6789068426640514777096) (lf 11074183301)) (node (lf 810742502000967812) (lf 139646433034307) (lf 9445795934007196483672) (lf 810742502000967812)) (node (lf 1153027620096901296) (lf 7084369466302363254814) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1621357445551800392) (lf 698134917183275016) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1215997189164187654) (lf 878287699444989976) (lf 8560181040999756775438) (lf 1215997189164187654)) (node (lf 61026049777679) (lf 10201169944) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040648847) (lf 117660629778496) (lf 16040648847) (lf 16040648847)) (node (lf 16443662549) (lf 747682759824424974) (lf 16443662549) (lf 16443662549))) (node (node (lf 7822230220957885309074) (lf 783713201077731358) (lf 8707655926492527198244) (lf 7822230220957885309074)) (node (lf 9002857885867424759972) (lf 1143997876692320280) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691792317210438565912) (lf 6715425586424339398702) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 14093889002893308837950) (lf 1130512369127571492) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 119307280490633) (lf 107213927055404) (lf 9445624775231123537968) (lf 119307280490633)) (node (lf 1564827) (lf 7822284264148849655836) (lf 1564827) (lf 1564827)) (node (lf 876647) (lf 7822284278442500816950) (lf 876647) (lf 876647)) (node (lf 3178789) (lf 972885277557686299) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 7969822176946659196936) (lf 10134560903)) (node (lf 1035923583015338118) (lf 116559172206676) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681079912863791333380) (lf 963857187447865374) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906717924) (lf 1130511267736879112) (lf 15906717924) (lf 15906717924))) (node (node (lf 11879440525) (lf 83567716098072) (lf 7969885233938512265236) (lf 11879440525)) (node (lf 8781505959783715618958) (lf 9371720692151699734552) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726248130400518164) (lf 14227865684) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114783959) (lf 698140415546802196) (lf 17114783959) (lf 17114783959))) (node (node (lf 118207768879251) (lf 963857187447791646) (lf 8781623046772594769956) (lf 118207768879251)) (node (lf 101717107957927) (lf 95667980976156) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765570287955020955674) (lf 864786790799114286) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 8657969249) (lf 1130511269750145062) (lf 8657969249) (lf 8657969249))) (node (node (lf 1286173) (lf 954858789453594670) (lf 8560172056890246201400) (lf 1286173)) (node (lf 499765) (lf 954848890426392604) (lf 499765) (lf 499765)) (node (lf 1990819) (lf 1144014369366736950) (lf 1990819) (lf 1990819)) (node (lf 3359023) (lf 1044943975603830854) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1153059507812696152) (lf 1597573)) (node (lf 6509813789) (lf 100066497462326) (lf 7969885260326791331908) (lf 6509813789)) (node (lf 8523341855) (lf 6420241643651337650206) (lf 8523341855) (lf 8523341855)) (node (lf 16443547813) (lf 1144019866925006912) (lf 16443547813) (lf 16443547813))) (node (node (lf 83572078723204) (lf 3457393) (lf 9076861008551869251592) (lf 83572078723204)) (node (lf 90673421184014633310388236) (lf 6641530511643681980440) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48933166964745) (lf 11543642156) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114718383) (lf 738675560435449868) (lf 17114718383) (lf 17114718383))) (node (node (lf 15944596496403) (lf 13087506460) (lf 8707691947592964833302) (lf 15944596496403)) (node (lf 12282405043) (lf 819738699897421848) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 7084369473998944649260) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248985305) (lf 1130537656821645332) (lf 17248985305) (lf 17248985305))) (node (node (lf 1253401) (lf 13087801408) (lf 8781623047872106397734) (lf 1253401)) (node (lf 1405158271937331224) (lf 774704905331245084) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 6510321693) (lf 9371909855430677545006) (lf 6510321693) (lf 6510321693)) (node (lf 3178761) (lf 1062946276330831899) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3375437) (lf 1108015258624950299) (lf 2483134469)) (node (lf 1400995) (lf 963877535526600768) (lf 8707836089169320017990) (lf 1400995)) (node (lf 8657575985) (lf 7895990176750040891422) (lf 8657575985) (lf 8657575985)) (node (lf 15638257831) (lf 139646433230924) (lf 15638257831) (lf 15638257831))) (node (node (lf 10537246859) (lf 3506557) (lf 9445705820233207054348) (lf 10537246859)) (node (lf 8707709974640019669132) (lf 711652309108768792) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249052438445024641036) (lf 12080382004) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7986913395) (lf 1130533258238197772) (lf 7986913395) (lf 7986913395))) (node (node (lf 86321931657349) (lf 107212853477404) (lf 9076861016248450646038) (lf 86321931657349)) (node (lf 93089501971846011145191444) (lf 1143997876692123672) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798001593970114710) (lf 94564443062316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056435) (lf 1062934734277804054) (lf 2056435) (lf 2056435))) (node (node (lf 48932092846101) (lf 783720904101576748) (lf 7305793455477668479024) (lf 48932092846101)) (node (lf 516147) (lf 810733701276532764) (lf 516147) (lf 516147)) (node (lf 1827031) (lf 954862082686812212) (lf 1827031) (lf 1827031)) (node (lf 3195157) (lf 972878680487821339) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1105927) (lf 3277145) (lf 7969669054559328321544) (lf 1105927)) (node (lf 8412526040113556504708) (lf 117653516156995) (lf 8781713156148537688168) (lf 8412526040113556504708)) (node (lf 614467) (lf 819742000042917918) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 698139315229851656) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171595) (lf 774708756306296856) (lf 8781713106670514438158) (lf 1171595)) (node (lf 97318524510375) (lf 10201464856) (lf 97318524510375) (lf 97318524510375)) (node (lf 14295916691) (lf 622664) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 1130511268139532302) (lf 16443416757) (lf 16443416757))) (node (node (lf 1237015) (lf 819744752982736926) (lf 9445561718239270469668) (lf 1237015)) (node (lf 9002857885867424645268) (lf 6420178592157042720796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384981) (lf 7822230230848925761582) (lf 14564384981) (lf 14564384981)) (node (lf 9445881521099734106334) (lf 1130531060825522212) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 972861642219094152) (lf 94568939651116) (lf 9076770958549554233392) (lf 972861642219094152)) (node (lf 2056371) (lf 954848888547246108) (lf 2056371) (lf 2056371)) (node (lf 1892581) (lf 9371810780636921724982) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 1130531062973005892) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3228003) (lf 9445561702846107680776) (lf 11208351879)) (node (lf 3154485291) (lf 117660831187030) (lf 3154485291) (lf 3154485291)) (node (lf 116561454579844) (lf 7896161313535881281566) (lf 116561454579844) (lf 116561454579844)) (node (lf 130307833233580) (lf 972862740790706184) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1450127) (lf 954852741401444376) (lf 9445795896623801139220) (lf 1450127)) (node (lf 62125695688749) (lf 783709902878392344) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704738771141) (lf 917600) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577650871) (lf 792718756500865044) (lf 16577650871) (lf 16577650871))) (node (node (lf 100615582834823) (lf 86868935073822) (lf 9076861023945032040484) (lf 100615582834823)) (node (lf 135802102669463) (lf 10469572636) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056413) (lf 864786792409727022) (lf 2056413) (lf 2056413)) (node (lf 17249067201) (lf 1044926383417786406) (lf 17249067201) (lf 17249067201))) (node (node (lf 85837127663780156267462668) (lf 1144009973803499566) (lf 7969885253729721565240) (lf 85837127663780156267462668)) (node (lf 12953559221) (lf 9371909845535072895004) (lf 12953559221) (lf 12953559221)) (node (lf 7852597349) (lf 105559559307328) (lf 7852597349) (lf 7852597349)) (node (lf 3244337) (lf 1071965573368102982) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 1130538759688732742) (lf 548869)) (node (lf 8117414155484147122316) (lf 98960878886964) (lf 8707836081472738623544) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 95668115193886) (lf 12684992669) (lf 12684992669)) (node (lf 7852564549) (lf 105560633081920) (lf 7852564549) (lf 7852564549))) (node (node (lf 7305658333200028598407) (lf 3228009) (lf 9445615746041636225032) (lf 7305658333200028598407)) (node (lf 15772000427) (lf 7516979267) (lf 15772000427) (lf 15772000427)) (node (lf 12027736542807803314182) (lf 963857189192777758) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 69826572574823) (lf 1130533257969762312) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 96766553849992) (lf 83569326710808) (lf 7969741119849947774998) (lf 96766553849992)) (node (lf 1369155863667154990) (lf 783709905562746904) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 9003002018649834406084) (lf 7084333445201925619756) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17249001717) (lf 882790749048438804) (lf 17249001717) (lf 17249001717))) (node (node (lf 118209782145171) (lf 1144001175226966046) (lf 8781442903887011250214) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 10469900316) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826971) (lf 95663954657326) (lf 1826971) (lf 1826971)) (node (lf 3219847) (lf 1130538757541249062) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 3178821) (lf 1099005862830047336) (lf 1204363)) (node (lf 6509797401) (lf 100062001127478) (lf 8707836088069808390212) (lf 6509797401)) (node (lf 12819292335) (lf 7822194193255813709854) (lf 12819292335) (lf 12819292335)) (node (lf 7047274567) (lf 117655261069384) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 3252619) (lf 9002839847275296391180) (lf 11476787339)) (node (lf 130303739125925) (lf 7895909108658213191704) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745161) (lf 11677564974) (lf 57730333745161) (lf 57730333745161)) (node (lf 70926084202601) (lf 1130500272888872972) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 29139004465157) (lf 819740898585133084) (lf 8707745990788493377558) (lf 29139004465157)) (node (lf 8929043885775664726162) (lf 9371765728147973521432) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748119) (lf 9371765739143089799212) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248887001) (lf 1130494776001740822) (lf 17248887001) (lf 17248887001))) (node (node (lf 1677910025) (lf 1597516) (lf 9076861025044543668262) (lf 1677910025)) (node (lf 106115288719513) (lf 783712101901647900) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241755165) (lf 819754094670823476) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 1098975076504469552) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3375445) (lf 1130537662861443182) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 105560633008192) (lf 9003074066341757288518) (lf 10773348923200854310916)) (node (lf 141300197728433) (lf 810734799177547806) (lf 141300197728433) (lf 141300197728433)) (node (lf 16577781927) (lf 116555749523540) (lf 16577781927) (lf 16577781927))) (node (node (lf 11611119757) (lf 3441023) (lf 7969669057857863204878) (lf 11611119757)) (node (lf 61026184060971) (lf 9371657641756916432920) (lf 61026184060971) (lf 61026184060971)) (node (lf 1663175) (lf 117659958689846) (lf 1663175) (lf 1663175)) (node (lf 16577880243) (lf 1130538755796418572) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136316053) (lf 10940039198) (lf 8707610890496253411364) (lf 117110136316053)) (node (lf 103916265447589) (lf 954846690329395224) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348809) (lf 9371900847131911159852) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711438234930348092) (lf 792723704772952100) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 84122774184073) (lf 819749701120606252) (lf 9002893910262034235440) (lf 84122774184073)) (node (lf 1564861) (lf 819740899189112860) (lf 1564861) (lf 1564861)) (node (lf 17114587295) (lf 954862084565925940) (lf 17114587295) (lf 17114587295)) (node (lf 3391773) (lf 1130533261190987832) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543626759) (lf 3490139) (lf 8707610875103090622472) (lf 1543626759)) (node (lf 10847144912192639614982) (lf 13087146060) (lf 9445804952201567518828) (lf 10847144912192639614982)) (node (lf 1728707) (lf 7822284265248361283614) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 1130493675550572552) (lf 1941613) (lf 1941613))) (node (node (lf 1302671) (lf 810737553325326360) (lf 6789194534027151147028) (lf 1302671)) (node (lf 131403384971407) (lf 7084324427007554584600) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972254741) (lf 17046683720) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975031351) (lf 1044920335231418382) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 30238650327059) (lf 878307491057238046) (lf 9445615761434799013924) (lf 30238650327059)) (node (lf 65424767508519) (lf 711654508132024348) (lf 65424767508519) (lf 65424767508519)) (node (lf 778333) (lf 7084369475098456277038) (lf 778333) (lf 778333)) (node (lf 2105473) (lf 1130537657895387172) (lf 2105473) (lf 2105473))) (node (node (lf 237595) (lf 1144021519279570988) (lf 9076861030542101807152) (lf 237595)) (node (lf 1548349) (lf 954848888547278876) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 963870381587398710) (lf 1990887) (lf 1990887)) (node (lf 3260711) (lf 1098986071620747332) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 155659) (lf 3277113) (lf 1130531064315183192) (lf 155659)) (node (lf 855771350710796430) (lf 98962489499700) (lf 8707908139066776682552) (lf 855771350710796430)) (node (lf 4362592287) (lf 10603790366) (lf 4362592287) (lf 4362592287)) (node (lf 16443580645) (lf 954868681635692608) (lf 16443580645) (lf 16443580645))) (node (node (lf 9740205143286557491204) (lf 3359083) (lf 9445624753240890982408) (lf 9740205143286557491204)) (node (lf 1417261) (lf 139651063988320) (lf 1417261) (lf 1417261)) (node (lf 14430036103) (lf 1144001175227334686) (lf 14430036103) (lf 14430036103)) (node (lf 13503521126143666995246) (lf 1130537656016338952) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 82814444134824463330082835) (lf 1144003925751349272) (lf 7969786155846221561878) (lf 82814444134824463330082835)) (node (lf 12953460911) (lf 810731500642664472) (lf 12953460911) (lf 12953460911)) (node (lf 9003002017000365523092) (lf 783720900679024684) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001705) (lf 972862741596012564) (lf 17249001705) (lf 17249001705))) (node (node (lf 118209782145159) (lf 11678277678) (lf 7969876236634862157862) (lf 118209782145159)) (node (lf 1515577) (lf 6715389547731715719196) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 95665028431918) (lf 2056395) (lf 2056395)) (node (lf 3326211) (lf 1130511270421233712) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 1153049058358591592) (lf 7158066364012550996100)) (node (lf 1297089471254331416) (lf 105557948653632) (lf 8707908145663846449220) (lf 1297089471254331416)) (node (lf 17114325167) (lf 9371720695450234617886) (lf 17114325167) (lf 17114325167)) (node (lf 7449927719) (lf 116554675683404) (lf 7449927719) (lf 7449927719))) (node (node (lf 42333143932939) (lf 3187075) (lf 8560172032700990390284) (lf 42333143932939)) (node (lf 103915460010125) (lf 86871619387416) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663115) (lf 139649654702126) (lf 1663115) (lf 1663115)) (node (lf 70926084186161) (lf 891797947766325260) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 83418980840614172431630340) (lf 89620667236380) (lf 8560262110191096102934) (lf 83418980840614172431630340)) (node (lf 29140480991253) (lf 7896071238244798824472) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415255) (lf 864785692898099244) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153056760913527000) (lf 882790749182656534) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 48929945346057) (lf 1597536) (lf 7305739412282139934768) (lf 48929945346057)) (node (lf 12953526453) (lf 783712103512260636) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 7896071253637961613364) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 1130538758212337712) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000375941) (lf 3539285) (lf 1153059509691744372) (lf 10000375941)) (node (lf 125906229502117) (lf 1144021520621748288) (lf 8707908156658962727000) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 810734800788160542) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1621357445551800420) (lf 1144031961552781398) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 25840603750407) (lf 107212852977692) (lf 7969876223440722624526) (lf 25840603750407)) (node (lf 25841409253391) (lf 100065759117336) (lf 25841409253391) (lf 25841409253391)) (node (lf 1630351) (lf 12885491776) (lf 1630351) (lf 1630351)) (node (lf 7852679253) (lf 698140415144149006) (lf 7852679253) (lf 7852679253))) (node (node (lf 117110136283269) (lf 774706001822973982) (lf 7305703376888051138596) (lf 117110136283269)) (node (lf 103915996881045) (lf 963853890657894424) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287332377) (lf 94565516967980) (lf 53332287332377) (lf 53332287332377)) (node (lf 70927023792239) (lf 882795697320525860) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 119307280507017) (lf 94568939323436) (lf 8707755012281399296048) (lf 119307280507017)) (node (lf 2056381) (lf 9371765730346996776988) (lf 2056381) (lf 2056381)) (node (lf 12987084341976450695256) (lf 1144013269855109172) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3490079) (lf 891820483057057819) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764917767) (lf 3440993) (lf 9445525674049088651272) (lf 4764917767)) (node (lf 127005875298439) (lf 963886881576763476) (lf 127005875298439) (lf 127005875298439)) (node (lf 55531042086981) (lf 9371810767442782191646) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584194605) (lf 1130500272620437512) (lf 7584194605) (lf 7584194605))) (node (node (lf 10671480967) (lf 864774695835664408) (lf 7305793440084505690132) (lf 10671480967)) (node (lf 8781505959783715651750) (lf 7895981166252251250712) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762089264516544363790356) (lf 917580) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783987) (lf 1130534357884059662) (lf 17114783987) (lf 17114783987))) (node (node (lf 84023517546404981246148614) (lf 107212987531294) (lf 9445624768634053771300) (lf 84023517546404981246148614)) (node (lf 93694038668630720082395158) (lf 711654510547943452) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778315) (lf 819750796135940142) (lf 778315) (lf 778315)) (node (lf 70927023743073) (lf 1130500274633703462) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1302683) (lf 878307492130979886) (lf 9445840948013237714992) (lf 1302683)) (node (lf 532541) (lf 1144000075715411996) (lf 532541) (lf 532541)) (node (lf 1925315) (lf 963870382258569270) (lf 1925315) (lf 1925315)) (node (lf 3391789) (lf 972886377069330459) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1106053) (lf 3473723) (lf 1130534362850115672) (lf 1106053)) (node (lf 8191210140077751713934) (lf 1144013269854871604) (lf 9445795916415010439224) (lf 8191210140077751713934)) (node (lf 8523341879) (lf 10603986974) (lf 8523341879) (lf 8523341879)) (node (lf 15906676933) (lf 9371909865326282195008) (lf 15906676933) (lf 15906676933))) (node (node (lf 1188989885655097348) (lf 3342703) (lf 9445705818034183798792) (lf 1188989885655097348)) (node (lf 59926672416781) (lf 85772107743256) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259987013) (lf 11543314476) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943791) (lf 698139315498287116) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161207443) (lf 711654507528044572) (lf 9445525681745670045718) (lf 14161207443)) (node (lf 3691421747) (lf 810731503327019032) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 7822230229749414133804) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577798329) (lf 1062934734143586324) (lf 16577798329) (lf 16577798329))) (node (node (lf 7896026202252887867526) (lf 12080144436) (lf 8560181054193896308774) (lf 7896026202252887867526)) (node (lf 35737953542169) (lf 7822194192156302082076) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321749) (lf 9371900848231422787630) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 1130522265537675312) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 1130534364192292972) (lf 2483101701)) (node (lf 319523) (lf 954868679756505152) (lf 9445795923012080205892) (lf 319523)) (node (lf 4362575929) (lf 783713201413275678) (lf 4362575929) (lf 4362575929)) (node (lf 16040927463) (lf 117655261069388) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887652997285959254020) (lf 3416479) (lf 8560262104693537964044) (lf 9887652997285959254020)) (node (lf 8707709976289488486564) (lf 6715326495137909162008) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551710733) (lf 12080218164) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161132323242032) (lf 1044920335097200652) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 117108257235091) (lf 963856087936163868) (lf 8707908120375079010326) (lf 117108257235091)) (node (lf 64325255864357) (lf 963853888912949272) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571222) (lf 94564443029548) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153056760108089528) (lf 1130522263792844822) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 5972893717) (lf 17046683715) (lf 9002839867066505691184) (lf 5972893717)) (node (lf 499763) (lf 810733699665920028) (lf 499763) (lf 499763)) (node (lf 8523604055) (lf 98962489540660) (lf 8523604055) (lf 8523604055)) (node (lf 3260687) (lf 1130511270958104632) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 7969660047360073564168) (lf 13221666949)) (node (lf 1026919682631049378) (lf 116553870311459) (lf 9003083083436616695896) (lf 1026919682631049378)) (node (lf 1597507) (lf 819741998700740638) (lf 1597507) (lf 1597507)) (node (lf 15638249700) (lf 1130480481410842632) (lf 15638249700) (lf 15638249700))) (node (node (lf 1215997190170861578) (lf 711652308504789016) (lf 8560262105793049591822) (lf 1215997190170861578)) (node (lf 91276186993368266130636814) (lf 116558433779736) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1071978770662473870) (lf 12885688384) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16443662517) (lf 792718756098211854) (lf 16443662517) (lf 16443662517))) (node (node (lf 7822230218758660702340) (lf 878297595452440606) (lf 8781442902787499622436) (lf 7822230218758660702340)) (node (lf 9002857885867424759956) (lf 1143997876692451352) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691760790363645214744) (lf 7084360467899201519662) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 14093889002892771967038) (lf 972867689868099620) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 119309428007061) (lf 954857684640227372) (lf 8560262124484747264048) (lf 119309428007061)) (node (lf 2056383) (lf 7896071240443822080028) (lf 2056383) (lf 2056383)) (node (lf 942183) (lf 7896071254737473241142) (lf 942183) (lf 942183)) (node (lf 3195173) (lf 972885282054144068) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 8560117987306438590472) (lf 11208302727)) (node (lf 1035927981061849222) (lf 116555749425219) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115941660810297348) (lf 86867861667870) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307833233580) (lf 891797947497889800) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1171597) (lf 107212584845336) (lf 8560181044298291658772) (lf 1171597)) (node (lf 8781505959233624260750) (lf 6641611576436974796824) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311307530437) (lf 14227996756) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114783927) (lf 738675560972320788) (lf 17114783927) (lf 17114783927))) (node (node (lf 87421443301511) (lf 963877533244899358) (lf 9445705833427346587684) (lf 87421443301511)) (node (lf 105015777091751) (lf 98966515908636) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827037) (lf 864786791067549742) (lf 1827037) (lf 1827037)) (node (lf 8657969217) (lf 891803996086911014) (lf 8657969217) (lf 8657969217))) (node (node (lf 1946329101) (lf 963865988708352046) (lf 8707746009480191049784) (lf 1946329101)) (node (lf 4094009373) (lf 9371900838335818137628) (lf 4094009373) (lf 4094009373)) (node (lf 8929278100447367282850) (lf 1144014369366868022) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457327) (lf 1130531063107223622) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 1062977065811017832) (lf 1138823)) (node (lf 4362330137) (lf 100066497495094) (lf 8560181070686570725444) (lf 4362330137)) (node (lf 12953575607) (lf 6641602572536254922782) (lf 12953575607) (lf 12953575607)) (node (lf 15369543845) (lf 6443073608) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 3482023) (lf 9445795890026731372552) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 6715317487938654404632) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259986953) (lf 98967723868206) (lf 57729259986953) (lf 57729259986953)) (node (lf 1144045712696983726) (lf 1130493675819008012) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 29138736029715) (lf 774704902311346204) (lf 9445561710542689075222) (lf 29138736029715)) (node (lf 12148170899) (lf 819738700165857304) (lf 12148170899) (lf 12148170899)) (node (lf 103366625961301253300994070) (lf 819749695013699628) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17248985273) (lf 1130538756333289492) (lf 17248985273) (lf 17248985273))) (node (node (lf 1677910037) (lf 1335368) (lf 9445705834526858215462) (lf 1677910037)) (node (lf 1405158271937314840) (lf 9371720694350722990108) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 6241820749) (lf 95665028595758) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 1062946279485440048) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3391821) (lf 1108015261108060268) (lf 4630618117)) (node (lf 1466531) (lf 105564055797824) (lf 9002983994349209714758) (lf 1466531)) (node (lf 96718788228421268288241712) (lf 783713203023888414) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16577847527) (lf 139646433361996) (lf 16577847527) (lf 16577847527))) (node (node (lf 11610988683) (lf 3539325) (lf 8707908114877520871436) (lf 11610988683)) (node (lf 8707709976289488437388) (lf 7822131139562495524888) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124496039062568972) (lf 12080513076) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7852679219) (lf 1071941932861472780) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516339658901) (lf 85769423708188) (lf 9445795897723312766998) (lf 99516339658901)) (node (lf 93091568025198314593337364) (lf 954846689524023320) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777753) (lf 94565516804140) (lf 1777753) (lf 1777753)) (node (lf 2056427) (lf 1130538756467507222) (lf 2056427) (lf 2056427))) (node (node (lf 3825410057) (lf 783720897659125804) (lf 7969876242132420296752) (lf 3825410057)) (node (lf 516123) (lf 810733702350274588) (lf 516123) (lf 516123)) (node (lf 17114587351) (lf 98962489573428) (lf 17114587351) (lf 17114587351)) (node (lf 3277077) (lf 1130522266074546232) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 8707538817509052563464) (lf 1006706695)) (node (lf 1368103) (lf 6443073603) (lf 9003074085033454960744) (lf 1368103)) (node (lf 680003) (lf 819742001116659742) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 1130484879457419272) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671480967) (lf 774702703288090648) (lf 9076861011850404134926) (lf 10671480967)) (node (lf 105015240155303) (lf 139648178307096) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134419) (lf 14227767368) (lf 14430134419) (lf 14430134419)) (node (lf 1103514964915290292) (lf 891797947900542990) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 17044108140563) (lf 878301993499017246) (lf 7305793448880598712356) (lf 17044108140563)) (node (lf 1499191) (lf 6641539521041959993372) (lf 1499191) (lf 1499191)) (node (lf 119311441764505) (lf 7896017207143898185774) (lf 119311441764505) (lf 119311441764505)) (node (lf 9445881521099734106302) (lf 1062939682415673380) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 972878684850667668) (lf 94565516730412) (lf 9445705840024416354352) (lf 972878684850667668)) (node (lf 1400987) (lf 963856087936204828) (lf 1400987) (lf 1400987)) (node (lf 1925349) (lf 963870381587365942) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 1062957274601717828) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3309923) (lf 7305793433487435923464) (lf 13355835527)) (node (lf 3020251147) (lf 117655261069379) (lf 3020251147) (lf 3020251147)) (node (lf 125357547602052) (lf 954849988864278558) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906668716) (lf 1130522262853320712) (lf 15906668716) (lf 15906668716))) (node (node (lf 11879424137) (lf 954846689523949592) (lf 6493992586751244533782) (lf 11879424137)) (node (lf 62126769446959) (lf 783709903146827800) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311307415701) (lf 17046683744) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204310421719) (lf 1130500273425743892) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118207768879239) (lf 89620801781790) (lf 9445795905419894161444) (lf 118207768879239)) (node (lf 100617327796375) (lf 10469605404) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810587) (lf 864786793483468846) (lf 1810587) (lf 1810587)) (node (lf 17249059008) (lf 1130531060959739942) (lf 17249059008) (lf 17249059008))) (node (node (lf 846763051944411276) (lf 1144009971319988270) (lf 8560181064089500958776) (lf 846763051944411276)) (node (lf 12953559213) (lf 85769423945756) (lf 12953559213) (lf 12953559213)) (node (lf 7047258181) (lf 105560633049152) (lf 7047258181) (lf 7047258181)) (node (lf 3424565) (lf 1130534361642156102) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90119) (lf 3522871) (lf 1153030364848504859) (lf 90119)) (node (lf 1302559) (lf 98961147322420) (lf 8781623057767711047736) (lf 1302559)) (node (lf 1564735) (lf 98966650126366) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 1144019866924712000) (lf 7852564517) (lf 7852564517))) (node (node (lf 1122313) (lf 3260777) (lf 7969885227341442498568) (lf 1122313)) (node (lf 11745452171) (lf 13087146080) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821732469624815622) (lf 9371909846634584522782) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856897071) (lf 1071941932593037320) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1204243) (lf 107212585041944) (lf 9445480645749396258838) (lf 1204243)) (node (lf 1369155863667154988) (lf 9371729699350954491928) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 8117540287063797563540) (lf 7822203208151649861676) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577896681) (lf 1130511268542185492) (lf 16577896681) (lf 16577896681))) (node (node (lf 100615985488007) (lf 1144021518340046878) (lf 9076590809066900946982) (lf 100615985488007)) (node (lf 9076626847213796245654) (lf 139648446742556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728715) (lf 954858784151928878) (lf 1728715) (lf 1728715)) (node (lf 3260675) (lf 1153059504457252902) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3195205) (lf 1130537662458789992) (lf 1597579)) (node (lf 6510092317) (lf 100066497790006) (lf 9002983993249698086980) (lf 6510092317)) (node (lf 12819292319) (lf 7895981169550786134046) (lf 12819292319) (lf 12819292319)) (node (lf 7047274535) (lf 7516979272) (lf 7047274535) (lf 7047274535))) (node (node (lf 7453250302387237781643) (lf 3277175) (lf 9445561705045130936332) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 702645111196188696) (lf 97318390243469) (lf 97318390243469)) (node (lf 7181279307) (lf 116559910174766) (lf 7181279307) (lf 7181279307)) (node (lf 62129856913457) (lf 828747552983023628) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801187861) (lf 864780749122306076) (lf 9445615753738217619478) (lf 46732801187861)) (node (lf 1482805) (lf 864774696171208728) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 864785691555921964) (lf 122610110881991) (lf 122610110881991)) (node (lf 17248886969) (lf 792718756635082774) (lf 17248886969) (lf 17248886969))) (node (node (lf 3825410071) (lf 14362632278) (lf 9445795906519405789222) (lf 3825410071)) (node (lf 12953526455) (lf 783712102170083356) (lf 12953526455) (lf 12953526455)) (node (lf 761885) (lf 864790089333997620) (lf 761885) (lf 761885)) (node (lf 3178765) (lf 1130537658700693552) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000343173) (lf 3391829) (lf 1130538762373087342) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 107215269527616) (lf 9076861042636729712710) (lf 10773348927598900822020)) (node (lf 141300197695665) (lf 810734799445983262) (lf 141300197695665) (lf 141300197695665)) (node (lf 15503777959) (lf 1144030862041153620) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049477) (lf 3473791) (lf 6493992582353198022670) (lf 95118293049477)) (node (lf 26941189316623) (lf 94568200896536) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663119) (lf 12214599734) (lf 1663119) (lf 1663119)) (node (lf 16309182643) (lf 1153006726154289164) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516339626117) (lf 10603749406) (lf 9445480653445977653284) (lf 99516339626117)) (node (lf 101716973625493) (lf 954846691403137048) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348761) (lf 963864884700430380) (lf 53332287348761) (lf 53332287348761)) (node (lf 1711438234393477180) (lf 1130500274499485732) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 101715094462613) (lf 819749694678155308) (lf 9445615768031868780592) (lf 101715094462613)) (node (lf 1548467) (lf 7822239228152575868956) (lf 1548467) (lf 1548467)) (node (lf 6510338137) (lf 9371900851529957670964) (lf 6510338137) (lf 6510338137)) (node (lf 3490077) (lf 1130537659237564472) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 6789194527430081380360) (lf 2617368583)) (node (lf 88859811120685952352403462) (lf 139646433067075) (lf 9076897092324469669996) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 7896071241543333707806) (lf 1613893) (lf 1613893)) (node (lf 7584194667) (lf 747682759421771784) (lf 7584194667) (lf 7584194667))) (node (node (lf 1433743) (lf 810731500307120152) (lf 8707655917696434176020) (lf 1433743)) (node (lf 131404458746023) (lf 774702703623634968) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327403610133) (lf 14227767372) (lf 64327403610133) (lf 64327403610133)) (node (lf 65427854778423) (lf 1130531059349127182) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 47832447049751) (lf 89620801454110) (lf 7969885242734605287460) (lf 47832447049751)) (node (lf 65424767508503) (lf 7822131141761518780444) (lf 65424767508503) (lf 65424767508503)) (node (lf 761931) (lf 819750794525327406) (lf 761931) (lf 761931)) (node (lf 8658083953) (lf 1130538757407031332) (lf 8658083953) (lf 8658083953))) (node (node (lf 253979) (lf 810743601377476654) (lf 9445795912016963928112) (lf 253979)) (node (lf 4362575925) (lf 963856087936237596) (lf 4362575925) (lf 4362575925)) (node (lf 1892547) (lf 100062001201206) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 1130537660042870852) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286731) (lf 3359035) (lf 1062968269717995608) (lf 286731)) (node (lf 999886538786652302) (lf 98966986162228) (lf 8781713129760258621496) (lf 999886538786652302)) (node (lf 8523358271) (lf 10603823134) (lf 8523358271) (lf 8523358271)) (node (lf 15638241477) (lf 9371900858127027437632) (lf 15638241477) (lf 15638241477))) (node (node (lf 1188989884648439812) (lf 3162479) (lf 8560262102494514708488) (lf 1188989884648439812)) (node (lf 24741897609229) (lf 139648916504688) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503777927) (lf 95669054717996) (lf 15503777927) (lf 15503777927)) (node (lf 13503584177088541573166) (lf 1130538755527983112) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 10134659219) (lf 1143997876692082712) (lf 8707655918795945803798) (lf 10134659219)) (node (lf 12953460909) (lf 810731500911099928) (lf 12953460909) (lf 12953460909)) (node (lf 9003002018649834291348) (lf 9371729710346070769708) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17249001689) (lf 1130522263658627092) (lf 17249001689) (lf 17249001689))) (node (node (lf 6715326495144419672198) (lf 11677491246) (lf 8707745999584586399782) (lf 6715326495144419672198)) (node (lf 35737953558581) (lf 7084324429206577840156) (lf 35737953558581) (lf 35737953558581)) (node (lf 1663131) (lf 7896161322331974303790) (lf 1663131) (lf 1663131)) (node (lf 3350935) (lf 891809493645049904) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3162439) (lf 1153059508886437992) (lf 1089541)) (node (lf 1297089473536049176) (lf 107215269199936) (lf 9445777908613570691140) (lf 1297089473536049176)) (node (lf 17114325151) (lf 6641611579735509680158) (lf 17114325151) (lf 17114325151)) (node (lf 7986798663) (lf 116555749425228) (lf 7986798663) (lf 7986798663))) (node (node (lf 42334217674763) (lf 3219847) (lf 8707745985290935238668) (lf 42334217674763)) (node (lf 130304812884133) (lf 6346391613663047041048) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772246155) (lf 100067638165556) (lf 15772246155) (lf 15772246155)) (node (lf 70926084153393) (lf 1130512367516958732) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 83418980840616371656237060) (lf 85766739353628) (lf 8707836062781040951318) (lf 83418980840616371656237060)) (node (lf 64324987412517) (lf 864774697781821464) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116066455) (lf 9371810775139363586092) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153056760913526968) (lf 1130511268676403222) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 48932092846103) (lf 1335408) (lf 7969822198936891752496) (lf 48932092846103)) (node (lf 12416622745) (lf 783712104586002460) (lf 12416622745) (lf 12416622745)) (node (lf 6510338135) (lf 864790090944610356) (lf 6510338135) (lf 6510338135)) (node (lf 3293453) (lf 1153018272033013808) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 1153059509825962102) (lf 11074117765)) (node (lf 125905692565637) (lf 13086851144) (lf 9003074076237361938520) (lf 125905692565637)) (node (lf 1153027620231151792) (lf 810734801861902366) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 13282160193960349040712) (lf 1144031961552912470) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9961448981879698046982) (lf 10939334723) (lf 8560172033800502018062) (lf 9961448981879698046982)) (node (lf 61026049810447) (lf 105563317338136) (lf 61026049810447) (lf 61026049810447)) (node (lf 1958111) (lf 12885524544) (lf 1958111) (lf 1958111)) (node (lf 7852433461) (lf 738675560569667598) (lf 7852433461) (lf 7852433461))) (node (node (lf 6641530511650192507012) (lf 878296495940796446) (lf 7969786163542802956324) (lf 6641530511650192507012)) (node (lf 134702322458773) (lf 9371909843336049639448) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972287513) (lf 1144008871808598060) (lf 48933972287513) (lf 48933972287513)) (node (lf 14093889002893308969054) (lf 1130511269615927332) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 119309428007063) (lf 107213927022636) (lf 9002902917461288992816) (lf 119309428007063)) (node (lf 1564851) (lf 864776895194464284) (lf 1564851) (lf 1564851)) (node (lf 876645) (lf 1144013269855240244) (lf 876645) (lf 876645)) (node (lf 3211553) (lf 891820488761327684) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 7231952413996934955016) (lf 4765048839)) (node (lf 819750800901554310) (lf 116554675683395) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 46734412128261) (lf 954849988058873886) (lf 46734412128261) (lf 46734412128261)) (node (lf 62129722466349) (lf 1130504670667014152) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11745353871) (lf 878307490654584856) (lf 7969876226739257507860) (lf 11745353871)) (node (lf 8781442908838841073806) (lf 774702705234247704) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 102762974726248130400632852) (lf 17046683724) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880247) (lf 1130538755930636302) (lf 16577880247) (lf 16577880247))) (node (node (lf 87421443301523) (lf 954849988058832926) (lf 8560262117887677497380) (lf 87421443301523)) (node (lf 93696104730989123407855638) (lf 9371657643955939688476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778267) (lf 819750797209681966) (lf 778267) (lf 778267)) (node (lf 70927023743041) (lf 1130504672680280102) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1269907) (lf 95662612267043) (lf 7305793459875714990136) (lf 1269907)) (node (lf 4094074925) (lf 7896161312436369653788) (lf 4094074925) (lf 4094074925)) (node (lf 1925283) (lf 9371909859828724056118) (lf 1925283) (lf 1925283)) (node (lf 3457325) (lf 972886381565771846) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 1130537661385048152) (lf 1204357)) (node (lf 2080612377) (lf 864791194952532022) (lf 9445804923614265196600) (lf 2080612377)) (node (lf 4228243487) (lf 10604118046) (lf 4228243487) (lf 4228243487)) (node (lf 15906676901) (lf 105560633245760) (lf 15906676901) (lf 15906676901))) (node (node (lf 10268778631) (lf 3375473) (lf 8707908112678497615880) (lf 10268778631)) (node (lf 59926403915789) (lf 6346382606463792283672) (lf 59926403915789) (lf 59926403915789)) (node (lf 40136939708425) (lf 11543347244) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114718439) (lf 1130484879725854732) (lf 17114718439) (lf 17114718439))) (node (node (lf 7748434236364146507923) (lf 878288799225069596) (lf 7231952421693516349462) (lf 7748434236364146507923)) (node (lf 3691405331) (lf 9371756720948718764056) (lf 3691405331) (lf 3691405331)) (node (lf 65426915254295) (lf 810742497369554988) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577667257) (lf 1130533258775068692) (lf 16577667257) (lf 16577667257))) (node (node (lf 7896026205551489900678) (lf 12215148598) (lf 8560262118987189125158) (lf 7896026205551489900678)) (node (lf 1405158271937331252) (lf 7895981168451274506268) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 6510321741) (lf 963865984212058158) (lf 6510321741) (lf 6510321741)) (node (lf 3514795) (lf 1044931880975925296) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 1099008061853302892) (lf 4630585349)) (node (lf 1351843) (lf 954870336271843392) (lf 9445831951809099235396) (lf 1351843)) (node (lf 4362543153) (lf 783713201681711134) (lf 4362543153) (lf 4362543153)) (node (lf 16577798375) (lf 1144031961552699468) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887797112474035109892) (lf 3441021) (lf 8707836057283482812428) (lf 9887797112474035109892)) (node (lf 8707655931444491223180) (lf 7084261376612771282968) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 116560312827956) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577380161132323209264) (lf 1130531059214909452) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 99516339626131) (lf 963877533110681628) (lf 8781713111068560949270) (lf 99516339626131)) (node (lf 64325255864341) (lf 83569326751768) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076770979996205891734) (lf 954857684640301100) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153055660596461752) (lf 1044920335768289302) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 31337759285257) (lf 17047249022) (lf 9076626843361478115376) (lf 31337759285257)) (node (lf 499755) (lf 810733699934355484) (lf 499755) (lf 499755)) (node (lf 6376054815) (lf 98963563282484) (lf 6376054815) (lf 6376054815)) (node (lf 3391763) (lf 891813891691561016) (lf 3391763) (lf 3391763)))) (node (node (node (lf 13221798021) (lf 3539287) (lf 6493929528659879837704) (lf 13221798021)) (node (lf 1026915284114751620) (lf 116553870311491) (lf 9445804941206451241048) (lf 1026915284114751620)) (node (lf 565315) (lf 7822239229252087496734) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 698136016694919176) (lf 7449976939) (lf 7449976939))) (node (node (lf 1215997190170861574) (lf 878288798956634136) (lf 9445705821332718682126) (lf 1215997190170861574)) (node (lf 91277957943850287122169894) (lf 117657945423896) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5839167571) (lf 12885819456) (lf 5839167571) (lf 5839167571)) (node (lf 16443547861) (lf 1130500273023090702) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230220957683957892) (lf 810737553727979550) (lf 9076590807967389319204) (lf 7822230220957683957892)) (node (lf 9002839869819446395028) (lf 86871887822876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691792317210438467608) (lf 810743595270570030) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14093884494345342271550) (lf 1130522264732368932) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 119309428007049) (lf 963864884029186092) (lf 8707836077074692112432) (lf 119309428007049)) (node (lf 1466539) (lf 864776896805077020) (lf 1466539) (lf 1466539)) (node (lf 843843) (lf 864791190456238134) (lf 843843) (lf 843843)) (node (lf 3227941) (lf 1130522266879852612) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 8707691939896383438856) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 1144030862041055299) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943859833552900) (lf 86868935409694) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 130307833233580) (lf 1130512367248523272) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11879440521) (lf 83567984533528) (lf 8560262109091584475156) (lf 11879440521)) (node (lf 1450033) (lf 6715398552731947221016) (lf 1450033) (lf 1450033)) (node (lf 134704470319301) (lf 14362083414) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781975) (lf 1130493676355878932) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615985504407) (lf 86867861594142) (lf 8707908128071660404772) (lf 100615985504407)) (node (lf 101717107859607) (lf 100066027552796) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810643) (lf 7822284274044454305838) (lf 1810643) (lf 1810643)) (node (lf 8657838145) (lf 1130512369261789222) (lf 8657838145) (lf 8657838145))) (node (node (lf 4093878285) (lf 95663954616366) (lf 9002893914660080746552) (lf 4093878285)) (node (lf 499757) (lf 963856088607408156) (lf 499757) (lf 499757)) (node (lf 1876069) (lf 105558217130048) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 1062958374113345606) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 1130533264412213352) (lf 1204359)) (node (lf 6509813785) (lf 100060658950198) (lf 8707755023276515573828) (lf 6509813785)) (node (lf 12953575599) (lf 6715389548831227346974) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 116554675683400) (lf 1892455) (lf 1892455))) (node (node (lf 2885804043) (lf 3277173) (lf 9445831918823750402056) (lf 2885804043)) (node (lf 90673421238057828838834188) (lf 7084252369413516525592) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333745221) (lf 100067235512366) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856946281) (lf 747682759690207244) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 29139004465171) (lf 783712101566103580) (lf 7305793441184017317910) (lf 29139004465171)) (node (lf 16308936883) (lf 7896026202248525037592) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151126) (lf 7896026213243641315372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443580633) (lf 1153059503249293332) (lf 16443580633) (lf 16443580633))) (node (node (lf 13745439023113) (lf 589891) (lf 8707908129171172032550) (lf 13745439023113)) (node (lf 106115288719541) (lf 6641611578635998052380) (lf 106115288719541) (lf 106115288719541)) (node (lf 761941) (lf 1144009971320225838) (lf 761941) (lf 761941)) (node (lf 3227913) (lf 1130533260654116912) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483200005) (lf 3440973) (lf 1130538762238869612) (lf 2483200005)) (node (lf 1351717) (lf 105559559266368) (lf 9445705852119044259910) (lf 1351717)) (node (lf 141300197744825) (lf 783713204097630238) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040911047) (lf 963886874932985940) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049483) (lf 3359103) (lf 8781713105571002810380) (lf 95118293049483)) (node (lf 1433647) (lf 7895918115857467949080) (lf 1433647) (lf 1433647)) (node (lf 12249124504285601153036) (lf 139650057355316) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7986896947) (lf 1130534357749841932) (lf 7986896947) (lf 7986896947))) (node (node (lf 117108525703317) (lf 107212853608476) (lf 9445804904922567524374) (lf 117108525703317)) (node (lf 93091568025196665124454420) (lf 963853888912982040) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287348821) (lf 1144008871808434220) (lf 53332287348821) (lf 53332287348821)) (node (lf 8658002029) (lf 1153059503383511062) (lf 8658002029) (lf 8658002029))) (node (node (lf 5972893705) (lf 878297596391964716) (lf 8560172052492199690288) (lf 5972893705)) (node (lf 417835) (lf 9371756723147742019612) (lf 417835) (lf 417835)) (node (lf 14967038111) (lf 98963563315252) (lf 14967038111) (lf 14967038111)) (node (lf 3162391) (lf 1044936279022436408) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1543577607) (lf 3391835) (lf 6493992579054663139336) (lf 1543577607)) (node (lf 10846928735012479320070) (lf 13087014988) (lf 9076861061328427384936) (lf 10846928735012479320070)) (node (lf 1614019) (lf 9371765731446508404766) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 698140414741495816) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745222791) (lf 878296495538143256) (lf 9445795893325266255886) (lf 11745222791)) (node (lf 97318524477583) (lf 6420241640352802766872) (lf 97318524477583) (lf 97318524477583)) (node (lf 8929188018558074372242) (lf 14362001480) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 1130512367651176462) (lf 2023543) (lf 2023543))) (node (node (lf 30238650343447) (lf 864777994168983582) (lf 7969876235535350530084) (lf 30238650343447)) (node (lf 31339772796967) (lf 6715326497336932417564) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384921) (lf 810743596881182766) (lf 14564384921) (lf 14564384921)) (node (lf 9445881521099733975230) (lf 1130533259848810532) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 972878684850667656) (lf 107213927350316) (lf 8707908134668730171440) (lf 972878684850667656)) (node (lf 2056363) (lf 85768350007324) (lf 2056363) (lf 2056363)) (node (lf 1876163) (lf 100062001168438) (lf 1876163) (lf 1876163)) (node (lf 3162407) (lf 1130533261996294212) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 7969876220142187741192) (lf 11208417415)) (node (lf 7181033515) (lf 1144031961552699459) (lf 7181033515) (lf 7181033515)) (node (lf 1026937276495052932) (lf 954849989938020382) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1957999) (lf 1044920334828765192) (lf 1957999) (lf 1957999))) (node (node (lf 1155209) (lf 954870333587488792) (lf 8707601875600417259542) (lf 1155209)) (node (lf 62126769446957) (lf 7822203197156533583896) (lf 62126769446957) (lf 62126769446957)) (node (lf 134704738771093) (lf 17046683760) (lf 134704738771093) (lf 134704738771093)) (node (lf 140204310323415) (lf 828747553519894548) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118209782161559) (lf 86868935335966) (lf 9445804912619148918820) (lf 118209782161559)) (node (lf 135801968320663) (lf 116558702215196) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 9371810776238875213870) (lf 1827027) (lf 1827027)) (node (lf 3162371) (lf 1062940781927301158) (lf 3162371) (lf 3162371))) (node (node (lf 990878240020267148) (lf 819754092724666420) (lf 8707755016679445807160) (lf 990878240020267148)) (node (lf 12953559197) (lf 1144000075715575836) (lf 12953559197) (lf 12953559197)) (node (lf 7047258149) (lf 954868679756578880) (lf 7047258149) (lf 7047258149)) (node (lf 3522869) (lf 1098987171132375110) (lf 3522869) (lf 3522869)))))))
set_option maxRecDepth 524288 in
private def p35651 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f1611a863304c94f0e31d93048a4b08d40d583630a4a024a9e0c2c704c54efe3d293bd903620e49ab53bb809a4c829dcc4590c5e144c24353b785c24bea9dac42f2767171410853b191121942445c88b0fd10aae00a80230c3213ec23f42a385560a8c1f153af90ce1f9a9d6c5eb0d394eae32893a9a65222029d3c2c904c54cce22b860509c611d229cc461266514de29b857f0a714e9626c8534a7471b0430c85f4a743139423a539f8c3213ec99a528b88be4a2a9cec1a501214e361b5938c9117206c445864c8f871164243816b0f8620d259ac1ad0a2a2cd29cdc62f0a32121a9ccd37b00c622249cbc091272b219c3d15393839a4e46039809a8713190c03b8490870f0e1c1e78388a71f0194104816aa64b08cc992538d846a4b329c5c0e503254e2611a82c704c6033c9c3c7e3270b22943d952e58be217949725383802e00540c75381846a098c26f8090a59b189c0358264834308d408481a106c609940b692c38fca1f0e44987c286b71bcc37a819286af0d6c1e383569147020c9614509827e16a428446e98bb21ba443c88af1145065e21692cc82b31ddc0ac4193832e007c0c953038dea4c0a9bfc237009e094a33ec10f029d19e633e85dd0cf14df645c87ef913a1fba9bdc6250ca1096e30e825a81d303a40164277884e10ac13b5379821e06429bbc5db0bba1a729b6c81b11151fb69b687eca6eb19443c0c78111010916119803b052e09129b9c10f02a94dc62dd8590a6df0c54998c3c3266222c29b6c8b511854dae11c864504ed130e20f84c2a6d3232c40cc3c3104620629b3c36f26cb2314402c8ab1009084e21582128913144c22c86230ca22204456882f0911080e0f582028eb31d6420f869ca6c708ec141802ca683018c9a05361858e034a9afc36504c94d7620f8448a6b7018c01a93408f031e044178484a6b300842fa53578c66121622c8484a6ab11640378486913f1f64449889ea6a70f2c1ee82b2a6a308e432085f48a4b099426fd2870f35045608a852509bd4d3e320807504e54d3604787d58faa4d2e457879c8ff722943fd53498c9e4d1e1319345a50e22029a1c8ad0fed4d0622c8485267f023c99ec82f115a1e6a99dcfc706663c6a99cc4eb266f22dc424c8ab10914cd622f9333809611fa361c5f50e761b0c2c853319182203a997c40b08794cb61f68742a65716643a0447388ae11ca994c8ad105d2f3e1b28cc296c708cc1224aa1979e2d8c10e8aa0a1c306c40d281bd21c14c9e1f98742a64b0ccc2ff803f048d4c8e2fe849f0ca120261cc87df115a2022990c10f02a14c7e2e2842f0ec14a36213928ca63b108c39c86ed0ef61d7a2b3c3f70ce21d1a108c1ed0421130e140830905e112f625e856709854c6e2ca854b0b994c662d1866b24f5114e211876082b31dd43b58e5082a7054c00b815888a3114c1e28450a62f015423d478589ba1334299478380261e143c15315a4e621a295bc309255d002e0058001256d4c4e2168762a623183c23c530f8c221952329c6a70c42194a986c5ff04894c2e11c8272a60b08e4982530988c24b92983c2390c8e09ca982c37704e94c0e214875ca6030e1429a831b09b2055a97fc52909214bf631d8274a5f708e431d8272a5f313e42c852f788c218e424852f586360e0a979c05502a94bc602a850302a9216e973880a8f1322b444045558f12216c2aa52e183d64b82977c10f03291d8e39c8762901b224c406426f847209ba3ffc45f046e015c0164009801200043ff47bb915e1eea447c8ad111d4bb67768eeb0b214bae9738882a5d3187402b847c9057219c41547ff825a1ffc2aa52e7915e1f52972c52b09211f7608883e28f1f1e3c3ee40a783e2029a16ec2dd05b60f8a95bc555256e11d2971c89310b54b862c883cd040947a6310862323d14b7e26684cb05e14b761e482f0a5b7191413a52d9847209da96bc113031d4b56087818ea5a7101410052d1829204e40164143826a050c01652cf899a3e3a100c5a90401084e2e181ed01de084a966c7390b821a6c3b052cb8472191c13b52c987fe113a3d5c8a50f554b1e2d4813f0a1d4af61d88adc90b307ac95e47bd91261ef23ffc8590f751e663cc87fea58b22bc41352c38c8e09d2427c8c1109d4b0645a87eca57f213c46088b090ab21cc42a47938f26214a95ec3ff04054aee41588670fb54ae61fe92a6a56f209c42cc8af10b11d7639c875ca56b209c4578882a567196c33a48bf912e1ad2459c7fd115622da44dc28105d91e46459866d0f22226435c4897917e230444b47958f2a226a94ec3f525394ac693988b0a55f0ff422452ad875649ba955c3b506dd4aa611d823d07c54a9e14082b88687076c1a181dea527102494947c5916a1f12952d29708794a8e23184650b214a8626b851ea4f349e435c529f8cda0a7294ec5a70cda1d1a94dc31b25330a0420083e2a52f49dc40e5295880604f49365293862a0dba948c5a70e894a3e0a281e0a51b07b40bb8210a517186423f52898fa64a1e45687dea50b232c941c43d10431e6441048778f0221dc2ec47f5913a1fd23f9c8c10fe54a06087802ca4ff07b4109527d89b2142293dc6b50e8e49e644c9277916a22ca3e5c8c10f9549d646487cd90e61f32939c8c1117d49c61e38382a4df0fec22447978f2e1f1a100c1eb027e0802936c1eb0401) (ReplayFast.packedGroup 6 0x97a9c0d38126ad508e30a847ca81b043c94953ff817600b29eec8c324ee4a729d1c09d05a64e6e069938704c54e660349389a6ae18cc163938190721fa4131455989ca15629a4c64126154c362e1842f24fd004e3de8012a53f2cbc5608219154d4a4e0c88195084e170c93f4b358c8e1242460c067271122d60309380915f12749cc48ad8c4e4d2213bc1ed04ed22ae030940c825706d409548a989362cd2453c3f7253d229624c9422913b0174a1348938c6a1952446c365115121fe03093c090fb117c9d1487b80de4f72439c459273521c603793fe90cf08cc98642438466090a124c233049109061198240848f08cc12341fb83ca07ea238c45708e111de22b847690cb0e3c949420b83ce082a133c23504cd097e11a825e890f11642434263846a098a130c23504c1208e24f9454900f208c40347c990461f22409c8731025210e4398870903721cc421478d90361e323d2c81b0f491e2e433878a906f219c41b47af90ce1eba420c89d10811ff645587fc902322d44084787916a1e1a086c8b5021920f645a883c8cb3230432c481591822052400c8c11001218e44988a68fa322943e847a9915e1ea23bfc8ad0efd196644686588bb321fc2ec486190fa176242fc87b0bb115ce430857290bb218c2b9481590ba15ca409c8650ae5204642f85728787204c1e147b7902a0f0a3c3c811078504363db810c80271e1c009477f8efe004a3c5c78b00251e363c68012a7e307ac9f853d980d24f62972c08125c94f1603793c4871311841c453d789364f5a12dc23704b54d3e11c934e848b180c122411588ca04529abc06f26ad4c5e22f9316a56f107c95b44538e72114a988c45f26214c1603f9304a613020498454458c764c3a08bc1ef022d1b2639d86c8851708ec145475b8e721d6a3afc7390ebd1d8639c876084e308e413841fd83d607f20ffc1eb03fd08160f5820484b308dc12c4255846e095212bc23704ad11ee22f847a8cc71cf4331449188c21242192c23d0649094e11b8252841f07b4107421583da0852106c1ed04194a461fc929088fb117c23e447988be11e296dc07f25b54c4e2e093128a5f190c29753c380fe4f0a9f0c07b27c14c7e39c931ea597020c96552e988be4ba29d5c3d707a20e0a139c02d0bce09ca241c62508b24eac241541f82de00b2a02c1cb00e651429a2c49f28890af603981cb013509963138235268a099215bc2b707920af2966c2392809205e2b983c3102e2192961c06b046a507c96192cca743127c9d05457813a034aa2ac04127411f7e230852907111e2631287df0f124deaa29c61527b54a6e212929aa8a3012c04d47c78f8e0f0c40bc873102d513e14680b4a89b0c9c0aa544b80ea4f3a417c20915591fa640d87e88fbf08d422c87df105e0994243835d288714440ca534783a6011ca214653846a194c1649346816f07d405b5349846a0b243539348a893012c9c947818c4a1e02a23c65b0be951160209323256a4e82a21c07501354dd62fe9374a68b4d1432852db84720dfc96d54418e1e114213bc23904ee0832a1fc2bf01a50dce11c83790c8a09c213ac23904ea09cc1b982dca87b20bc456879b01194f3e11c93cea87721ac423c8b5108d50e60df8092a743115c2fe93a0a86f144c66f542b88b250aa3d1c88910ce1e8c04954358c2619ca23ac45708e950ce11a8264a7d708d431393eaa8631894242542f8006023aa14c239285150b601981b90121502ea05879aa857145424353a7846a4e9a451c23906f2228a429c57310a622ac430542986ee228aa13c6272781028e0518590a84b17f431086a70c9d508e2fd937aa79f19149e7465d8cba1642a10c65b0ce54db63d2936d0c9d4c4e34d9312a83f04240d1816c90670744419541d8fd2176440d887ea7cb02049f2452f88c202042978490834301ac0d0541b84120b4c6185419812a505e3ef88ad0f36022a454c0611151505637d93fca82710e41cd541183820e6aa07c04b0c1e4cd42b0809aa81b0d944048094a817034c3d8c8ad0f614d0e9a18302a7df08d49f7540983a620ca44ac68d0fd2206c44a53c78c1e4f1a0b4c20901ad00360068168a80f1704951540581ce09ca9e3c4fd278d203e460880f07851ece0d487b2a78308d49e05403837a4efaa00c4e9196d4ffe1b193c4a77b01bc9de93c4a7fb08e445153fba70e034a454c631012a1aec37588a90fd14fe637d8386a5fb071404d450f84724bf2285c50b0aee143a9f4c06f27d14ef69de87e8a7ef0ff41594833808e026a3e1c6fb0a6d04ae01e810909ca07d409547b380d2116428a8209090e1f0c419800d114a1ecc067447f88be11fa9fac48527e7034c9c28832a7e316a40ff53ef84c60c149a1d3430fbd4fb61e482ea8f7f22b43df53eb86c609929edc45f27b54fa69dc93af01294efe9df8090812b08d404a4cad859232b29f3c10902d94f9631c9308a7c7118430793daa7c30b7c97d53df8bce17a401653dd88b20dac9cd93c5275f4ebc41b53db80a211f297fc4610c6e4bfa9ecc62b09094f5e03193b8a7ab17043b148a9903622a243cc8af10f217629e9c23904e94f460df808ca6bf08d403080958c624d7a049c093000202529e7c37904e94bbe0e392eea79b10dc1cd53c788be4f1a9e5c63326814d2e14483e2904f4d2c41353c9806e4cca9e3c05508fd)) (q (ReplayFast.packedGroup 6 0x91c19a871f24cd52c69c5925f020647943d991a501a207349f2924700de03e486e93c10fc24b9ca58923329ce45ec020804321f2091c023810f064e0cd40aa84ff24cd01060208333048d539e0249392a98f00fc12354b1a8920342a26c06b06c650ca9c5c10323ca1ecc8d280d10c4e52c492394c729ce19344409287284e513486e806b09a644ec93181cd0a560b24130835d2715539e06885fd0bf65396919939f24cd5136313942704c64374164944ca9631ecc8d2806f0c4e040c8f280f901fe43748609335813a4e6a443c8490ae51ece3d9925f110e01d4068940921f2539c65994b129ca026c2ed86470ac24cd492384952465539e19b833324ce45ec024861b04b1539603a93d32616109408191e50f66497c443838d01a252c49c98385078e10dc2248cb0a963012c0249233296245ea3d9c07501a2040c8f2903f207a1ecc31d9409281e45ec38f93d321f248cc304804324ce0d7419c82470e4a1f64a71d26b101a4c8621c8396910f0344a7188870e3e497a443c0d129c64e7c919832700ea0e342fe94b122f601249909247092a4dec443880d0136040c8f2819b086e0e72a58c5fd0206479402194d9048e491c97394c71106193431094b0a9c701d41c694e329ca0d5aa6cc043092a536412354e5a8120342a71d267064e01d41c680d10206479481f903d00921ecc92f85fb2642491c312809b0336158421b839d101a221c32884952466187499a5321809201d432393fd27264c2c18d84250709192e2ba853481a3040c8f2864b01a2497ca63932119c5034632580d129c245ea990c64b01a245ec990925f29c31844a6fc6390ca94c86068917b24a2127ca6d482582e6045a325c0ff0c9603448bd80492182209412c840129bd209692892472642497c24c862501a245ec024861d0c3648cc9338733007a4ccc412932928560af489d54df8c96040c95382b924a2491c990925f093203448bd804923ca53848d294df01f24372a70c3d107ae01d4137809b26160e841c285e702e24d8aa6fc2c719454c8692380d122f64944990849329b74ba4919532181a245ec32580490c220964200810323ca4c8486e807101e2026c15c83d1255a536c90994dd886e3332a6dd0c10c96100492380d122f649441a381cb21f207f489d853703ea14545ee5321a07a40fc068917b0f66469432580490c220964200810323ca0b1c07f92a719451ece02480752981192e92380d122f6012412982570c22186c325809b075e1cca325c0d122f6184492f862524a2187491984930206479403a807300e2469489d90dd058e1eca068c0f901a10c1e973864a81a3034408191e521ba4c8489d80ff218200ec14894db248e520492f94c710ce1f4c3eb92870ff6509c18391a5086e535aa6dc0ff2182040c8f282910076034492894db2902497aa6dc5ff10ce1264a6cd2e711064deaa6bd42924254dc626c9370a643056c86e823f24a2040c8f280ff21820adc14881a90412174487c932103a2484c21b8c0328ee324a990caaf15ce083c2df8aef0a8a2bb22e8c09d052200ec0328233021207d405a87a70f5e1dfc3ed85d116c5003603287b10f7e003406740d1a64244ec91980430c12040c8f280f901fe43748608065013a08241488b6301a21f4a990d233264203fc86054d580861824a688333295720b43c78246a643040c8f294d500861824928829116c61f4c3eb87db0f621eac3fd882b2956534423a90f909c2071499081f301f202d404e90dca957494408191e5092652ac92390dd013a132c05a926305960c0410c80d4a9ab08fc928810323ca011c022809921f2430415b8291036a2b1aa69d4c9048d53462728474a99f522c3e954cd8db6142aa65c333264a532642d839ca7df019c163862727dd531e35394b0a98b0ab412954c3a8fe48caa60c63b0c2252fe9e9930b04b24a6c12b54bd8c3a0962a5dc3fd089252e61e882b8a96f4da43a854b582d244ea41ac61d04ad15562aa8834a967012412954b18996498aa57c5bb0a6152ae24994aa8f7b1ef43ec54ad871a0e1c1b18cc4a9571334923544d89a6498a9c0c04308ea091c270944c90071e743cd92e7250e091c5b1826328660fbc196827b08221e1c401836ea6f318cc03782c9270111c60208470a59b191c9665349821e03a49bc42e985d24d22a15c06d285552a61d28448a94f107422554a5853e1fbc3db53f380d24f6416593f2a947043c97954a186360d42a4fc645261552763758863110d526e17183e281af0a242fa40d581ae001c06a464b9106192aa4cc2cb0d19525e2f1867282d301940b45495874e1df2a49c421089d11c627284708aaf4ee42898556a9231854339548f8792080a9f5c06b27d552361a58504a9174ca49ab53758c4a4dd2a44c5fd0ca1521e2fe8264a90b17ec32854838c0a11d2a40c04b28ff183c23e5451a8a2035a9cdc2c7273551f603b809aa8f70834213842b04dd51e61ff926ca8ef10841064557906a4b8c2ab5475884e0832a39c363277951c618e8116a8df1394a2d40d18f620342a36c2e1269d51ae1b18cc2a517140c945546980ee4bdaa33cf511ea61642a32c5c3041d518ea1994618f161f9aa2fc60b0ca9516ea2d85fd0082220c9628474a84f019ca13545d8c4e098aa2dc5fd0c9d516631f8490a70f098c9c380d6a8ab49c42255451a70e) (q (ReplayFast.packedGroup 6 0x497c3109322a7c70d2412c536d80ae11fa293c79b0f624ca494380d12136017c29185cf2182498c44790dd27b20274a769247234a149c323943f2615223e3cd93290a46498c04f925f0c42133424292468f7b4db40474523813e497c3de913b111e45ec2ff8522911f034484d809f24be128ca6d47bd8b9e430404f925f01a2426c24e9247094a494493193090c8e13348d290dd00c20b4c04e93fb29cd148e2e790c101a2426c018805f0a460694045452381a2426c04f925f094648cc2529251093a491c2e790c1006240fc81e879d0f364b9c94382470a4e1ef444784c50a45223e27c8479262e186487c833924cd149e04f925f24c6020c03e85268f7b034484d809f24be12749239263166a1334293d1a529ce4372291c5270a4616422e7c09f24be034484d85cf093a1294251924724a248cc02893db25d211ec2fb85db0c3245ec27084fd2612499c01a90f922760ce40cf81090f471ef412345cf81a2426c447809f24be173c8bd85ff24c618849f191e50d4e1e8c32753e381a2426c9f1805d29dd4f8e447809f24be173c8bd85ff27c6498c31080d1213653069d88090a933111c909488f813e497c2e7917b0bfe498c3109499111e4ec69ca93b0a933531492380d12136017c030913b234a06f4a6b488fa7c60344047909a8b9f4f8c068909b01ea437402e808f01ea4374931809f24be18843cd93952982223c44491e50d4e193c2e79498aa0703440d8909aa983013c9ca88892981539e169945ca98b498c04f925f0c42034484d93e326815306931809f24be188415382570bee1942a58c4fd262d4f8e068909b006a00dc8bd9233274f18749ed43758c1e4f6a04fc09f2962479493180d1213640fc81e93a7248e018c9f183750936125c8609251246600c49e390f9298a1e743cd92e7250e0cc48d2807b298245ec14894c70482181c199950aa98b4f1c87c80d12136430401894c38362022a9f1d263274e491ca5891e527c64de48d253e3a7c648cc93193a7248e18ac068909b013e40fc81e807b29824d6c8bd54c180ae5302a5ac05525154f8e93193a7248e18ac068909b006e4d029d3c4cd013d40ee30394c6866318b49d3409fa962479493180d121364374165809f242640ec94387b1066246949e194b4a077027c909869101a2426ca5891e500ba498c3cd808f01164f8c860809d207643e4a73819f248e44ec31593c32736469281dc0d12136530c9198497094240ec92354c38c1e514602a847ca7c70dd492394e721f20134a618375248e034484d84a1207749449f294508d23034484d802f006a00cc8bd90f90d1f18442e9c34704b1027e068909b013e00bc01a803722f648cc308847c813f540c86080d1213652c48f2926305960174a7e879d0f364b9c9439329111e0cc48d2868f248e027c2e986a9288a49ac8bd871901aa499a347c37527b10cc6316887e81ab0cd4a62409fa9624794931903b0596034484d950300ba53f43ce879b0f3e1fec3d880d501a6027c34786a9250e4b9c86085b908361a143a993c111864694a22917b27c648cc304824706620ca43c3468f886e0c122e9c68f0ba61a42a81c0d1213652c48f2926305960174018809d281653f6068909b011e022c0e181ab036e494489d90f927ca4f1c9238497246553ee3048472a9db18b401894eca98b181c12354b1a96245ec068909b0202430401894fd298a4944395871f2426499c19a8607048e1f6c9ca81bd2a055316068909b2a1253eca625509aa1a48cc3079508aa1b034484d8101218200c4a7e950d105a1e949e8550d81a2426c08090c100624ccc933860d2a13542432a54b1a9625424987550ba4ce1c8490955078c56541aa84c1012182034484d861f0c72491ca83c031268152c630894db01a2426c24b94b0aa0b0c6c1c2550381a2426ca80c03101155396a729246a9ff216c1cc54fd81a2426c030805d234a4f8486e54fb894253c23dec7bd025953e60df9250a9ef4e54045437581a2426c1ba849700a248caa7ac0d1037a426aa79c72124cd53c63079232a9df03cc86e54ed85a6023c26f8262a9d71caca74c4a124a1539e068909b033e06e489d93e524a1539626690dca9c718ec1d18270a98b034484d849b2963537c9235451834a44ea9c5c1b90e5649423d9c0d1213606ac0cf9213068e43e21bac0d12136125ca6142dd81a2069484d4169a70a05a213ac7b3054e095c9bf85db0bba0d0413a82dd003a09c4145837507c51ece1a294c481a303fc9c5913b2182040c8f280f921ba027410480d100ee01d492391a50c662302068c0d10f66484c0eb80f921ba4e2c89d90c102064794419809b21f201242e8917aa71743040689449246600f403987b32426040c8f28833272643e4024917b05221824a6387d70f5603e486e809d03ea02d299ac06726694c86a4591a48f67034408191e50f6646949c5925f264218cc316924724c64f94269913b21ba01ac1b182c704125142990d4b12641531e01d829116c552c606885f7296245ec303860929c952c69c5925f020647943d991a501a20124a73825922760c9c1b1944d0fca1c94a715321a716497c08191e50f66469406894b122760d8ca2687e10fca4b9c40694c722f6012430882590e4a0c9c990926aa98f4e2c92f80d129d248cc9cf93c724ce43e419b94c6a9d34e2c92f80d10086) (ReplayFast.packedGroup 6 0x1564933412f89d20cdc09745598d5e1c6438f926b24a2172c2ac48a984b6497c3078893013d096e13a91a5055a484c068909b21ba017487c8033036e022c3cd928728664f048f2879d25ce4c948bd88a904b648ca81fc80f11621d0a12dc61d00ae034484d803300ba06dc04587a1101a1e743dd87a9020243040fa809d016a0a3412d847f071e40fa454c2ad2426034484d90f90066437402e81b701164e5444484a32911096e02b88a904b540fe270812e91530c9c1ce488f858e0c02120c333048120be31985ce855b43e4156925f04ea469431380d1213600cc86e805d2932023c9ca8889291248cc32885f70bfe17ec8bd926700ae4f8a156c0d121364e2c068909b055a45ec01990dd00ba0d34a794691a6ae491a156c09f04ef18d4987427581a2426c86e805d04ee497c15692130d224f0c390913b24ce09d487c819f25e20d36303833901161f54123427584ee497c1569213013e1904173917b04ea223a173c0530d1d0b8e307865484eb09dc92f82ad24261a44068909b21ba017413a87db272a53ac047427584ee497c15692130e42499c30393c322761a44068909b16c60694454827523ca027c56d82fb15920b9c13b925f055a484c9e1913b11524374106882e855b22a413b925f01a2426c86e827523ca0174a72917b006a53f43ce879f258a4b9c3e880d524ce504c89d81ab055a0b8c91983270666182487c834d207e054aa09c0d1213606f4a0953818c124e02a09d4e522f6437404f864104ea479413b925f05c60ccc87c810f00fe034484d803500ba53f43ce92e701aa499c3d0880d11521c64935941306ba4b6496a819505ce53a62df927ea9cb09dca22925ea79b491c89d92510a6e145456b48a984ee497c45493cd24650ab630782ad05c54f36307809f0c821952454c19b04ee497c068909b21ba017404f80371152499c30293cd242653948bd808b0f3a4b149738247067243e40ea925109424ccaa72c6410c220ea41d793d3297b005412c53cd81a2426c01b94fd0f3a4b9c06a92f1a88a45ea454c2771152497a81fc1f3041210dc11548a9813e190430686548d5f034484d84a10e3e49421a6c0d1213600dc27084ff29d211d2171c0d1213600d402e808b0f3a4b9c06a92670f42203438c926b08720e72156c3350666499c87c80550a0611fa13bc0d12136437413a91e5013e1904a4c82770336024c3cd87a1101a0ab498593d3057e0d74006913b260a4f34909400d84120032156d49901a2426c86e82770336024c3cd932900ba020ca18924684ef034484d8275013e190481f903d04ee43e41a6917b0d5e01fc982930b27a6484c17382e306fa06dc1f180d123ca041421b804f055a2b3c1fd82528d5f5264068909b04ee43e489d819f15a10d36a4c80d12136437402e827523ca09dc87c8033011e1e74973809f0c8217fc992824724260ce493393052276067c56d86af0e3a49aa13bd49901a2426c13a91e521ba027c320805d207e40f413b807f021e4c2c9e982e705c60ddc1be83e324260d348bd80350bfe53c4047879d258a4b9c9c080d5048e48cc933832725e10d36029834d04a6101433e4277a932034484d90dd00ba44ec45494f704ee00bc01a803722f652f4919427781a2426c86e805d04ea4794a4c913b115253dc047879d0f3e4b9c3e894e522f653c44338277034a082400f8adb029e0bfc0f9822aa9cb5264068909b21ba0174047879d258a44ec45494f724ce17ec02982590c3a48cc23a84e129ca0552a7bd2670bf60c9ca7b879d25ce542412394f8aa13034484d803529f345ec3d98ad0a9ef034484d808f012600d43d9917aa933034484d849d2932491a454d13b01a2426c86e805d29de45ec01a85ff11520c9c1a5824724261f6c0d594f69153437413a91e529de45eca7894e52276034484d815504ee13fc0419251248e14dc45454f181a2426c0268055218248cca4284a30fb64e549ce54ef80a6186c1a78258a9cb007c13bd13b01a2426c04f864121ba09dc0d2882ea9b7214428d54d780a211eaa4dc2e729355266265809ea90b17fca63536d8c3a4db2a1fc41d25594fee3fd83028cc3189424e80350bbb17fc3de45278cc20a2a13ac09f0c824374293925f276e020c923926304ea1e74973809f0c820b8413880d12136511432a917b0bee1774306803516c6091c34e9267051a17042148335062252643af526381a2426c24b888fa9e21952293c09f21ba034484d852704ea12742e7c4cb248d09d6068909b00ba4e74860827522f600d40474275813e0b8432080d1213640fc81e82a7009e4c2c12b827500fe1874909913b246606ac01b80908a4f034484d90dd00ba034484d879b2652027c17086412616020c923849d2861027e293809f21b9149e44780d12136017403194e48a4717fc31086a7060e531a04fc09f24be149c8bd85ff0a46173c86092630c42034484d93b1a7624e76018805d011d149e2919263013e497c3108527272a22249ce948924654e76931809f24be4e749288527272a222429186210c3a015c23f84fb290a499a447c88f0a4d4e769fd85278a4e44ec29180d121364e740308063234a024ca1f9246a98b14ac59a543f8c8e034484d930929f14e7629180d12136173c8608031011d149e29180d12136173c860803100be149c9ce53fba9b64e544449263013e)))) (q (q (ReplayFast.packedGroup 6 0x548e07382f0aa430ffc226551f89021352a8ec30d2559546e13d82fb0539546633885a30e91545e2d18566aa2b212427740db895a036aa89c78b10c154462078752867f0cfc60654a9883a52a2a87c3f30d9e1d12a86c8550a3d542e3449318867f0cfca7ad4f51999542620280c503fa04c409d92330af2025c01693631aae03dc05354fd818653f2a81c2810616039c34d842d05e153fe3448754a9fb02f401640db81b6029aa7cc31b06a953de9528744a9eb088467054f18cd653ae21e92970e8d4d9692384b8912f4d943a946b1912e1ac2995c66b09714c9e20294e491670fcc45987449b6f186423e4aa18c8209c226dc4db022d0cfe1fe8aa1061e0cfc2118d81876211226abc0c503fa53d415c433f9aae2a84714830f07fa086c2cc8be30402031471181fd023204f409d8db907e61b3c6c087650e8a22dc3fe8db708920f4420e82b31bc608fc18a833e9b6f0e341d2833d062a378a6c0c3fd089e0f4415c94f30565359e93c87409aaf2a846db9327061e4adc1fe845108921d941e8841d2656359c6c2821b0b322e9410080c51b0636040fe82b30cd6046409e823f1aae0c541f986cf29d61d1a995c4510eca16e420d86890eaa230c93b94f104362dec9958665018a52ea995d4f107fa11241e883cf08a21d9499586cb291203140fe94bb29eb0acc09d94f38c2e0962a78c3fd08920f3c22887651c3a168c33587470e820fe41f986cb17be36d4a44c13d06a94c9e1d88aa0a5170ff4184928a9bc313642994db79542522455083fd0eca0ec4713830f043611245f083d1083a080406282b90566378471081fd0cca08fc08c813d1b6e0c541f986cf264e53ae45b87fd067d539606281fca9330ec422854898762520e1878450a8e71d9c3aa5439828a0d52a19c689117d2a865508ad0a82722ec9f1c8430b992a860cd821d042e087c5508dfb1c3a4f8c5ef8e27246603142ba85790b2616a40fe8e1f02321d9c33594131c4e1d9c2dc841b061e066c22492b707a210746c282b90566377c34480530c2e057c3aa86731192196c3e6820b0196041404d807709a9504e1c683a7075a377c6da831507e61b3c4598746a7c70c3c71493cd88464efe3bd844ea763020496a48bf917e1d52550c3fd080a2a849d8822304322ae29d8cb27042e31829d0d37d05314c3e3728315261d4e2e20e83a7089922ce459833ca6b70f5c15a533d829649b2990c84909d54c3e9b48756a5e30c34945c41f089d4a0620f82f0a4df1b943a9526b862a203a933c3ef0b3a02cc931c12703f5497e9588752a4a318ec138485590aa2322923c81b117544b686a8209225948ce0628202a4270acc8f2c2850ce5469602a9422a2f707d4877513b883a0e7c93750f98c22095286ec41d074a1132860c061093618cc048933d090d426e30494c691531844413c04904ad202606a833529fd1ede02e808a8f6706dc02086918faa024a347c04301aa4aec99942e980f24a0216ec63304c504be9a694c68223044419240d1851a0c0204fc12f013e134c06842d985b21fd43db40d1a48e0b748bd809f025e0ba48d286330d1e03449ad909a8d1f04bc04f80d12136134c923849d24be027c31a926285bb04bc04f80d121360b742699247093a09dc92f42dd813e04bc16e84d3248d00ce019942d104e4e8216ec0d121360b7487c8033013e04bc17493cb2349173e274948285bb0b7492f809f0b9e034484d812f05d2469403080530d1e484c348810f0f661e6ca7a880901211ece04f812f05d24c8216ec0d121360b7486088a921f2014ca77834724ce09642fd87b291530b7404f812f05d24694068909b00c222a2860c2dd013e04bc17491a501a2426c030869121ba173c09780d1213653bc08792670bf622bc404c037006248cc86080a10ffd0b76068909b05ba06f490942dd81a2426c16e8347036243e216ec19b05ba44ec404950321f120262e780d12136027c09782e9234a0184029810f04b217dc3c445cf81a2426c097807922760694097807900fa491c068909b0b9e497c24e8691013e0ba48d2880901a2426c24e8061068e437687c88a980664efa404c0d1213604bc03e92470b9e497c00a82590bee1ece30e9233006e22ba348c09f025e0ba48d2913b28e6484a2e7c09f025e0ba48d2807d248e01e489d80150c22096419387b30b9e484c43883631011173e00a8611025e01e489d82590f6604bc03c807d0e560ebc9e642e980f60ba2156c6270ca109d63139322825f034484d82ad21ba01740979233006e023c3cd932904ea469404f84cb0d210ab604f80d1213604bc91984970b9d04be09782ad2962494244ec5ff006a189c02e879d0f364b9c9438867048e2274a2e9433062a0fbc16682d10a07203c3f5829c855b22a486082ad06ea497a156c0d12136129415680d12872426a156c0d121364e5444482ad24be129428148a9825e015413a91a521ba034484d82ad24be189c94592670bf622a492884a5276122a6a58812e905f07540a9450384ea4694313812f0ca217fc2fd917b24ce140c9b646af89364d02156c60f28a204be13a91a5013e20bc097425b80661284a68412fa1ba034484d805d04ea469487c8033055a484c0db808b0f424b8c3cd92870f3a1eec9e091e504b6497c454812f246515660278256825f034484d81b70066040486081f5025e) (ReplayFast.packedGroup 6 0x22aa91c1b901261edc24d8ec79dd21ef62668ff684833ae43ce92e716c652141208607203a3f0c39090368173027405c434987960f7415c89bf06921ef476384d102093b1e763829503d6012c02395231e0a55f60fa8b70aa470a54a2d4ec7805e394c0258049008e3aa4ab78e9b2a463ad4abe8e951d5215f42c584cb1d5a1c6438f8ec71d62141c356849309ca3882abece951d363aa41e5857d07b2162c76083590a1a55f2a91c6010d56219c973888309963ab424a86250c9d1ef61a495230f7a132c75647bdaa4626fc01787bd1d6a560c24d8eb10e3e1c94760873f1d8d560e01787bd1d6a018c047879d258a4b9cac28e9b0c06560aac2c02f03de07c43ff80531d523a54300825b0b9e3ac438f8ec0ab0755bc5b18e9a8f7b018c35585f9093a18943de55819a2619ac68c5523852a0f2c1ee82b9192e19ac64d434987ba0f4ca918348aafb13a419c8d14aaf74b9c3fc4f4986ee4e0a69ec1ef03da066c0db819f1e923c841bb818e86930f2c1ee82b9137e0d2469e86a32ade0f2c1ee82b9193555d616583029a7b55bc75e81eb16e234f478c80551fc2516e25b8c969a7b07d475e4349937e0f2c1ee82b903de07ac0f887ff00a60d247f08ebd1e3212dc14a81f517250d260f881ef0ffe26fc02483cb07ba0ae432b86a31a7a3aa4729860128b63a7c985861f0c760d2475a4d3d8d460a54aba84b71a7955d614a8e71191e3dc498586470c763f3c7ec849d1929323e1648c8eaae314a41c2545b859218b40308895912a098a4dfc3cb07ba0ae4abe945b07960f7415c81ef07a607c4ab8956f2af626fc1768239005a55d4ac08ebd0d46277aac0c4b72b0955d675c95751eb926feab781ef03e226fcac0958320660b247bf8273847209caac1d57b096e07bc0f89585005a17844ed847d2b05561622f89df2b071a8c7f05581937e07bc0f88eb91d7a1a8c1648e9f0472277c016556fab0255bc75c558185220a547ae557faafe0b2c1638f80aaff163c2c2857d0b163b4c16492ecaae30f2c1ee82b91f3a55fc751545b87960f7415c945b1f3a3a8cab8957f9e8a0a5c0f781f12af612dcabf8f8aaae30f2c1ee82b92af9516e1e583dd057255f41e983cb07ba0ae4ab884d105d6516c0f781f12b060a54ac089bf005a117cabd84b71ee20b1c76c55839d3e3a4c74d82c7052626faac0d45b052a0f2c1ee82b9131155f60f781f12af955fe22f8989005955f612b82370bbe00b2abdc1ef03e227444e9802ca8b70f2c1ee82b903de07c475c945b005a08dc7ae82911311516e1e583dd057255c47bf8eb908be11847ee8ff7007a18cc037945b1eba0a443048b630fa64a1c9e084d11dd155e624b9340aae307bc0f88239005a177cab88eb92aea095c7ae55778c4a4d02abac291131555c6aba9570860f0c1c43355758526274c33589deaae74b9c441864caae3177c22f9571052a274c25b82571e9955c612b8e9a937f07bc0f889bf137600b2ab7c2931d35516e2ef8256869307c40f787ff1d5200bc02480531ca63a54251945b0c9e13a44448ec1272a186cab781b706923a9aab7c0910f6e018c74984cd1d591556289855527710d261a48254aadb18543098504aad716fc37d818b0a69533611d823905d505360a694ccaad3060c0c4802caacf16c40f2859b1021559621385bf03160842ab1c5af0b623852ab0c42702ee0832aafc5bf02f2083a1dbc5bf02f20842150c427030e083214dc2a1076e0a6aaa1c55d2a8555762d885b318d9556e11088d6aab3167c3678749266e555e26b854309dd53d617d868923c1303610f8221164d0cfe19f94f51819555637a84292aa717043af5551827a0d5a14ec3e905f20a72aa7c5bb091a1352aa6c42d05e71bcc2de875e85df0bcc1e882eeaa9716ec0b9855f0a69552609f93f0aa77100ca9d55478de64c4a2b3c5972826159a14ec27b053955160ad80cb0415550e09f8506aa8323143a9433f867e338aa9ec64504e154c626e8116aa430ec4a9047578b72106c3728756aa4b0fec1d5844caa2b01ec137527b85f609ec33780b3053944d62978b35070536e689a820921b13476a8a88b697231a24281c41b0b721d5219fd531181a0cfc1d885030eca1dec68e927b1b722e44a9e83f7083e0c3470f83c92a4a230c93b9540aa4b16e420d95250ea955063368747253a16645ef553f895a029a93dc3b107fe328c70fc41f061a112268ec5030ef634741ff8201192a339417d927b0b32167c70f45038762140c211844d07fe3472a9ecd8504362e92281c3b108a20c342818ca2aa7704f40fe45038a06164c1d8845105ee339493dc4170b721a2493d8d350ed234c4a9cc66b117d49ee344866d07ee1d9c93d4de38c2e095a281c3b108a20c3417b8ca30a0634725c8cd3504362e426dccbe3043638a268ecce104362dea281c41707fe49b486e813d0a06377c6f18d1d0b661db433694328a07080c64a80a9082e079c13d866d1b720fbc18a85029b73105c6da8db90b661db4a19551d883e54729d6c3f524ce1b3c3e488bd2a3117962f293acaa6f168c3a3553584f6140aa99c37700fe4b52a19c2fb286549d61fd844c8eaf059c3ab927504151fae40787eb053154c66068ad1043e3382a97c3ad089954b61ff938a865b0cb40fd552b8ef6065a25fc4bf0ada1732a94c3ff2a4f04640fe55258cfe)) (q (ReplayFast.packedGroup 6 0x21cc86040338c063e5c00382550156023412a853d0c063e5c2c2858b00663dac9e78fab02ba3c9c29a869109322cd47c746919a661e94417415d8a7a07bc2c2858b03da0ddc0cc94290a6100ce699802f03360e340f186270f6e3c9c0e581c71cd63bec2528061012600cc9ca8f8b1112015c41788031e89023612a86031f2e001c0f781ed011a063c1ae837706f63dac7d580ab1f2634cc132882f00c2220c73592c50d2102ae0f690c1067d023612a81ef03e23c9c046815d08be02ac01682391ed5057629e81ef0afa162c0f88f8b02ba3bec28384e5034623fc47d802c82bb07bc0f5857d0b160544a46814e81573c9c3018f970c4e001c12a808d21823a8c1ee81ef079607c422f87ff005a0acc7a2803b00d608d40f581ed11e2233c49689cd12ce02ac0ae815f28c5430624f94231f15023679382550c063e5c0468f6b0f6f1edc7c9c4a5093e39ac439c04b1f151ede3138d330ca21e964418889258a4e543488e6b035a024a046c08d1f1e14f42c2858b279e14d459a408d805e3c9c7cb8625093250ac036883110724b143d286911cd606b404646918096011c7c588231df50d26a1e887284ab180c7cb83491a661a440178f931d46001c1ee83cb08e2430473584a3093a3e2c7c7805700aa0acc7a28efb08f21edc12387db272a1ebc12a50c18096011c7c58efb092a3e3c0fa92cf1daa02640f581ed1d8e3c9c0ce820915253b1e0f781ed0a560642699c5fd0bfe3e2c02b8f44905f188c328482d80ae01547a293251df520a632393088d230d24017801900363e4c3018f97000e07c40f685f70bb6185430b86131f163d147d288291cd60164251882f09c2050c23a882d0f4a1e3c06a8f89011e018402f8690905f3e5c73584a31e8a07ac69987db048e0354193882f1f1134ce9ca808f00c6017c7c793091e4d20a67d28f451f160f2c2be83d90b16011c77d850d06b213a419c8cb686933e4c3018f97000e508c7c581f103de0d24699802c8693001ca118f8b1052180c7cb8ea304723dac4ce84951f1e4c2426584cd1e4e3e8476a806b069134ce2308f8f192b125423847b789fa13ec77d83391f49180e30188290f6d26fe03181c3012120a60f781f127bd1ebe2f1867a8d233c9ca998f6a8c07001c1ee83cb0d22014c30146918d223e2c3d78f931d4615f42c58efb0a0e13940f581f516fd1ef631d86548f5f1a447c5802f0f6e187c31a86391f1e55e473580470f5d1edea2f80068f5f3e8477d8f8b079616141e9857d07b2162c38f87250e261cac7d2850d1f5e1d847d58f8906aa13a43a683371b8d1a4600383dd0796015c301c2b30cf10d2631693a2823b0d9465740898a264302003c3cb07ba0ae44df80891f3a3a8c0038f8b023a015c02a8efb009600bc1a48f971e8a09143ed93951cd6180c12a8f8f00c612740474255a6120952301cf971e8a091497388830c0639ac30f8691093a3e3c2658fa10f4f1a7c32646919e8a0a5c64a43499f3a1c7c3928fa50e7e3eba12ad5831e4d047602a8efb009639ac02b8f45005e3e4c0dc811d09363e3c2668ed500ba0914120c7d5011504760258e6b00aa3bec7c981b900ae3d1405bc6910489001e0448ea31f3a26fc01783cb07ba0ae430084b7023a0a5c7a2804900a639ac77d80071f2612840dc825b105a1e94046806300c201747c78f6b259a3b52003c0531df601247358467005e07ac2be858b016e09042398829105a1eac3d282550c363e9428684e91b762f9409080068483128c87c8f96816f0124735805307960f6405b84a31f2e1cac1208354816f014c77d80491cd600bc2398829105a1eac3d28349000f023400380b68693014c77d8049036239aa120c4a10e3e3e4a08ec0891d463e741e583dd0572516a044c9bf07960f7415c83491d7209047ee80891d060124ab787b7023a03e4774411d9fee01247ae86090466011c78a8457005e07ac04e806903ea02d404c87a70f5e2a5c3bf87db023a09223dbc4cb069226fc0448e8300923d74ab782411fba3ae4819909b0fae1fec3db901d0d4e55d476347b7869226fc0448e8300923d741e583dd057209047ee8eb921361f5c3d5802f2ade011c78a903308e20f4c2be858b28d2133496f8ee90f6e0b2c05c850708d2341a3dbc52b0ba23cea238c1ed067d02261a483cb07ba0ae44df82411fba3ae401780891eba014c238901d0f6e1ef425195768f6f0d241e583dd057226fc1208fdd005e3ae40448f5d00a611c480e84a31e2a3ba402e939d00661e6c9ca900f250e2224a138f7f284a40cc3db84cb26823fda3dbc6230c4a40f47fb8529166911c678a8fdd08e2125c2508ff7201e18e426584cd261240cc7748f3b013a0b2c02e940b2b0511c67ee8f150f6e1e7496285cf206e1c7c78a8fdd03d615f42c5900f0a0e11c42728d3301662f6a3dbd5232b06023c8078f3b00c64f947fb4089a1361f6c9ca80891fee018c24b808e81131edc84d87db272a1f4c3d88089273a3b1e2668ee88113022426584cd20663ba404e82cb01a51ede84d87db272a024c3db84971d8d0906017805700960154ab78f5d1d063c541209523201e560c79d94c3203a219c3e992872b0a024c045849d00c23fdca628f7eab0b07bc0f6819b036e4e0c0c88fc306ba14ac1bb8ff7278a3dfaa61c02f2b063cec9f28ff700c6530aac1c05f033e) (q (ReplayFast.packedGroup 6 0x125c8078fdd278e1cac3ff903ca087163c2c293e1276e135281ecf5d1e2a3f0c0db808b0f3a1e6c973928701aa025481b8709207940b60f781f10472020c0165029856a03222ebc60900864d345b1416587960f64395835504b1033e11a87b1250e098c12f80cf0bae05943bf5013906a3d727eac21b18c53eae66a8fa597063e4e10c8c149f13169c1fc87469eab3e5c24e8f8e9e4f323c03b8ed9092a3b72790c4a3094a3f5277ac083260d3a560198e9501c2395a770c2c926860cc2765c60b11253aa61c0812d86c6327a009c01302593a6e14a86ab060502e625b80b89d2b032c08240ad8de614c2019c007015a323c01949219242086c4aa4e939d523ad424a8eac9ca73a4c7298495093e3fba749cfcf1fb212647ea4e539f263fca699c0672735323e30a89ef809611f2019c0ad00660f741e589ef046e0acc4c48c8f052203e411c8e9f07a6533474982c71319323e0f58919046e3a6c05989a293df27bc05680330b1e0f741e581eb0b0a15f42c581ed191e012402382b31d9634cc7298e9b1dea07d45ab80f901323b3c19f8209092a127c79094671d8e3d52729c0ad191e0f2c1ee804905663b2c02380331ca60a4474a4e5387960f740568c8f00920acc01981eb1ca63aa44f780ad00660f741e981ed01f20264749833f092a127c7568eb109963b1c75e82f11d320b2c0ce8ac89d9707ac0f68c0316e2085c04c8ac69ca70a44abe4c8f83e207bc01685df015a07ac1e981ed12362524647825901364ab410c899a991f11844f7803307ba0f2c1598c8f1a663b8424a89a093df02b44f78ecb1e4d27be4f78eb500660f741e5823700320acc7298f589e4f27bc7ec8f891e4d3e4e249900a9f1327bc75a80ad03de07ac0f881ed09963fcc19f84932016502478881f512362d5c5c1802d043e026454a4f2793de3ad405680331e4e03e41ee83d305e202b42c7858501f24c1c26a4f27a0420f741e98f7b05da0b240f781eb03e22dcc4c8802d008e07d47884f19a90a4fec3eb4d339a663aa2786c3a91dff05fc3574efb82465562770c58f0b0a15f42c58ead0522519a766cee5058e3dea765c1ef03e2117c025802c9ca70a446474d3385223d32689c9071276085c4bc4c8f83de07c44c4898b005926e610c830092cf07bc0f889670ffe26e24f8c60b25651abe37d838489f73c340e18efe89bf06dc1998b0c825f023c26f833082370184a0b8330815b02b42668104815b13ec4f78e7f00663ad4018812f2042001c1ee81ef07960f4c0f88ff300c6046c15f82ed04721abc22f86150ffe00b41598f5900aa0a4478880ad1006402c24d942d11fe1e7c81487fb0e0a0c0c354902c8d5f40847f9862b1cfe00c4abc8fd8823713ec4f78e7f025e40840f689f10472046c7ec834d892e0cfa08dc62b00663ad4018800707ba07bc1e581f108be18543ff802d0566015405688030d5e402a056cf111eb20a44119806308b200c41e581eb07b240941ac860706720d34a638d131716046c3e980ad0efd27c609784fb13de40843158e7f00c600cc75a803107ba07bc1e581f11ef60b2413187e7272a023c24b8fd90ffe0acc7ac8291191d27be00389cd8c16525c32a49b9806200dc75448739a5a2e3c10d8c20825f001c32d8873025e182c33a4967806a00c474d412f800e21cc41684fb00663ad473f8fd9006226e47ac909b0c121f6c9ca892d025e4e740318966925b125c49649b98c2e4aca4b3cff309a63b92439c00709f60f741e582b30c2e21cc238492d89963fca47fc063267e4f5a47dc6172841233e15986170ce521ce0f881ef0ffe132c43988931cfd21ce439849711263fca439c8931fb113ee00383dd03de0f2c0f8847109f609543ff82b31059095626586c10946127412a46c19cea125473844fb88e200cc00383dd0796233c15988fb094a128c24e88731d623a6c7548ead006a18548d28479099a3a5427d8e931d8201741a6819b033e1b02439c3cb07b223c44398f6120263f841488615234a11e478c84fb20860d6419c8c9090e71334353892d10e63d5447f8ee0925b1a9c7a688ff1db121ce35384cd07960f6430a942300aa11e427d835910e63bd476588ff85225214abd957490e71a9c1ee83d3099a0bc401881eb11fe0a44767809d00ba0b2c5d780b31ab224b40908872925b02cc08f89ef13e21e0a47fc6a7006223fc3d492e7290a3b3c04e805d059602d44dc89bd1a02047c3c148ff80621e743fc95832aea0c0c76694c52afd23c62c785850afa162ca3388f11ff523ee46780331ca63a1c73188f18d4e18842ff95732909233e238803307ba07bc1e981f10ffe23c47438e710d4e125473a84cd1cae0bc446748f183e207bc3ff8033094612747f08fcf0d4e13347f083dd07a60bc476c88cf859632aa439c79d011520b630a92b2900713ec23c47b79d8e3cb23d2cfcf0cc23d32360cec71d31198603186608d2301bc4564603886e07d45bc427580d24fd212ac4cb1f9d057603184868157132c73a408d8cb64d42019c0071d46180c7cb825500663e240468e6b006212940e180930f3a4e5496292e7111202ac22f84611f163e3c3129322815702ac7c585fd266609d4991882f1f4a3dac30f86211f56184c3608239288e3e82055c1ef03e21ffc4168f45005a17fc11c86510c4e3daa046c6031f2e09540038471093e) (ReplayFast.packedGroup 6 0x40b40278f590c12013427d8f108a4b001c0f581f11fe614947ac82b1009e0322292c063025e3f640f1804d1e22182403184fb806e023c3d9879d1f7e4b142e794d1204a1c8c80541e3825e3f640f581f10bae0a34064412fa8a6001a001c031000e000c01b803528a604ba001c003099600c400181e308c213ec8168051009a013c7c58fe10d4e149227dc03103c6001ca298f7101ea01840478f8b2afe15f20f1c0030996078c2fe8467000600c41ee83d305da13ec7b58fa1099a1e8c65144fb81ea55fc27d805d011e15f63cd9395250e2224a2e879e89f73b4c27d80611159078e0018461205a00c4026804f0bfa078c26583dd07a615f41788ef48afb120406584fb284a4b3a27dc58f0b0a15f42c584cd25d9078e00a81ed1106222496292e7272a11d4047809300be066c0f18ef31e923b1c27d41e383c634f2292c1ed1e9a3c142ff8fe10c42193c441888925ce4e5499280932b063ecc0cd8f491e59078e0918246825f05947a640038062000c097802f006e00d400381eb03e2032415894231e9904be0979577000e07ac0f880f501923b7414682b100ba3d4404787d510cd04be003865b0186013c026805103da04bc3ce808f0126018c030805f03363f3c7848f511eea3cc42fe87b31e923eda097c00725ce04bc7828f4d0bfe091c33b83390c263f92097d2c50bfa55dc7848f510f66173c4118fb71ffe1c8c7f74003806207bc0f581ed025e08e40f180032aee3fec31086a70a4a50942fe888311124b149ca8475011e024c270805b00be066c798818f06ee3edc0db93bb1e11149600381ef03e23f3c22f8051005a1b0402d85dc800708e400381ef03d607c40178003006e00d434886a70d824fcc330807b005a117c29287a48d83163c0f585850afa162c0f8852528cd1a460f581f10a4a3d82330c1eb03e2149476741e38062001c0f581f1100600bc330412f8062001c0f581f1025e189c0f18f8f0ca64d04330c0351e8a149615880c883c704bc31380310a4a3fec0f18653805e4d020f1c52500c202a400381e303d607c406480f505623bac7b08035113a023a292c62700c2194a097c031000e3dac7ba8f810d4e19840b28f408063001c01987830d8201ec4bc882d00623a7c7ba95071f0100c601986c100f625e40038783105a04bc03c805b0c4e24ec0188ea31d5a3a6443d8ebd0d2214942fd8ea70e163b0249dc6270066016c047879b250e517449d82c926823e3a49dc62726823fea097c03300b63e5c75a8f7b204200c4097482d80660054416896712763fca4b3c49d12cd25e626886c090f73ad474c8e9f1d86127443d496789464ba47e748f18c4a12749a0482da6a600cc00a8f5512763fcc75684a31f9e20b4478493b893a125ca118fd890073d547c78f971f4218849a047d19f2e128c7c547a385a63b523cfcf7b1f0250947b84783806601f4360c087020918761d183af032505960278164869b4b7c77a42df8d820cfa168c4cd05e908be0bf81dc83f318eca2f41f785be13520b2c6170562095a0a8c1510432088449d41519256086c520410b92ca245c1138978819f182ca6f4007800e00540a88fdd08e2033c774807d00e201e47fb8e831e76127424d901d201e0dd430793c705563ae423f8f15206e042c01884e10212067c7ae860706721e8a067c34d1efe11c40a88fdd000e016c00a80cf1e7601cc0408e831fee127424d901d201e0dd49e382ab1d7200c4085872b2079042e9e3860f02c9033e0a88fdd000e0054067810b1d0600d47ae861d08f9042e06781511fba001c00a83dd079603fc0818eb9057200ec80940cf81960d347bf81511fba001c00a83dd07960f4c0f680cf1d0603fc0818f9d05d60ae41638835041255bc60d40cf90060d347bf8235000e016c0f181eb03da040475c81a504120274045894716ae1e743cd879f03ee07e43c180cf0fa2042c16882cd101e22c43a38c170ee61dd4117480381960d347bf83dd07a607b47ce82eb0fff0b1c1048c04869b11c40a88fdd000e005404180751fee3a0c24e947f203905460f6833f000e005401181511d06128c24b8037094240747fb900f205a02047bf8f3b29c23d74395871f1f8640dc0d5815386c620220a8c007002a163c2c2807100ee01cc7748ff7092a124c80e900f02a2184444984d482a33cec0a880ff1d7105467ae81ef079607ac1ec81531e2a074c0a8814f09fe1cac1a941538ba2040c7ce4007869a001c0a9901d03de07c40f6810301f63a0c7748967067e017424e84a3094a3fdc7ee900f0ffe3d742ff902900aa3c540d8808b0f3a4b9c1238339206e1864401502988c207bc0f8802d0bc211f21a6c153203a0f740f783cb03d607c40f680ff02023a0c19f84a31fba1ffc028902882a7054c1a680ff1d050d360a983751fba00dc1a68f7f20663fdc24b93caa0673dfc1ba8fdd07ba07bc1e583d307b207c423084cd09963ba481982f505a6328c4c684a1005a403c027804d0e3e3d7478a903706b20ce464e434d82a60f741e9863b26160d3408092de869b054c1ba8fdd03da0d347fb4153a0863fdc23090c11d0618e497b81ef079607ac1ec81f103da0b8c32a8fdd0bc21834308802d00b20cfc250900f0e56157c2ad835302a543060818006a08707b419f80070902410c7bf80072182040c74150c180de07bc0f889670936))))) (q (q (q (ReplayFast.packedGroup 6 0x4a82076c16f09b503a607680e89dd3157426c85089dcb49dc3a34edd8cfe4f5276cc1ef063a4a6276ac7652a2d3b4e11f83509d9f17149464ecd826e051c0164ecb8816103461e4ec7aad20842761c6411d8301fc9854ebd9696059c5604eb987ae0f241a94eb5826600b2759cb211bda058462d4eb186a60d54543c05304ad2a0e5418a870be93ab63368d3a9d4f168c2d38be89d4712ac3314e9f863a00b274cc2ed1d260bc206bd2a901ae0f8a74ac40d0812316a745c40b1d153a4e03d93d29d1710246b646f98df20d62743c02503293a0e03a826e9cff092c15b434186820f8a73dc5c5085e1d8a73ac14b040939c61a382b68ddb16a43764e6b8dea4c4a733c42707c5398e3f7829c8f4b100c3d24e5f8cd654da72dc1450a1509ae2fa86ef04d60e0a37cc3d705751bbe37786f90be9395e40d87f09a7b100c9364c95883250ca59ac6912a1116163b78584860b125418240c98c6603224dfc49b137d23fe24d88fe92f31824a6c496780ce53b249dc49f290d24b624a9374915b186423c489d883253fa43fc4210bb9163e2d7858e90f717ec41740ab8c0e02aa433c3f31df520d626e954a905b1364aa1482388065222401c06129cd07a603393c0821b07a408646c98b721b22360c4150d8111c62e084708fab010ca7d42dd80de0b723e8c59f2a1d0b8e31c82e28f7f12849e447b787ee54623d9c40524651e962d4933c8f470ffc10046978b861a5a3cfc05710691e0e0418b348eb710841db46f1a5d2514c15946eda4da080c05092d08d93106c3a946c18b6a49ba34bc42b01de0852348c0c52a7519de37a83848cc33acc75885908317062ca3a4369a4e61d543a8856f06d2203a329c33f085e13ea327c4030401004e04e803900251776187844e8baf170c2e7c0e524fd163e29f92a08b0b103c34482fd117d15f62e2842f0ebd14960bb8427070113ee93f833e890b10049ad835288e31a5c378875a87b31bcc3ad43d38d2617d2182c0370bfa22bc31285fd26f600dc4418881258a4ca423a854302b90b7e1dc885c84b700d42ff88ae84ab0184a2e416da58a4b9c9c040cf80e6043c0e28194819350ac9d7944c81570ce4123403386c60992017c2191c05000e12a800300660f741e980c905e202ac0018033019e39fc0178e7b093211c2067c00704aa0f741e980c91d960bc2064c0c9019e4bec0678003006609540178e7b1cd63a540038e7f02da3a1c353862104b639d4230902d28a601347388e5b093e51ba12dc58f0b0a547a0b6c003006639fc00382551cae00bc73d865b099639d403484990c4a121441b8889114a50d474540cf800600cc12a8e57005e39ec73580071cce019c0678e7502da39fc24c938882db000c0198007005e39ec12a8e571cce019c0678e751cd63a541ba8e7109264e22067ce671d2a39aca2984cb1ce23a1c0b680cf1cfd05b62fe849f1159032600180331d2a001c12a802f1cf639ac1ee81eb07a607c4011801500b6032414682b11cc611c4a298e710926127c0f18e751cfe1f4c81692871cce0bac198816d1d0d0956001803301ea3a52097c609025d046e304804304a900be017803384b601dc07f8032805f000c017811b1cfd00be0018e95000e514c7388e6b04b611840f581f101ea395c017902d0192399c14682b1284e398c3f0804325ce219a017c0031d2a001ca2980f51cae39c42fe8e6b04b60f740f583d3002a00bc026804f0996396c7318e8705e21a9c1658baf05be091c090811f07b24fbc1828e670fee191c59a87bf261214449c78e5e87b307b410c8c3e85bf1f4c94394271dea399a12dc003000e07b41ec825b1d2a514c16f425b87b2046c0038c8f01fe00cc292825b1f1e32547c5425b80e601d427d8f751d5a3cc4313825a8a4b01c40f68f27067d13ee03980750c4a07b419f84951d263dc412d8f2c87b3046c0018f971cfe3fcc07f80331d6a01d403880731ef63b9479b863304b7027410488c0825f010c09742558b9e0ce4a5541e3808618245b1416d804218e4230860b0cb61a740b685f4833f008c9ac416d8b0a0f4c1ec858b0dda1d7c38c86c8825f11cc95d8b628237273400340938c1619ca018c031036e4e5c3ed408f844e0884549404184362a7a001c007139a000a018c6090081000e043800707ba07ac1e980310006514c3e8808f093a128c7908fcf01260054017804d009e09547828f4d1fc2133417885ff0d4e3b6402e82cb175e04bc045811b0f3a1e6c7b892e70f7e191c59a92cb048e4c24288835d023e05b4796412f8336067c3db409388c2001c0f581f1205a03247b880f5051a0ac43138ed91e9a21fc01a928910cd023e0018031000e514c3e883dd03d60f4c0f68fd9006e125c7f98461011e40b47bd80f505d63b342658b73180a408410b811a811f128480584971fe600dc1ee83d3002a01344968f112042133477282f100ba023c045811b0f363dec3df8647166a4b2c984851106ba4f9c79b408f8336067c7638f368007000c0498f7b011e3fcc09786330ca504be00180931ef60184018800703c605947ac408f8062024c0018f7b1f2e01840978fd9006e023c3cd92870662132c8104093800600c40978fd903da1494230902d009a013c7888f590c121ecc27d8fbf00be3cdc7a4819b039e024c805879d258a096a27dc003006204bc7ec852508c2) (ReplayFast.packedGroup 6 0x34c21a0c3450681524e0ed834703bd1be6200805100aa1be2a46c07900f63f8274fc40303d64aa474f83e2a91335d42348d76a90f0b2c163919a929f25b4a8b894ea8df15dc08b545b8b0e1352743c5af0acd146e2d7851a803b0074743534b8b521eca809c0e52abd3ab600f801502ad38e62db816704151b4e369934a8bbb546c3f6889c88a7109c2eb43c381ca4c3216cccbb1c72108c75682d925920c3c33c8d4d08460ffc22685cf0b821d7c17995210e2e064c759912f15b233dc2a48ce085b338e421185dd1c72065c2e084530b9e108c7568cfb0ebe1b7c33f94610762114417b9421182a2e0c6638c9919520c54208827b07860b622eec3fd0bb93ab6aaa8e399c7232ea359c6b3118d38e667e8e3907fe516ca378cfb1c720ffc2e792f120263ab2a3fd27328eb1d9c44e4ead982a331c64c8ca903ce3ab2a39c30f259151bea968e38a8b7031418781fd25920f4415994558572014ca794e3999762e0c71c85cf2932516a71cccfd0b9e38e4187830d19f6404ca108c15193232a46638ead8b721a2418a93ef118651ca71cccbb0b9e5084756838d28aa437422883fd05ee0c3467d8cfd182a3264654841b0b7238e43b388c31139518e2b0814303c15186a2d8b82a8bb30a410b8aeea8b7305410b8ad89d5b3ab41d384509d5b33f4187830d28aa0e947568cfaa8ab2e0c56c85cf042e3052756cc99195219b475643c387e2169c336880f0fd622c419a874885b30bec13d83f103ce104418a83c305b22014104836e8227044c9f35447913a4ac472f45cf8b8610842e7543da5621d1a75ec31527dd09a60bd8269070d3ace75e8eb2905b16a44164031806e00c2a1ac5a904054b3e03f92d89d7b4b3c75e5433998e32ec1c78cd4a74716a428352ef818e0a8e09d81fc822715f41ff8ff7085e1714108837b1fba4c3498f81eb0e72044c1f180a5054607f417992ee8d8b108c9d14325864a0f8a089c1130d8a0c92931c3f10b42498aa16c26f1d0601fc0ec542183ca079c5b5541f8c261b72459c1fd0d9e04644595285a50a1b02a0ec3ed071e1f44a0bd297265d3dc62e18f70a6b31b6ca1c503f82ce0492756c76726b23ab490a4ec78b7e3b1a147c3ef051e0cd4194903e8f1b10743c6433d87ce0cf2a05c05305654fee11a941d04c14fd61f687469fff03a47ff802c8d87190c36153f38826106c6f953ef84f60fbc3c353e787fe524a3a4c3f30e914f7e93b874325674b043c3832f05313ab6959865b277538e613d83f725821e1c1948ef29a9b35343358eac9a9b38e46a648fb91f60aca9e7c6f50ec54f2e1c8836ea7931dec9c5526b882249aa363c6c709ba0c92077c42b01de53329e3c6cf0b3e048c45953c187e6397a3c6c3a708950efe1df83130f1936062108d80a777176c34e53b782c604929d7c32107094e8e1fe844ea71f11649c7539d8812103c6f948b5893618cc45a539b8b6e3932380c4290e014e5e31c85f4a027404c6b684151b3d4e3e037946105b94e263bd875ea6cf10743bd86f528a90b9621486f50ef6554a052c2e501494c3e20886890b6a4c3a3c6c38304ba0b5a092c4150dca4d9c360411f823e04943c653818566185c9ad537584d20baa16dc2db27554d6e0248258a6b31d9c34492169e2b1bec0bf8f149d2718ec74953538dae1cda9a6c6370e054d2e36b85f4a687013c0268350a6830fa414c533f8bfe091a99ec4030ab14c1e950804906a1156609e85592a75491e25e92472a2d3d767ae8cd49c7319c471c52ed8a923842967c16302be320a143c2872a7d1ace3ca86b2a59b4df43a152a186a2430412b5299a6fa0a7a36cc6170ce909ae18d86d90daa09aa93ec73d2695061e0c38181005949be34b8ffb8a4e01fc17545279ff60bc2052c0a50a4d48ce42a851aa34b13742c850f98b6a1b94360854309ae058ca8650338db616a48194559a18215641a850c186a2186c1aa50438806051c1ab804f03f940f604081949ccf0c6c733503786a60f8c11f8279053140ce0a59020a05b153c23484eb205315c425c436988321fcc1b450258ef63e02810c55b24f94076208880ea027104420c8df2a01f170c946500b882e1064645419983c207642af81989fff05d4a324ffb8d324f4c17540458802092c0224ff7884211327f9c6410d393fbe34d82f49fcb157c29b4fe186360e027eec21100f249fa7ecc401028e031c0fe4fcf91623f0e93986c09f7f15d42bc84d49f670d7c7d94fb787ae0aca790c6451e4111c646186c087a7170423883d30ec13ece2088365059a52da292c1770a4a0e14322930b00f608327d0d20b226606ac84a4f9d86361bd41c14f978abe077a022c04505653e3e17882eb0c823e2e03a93d29f031bd42be4f7f89c647e27bdc5b511393dd62a192a09ee3056c1084e758b5239d27b5d53d259609bc03f85369ea30c6c782929b0e763d427b0c77515053d7656c8393198d227e44f86d09eb30c7408783509eab0fb43a247018e021d8a7a8c31b2536109439e826a9e9b16ec3c14f418db605141ab4ea38c7a1c0a349c6350be90a261448ea28cc712ac34986629e77032c16a4f37a7fa14da798c46909793cb611e8e9e9e4f05e434b4f2180f64c2a78ac55f1e230e1c77a87c29e131cf414283e29e0b100412686d906a50da61b482d69df705d4a0f4ef38cda09ec14c4eeb8a82)) (q (ReplayFast.packedGroup 6 0x33fc64d876b24a619c464b414d87262b6a0a5d2910e1a1c4c38387150c22182c307846b217255e40a58be1092612846fe8e0d1e820534abe907b0e7e41dca3e91fe9bfb55e42348e0482971c3438387150c16183c389846b217237f40a58e211efe38947134be18e1a1c4c38387150c16183c85c8be11c563dfe7bf92189c571c3438987070e2a182c30790b917c215040a5876b2af647dc8528e2b22e52f8638387150e1a183c389860b2172052c5f0957b214a38ba5f0d21923f2485425090a71c5d2ce656d855119f5052e389860f2522053438387150c220d5c0a58f410e1a182c85c8be123ee2ce424984a1240251f483c4be18e26183c948814d0e0e1c54308835702963d04386860b217248245f0957b16712f8683d8b399672088c5f0507b89261284901947d20f54a4665e8ce3252255daabfd209066a459439f9162aafb4294702557b8e1a1c4c38387150c16183c85c873f0eee1dac8fa8493094247fc83b94690de63942948c7130e0e183c38687150c1611ac66b92912af633241c790b92afa1ddc67d557b88d6335c38687130e0e1c54305860f0df61bd467f876b2af60cd485c957da3f2485425090a719d955ee307860b0c2245d48b2916d22fa1284a349060a52311ac66b87130c1e1c1c28586df2af60e3c1ca8cc915b61bec37a813f19f233fc5c285b50ed64a449589510aaf7183c30587150e0e1c4c8528cecaaf348248fb55778e1a1c4c38387150c16183c235957719e948268fc873f23e942e685c9204a14f1cfc25b907b01fe429a852d211241247dc25084b720f203fc85255778d9e335c6768469244e47dc2a0838f19f21bec6644dcf8ee2373a8b9ce3d08d23922831d17122ea1a848b94e258a7e1da47124e2b8de638d2712ce2b0de63892830d0630e7e4182abac3ff286955be6a186711c5d55b6abb926896a32d1c5a8854b167111de4158476a57701d49855275a82a1e0a85cd20b0e7e4822235c60f0c16184438a87070e261c342354ce9892e06ac91f852f2265325e8ba92592416010c06a87d9a57611da235d56d19d2338c67a8cfb08d615442a28adb19f21e8c3ad8b850436305a235cce9192e55b467a922708d6494c8ba9259241619c419a8c9b2ade32f2235cce308d633ec3b48cff08461f64338873f096e326c85c83fd0202112a3ecc6f5199210c49279171240a035419a87d9197a173c4068f4106b6305c1ce815f225d33a664b956d0cd633a4929924f22e248143b38773066a33f465d842324e933a6335843119ce1d9c3b98ce119fa33cc3798cf70a922b647a082d899cf49a490a917d246a0cd4021868f0926035492487d90a5e203489e81af0739325eab68cdb19d6339c64b85510a8a2b4c67487a30eb62df410d8c0e992f33b4675877324a645d492c920b0cda0cd464b8cb52adf0c3c242556daaea1b3cab7956d196955beabc866b2ade33843b99577a4a6138c91a556f88d2489cab7854b0a8233f43798cf6aaeb55d4abb957999c633ec234854b244d55de335926924621dcc2348ce0aaeb336c6768ceb0ee6152c92c556f8cd61d9c91a556d87f6541c2265227a44e48ac39f9224a127424484a873f212545b68b6849322c93b1e2108ec6a97b10741d384488cbb55b4339873d0cb94ede18a93b6a8730c6c1d09438a6d30bfc21e52fb871e10f27fbc27b26d2227268ec7d10d9e34727cec07b25f53a9e138826f0bb652f271cc3a31f3926fe01a89be90ff104c71c469587fe3fda076c13501d902ae2cc8ea6807f00fc055428787fa21fa075c0eb050d0a2634a828887bb0f74001866507960ae23c4c06f0f11355e2028d56a95b056ca56534980f24d2289ac081226937e6ab78df90a9a2c9aab7c5510a962caa48bc4151ac9235eab78917044a235aab7c21b043e234aaacca330ace272aaa5d54b155a08945ab5553843e2592aa5c21b043e2a52aa1c353296a0d42a9ec3f70e89249e2d885b31831244e4898926aa6f050412583509a63092c6984ee590d60fb477255338abe12427a0c3af1e8129b62a2854b14d90c76099831caa5b05444b28227122d321e2d885b30b5e321aa91c5bb0a65516e2bf945aa5b7191c2fa5071a5b614c2837d06f092a41c2a8fd1f3092e47f2a8cd51919ba14fc66f55198a96151467846f98df211eaa87c74724ee103ca86c81d087953cea76907f29e6423aa84c5db0921541e1e783c506a553fe09e81e0a6bb08dca7f4e7587f64d72733c4031ce907b60f68e66854f1004153834f03f953b6a769223092e48e2a7fc23b056953eea76907f29e7125484354ed893a128c90d54e78b2e16546ff54e18b2e16546c354df90c61baa496c063125953663328002863b137418e54c58c1a18441a94897a98a11ea1b8c415112e0dc2a68d4d11656151c70454d18a9a14fc59654cd8b36165c2ca8be48df3015c37c4a598b2e165452c54c58806051c02881fc88fb100c796835506a608dc766401988fa00642fa4827984e19c463948258c2e209a18ec31d104925862e08e7b085e14bc108408f811e08841138b56924f258410d8926922708841138912811f023c6054eb5809a3ad2a61c5af184d3f56a618fd517a1530e110822716c9023e10d8b788083023c020808f156e08945b0408f8452023a020c21f008152de30a8478a957011c75a809a9a63050402c4345896e) (q (ReplayFast.packedGroup 6 0x4a1c44282dd0c9a17ec7c14ce7a6ae401266dc6250c4e3dda64dcc8f1ff1325e647901097c33de47ca94271dc52ce67fa8fdb092e3a02489c5fd0bf63f9a43bc63303d24a240f1485390a6125424c90aa90a742a424f90b090171dc4a8847b18bfa12549bd476f87fe07f2368c4e30c0a1b42356c211067d1aa6211938888ef01cc02392fc88d711ac23b908c8bab0a4c648448589d2368a23bd221094248fa235c46b212a125c915446b8926126c842425f922626a20a9c8530a41052e3199354825f02e431b865481732f84307860b0c221c54383870d04be202c97385d5017248548be923519b649a205cc5d50c6e1f6438687070e2a17dc308860b0c1e11ac0a5812f0172097c40592e708ee51a437d8f8b0de614bc3b78b3908d6052c3ec870d0e261c1c38a85f70c22182c307812f0172097c40592e708ee51a437d86f30ede175431b8f8b0a5e12140a986a90d5a132c90746ad86c6451466d91a28bab18dc3ec870d0e261c1c38a85f70c22182c307846b029604bc05c825f10164b9c23b94690df63e2c379852f192e326c356916488ef11dc2ea916d0d5a124c021920301aa492a356d1f9246e471c19a8293048511de23b849323fe45ac66d924488ef47048b194c701fe42ba12fc0b9025e052c235860f0c16184438a87070e1a097c23b86ad0f6247d48e09163246210e419a81c107391ec624991ff22d649148e68439066a0e743b3854919b21bcc66946ada46a124c924447784be02e43ec812f0296183c30885f70e2a1c1c31b870d0d5a45b43d884930086480c92580d509c61f6c33584768f6348848fc9237238e0cd414982430fa64a1c0e0839d07320bf41ae82dd1f164642356c25f017204bc0a5860f0e0e175635685d50e7e47122eac4930e7e473a12fc0b90fb204bc0a5846b0c1e182c30887150e0e18dc389870d0a5e51a437d86f31f16175412f88a10f1e1ec22eac52f0baa1dbc43b8b39a3ea44941b1918e8bab47e491b9165224e17548c848778d421ab426591c284bf18dc3ec94690df63e2c379852f025e052c235860f0c16184438a87070e261c3412f87d30f63121459c8c9b0ede1a84356887706c61ec264dcc9b22b2132c351917e9937078c122829301fe428a59cc12f017218dc3ec94690df63e2c297814b0c1e182c30885f70e2a1c1c389870d02a62ce48be8ce705fe078a59cc6a901fe132c85f94c722f1121659c8485223644e466d90fe9673450488e8cdb220112163568b3884bf04bc31b87d928d21bec7c586f30a5e052c235860f0c161c5438387130e1a4a1c242825f192f1a8435688770ede1ec41b18b398e7e44423d8c4cb23091dbe660876f1995097e31b87d928d21bec7c5852f017204bc0a5846b0c1e182c30887150e0e1c4c386825f2312445443b915923d617560d78363066a0e6212fc52f0d46175412f84cb227d175626591a884bf01ac12f83630996485a12fccc105fa097a242c7b1250e04bc05c86370fb251a437d8f8b0a5e052c307860b0c2217dc38a87070e261c340a98485242a45f4ab691a724d244f419a86d10baa51320a9c87722a6478c8879183008606bc0a944858c6e1f64a3486fb1f1614bc0a5860b0d5203fc26584cd234244dc85f90db00d602749b040b98e1a1c4c38387150c22182c307846b02961f6459c8c970fae1eac081848519d202e464d4ce9a4b21ab48ec40b981721cfc8ee40b980860a4c35680ff01f242ec05c90d6890b45c49299205249e475c19a843919621214649829101fe42da64bc70d0e261c1c38a86110c16183c0a587d9167204bc5f08c9722e248149278cdb8086035264bcc971937453c3569174992f010c0f1829310ee03548ec4be182061f6259cd22b244a1ab408191bc8fb3183c30587070e261c343ec92270e1a1c4c38a860b0c1e052c09787d9192e18443838b3922e242449278035092e48ec297912f035620241ae836327fa466259cc70d0e26182c3ec870721261c3438987150c16183c0a5812f0fb2325c3088707092e2f8459c923e97c300dc24b852f0996418c64d86a119d24964404835d17c1326e8989255035620241ae836327fa466a64bd20523e2482c83986a1092e481c26591fa8fb304bc0a5846b0c1e182c30885f70e2a1c1c38687d9192e41dc84e90830ece1dd42498cd921161bd42978cc127fa41741b19064992f1284abc923522c648c40e18775006a55fca6947d98fb2126c25095790386325c910923722ca14bc01a912710120d741b193fd2321325e3358c968fb319b433590610fb2325e3ba8cce8fb3427c84284e303c6010c3ec4b39a4761cfc91e4877a37246ac8d791b10d42124c8d984cb235909260218248825f184438a8707167232cc43b870d0e0e1c54308860b0c1e11ac0a58ccd0eea330c1c79579242a456c335866d025d21de37a8ce50df6325c66f46858d0a21da64bc46b0296333436f83ed0eea16d4a8888c324ee397c66d4b39867e541c2eb414d918649dc7c4414b99c6052c948870d0e261c1c38a86110c16183c2358b39244e541c66b8c9719f21bec664814d2aa22e141db8219182d325e2a28cfa96732ce42348cec97c348fc29793fd22660d8c8ce4b39a52218445f08cf51e822ce25f0c61125222f847a08cf497c31c3438987070e2a1844305846b2522052c66b85f7029a332437a831b1e0a) (ReplayFast.packedGroup 6 0x14ec7778d6b1dd9034e39e873b046e082406982c705a63e647d186110d25034e1ea83df05d60f542c182150af60f341018b5b04ce3adc06981f5068e3c4a133c5830e7a163439d8237023d08161ea83df05d6160c10a8edf1eee3ccc3ff8f90823f184408f85f482d3160c2c684d4823f18d426a40d39e723df41ea83db1d523f02009c049001e026c009845f0bbe179c12b82590d22034c4428655201a3fd42498fda81a7026c1ea8103255a03e407f83cd07b64e4ca0481d701a61c6c38f811f02d212547dc8f911d5e180c78541698b060f5493f845f1db63e347da8f2f041210dc4b2411f8b060f5493f902f1e263f0479c8eb71dce3e6421c820903ea2d82009c3df0b1a021c009410786c610dc660408781fe03e405340138092026c0cd800f0e7a0f7c2c6873b079a160c1ea857b07b6162411b802d020e081408180ff01f2094419394ab022e072c0b893072182149c15c85f5285a323c44280131fe240347ca86611fae3b8c7bc8635290e00f404e8235271d004e0438f771d5e3b7c7e88f0b046a019c22b84e50025021e2498eab1db63dcc7c68f070072027411a82c7271d003e0b4811f0206003c0b4811f010e012403b809b08c20f7c2c683d507b6162411b80ff099603e417880a71dea00b412894ab063a045c1c481cb25d233b2128c3df079a094c12c8617057108169c99409022d021e043820482d3003c0438169040b4ba47ed4169801e12940b492e91fae08147f382671ee64ff43c1835d099614442948fe31fd2188412886bb2939099e31384cb1fc6094444092871006133476d42518c9a1e9c3538fdf0db23e32102c46109021cf439d82370c361c8c86d85f521463ed47b984cb0c3e427c7f186a50e363faa0b4c00f08c2120439e858d07c20f342c183d50af60f6c11b85f70bf2436c361909325d23f5c48990a31fbe1c8c38d86d907063ed47f5844b1f1a0d9421c8cc0823f003c027d2e91ce5003e230873d0e7608dc02785f5091e08dc39d873d08c2013c2fa863f0c3e436c007849f094617f408f8e691d12133472c82d300ce05a473686a71116509a0b4d07b0db23a1432b8894823f08dc39d873d08c217d431f90db07be0f6c2c4804904ae0a3408f93932812045c01694fd01b5047e80a80f902063b8c7ca8f790d4e019c77040d3a812075c1aa404f801e127c251861b0c2e17f422b83d507b61334027805b0102020c03b8e611cd239f47428e8d1cb2189c2658e890cae0b4c0698e8f0e2e0e0483c40d3846a1aec1b585d90fd2099a027c5db099a186c30b85fd08ae119c1e6857b0b12124426580d30092014c02782511cfa3a147468e591d12397428682051caa4c2429486210cae13a425b809d1cc23a3c5f28dbb14aa019435d811f0bb1034e2ed84910996133430d86170bfa160c1ea823701a639f47428e8d1d124c24294869f0c42398410a8e8f0d763964032865708c20f7c1ea816902024b7c73682cb041230fa0b4ce5908ae0f7c2c68e55014e00f425b809d005a2984083951281a711841ef858d079a08dc07f809b0206029c15c802d063a094a007c08707be0f341ea800f1d02034c30b901f099603e407f810320463b9c75b8f9925be0ae414a86a305963432069c087001e3a0403b804908c208dc86d82591efa08d4193809b0336115c1ef858d07b6162407c80ff1dce3adc0538067005a52ac08381171e26004c9c984e52019021e11b86112149003e250803708ae119c80680870e46409c30290a7001e3ce438b902b27fa3df41b583df0b060f5426584cd20460bd477382152835003e38b83d507b60d741c58783099a132c2889023046e436c30b901f0cae1c5c81586291dce3bd415f8f390e46409c35d800f02d2217a007d02b204618a47738ef5057e3ce402f800f01a6537c3da50a78e2e40ac39190270d76181422b8081261214aca1494590c3e13347be90231dce08d403082d3214e0d7413387e10fc621e49c28657203e0594a2b8eb6a14f073c2c183d524fe064a043c08707be0f541ed8fc12202429c04093090a5640aca2c8647226a13348118f7d05ea3b9c1b282d3193d44067e083d507b63ce402f81ab21fe3df41c09079283240aa83cc73b0e72190c83c50ffa7fa55c43c150458996411286dc73d0e76118496d50bf8a5a0dfe39d87390c8a0dfc38150b989963f8a02bc05707be0f3485c50afa9163e42699c061215e3fd426584cd20463b9c31683310fce34cc9ca942ea15f4de49cc90af204542e69d39423057142de394900ca15f134477350a78a5e2ce2852c73d0e7611849cb4781893a018c3c050a38e7a16341f085830af63fa47e884610d85427e445935e88e712dc2395093a5d23dca36cc73d0db141ee39e869f1d0a1b6615486d8a0f314a43815077893a128c7e847a78bf21e9a832d00d093a39f26b5c36b0a3235aa831cfeb092e3a42830ce8f200a125c7f4505d86ca0dac7954f7f9cd23ddc24b8f729c570d8c79e4e279c4e39f47f884971fad389e7138e7309363f42713c493094239da712cfbd09323ee26fed005092a3fa26b5c2c91ad5368e020929f1b46087410b8bd69b4731a41118b6a99f3132c80a4ced87be0f5417683db07063fa47b98fb51f1a3f8c1b286a7059235ba674c6f70a612216442849509323f5a442cff1093e3f423fbcc8f20710c0e18187f70ff6)))) (q (q (ReplayFast.packedGroup 6 0x127c3d684610206472c23080f901fe00f2034c00d093e00e43d6846100d21f5c3fd8455239603fc07c90b321a60a44447406988c2003424f87ad00d2040c8e5406988c2426c07f90b280730034280849902561eb42f385df08be040c01c8655086e46fa01cc00d0bce177c01c8655072d00e600d80230f5a026c0cd80ff01f2040c0068501093204ac2ef845f0ffe0af441991bf219e42b489190f100d2027428a8209021207d42e8803902d645843e082570f52513a280c12b0f5a177c23080230036117c04d80ff020603e428090a92376432c8f782bd1066447c87685d122ba0ebc12c450188c2117c0818437237504ae095845582061eb2095c00d0926127c2f385df08c204ac21b8655239504ae095800d093e124c23087ff239504ae3d680ff01f2003424f849308c214043ff803da1a61184859809d007a177c22a80230036026c15e8833225643d40958065021207d42e887b922d21dfc12c953b1199140624f84930bce177c230865523f90e5e22f8397092612648f9439788c2117c8fe849f23dd02d646b8d128093035442d8396801b179c2ef8655001a1eb422f8501016a012491140b58f5a006c011845f0a0203e407f800d001e177c2f384611ca652fc05a809b04ae09643488495232e42d431990d5013a246c46081f5225a071487b45018036003400780230bbe179c22f84611ca652fc05a87ad0136095c12c86912472464c313891b01fe03e485890d103ea027487988c1038a140205ac7ad08c2117c3ff887702064722006c5e70bbe1184429800d0caa48e2006c46110a6459c22f921b0086006c01187ad0136066c2f380ff020603e485891c921a20a44a42809d0fa61f5c94387ab284e02d48c981f527a64c2c879835d057e0714006912890a71eb422f88530ffe21de08191d5092a46f2429c5e70bbe195400d80230f5a026c0cd85e708c2117c07f80f910ee1254429915f219a00ec04e8291290a1f4c3eb92870f56509c05a918d22f64f4c98581c506ba0afc006912090ef179c011845f244645bc85a90d500860274148909b10ee1f5c8cb87ab0ff64f4c98580b52ac20afc4dc8948904b20945238771152120963bc88248f5b117c23087ad0ffe297ea76849b094a128490e4a558b7a1642489c49309324202457c5ed0bce177c2f887f915061d9c546485f8bda179c2ef85f1150619ac52f48258eda29323d6c7ad08be1184a7d908f0fff177c2f386548ff31dcc3b48a908f5b177c2f384610ff2124c3d647f988be11842f385df20fa41fc24c865521011f8e5368a7b0a8229c23dec46108ca52ba056c5bd01591ed624f90888f5b127c32a90888e9b10ac93f465f8b4e4d947c440ad88c211940564481908212e21cec3fb089d0e6e8ed851922190c0610f821b155109861b282c904c1094e03a883281a3017c3a640498c4a012407f810301f242ac8de90cd01a246341cd91f1086e0c04412825304ae48942ed82951f1644ec649439b80ea433424082bd28964484a3d92290a6e082432f4301851a012403a809b219a02748de838d086e0c04890947b0412302c1fe92b729523a0a180c437009201d404d819b08ee43bc8bd8039016a1eb43d4880d0ff20e741cd8301064e0d7415f8ea681a3027402482c7284e23043f182090ff6448474d82bd244a47c46f1843701a11d3601a81ab01210d2602f83488e7f0fdc33685990e8d0e661ff86ec837706ec1cc465f8a32304a32ec5610a151406894820921a105460478faa8217054408544f78c2611e428084f70cba19cc33c865f0b821df418783fd0de11b6632d93bb0ce511d602184748d4b0a4c5b146a38c8621f2350d42b1e551a4e7fe90470a264052314c6e5013d186e7dc83d507b618dc31d900508723dda302c50509c63372223c4470ef9180e16482548bf30afc1648ef51cd1176699992b52645174e07f8eba869b0f7c1ea834c88e700f4239455588ee1ab2004c1bb0a2600242aa400b8a26002c2aa45298a4e3a0a233c063286105660ac846689d333743678cb2896f160c1ea86ac88cf119c66c448f8a320d9c66244678ed2335221cc383179d0e267be86df07aa0f6c7e0838306ca3322133c73d0e720b847f9425180a6174a10ac1031f61081601b81bd115d013e6728ce30d12328a007c3d5001e004e2eb833e801f003c009804f0c224ba471382050e4a418c10a82511d0a1cfc38f8e8c84a31cf4339421580264ba4102804f001e389c39290630c221cf424b82151fce19cc39f8fde842b004c974804f001e1c7c7134205809e18443de801325d2003c02786111c4e1c4c83088931ffa1c94804874d0e723dfc10286d91ff21a8467f42059ffa0f7c1ea873905da32b47c8411f89363ef47bc81bd1155034e73b90051fe23ddc7dc81bf1155013e0278013001e4ba459c4057a0ee39dc24a8e72809f004c02b849d092a013a02bc00f002639dc25192e91fa1004e0098049020603fc128401387aa004c038858300e6085403a800f07be0f3407f8103040a034c24a8057023e1e7c64782b8823f0f541ef82eb1ee63b6c3ff8f8c80af3cbc02b879e81a7003c009807100ea01cc07f810300461cf42c6873b0b0608dc069811f1e71034e2c1873d0b1a1cec11b80d3023e3df2069c20507aa0f7c175873d0e76160c1ed8589046e034c7738ed70c2217d431b86350716) (ReplayFast.packedGroup 6 0x2b429e801b146e293452385950b6217344349273113a27b414580b58b7e1d32011c9ad015a006c41289ad015a01a4006855b0ffe008c9a580b50452003429e801b2ab102d6006853d11bd008e01189ac80d326b400d8a2f045223d2011c01b111e24ac11288ee803726b40568023135a006c2e7896c804701a41cb84c30cf6038c01185df0169006e034830f099e006c3b294988037133c2e789ad0036234c3fc846510d249cc2f3889d0436250a232c9ad0b9e11944dc44cf935a133c2efc069061e17b42ef80c50ede19cca5d8251056d006e03485ed0bbe006a405c54d0b9900f62af803c8ff31fe42e789548ff301a44d685ed0bbe081c10f892111c6006e06286730035179e4c3889d12a9006e034830f0bbe006ca5d82b707560962232c599135909ce20e846480570e7c97a40278b622272011c069072e179c011841f06120a044d28e98804700ac011801b004e09ca33dc41f0612226a2d6c0c5056505ae3b4951680d305ac034880a899f173c46b4465873e54120b5c16b135a02b412b830d099d05ae4d6825702d60ffc034839708c200ac011801b08c61194a5e85cf031e16b426a80f50ede00f40aa8563075a510429d45ad935a16642d685bb1372158c435800d24ee19ea0b5c9ad02d6095e05687f882d716a40f58257254626b42cc85ad00d2173c2dd89b910d649dc4a7867b02d6087c46fc8f90ace237a457c4191fed1ffe2d885af150117c63368c9480d31ffc0348765061a26b417284ce80d326b40568068899f26c44c589b7132219b42d88c9480d31ffc07d89ad00d21074ab09521099d01a63ff81030202008c015801b004e0c3413988af13a60ec407d85df135a179c2f8806913be133c3ad87030caa1cba4efc39708c23efc42c4069872e17b42ef85f10cea1b742b0800d00d2437c93291a72186259c84e49d3935a0feca9d87a9099d1ffe3ff9498939f108c3ae49a181ce0bba3ffc7ff001a26824a4c5991207504c39f47ff8eca26b42cc85cf0ffe22ec42189b90b6625223ffc5cf135a14f43b2894f0b66240a33dc9cf2a2e293a22fc3ff2951095e2c1839708c2118c26a85ed0bbe19d43ff845f001a0e5c07a806901f6095a22fc5ed0bbe19ec007873908c2117c45780691ff23d7c7ef90410e4a1ca438d901f1f8a40e419a8978889b0f7c22641238b3e135c0918d1c9397109c10849b98b9a0cfc29e800c934b0e9495b47e387f61f8a48dd085123642323a6c0e30e99266ea1e85028a4f038c29349078b3217344359277120e253c2b382211395246e24a90989207262c2b389a4872f0b941cb44cf9236086c4a4444d801e0ad21e5c05716710e5e2f685e70d3a113429e85df135a084c1cb88250efa19cc19f952d120e0a2c481866b00d24b4c49b8980872f11342f685e70d3a0e5c1e5899a872f179c2f6869d0cfe11342678213135a166429e87f913360f341fe83ff25460e5c2d585cd11ae1574643499ba5e21ca470f496d8b6216cc4c3439790d20e5c435493f87fe387c39392f0889b17b42f382e50d3a084c01e432587fe1122172c0ad1359042e071930c815b0f0c056810b05170a2caad88ee851708a4aa9410b815a00ac3bd842305ca1ce42f685f1004e065c46b81eb07fe4b24226830f075a0a2c19240ad815a00341e1833e815b0f0c2b0853d015a0cfc08588cd120e24fc4c08221148d24fe2cb87730cd624dc4ba897112ca16bc772931a926f165c2d982210b9a159c51b886b139649dc34887d11405241e519822112d9240e2f385df08c2117c91a9249092a195493048cd88462332085c3c30ac21ce408584230ef60ec422683cb0b56501a469c981043624fa466c77b2a4102b62af80ac90df210443748c18eee3d52447c229044e234a43bc42f05e5217e36d85611cb51fee09f85610ff51f063e0951f20e9216e73894ba90a73e2495885029017173c05a47fb88be11949d147e3873e529a3ebc42f076d12f672f866b1172210425e4677863610a433b47c1a0de127425191ee8f7b0fec1d5952508a20f3c18792a08f730fb4a7b47ad87e64a943e847ab86360e7c20e83808f531084a974523885238e2280c5b11015115698a85cc872f49cc93b83970a06253a1cdc30925710e5e534951713c9095e0078f5f203e40d475d85231f3d01a60348a650ce2277a034c66b0cda274a01ec00d067d00e61cd91c8801b003401e854500d21f8c12b80390f4624dc10d85cf12e900f6006803d0932124c2f685df08be1ffc42f86732459095e0b589070a9229ea0b5c5450aa2240a034c46108ca01a4a91412b884253a2034c7ad015a00e43de85bb0df617b42f384610056008c231810301f2173c26a818f0d3a0ec420f8e1f0792149a01cc039001a1eb422f8a410a8a152c2a88a3b146e23bc416810b01f2557a01ec7ff00721eb4230845f1ca600f422f8461243a3f442f385df0046006c08180f901fe46ec86590a9013601a48ae8259297e462c163899b13220eac73a406988be11848dd85e700465214148899b0fa6262c94383fd284e52a49e9918a807b1eb4011801b01361184006849f1fea117c72980390f5a179c2ef8023003600f48b4810301f2472c869899b04b252fca8e9195058e264201ec461001a127c3d6803d00d2465401c85e708c2008c08180ff239642cc4cd930b05224adc4c5403d801a)) (q (ReplayFast.packedGroup 6 0x127412d937b033606ac0db88811e7e3c7c994810f28860572155c089209e1cbc8178fcb001e3da40648e911f0e4d7c21c87e109464b9c7f5932504db52d478f419f825a4ff2044c19f025e1cc4006812f209e03247488fcb033e406c0e1800f1ed200d439e873b0c1a09b42fa90a50c7640240448f8684db04bc82780c91d223f2c0cf901b038604b40078f6904723e1c1b288ab14360ccc2508f1f296a3faa0cfc463025a020c7e5800f1ed2032474880350e3e413406a87d3250e4d7c2878f86825b09b4096819f20121e0c32383d507b61abc29793090e6909b60968239033e402486d864701063f2c0078f6901923a4401a83d507b61834307904d1fd603543ed882b0f7e406c97f93090709067e006812d04721cf439d819f205e18ec15585f483d30dfc123419f801e3da40648e911f9606f412d412d86ba3f2c0078f6901923a4401a83d507b63e1c1c183810a5e067a041cfcb001e3da40648e91006a0f541ed812d06ba07a40418f87070202040cfd009278a1f843f392e7272a03544df904d20361c1c1bf933f205d020e096800f1ed2032474880350e7a1cec041826d2012067c15588f1205d0aae7e5800f1ed203241e683db0c1a183ca62904d20c6098619a8cb283d30f541ed838300fe0e12096cfcb01923a442c18589025a020c03f90091e7e06ac0f4904f0a76123a0f4c08320123a440078f690e7a1cec322819f0fb2096c817412d801a016c0108fcb0e7a16341f085830af63e1c096904f03d2402404090790d863cfc80d80b90e6e18641b1902f12763faa0f4c12d209e3e1c7e5873d0e7218cc0f487e705ba513415f8f3f00f23bc41698261209107a67c38633025a413c7e5800f1ed2032474880350e761ce49ca89bf20361c2482680d50fa64a1c16e944d1e7e01e42968ef10e060b4c31e9048825b3e1c02d8fcb001e3da40648e91006a0d9404a87e10fce4b9c41b80d5209a07a40409009025a4ef20f4cfcb001e3da40648e91006a3e1c02d80950fce4e5479f81ab011504b674893d720c60aac80d40c99f960f7c1ea83db02063ec4064807100ea01cc77882eb1f0e3cfc1c082c7025903267e580c903d2112c0078f69066a1c7c826444b83d2032400783cd0af60f6c2c4871f209a0d4ca04940f1e3e3fac286940086ff003c7b483350e1241320f4d02f01920dfc3ef90090c4a040c0f48fb086ff40bc064800f1ed23f2c08183cd07aa112c1ed904f0e5e4e7c7f5837f0bce0e1427f89791052402227fc1cd001e3da419383331e3e011c27f93728bcf4e7c7f5800f1ed23ec41ef873b079a17b478f804703a613fc2f383270dba0554309810f20820ad479f829306ce346c1ca8ae28bcf003c7b483df07aa179a2f6c00f1ed20f7c1ea83330bcf25e480492df25950dfe82780c9001e3da47e583cd07aa0f6c7c3838306ca502478f8351066632ba0f4c00f1ed217fc0f492e7110619343d886ab1fd6323c82041e9801e3da4a4280ff1d9103260648f870bce1cd40f4823906fe436a2f3c12f01923e1c2f381e90472406c39e902f093e3fac35187368bcf0f542c186ad047207a486d852f0e6a0dfe306873083d3406c2c18589201206ec25b9071203640240dd84b706fe50dc82741bb801a08e439e873b0932124c8178feb0c76183c2fa40c9a0363f2c0dd8f3f03d2402443880c90fc24b9c2f641e99e7e01ac7e5836307aa0f6c12e838103d2190c097901b0e7a40bc39b893b132e21f47f541e99e7e097480d8fcb0b06162482785350a2e52b20ddc25d1f96040c7d883cd07aa112c1ed81e90fca218c0dd852f209e0e0c31883650e6a003439e873b25ee18e428886eb0d76413430685f5086e285a0ddcfcb02063ec480d81e90fce20dc3f2880d0fc24b9c12e83cd07aa112c1ef90090376179c82482ed059217b421b8d728bdb003c7b48499092640bc7f58375191e3b2412290408377097480d8fcb001e3da42c183d507b6162482783830a620d940678f1f066606ea2f3c06f0c663ec42ef835d086e50422efc63d0e761ce43818511090e1264232c12f205d07a639e873903d2402403782dd0662025415f9049209e098631e869c83d314bc827863104c207a482484d31de1118e389904e88730f541ed86df08710d167f59041001e3da41ef83cd1d920aec14b834483e30034212828106364a6c76c81f107ba4d0c016948d26e90e5e1488f1885cb18dc3ec86548047008c4398b99043230a2145c00d01824ffa056d0e120a6067482c408d811a02b4679854719e102b62a6854319ed023656a8ad90a7e2b5a01ed4d1007901a60068617011900f67058e110a862cba017cfd518ea00bc5f440238046086c1108b8e80472d641138c208037006c5ac8225155d006e10d821f152d00364d68069001a088400d8975007a008a00dc9ad001a088403480ad130e1dc423182e512e214fc2d78a5900360e5c4c085cd10d249cc36085e712ba039c2128257120d003600d8a2f001a14f414580230ac226b4231806912ca24dc5194463803626b4034952c88c3038cab042e58ff6008a145c01b05160b94526428b80361d2c41289ac84af0a0418582f080d3170c1cb846108c6039426a4023803601a4006853d135a02b4011856304ae11942cc828b045202d4488890b11c6133e2d884c388aa2272232c9ad0046095c034800d0ac6) (q (ReplayFast.packedGroup 6 0xf54294403f80320f7c1ea803f01923db40a58e6d00ea021c1bb81cb057a3d242938e82810f15ec2c4858301fe163412992e11dfa0f6c08b800d1e5201d407f8ea504720f7c2c680f9010e3b5ca3d802d041207d40ce80991525052e388814b0e523eb41ef858307aa16247ca84a5105e220499493d71f221e0c29a92df06ee4b2a064c19f0466052c39c8627019239b438e87110e523e9c7d68f950d7612944cf8ce50ca2220c4408879250e06dc12a868b1f4506de26590ae8193052c0cf86270e52032432888812652160c1ea84fb26ae13347c840c98c4e3e5424c849f1f223e342658c8f1f463e7c3d3888325ce091407f8ea4807f00640cf814b0e521c74064815d036e040c01f41b78c4e129424e80351fe2132c80a81b71006133477141b78fc24a1c973888116c61e9c1468679202100fe313873d1d1a39f424c849f1cee39cc2658e89007e4b9c44187a729223a1201fc03f1cba0154a118e85048a040472a40c980321c44394806d02ba160c2c481b71ef2040c83280c91fe106de2c18589093212940db8103019239da0dbc1031cd1067e0078f470e523d5c0ae800f094a040c732415d8b060f5407d84fa82971c74096c00f0bfe17ec7b2411b855a19443118f84819350a40644109a90a189cab940c98a6a1e0a035c00f019201ac7af40c985260a4475d409d801e0f7c1e682b328a61132041c7291cf9004e1ea801280df1aac300804305260c1a036c727003101ae14a8e9c8067128419f401980d640bc00c90090066160c2c4806d0e2a1cac03785312036020c24d84931d2250147f540839e7e413c1ea83db03760272036c06b205e0064804803300da01be38a872b209e144c80d406d80d640bc00c90090066337c04190490c5601b441c87e901923e1c0378263009f0afc39c804e8193160c2c493c30a761c5c299406d8296121c7c3806d27863cfa041c00d19be01ac8178019201200cc0078f690e7a1cec2c185890c6a267439085f5209a17dc3078feb02363c7c041883102963e1c9e182530fb214ea041c043258a4b9c23a86cf048d01ae00c9009001e3da42ff806b20361264041904f0a26120a041c08320920064804806b203600cc24c8625001e3da42ff870b0ca24134441888125ce4ca401f942b27b23c7c79f8ef1038e043c1bd80790f1206547c3851128960574748408380324024035901b09321894019873b0e72020c7c3864101920de4a25870b0e063a44826851102ba4ea445240c980324024035901b0932160c2c4904f0a6250da041c499001e3da42ff806f01061224827408380de003c7b484990c4a17fc156826511020d7499485de80d700cc38b8019201201ac748849d001e3da42ff878126f501ae827803307be0f540eb806b00e6040c041837727263a0c2939382810700648048f870066003c7b48fb10192020c7f580ff1d92533c84d408380e6075c0078f690bfe4e7c826887b0f12220c08792e701063c7a064cf8700324024312800f1ed212547f5939f191e03fc8208ec901f20a5c3558ef1058e0c0a035d04f003240242c183d507b6162479f853b0a3201ac04ecf8707160dac662406b8032402403a8cdf013612540258fea80cb1aec30386d111421e3c6e2866d04910066019801920360194395902e80cb00cc00c901b00ca027478f808325ce220c035904f09964124311873d0f4e5244820409d80ca0064a58901a8113186486d4083801e3da401f8723209901962c183d500ca133427d40659fd6003c7b48083205e128c74884cb209203fc76480650c8e3e1c0818fb10d4e0b241cb406580ee006480d80ff1d92003c7b4804308ae08cc98484cd1e7e3bc403280891e3e042404e878b0fb6426c10a4089906600ca041c01920361cac019401980d6413c2c183d507b6162429e80191fd6020c79f85350a2e1e0c7c3838b06d6377424f84a1205e51a4748408380323fac035904f0066020c81793c31f0e18c404484a11d22133408180ff1de23ec499a8ec881130034035904f0032020c81786390e7a1cec044899d0be902267f5853d0af6162430686052099020e0078f691fd6182402180330e76188c24f85d9268a4c8c8268f1f11060d2c08781c7258a05b423a804d09c2507c1a240198032176c31c902f025a01ac00c86470c72020c7c380c901123a42096c4a513de3a42041d04f205e3e1c29e8f3f0a2e0dac961826d0e59006629e806b209e003c7b485830b12006481785ff010620bc4409287025a3cfc29a938d0f063e1a096c06b0032020c01980891d2203249828f868193003c7b4904f205e17fc417803511124e5403093d081135014019408380d6413c00c902f0c4614f401985830b12129474880770996323c26684912092410477885350f4e50a44408f87250e0b4c03382628033003439e873b0c1e0062035c4650a5e3cfc01987172036020c748944b1f0e189c0358089093e3fac2658c8f099a41248208ef10cae1a7c1698894811314bc25b408380661c5c80d852f1e7e06b40078f69006a129402f8091272a22242ff82ad11463e1a019c00f1ed23f2c0648e91025a022481785ff0106067c80490790a5e406c79f84a500be00cc93a8f86833f003c7b485ff006a127412d937b0386220c80d92e703d1020e0078f69011240bc2ff812d01063f2c0648e91209e188c155819f2012) (ReplayFast.packedGroup 6 0x126c7dc40918122126c80b9019066a047a048d001066a034a027c3db07aa18ec1c185890b0614c439c8ce50c36337c66186e50d2640647e48f85009e070c45a40878e7a024c2c487190af61c94282800f07b60f341a982e50b060f5404380911fce405c82584a109f64f8421c8f82812300d411983d50e720f6c19a860701aa13a465f8995197a32dc3e987db1c4e1b3441584cb0122070c3df854115963fa465c888d1dfe4ff47b94091a0224054333868481173ed419a8fe6810f16242bd85051f8e13a47de8fb5094239ba036c019000201ae1ea83cd08921ce43be4063801e018c7a58f65066e3bda031d33b066a0ce4780405f801e01ac7a38ea5052e3e7a009c63b1f15002600080190012004a01fc28b0405004e009800f1eb63f042c183d5007e3f6c02f806319660ccc2aa8f1280c700fc7ed805f0026003c1e6858307aa0f6c2aa8350807f003c7e083cd07b6018caa1803e80c7003c7ad83350666409ca5a8f1280bf017c7fa800f1eb63f047cc83cd07aa0f6c249900d089210dc38d8353204e0cd4658405f8026003c7ad8fc11f320f341ea83db00c6017c1998f1308ee3ce41a684491efa0e04083406380ee003c7e08f99079a0f541ed8351008e11dc04d8f39255a0d347be8fe1020d017e009803f069a017c3ef8705201a3f6c2bd8589204e14142718cb680bf3df47e083d507b640ac018c3830239004e0078f5b1f823e641e683db1d0200d40098353204e0cd406a8cb30fa64a1c018803f069a0f2a01fcf99001e3d6c04e8c9105260a4401f40319d023f0439e87391efa018404a83312056408c018863d1fea0b7415f869c8027004c7e08f99079a0f5402f844929b9004e74083d507b6004c1a680310705004e74093fd00623df4009902a80bf3a047fa849b00c5004e7408061001e3d6c7e080950fce4e5401a871b201a070c0454009801a003c7ad80011f82006439e83df0e760f5439c83db02063a0401a80091efa018400980a1006240ac1c18365012a265c66587e125ce0354813805f0bea18fc81183890d120b4464f40638e36403202fc00f1eb600d42fb861316c6407c3368cc880633df40078f5b006a3f042978f3903560d8c3828809204d004e00c8001020600247be8fc107aa0f6c21c902b002614bc79c838128d5004e0008fc10032040c0048f7d001e3d6c7408061006a500c7fa40098b060f5400486ad1f823a0400483d507b602840098fdb094243fc80640138472436c7e08f390356017c0078f5b006a1864813824101a9002611c8e8100fe0024297878321b614ac8068013094200c2009cfc1201a004c018cfdb0c321cca009c00d0386003c7ad858307aa53543478f13204e043c309901f016e004a004c00f1eb63a0401a8fc11fea018c050806d033602443ce879b25ce4ca406a902700123f6c0188f130392403438293b9205500260068239001e3d6c7e0873d0e760f341ed94b50c320d4478985f50dba0ccc322871b09c240ac004900c80db3f040508e81010e01b2050cff5001e3d6c74080350e72126c806871b0efa409c0de8431066a532406a4087801e3d6c7e083cd07b6028404394b506a6409c19a8b0d00aa05540e184fd2019021e0078f5b1f820f341ed8351010d02860078f5b1f820f347ac810f010f137c789406d87960572009ceb7009a00b405084fa80030064036800100263a0408180131d0203e47cc80131d02003c7ad83df079a160c1ea857b1dce03fc75b82b3040649fc148801b001e3d6c0e581d11e72174478940138e72004c2238f988107018c24d855680270bdc009871120560d347fa90b7001e3d6c01a88fe80273df438e87110e52409c815900d0d7618c4009800f1eb6181c7be806105ee08cc1ef83d505da408c16483311946263c3f084a125ce21e47ed903b0cae00fe75b9453203d004e7be84cb1fea1ca4806849b1a650006043803f0002006438e87110e5204b400984a5036e40647bc84cb0c464054353888b0c050006043803f0032020c00084cd0191006e00d945d17310006265800f0e3a1c44394812d023603fc0a580011d8a3e140848f668003132c0a5812d05ee0f7c1ea82ed001e188c326888300024b9c0cf8f4282971a9c3559015206a127c6478fe28003188c1ef82f7079a003c159812d0996220c44092e7250e509c0fa806b02960854a428b631d7e00041984215846a003c7b18f650592195c35d89bd10f107d60078c8f03d2531c2668ed083d316342c1857b0b12198424f8eaa8297003c7af94850ba5046e17b83df07aa0bb474486a70bf232aa041c03f010e006408d871d0e5204b4041888519b6003c647814b1ea63fe4355864d11064b9c0f4414b99b60bdc007858d0b0615ec2c484991eae052c355864d110622049739287290a2f8407886608377003c7ab82930297325c442411b807e021c00c871d0e221ca4096811b11024ca40a58ce71f09052e2c485830a62052c2c485830a62003c08d888311024b9c0dd8f5303d3521407f8eae837750dca458f78833f5214750414b9cee50dc73e4087807e006404382f7069a160c1ea814b06ee1ab40db8083810639da0a5c58307aa4ff40cf814b036f129424e87291fe1067e9fe8e77033e020e24c8082833f160c1ea814b89f60cfc0719514810f0bdc39c80f9292a021a064c58307aa13ea043c07507be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22c05b892d1cdd02de0968335040a3a32050cb0d01423ee44bc8fb4814306f473b89791ce502761ea83db00aa13f423f85db01224bcc00f810f25b21c3c1c240918b060f540e486ac80db00640008009006200d4324873900da040c1e5877d086252c40078091093a3ee47a98f0b037a532a048c00f1cca39bc72e81b3299502261018da280eb000401880350b1a160c03682e103ed01be26b806b8b3e3472030c04b08f500d61ed83d50c8e4c2487f4031806a00c4004864900020064030873324ea0f341ea873900d6099c069406b8b1a160c26a80e71e41018600682390e7a163439d83cd0b060f5439c861921b64d4426a80fb01a5013ea4f838504dd00d601a803104720024000800f009e3d5c7de8fd700d6436c030879d110601bc2978f3501a239f40818f95284a33e2037c00f1eae17fc417901880c3003c7ab80430bfe4b1497387d503c6091c03080a080d7003c7ab85ff0e763fc44bc937b064e028444192c525ce11d43ea81e309c21b74030c6130ce24042027c0350012000400c806100d617fc0278fb51fa218949bd8883110222249739329272a4c94a1589bf1e0e3cbc23b8e72809f013c7dc86250bfe0c149bd93451cde220c4408f0100de4ca4350404f8bfe1a3c0278075060a400404480430bfe1cec96292e708ea1f540f1824709c20c9c36e86130ce23fe203ac5ff0e7639dc746897926f60c9c44192c525ce11d43ea81e309c21b7430986711d09013e34785ff009e400403a8089910620bc382900480eb53540448f0a809f535434785ff0e7625e49bd832711064b1423a84e101123c6c38280750dba03f4309804e8113160c1ea806f0d5901d639d8f1b1d2e1b7423986131e2d01be08781c5008e05b2035c00f0b1a160c2bd85891e9e519c2fe800f1e96160c1ea806b1e8e13ec10280f71cc901ae31285fd001e3d2c1e683d505ee4dec18293451102399477b93292856112479181c1086e0714593406180621e0c01a858927fa55ac19f404f9e2e3bf478e862300dd00d601880090002003c1ef83cd07aa0f6c03086cb06a601ac01a88850996133402784a5093e39cc7a790b91db6040c19a8f8d25be052c1658d60809f2214265806b00c217ec0078f571fae405425180430c4239f406a810325ce3e54441814b0c9900d60008009006201ac03086cb001e0f6c1e683530bf608e40278f57014201d486d8615202200d40818f95013a175201ac00f1eae39f42658035202a035431092eb0f4d01d63248ff10c4a419464b807525ce220c32687a70d5640541338f9480eb3fc43249065001e3d5c2c685830af6162412282430cc206ec048404f80c21b2c00783db079a0d4c2fd84a50932013c7a980b71cee323c7fc80751ffa18843d3888325ce09141218eaf052603f47c84075801e3d4c1338f91013a0a4c3558d18809f129402784cb01123a22027c23921b61854252804f01123a12027c621094a01ac03086cb001e0f6c1e683530bf6022473283350f4e220c973804f048501ae7128089020d018611c80611f7a38947e3849f21b618647da406180d6018411c80750932127c08e8109023e057486d8c9b1109057630c86131fbd047e3fb8fe6823b127c24c8239023a436c85c861920890476006873d0e7622148008ffd0c324d42084c0750932003c3108109110a40047a994b51e161e9c08dd2eb2649042603580610113040c1a6407580d6018411c800f1eae405c2ff8089110a3f5c32390db0996010c30990152022188434f865700ea224497382450d4a07a4048c0fd1f2901d603a868d057e4c2a044c00d001e3d5c2ff82390e7a1cec30c94b526a217d47878c97202a187c992869f2ae501ae11c84a5093a128c80b8ff101123f5a030c2391cfa3a3424c849f1cee022473940318012000400c800f07be0f841e683db00d6018404881070062046c7328e7d1d1a127c7398619296a13dc9ed83511cba3a1472a82bb0211046e00783df0b1a0f841e685830af60f6c2c484a509463d5c80b8fd70c3252d427b93db06a23c3c80882bb0cc2042619982971921041e7de84a51cdd024673484a51ef100c600783db079a1b2c1a983d50122399473e8335093200c473b852f07023984064c363195d024600783db079a1b2c1a984a5093a3d5c7f880350142035404887d30a5e4a1c9f58f34810f4ac43644061820e0024000800f00d6006439c877d00c204247ab8f79010e10e40644109801a33844ce858307aa0cfc27d81c11fba2b443ad951901b2050a030c00f1f7a3d2c7378f6f0bfe00d40df862700c25302083c00100d60f342bd8ce103c249b4568822516f501ae0008019020601aa069c4490ef903263829018816f028424c8094801301b4081800881433ef419a9016812b400419a8fb881270d9c792409187b60f541c18fbd1ef2047480c4065ab02013e338866d1b7d002600480190002003c1e6857b07b616240278e6f1cca1c9473e82e50e323a3c1a98e8d066a00c431d81f90caa3a1430785051ce6138c03240319d1e39bc1ea83db006239a2027c00900da0064000804e810f003c1ed83cd06a63ef41309016809f0b94392800f009e3d2c7ab8f67010e128424d8f4f05c63d4a043c00f0b1a160c1ea857b0b1213ec9f084cd1e864fa4a33404f8e320b943928035010e183c17188930caa18ec02780911f7a) (ReplayFast.packedGroup 6 0x84014818f027a09b20cfc25b036e067c88441b786d606dc8c0425ba36e06dc88942499312017c21189b300be107c4c6825500be10844a282491325095602f841d132d092612481e707e6017c203831504f6206445e89a90b321da4a9e42499352017c211824904aa096ca4c821f1219096e12a82491352017c12d9499083e087c470425b93521da412a85b30492166402f841d0842101c010802904b61d4c281826b2932063c149821f11d10a4e1f98239062a0a4c8c4836b22290a4e0f38239046e0b241629147220e20640af88bd11b60a4c3a3426b84aa092413589a884b7095412489a904b609aea4c821f11c9096e461927700be107412d89c502d6287212dc8c303ce017c203831527de526410f88da84ab26a402f841f083a108c21089571306256c2d8876912a2260c4a585ef0bd2178433a869d12fa0954344866d2061092602f841f084610842f785e90bc21d6433a8249129625f44c1895105f6096a124c05f0eca26a420f84230b6609244f089c11376276c1f9889d118649dc72f89d0849317bc2f086750bd2017c3ac89a9083e108c1358a1313ce0924a7a8a0e84d70fdc2d981e70eca1b2c02f841f083a108c20386cf052a09ac4f98a2114e60c54457429587ee28a454789fb062a1cfc146c27b266109ae2f785e10cea17a402f8759083e10741468a2704d653d44f4428d8b66079c02f843f0eca107c20385e90bc209544fc873f116249cc3a986c10dbe27d42ad86550e65095618a83f7080e09ec457880f11620952131c7c724cd017e13183cd089e0a541d383b1071a0a3413187390bde17843b28675132626cc4c489a9135e23644cb83f3276e017c2d8821f0cda269c05485dd128a02d44c6429584c60f34224428d84c60f34137c3ad089109b648c8945043626a2135c66d144d098e1318267931219b44d7426380064aa41ff8267088652644d4826311b1099e228876512323e2445892730eca1dec4d489af1366086c2d8889d128a03bc4c64265847608f41fe935d29b20f8a131c2251231098613081b5037e0704829426184c241cc0d9905484c306f40d890ea815b098487080ad034e416a130c1b5037e06a4828425b8d1219b48f0425593b6545c531425382fe4fe2124c66d141d091618a93ca8487244c83e424190be4ba47a042358b3e204210ac0e528c908162ce902c83f30be4997400d81b200320fbc5c303eb49fc7ee8074804b009400f810883d31bfc37e803080d30a0417592a700d20aca0f1c3af03b906ee15282af07c506de1b38363230d067e88983652205061e2e0931c82db1bec0bf8fe482d349fc0aec3c50405050e0a1814b8eee1dcc66b414399f61dd466a412d87f6387a02ec05d2a01047e26b85af0a39003600682e8823b00341cc411b801a3b1a084c00d08f9041e0068f2c81ef0034a3140e9801a3a7a06bc00d1d69034e00694aa81a3003476640c9801a1b4a05bc00d030d02860068ffe813b003477d4095801a09aa049c00d07a5024600680e88117003406b4089801a3d4203ac00d0dd901b600686ee80c70034ab44057801a050a027c00d25a1012600694fc807f003459a4037801a4d2201ac00d26c500c600685f4805b00340164019806e125c1a440098b7a0f62000c019000200240188035007e1c3c38d804f0092015c7e48dfd00ea1f7c03b8f3d1f0a0d8c03640578e1e022a024c001001200c401a803f009e018c0248e6f09463ed2024c04f007e00240008031006a018c02b83d5009202242eb83db07aa1b7c1c18093012214ac0e4819281273024663821b16ed02260008019079a15ec10183d50e7204040694063879a160c1ea857b012601240e984770206084422480ff0111012636f83db07aa0e0c00783cd06a615ec9368063009232ec1138b748127003c1ed83cd06a615ec2c48fc71f6a12547dc80772812143403194011e01012600783db079a0d4c2bd85890a1a018c0498ef71df23c6c783804306ca0122049c00f0366532c7a18f4f1eca0d94242404f812a003c1ed83cd00020d4c00c8031006a0f54a24838101261c3c79e8fc91f0a013c0644095801e0f6c1e6800106a600640188009006a00fc1ea857b0e1e0e0c0458093012a49b40318b751976086c2eb8c06812b13f40e494a28127003c1ed83cd06a6024465794b100c5024682e80931edd022e1ed83d50706003c1e683531f923e14027808b195e01d4715408b9d1e12748024075801e0f6c1e6835307be0f54265852f208e3e1402784cd1dde0bd41698c9c80db003c1ed83cd06a60f541c08caf2812018a027c00f1f923d9c19a904a807f00040188019133a160c1ea833f1fba1ab41e6857b19c2013c08781c915a2089401f8b7a809f0f3400783db06a232cc38d8062806b00041e6858307aa01d4036808b006a01fc137833f08924a346668ad10452338201ac00100ea00c401a873d0b1a160c1ea873907b6013c03d8ff309a9022e0008031006a022ca3680f702d1022e000808b00da00640048031006a1c6c25b90bf001e02447dc8f5320024014785811b10f50246096800f26f6220c44092e72652119c7328e6f264a3972045c019000200c400783cd07b64d1c045871b06a5022e018806d012200640008009006201d4036809d0e3600d4096800f0b1a160c2bd858901163d2c7a79467040a3992045c0a1012a)) (q (ReplayFast.packedGroup 6 0x25dc0f385b706750f2e02793f0833b16d40ce897703ce0cee0b08463036f168c52e419d94ba168c3d28a0d07e616d422b845d08b2116c9a589d90ce206dc51f840f0ed60e54a8b88b1116e22e445e884f096e1ff442088210a3a0f04260843d033a0a4419d41b78b52115c22e845908b62164a3c8421015202ec260804f1076037442781b7041907d61ff842103e906c61e584e3036224e44bb844b14ba167c1988a0d10ce11fc33887650ed627641438a3e8897138c28884e1089616d422b845d0b3e137a225c457089506c627184e10a22115c28281b10897158c7e941b189c61414270851108b2158c7f685211cf2165422b845d08b206940d8844b023d148603b95090a71143e48a89250a1b170c4e545058b2a16d422b845d09bf12dc231884509bd13fe21080ef28f113a62ca845708ba1dbc08c876909da50ec2e644e38796115c22d84e912ee16bc2ca896b09c612e4335897e89c7115c22e8459107620fc427884909c513ee114892889ef0dac08944e989d20f0c54544e984520f0c2e78a4a89c7147426fc19d09d912de22e845b0b6a2052256c59f09d90b7622e845905b912ae2da8462891f295c3d188f68913115c22d85a326ca545a243c1e503ce121649485cf1229118e22e845908c5120e98684d312c111fe22b845d0fa211f6367933885bb0b74a6d447582b60852239c47b08f20054a844467910e13b2232c45708b60fb42d1866b0eea4d9472f446385ba214428e444faa2e19c4226c8b910821302225c851108e13b21e5c5b703ce117422d8543046a0f2a222c45d08b21b9429043cb90a20f2a220c45708ba116c2d18815107622c426095170cd6277221fc66b14e910e63358f88885b4c842b943cb88ba11640b0851c87070e0c917849724850e0e251849d244100861e985bb0b5207ac2ad84d90a6212340009371095612b401042dd88b6117440842bd8476523c05342ab826208ea145c077106509c61f4936884db16c42d98c8084cf00b40a78155017e50d2132c4050405097e3bd89ce817302e432a40c9913e091a010c021019107de01081f6847b00841c1400d804200320f4c02103d107d601081f483e300840f8423b80420a2a08ec0210239046e010811a81ef008407b40d78042035a069c02101a5034601080d0816f008405b40a18042028204ec02101390256010809481270084049409180420242044c021011101d6010807480db008403640638042018a02bc02100ad013e010804e80930084024403f804200fa01bc021006d00c60108030805b00840164239885a10a4138423783fa07fc1e280ef8aea0842033c6f31cf5008603380ef087e09b401080c5046d03be072806701de266421082650b0649fa077c23b261a26cc4d480670bd208e42f98431045208f420782dd11b2031407783ed2ac2557c4c4898d132e1c0c4d382f90dca1b048648fa9230e232c19e92828477019c11b899904be041211bc067047608dc9fb802084bf26a4218822905ba23640ae825f038a15d40ff425fa4fe083c1e281c503f908f64d487711365019e15580670bde17a42f085f304be173c18782bd04ce001c11e843915121d9c541425f8bde17a42f085f304bd0af61ff826c84bf11047b08a3c80cf0af412f83cb00ce10fa221c7ef11724fd221fc999128a08844d440678bde17a42f08239047608dc10380e504260f0c2eb869d078a19cc0338267018a0aea033d1a721be4994033862d05a64e1a1e5c2dd057b0bdc2e7830d061e26bc4c4898d128a0fdc13d89a31cbe22c445c92730fde2e4445389b301660f2c48c425f8556097c2e7830d061e11144d789a31312099c4a2898d07ee397c00388b1047a49cc5c889b284bf097c3be873908860af421f44438efa110c188425f84be0394986877c8887039c221444787ee545c33893a0888708e411d842d1fdd11063bb8773148510fe0f58405255110e63b98769151d0f6e2cc94130fa10f2e0f583ff0479032606483ca87b313642ad93a5282a14ca1e9c4d90ab616ec2458ce8879716a40279020877f0c84a9843bb899a0bba1ccc5a1024e13ba1cbc0b926a50e2e338924687131cc4097873682bb083c106857502b9065600b801503290e0e0f7804907b90e0633584690cbd0dfe08c81fa812b0e8c04a437b8d22355a08fc53f023d06ee00781ba86d70fec3d443678936244a1b1c391276d0cce17d8332804f1db401342538752094a012c017004900ae20e802a869b0e8c33b434b8c224d6a1a4c3cd08990d160078f4686831dcc39f429787de4aca147c297051d0cf61698fb2866f0eec1df4095884a025219ad4b70df10cce1fb8ef281130e8c04443318f4a225a183c00f06810c161d7935886070e9c9b342ed88461dec179400da766003498642e99e821e7c42f42e1878a175a16ec9991232089c4d4423d847608f439c842307c50b4620285ac85930c5481f426584ca0082162c38f062a0cf208ac4f502290af622083c5047608dc15582bb018a097c217877c855b0ea478a42ab8bde178433942958d66140a149c7690d8109ae072929284b744541b591ec84ab0c549e342498b3223020dbc15b0a39063e2d8875480bf09ec344836880531c5c2be40218042017c20f8989131a0bec4d7402180be108420e8249078a08f411b83ad06a60d4401082550472067c38284508043) (q (ReplayFast.packedGroup 6 0x8a448741e382f2157c09e81e286df559451580b513fa0fb4545877720664d2c50a89e3071e0ceea8b82f9282d0b162df81f4854313740c1813728e106c6240884a80f70b7449c8599127201ec2d8845d08b606c41508915057b079c08ec81502390a861038484836324e4110891500e224d449c82292026234203dc071126a250403d82ed125101ee4a083c3122a088449c407188b201ec15e89290542245419d807112824ed4986815b058a1dec80384d3263d01c619d807b0542245403881b1201e249219dc07b05bb24e43b9893c854301ec15e8929054224e42d7807103ce0cec4a084b709560b741d888b102b6059c36f8925083a0e141e3893929520c3c49e834112390cee03d82bd1252108c0f382a1127216bc03882c502b6059c49283a505ba1b7c1c283c70ef64372162c07b054224e42d78462857b01ec49c822100f624541e1807b127201c44a087710362245449281770a1d0a8603d85991271083622b845b089a4fd20d8c5b508ba116437292330d8101ee038807b0f464b4c1009549078e0f1406080bb01da06c40dbc599036d06c6054845708ba116c0d88a5d12ee27640f385b70ce2205441d84c0836302a422e845b0b5e112c0f38221102a20ec1b7417b82e205ec11d40ed81da024404e820c80f701c40d8807a83ef0af4537859d14b901ee03d85930aca15a42cc9295054101ee1de81310276046422b845d08b601ec27688451096213442788410f3207dc05480c5058a25ac243894c858b031405d80a901220274a3b844b06de113c52e41f7827a04c409d811903ee25dc506824502ba06943678a25038e1d941628695147d07de09e81310276046422c811f02b605740fb87770ed2258c466898482bb02440ae407b94de25bc0488245261a288c19d8a770dca01ea1dec45d08b20f04537896f14ae16bc1de876f03fa08dc51a840502b61ddc4ea851d257e545a1dec0c101760ef422543c1878229744bb845f018202ec22783bd147d117e22b845d2a7607f450684050d9e276427593370f6d113e22b845b0152030405d80c5013a276434b867113ee130472b829c87830f042d7845d08b2112ca9d81fd080a113c428851d02b608dc4b189590eee0692227c45708ba211c93b84eb0d9e281c50089c30eee545a225c0a9018202ec062842d013a0852220c45708b619c426088411172545c0b58777149510b622b845b12c625344b58777089d0f0622b845d08b2116ca3c876f0aea02a406080bb018a0ef44a6896b0ce2130441d8841109e22e428d816b0dbe1aa44c243bd813a13fa0d8c1b100e10af62ca859714ad06c62db81e708ae117422d81b1252a04f4a9d86910b2602a4060881505ba118c41d88b10dbe056c0b382bd06de08844ec848714b90dbe22b845b1392121c51842bd84e61ef450f8ed5138d06c62db81e708ae117422d82a10b3206c440a846307fe21144588167057a13b4084811913fe281c0fe938b015203143b28440857b0ffc0cd8a09091e0fcc51190dd08be1d941878e5f2ade1d1a150ca6f02122832122d56102c2036401641f788ba25bc03589588363079c1108a35021228020d2c59f08fd042622b845d08b6167c367842c81df02749da407180e224144688599120a16bc288845d08b2116c07786df0a3621440d2890f1022079c46a81090eca1ddc27b88ec8213116c22e88511022079c46a842f0b8a0f041dc83bd10ae201c93b86df03ee056c7ee810911fa1e940fa88e711da219422988ea82131d14365815b0dbe11fc47386f511d600740ca836f071a04220d2c90501de1b7c0d840ef920a03bc0d2890f03631da403d41a5920a116422e80ef0a3621442d7845b1022079c801848311a903be48280ef0ee62422077c0ef121e091447581b102b606920d8c9050b5e117422c81f70a3a059c0d8424581de243c48281a5048a235411088ed07fe4f22122c15b276a243a0fbc45d08b6214440881e703634ed446a41a5920a16bc23181e707862352077c90508ae117422c86e511d603bc47e847f11ce100c1d181a502b6047c428884709da13ac08c86cb29f1069618d8905070a09cc21388ed04422352077c90501de23b4110845311a906760b084270b52083493f81810b0208ec15e83ca82c3037415040ef920a16bc20e80ef11aa079c25b811d90d21732077c3ff03ed01ee2d7845d08b2146c16e8793077a5502038c24502c201c448a8163124a109c7b84071833a09140d8816102c601c4114815b12c6143450c407187fe05840ad807124da16a427f896e80e3056c0b0844b00e225bc4b585a9269621644a680a908ae0e2a038c15b02c201ec1ff8163084251dc10880710aea047442c8a2301e652f203dc3ff029201344b78203084203ba038c15b003e01f403d8071034a05543d58a22834b069422b845920fa13f4843444b8eca138c21093e7041a08442ba80f310b10cee3b48a76848b067422584df048a0cec27184fb0a0b1da44da44fb8eca13da271c77312fd137e225819d067608a44b187690786292a225c19d08b211742d7851d0f2621b422544878ce21302225c5af0b3217321b5c5c503e9091619d84fb122a166422589410b8a116422e85af0a3a215c403877b204a1aa449286df05ba0ef4122836b1245112e218848709550cee2d781e70b32118a0cec1b1127229bc0ce8a8b0786) (ReplayFast.packedGroup 6 0x119447b40a38a9a04a203dc5cb00f61e94051890f05da1dec480811301db151419f40a38aa2151c10f80a312e60bb44c240a386d6294a03dc11b0aa201ea026c0050022013405187a31462028c270804d044208da051c04d01460884533896b14ae1f5c29f8a5a809b172c2e3859908ae117422d81390cd605240268815107612ec05495492a760802026c1f70b8e172c0a48599027219ac332804d03ce03b414381e303ce03b49b685cb036e014405f81a501de25ba0d2c5990b960ee43a286cb0fa2284409e81a4850f27544f1894d0a7e1f5c4eb41f78b8e172c0a48599027219ac29e845708ba116c0fb80a9097620ec420881505be1d1436592c7050d078e53b89850a7e1f4453f81e314290a1e22b8201027a3c0c2738a74840329d43e88a1083ef171c2e581490b3204e4335953b03ee152c3e88a0483ef552453a400d885e00320a4c599027219ac026845708b622e442084bb01525524a9d8a750b3228440a4811903fa10144ee41b7aa924db4a9d81e70b3206dc0fb894d12b21014a93814883ef14fc21783b714f906deaa489d512de101415d93b503fa0a0c09d809c834b0ebc1ab414988ae117436787d102134cdc27840a38146299c1768a308147028c4668a7f0a7e29da008c005002204240a4853f0a8e1da42d88599036e069411081f681db4b4c1009549129a0f1c1e280c1017603b20fbc76903ee08de52b896b04630b8410041f7809a11944ee934b14e906de3d1848f087e04e20d2ca3514624b4c02689c8829314fc2a3876911fa046e47b804d0235042652d8769009a04244eb413988ae117422d84b9108222e416f874682134d2c535854b14a1028e51c853f1469004600887690b62166422e845b01461e8c10092d32a923ba41e283e501521b2c1db8745116220540f3842c8147004400280a302120472095c13d063a54ec11d817d012e076a08ec54b067d042609c955f027604c404840a3802216c408480a3146904262cc845708ba116c3ad896f03ce205441d8a57265629d2051c221202625ba008c005002215442a680a30212087c4b741098a9a08a42e78a3481471da42d8859908ba116c08481e70836204446180a2821301ec16289688147113c3a9407b845228b2038c5bf09b216a40f5820f24fe05a403183d5014500463b488f700222374026c67109110046002934b11fa152c479400580e201ec08e800500220424095804d02924c9c46e41498256013447b87690b62159a026c769027201342cc845b08ba16c415e404d8b321da40a481fd01520314026842c82930ffc201836f12b206944b7413982f20edcaaf8237079e0f1406e926d28de08ea095c7690b620464095814900aa04e40fb81a50896079c118813d026206dc4ac423191ce235415085bf0122083c93f818900c60f44106c23b2a7d04e62d48139027e08c20a4c119041a07dc2d4882d02720524118c8ed044223542df8091041e0e140b4420d88ae116422581e71fa63f34295855f042a23520fbca3511fa088409d813112de06de048955e825716643b485b108ba116c15e804c82374d2c46e41098022042410f804d8b32115c22d804d0ede02a406280c1023501362cc845708b604ac054804d018a046e05d811b12d62534338844d02d504ae42c85a90b62173c274896e82131da410f80110e9604240d2822912c628042df8403054228c4095820303fa15e40a3847e8257166405480c508822722084c109025308a451a41098b32087c0cd80110b62117422d82290f4a258c5009565016a4d2c1f98a1913d6272420a8391062a09ec40b855b07663eea008c7690e96296c0848a0b034a29ac09489730022240411485cf147100462cc87a325a60044aa441298442087c51c87a3120104263a585b114b6166422e845b021225cc0f3821f102a2404458869102d6275a084c5cf0b3228e411489012a761a44008c0a90882275a002c11d00f601c453c812b120a001451f876b14ba06dc008810908be55245374109815203141e0820c802304f409f83a4800b01ec08e807114f204ac4828011000a10c43ad87a312ee29bc0f385b904621f3c0fb87bb021204a2095c463147e04ac4ec82870b9e25da143c45708ba116c0f385b914ba06dc33888151076130405488590ede16a408c81f68257118c51f812b12ee079c2dc934b018a54a40fb412b8b7e04ac21081f5042229bc0c181b7050e02443b28fd90779118e3b5821d08c625dc2df874d13ee119c4ec8405269603143d98a6f03fa15e40d28a0d026e3f6423fc09102ba49fc03183d1014d119e1f6876b081e0be421e881d24ee545c52e41f788ae117422d8a6f03ee119a231c393043a2894ab28976889f1b7c010444b88ba116c2cf888708ae117425643c18ce227621c2c0bb00c50dbe2d48599269607fc054842c823b01ec038836f070a047453c82ed147d047608e8a39119a1dec480821f09ee25ca08ec2ed148a0bb42cc845d08b61dcc1e1896303ce16cc08e4385870a29742328a84877b11fc50643a594de0694506438584420e1423283c312fd0e1611083c312d50dbe038807b14fe299c545859908ae117422d836f1496173c4c281e70b6621742b9884110920e1442c876f0b5204642768a76870b2a2c2cc845708b602a406284c10ce2278a1b7ca8b0b321ddc110898506de29dc23f8a1503c6)))) (q (q (ReplayFast.packedGroup 6 0x14ae1fe8529861e52f2293c0a92ae91486a8b8c2a8a3b1bec1d38f108a372ac42a88c3489ff0fe427f450f810a012227fc3f316b91306a8b8af0895712ac2a8854d1b05113e2278b3b0a962d22244c767288d121639484c087bb122424240bf806a02fa051c3a9014505263ba814880f7005c03d43738eea13fa184c3731ed5048e2a18122830f0fec0c34307a56e0a0420f830907ba0ff4183400b8926002a0f8c40103e113fe33593f488df0314733432388de11b419144adaa2e346a22ec39302d10cee2cb859516790a1e17c8af084c709ec13141f98cde13fa02ac055045208845568055045255940fc828715fa2bdc2cb83c301ca175c10a82a1095a01c41e2818303122bd457f823b071e0c54459428783f201541149565078603942eb8215054201c41e283d10306062411d953f03fa018c0298047020a0bdc1de82870b620fb419d8585288e199433682bb15d10cee5a38b15283a3322143cb25162e50745a441f980aa08a41138a9483630fa40fc416987da0cea02ac05500822b3c10f8c3318c6165c0b481b12aba31b420c828718ca15342618c6a850f4d2c0108c210dbe497ca8b41b198c6165c2dd85110de600846358c650cd6153422e856d0ad615bc1438405018a07f408c8c6108d206c4276428798c631ac335874b12be308433c827b2a2e0fdc17d83d5013e22c445c867f0d0621043ca87630972101c236880f0d7e0a1a22ec5970ace1734610886b080a031441e884703fa046422e8c6082d301540b48ace88bb11a481484ec87ab0fdc17d931880ab0f541e1956501ca175c10a83c507a2101c0c181890902146c15080710476166406d820303fa018c02a80471bf21df428785b10b9a21a493987550cfe3efc29592cb21ae4674915845d05a65222287c50f1bb5146e1ea822516f10f561e18b330b6203943b483d5054201c45858b2b1bf20f6a1eacb2915f20f0c59987690b622a7c1fc9447166105a610f83d480e316a42df8071018205a2150c5bf0542146c06080bb0122018c107451b8b7e0a840a3815d00c60244220426387ea079418a82628a1f383c12a8db28a1b2f641e18da28a0b0384aa741478806051c0fe44ff85f61ad227ec66b1aa1110693f83d1088205a2243c7650e220dde394848686e73bd41b983770a6d0ad697486f105690d66309835889f7123429d40598396071c02c80c6860f0c1c15944f78e722952275c3d7022e00d2274c5bd0e010efe46782b8830b06141df44e3962a087c62744df8ee61da467f40b98dee02e2269c5db292d13061d38711260a3cda0d7d069035e415a0f7c1ef0fb912ee90982b6896f1da462044ad8ed22c1a255caff0a962bea231c57708c64ec4298448f8572185c15944878b76121c00083e2817f00b405f80a6891714ec387853289133bd4392863b1d821f0a243c6c70a6214d424692d6890b4b2c392870d0c764b3c29b4483808e19f2240c7770ed21dcc70d433588f2186419a447f89b214c404093a488cf31bc2a68ab888cb07bc8d2407980f24b520c6c18d030a00b222fc45f1059118e2bb864a88bf36dc774445da176435c8ce909512ce495a1dcc3b904690d5638d872906a9116e382871106a911662078419122d115e01a80a6889f15442a68e2287070e0c48d44418af2029a063c17d088102fe05f80c6889b0f447ee8034889716542cb8c70888b1b3c638444182e600b221fc769158910b63b484218ee632321eac77318d50f0615982b70c164792035c56b00d50ef63b4877316a909561c88254876f007c00a8154874b2d3c2a68e42818f031c016439b842635e21b4c68904f60da445841f7881e07da1cbc40525dd0e1662586cf18f50a1e14386870c461ada1b7c3b1256d0dae9be88a686470a5c15e42e18276031c3b742df8b3e4fd216ec117005906de20681b6800b00149fd42c5800a1dfa15ec00510c10a8e0028878852f00143c54287800a1ba211bc59f0d9e1d22100d27727ea4cb42b4829683ef102c6cd41e388323af20ddc7690ee6393a0dbc40918b106961ff93cc830f108c3bd952e80d34a9c1598069064606ea0a9c5b10ee654e20a4d29d252e09c209cc3ff277d04a63bd949882370eb419240ef86120eb473a407b84760a8a002c00513560894113845d08b603bc03d811b11da292c2d8956710a2085407295612026056c51c84451431046e07785cf00f700144d58225044e086c03d859b03ca117422d8963130a23544bf83b10b62559c40988c3117622744a992b7253a2532077c0051356086c1e1894680f726ac28280051356086c27193b502b61d942be86df13560014113821b01de17244d5877300f629f2049c5c1030e024c1cb875e81df0bb443b8962814705fc9fc816d1e9a0f6203dc0050b4e079422e845908b6054a008c5bb091633a429b954528b500164d58599000a004416e40058022028c4a085c100f6001429e80ef1252108c17683b10ef61aa498e8935012614fc1cb893281df004405189410786088448a40a38022001405189350a8a24ba051c5b1002224f403d845708ba116c809891503ce204440a88c31076227448f8931097612e411080a90cca19bc494839b123901ee008800511a21544497404d891a548a008c0050022013403d80a301de15342a38a7705da29aa077c90f11fa0bb429f8900814701ec05188ed1212) (ReplayFast.packedGroup 6 0x8942cb82f116da16bc2a3941306ed00de9da930d032a00dc0fe410d87fa4f32071c423061e04e205ac3fd061e1dec3c640698856038a01ac0c5080a3f6413281fd02c215ec09b803503d9016e114805a805709cc015807f0321016e02a80b500d207e4ab18e151c36151c1cd805b0ace34ba02dd5631c2a08540ad85d7078a114c6ed80e50b2e17344359277108e21a44278a49018a4d2c1dc81fd1c1e15c425384a90cd6397c3a08119281a163c27683b50d9a016c373810d06450ee693b934b1c1e397c26b83b8873701a40fc821f18d907e62e7858080d302d42cb80550b620f8403484e30a5207e42a385cd10d249cc01386c1090907e61cd85b10b2e009c34488c711921e5442181f90b9a34ac9a5803c8a53332470986c10dca0d8c0b188c51b621e4c3d28f751c19138e2d8859709c6151c10f85cd18a6121e7e1886880d30f8405a805508a616c42cb848709c6151c10f85cd10d249cc0138c3301ce01a423344e3843e319a243c21f18d50f8605a821f07c2173c2d8859700aa121c27185470b9a21a493980270d8230c41838567183d138e02a8c12890f332464286c10dca0d8c0b188c509c61e4c3d2858f18fd0f8610f80b500aa173c0d483ff0b62165c60b83e10a8e17344349273004e0bcc2b38c1a87c30ffc2d88c270cde32541798c3a860f0c1c29641a987fe14a205ac0b50352173c1128bd883df0f8443541a98352151c2d780b50b2e173c11285cd10d249cc36081ee890b084c6b241a980aa06a41128bd48353173c05ac0b503510f8693b8438816b015464382f10082165c10f8547044a2db42e6886910d649cc93b80b5004e2d6c186913b06ef13fc72f42f3861a52f2178c225043e2da20f8c20f019e0412071c0e324dd07be2298bc0816b087c3608b5e811302241f081f080ab000c569821f00aa000c05a8c0e81bf1d9443b815880070154109800303de2ab2001c1ef00aa0884001876501be2cc43b6954d1665037e02a841f0eca0bcc1de400380aa551c11085b303de0154001804116662cc406f8ae50ace0d0445892730d921b7c0108df881bf0c2c062840501be123c95385e30cb6039c1778f8b0209000e02a841f03de0c3400181eb064a0ffc96483a7075a14b417892bd00aa106c20f830d064a4b2439487110b66545c45887cb24e6140c33f80e70022121417742f183ce2bcc5788ae115c6106c1f983151cbe22c44078279090d000e186841f043616cc2a08aa9083619ac001801b0682159c458853d0f9649cc28186c90cfe1b7c073801105de0bc41e492f1090a387a001c003083e0a0494583fd256e03bc38894bd06ed123e20280c506164a9c3398421880a0a04062848e84cf0a0416841ef8452108410f8c0a81bf10940f5840505020314185808905a201a40fe800f00a6037c0f7826684af039c034c42503d6101414080c5061601a412b41f1874607c2233c5671841108602a841f061a10841ff92c9064a1d9417694bd075a1c44296821f004214ec2d8852f0aa2119a297c567180514b618682810a590c1e06283068a0b19fc4d0442185da14143b4821f084114161768055061a089410f8b6f16da16c433585050036159c28dc551067d1416001841f07fa0a04077928b256e52f424341a9844a087c5b7405580aa0bb40d444ab89562aec10d8aa28957089410f8b64889f0c542b7901c83eb12fc3f8951a835301540d484ab089e2bf4112821f174e30dc15085bf2aca35643b481f51ad209546c344ab835201545a18225043e2fb463c82a10b7e55946e0852f03ea37a412a8e30889f01542e7844f03522b4a227c7690352089410f8b650b6231dc01388c3119249dc4218c770b320d04611934b101631c20d4c0550352113c5838da1044a087c5d88c41054216fcab28d6303ea35c43b982551b29113e02a85cf0352146c558821b15320154227876d0b62141456f83410ace22c493986c90dbe008425545058a3606a402a8ab104362a64227876d0b624d2c57f850509560f6c57a451b80aa06a410f844f0eda16c42b98c1b0a36159a2b9c21f035201541128b5b07fe113c3b6830f269652f461c8c3104aa1414617444f960a089410f8baf187e16fcab281f505421da46b78d9304aa35820d4c0550b9e06a41de81a90b062d5456285b30ae601542c28af304f60bec1a0856711721fbc45380a92aea113a2c2c1a90b062b142d980550ae64d2c5a48505089e0f6c58b45838ed206a42c180270d12231c3ca81f9158e16c42c180271192210c0d4857300aa4d2c19f8489263614141f98b108b0706a420c85b10ae6160c2608af11162159c93987530dbe00845a84583835216c402a857326962d1c2828b1516a20f6a282c0c50ede1ecc2bc830f1fb20eb442d8137064a1b641e880db0a0a00b20d4c0550b9e06a42c044bf8b2e210c40d84be8b03087c60c41a98ed216c410f85730b2e01542be80270d12231446388c9100a1e5442181f90b9a14f42a681a903821604612848920660fcc60e458188320ffc18787b3018a4d2ca5e85750ede315c23184890dbe4aaa2bec21f182d15ce2b280548ad30fe424445658b9e552a2abc68905f6054a1eac68907a915561f984888a87152c1ed45419556086c562453b9902314412a8c5e8a7316c422a874e8a6b1da43b98da08a5f1dcc71e452d87fe031416894550edd)) (q (ReplayFast.packedGroup 6 0xc3464c8cbb19d632a467d8cfd07de12242dc85cf1829009665d842b02b2009417b82330616353464c8cd519d633f420783ef0a9d08ce01282f704650806100881c8a9f168ca87442b878610ac3bd82d9085508ce119857088570094215830b05ee153c2be866b0ae115f663a821d1c05153e70b821d191115262a785491c7d08ce1198cea885700941888d4d033610aa207c40f19a915ee84b81bf249915ce0fe85aa8ae3050c66a8cbb19d632a420583ed072a042a2a0d2ed1bf514be0618e7e8a37335428d8cfa829f00540a74259a9de096404c81e08a5b0bf416b420f80fe077a08bc30f29510376aaf831d0121035e04e85770aea084410783cf01ba024406b811688870be4654440f872a32ea1bed37f2966041219bccbb062a331a16ac3a905a90c5e1fa927a85eb0beca9a42db8b724e6a15ec36101320af2012c02519d50b161d080b081d70fb41c782012a19009666a80eb058a0092034c30b050201a2162c2131829009667d80eb004a1d2c0ac8ad90b460dcc4589273182a403c16286c1066d05ee062809102ba05d405f40eb804a2b642218cfb040e03ac140830b06f60542075c2070e961df40ac86791a9a054418b91e7081e0fb42d18373133653ac458867f24e61b2436f80eb020254ea075c38d286609a416d842501ce437c17a8209227a05ec0bf817106fa03ac89a802d1f7e04ec0ff4443804a33ec2dc83ed091232a2219c0e100590d862eb821507a205bc0ba809d0092036a19bd01319ed0b166b68f7b05890c662079284862f0bfc64c42d582fe3e5a162d0131bd90af610a80e502de05d414bc049020900960128cd484ff129c0634247850a198a066c5612a9204fc0bd81dc804b2b6401280cd046719ac67d40cd819a33f2034c46100d103360668cfa845b2ff410c8c88819b540c06683c3182903363ba840d0a360fb42d194eb04320334a198691170503361f6851b17061ecc2ba80cd0cfe4c62085c5a329d5033621493ce804b009467e40af819a479a012ccfb015e00940cb40cd886e4852012c0af0216305464c8ad9015e03346a68765081a4c4c388870f0e0a168c9fa88bd043220841389433170654ec01294ff208602ec06ac0970059033673580ae81630c6c99e40af815e19e46a687750a5902be6548765066e3a2c56c86791a9a10cc05780b1078630a2058c2fd07da1d942d193f5117a208499788b90fde546c19980b3016208b43e792e7048e03542ff8d66815f326417e87650b4608640f383ed27ea22f4410932f11721fbc458827f0fe609eca8d8333101e02a405880af0466110c1b0831706320d7c04f82d705aa1c343828687019a0b1414b87d3057a03542ff925c88873694a9d8bca88670bf474583e70b464fd445c88bd0fde2084997838f1a42546c19983c3051e079c62d4337aaaa2b647678d4d0eca0cdc0f985a5004608640598c3d08860a7219bc7651a9a19e456c86f51d9e0ea4188851b236210d4219852f0b464fd44588337175a357c2a0813d08060c6c04c92a0866f146c19b8d170adf170429443378fe63e6c214827b066e203a297c429193232a460a8edd0a5d15061d48bad1abe53fc09e840306360d5229dc2fd1a1514be17e840d03ce09ec29788990d6914be1f392c10f0e0ca49a043379dba0cda296c3110a36479a294c42925ea54147618762826704cc0a0802c8a370bf465444a78506036a13fc4a70d0619a413f86588a1b34b40598bd689df059c33c913c89c71a2435844db87e60fe454d44a98ce212a4a8b44ab9f9e545a254ce63117112161fc85b50911119e344899a850f119c1438b3088cf0bf417d8ae488b7064c88a442f8ef607b2215c1972a8e4c4c388835b0dea19e47598f5d22350f862dc848887972bdc3728b0087772a743728aa48407100c69e81370476080a1dcc30b254d0ed634c86470775090ea798a5f04850d6625d83d706b10e6e2d1837281d30fcc3c38d7504f6349a052c7770ee6381201bc7651f0100762018739085e171401b93b51fba4c3400e8195020e03a406880a5263e116c73d432386460f0c0b14377a76a058498681810476051e0a380908647016c10f8c0e84cb058c02d83c30955058e02d816304ca08a4703426580b6058c10f85cf18f1058e2d8805b00aa1da41148225043e09947008c6317a2114c6e886c106c6058c37288c51b521e4c3d28f751bfd0bce958834084cb173c10f805b0ed216c402a84ab18e6099462a86c106c6058c37288c5188e1e4c3d28f7518e109961ff8c770352308c1a088b124e6009c1798c3680b7016c0fc826505e30f0c0ac42658b9e07e602d87730af907b61ff92f0833b4c0c2918ec3069903661fd938a80eb1da4600404f82c2067406c80750796013c1e380c1047602dc26d405b8452016a0c8cc3f05fe306a01bc405018a00da09cd5171711038e1cf94a080b7016c1e18055043e038c09c8c670a8e16bc233413980b6061c02a805b027216bc2a3821f0322151c74341918b2e30740c88c2a8273061c10f8c2705e232143379517116e22ec424851b1086165c2e684bf0ad602a43b79575023231ec1c284ee81c7038c0f6805b0272087c7ec8401018a07f40068c0a83db038c10f805b0272016c02a934b0786310c633812318c904e6112874b0a19038e02d8055030e038c09c4191a8264f0209cc5cf043e) (q (ReplayFast.packedGroup 6 0x1a44a9d8c2701521ddc254452980b62afa25bc01d006a121c0fc822118e507e66338e0103f2079c20b83af04362f54201813d0d2254ec69580a904f60fdc338829f0f6e1b2caa88823047e0c4ca52429f916222e440787ef06263b4c14f41f983f22cb2256c323167d121e00e80550256023a233c09900590e2e272838a85af19b41fb846684ff0c8c59641f583ea0bf417c8c2a83eb31ac17d8c20806b02c46b080b1003a30bc1108d55006a086c5cf87a31ab607d46ae853f1ab253841ff85b3119a358c3b685cd10d249cc3608d53022e0e8468041f581620074617821b173e08846aa80351ac207d43b688cd1ac507d6058801d185e08846aa821b173e00d41d8855f03ea031401f82e104fe077a0fac01d016230bc01a821b173e08846aa8d610f46356c2d981f51a0102c601a801d01621a44256821b16e502c616b81870a6a12b410d85b305d202c45c48baf175207d623a833e81630ba416b81870a6a12b42d98599075e04ac058833f096e15140fa84871a1a159c6c644878a8a16644a485cd090e340a0fac53503ea368225bcd091b3211d46c744ad85ae061c25b84ad07f60c3c95683cf060a30e40c38c410d222d6c61f85b1186e099445d8843263630d2256c2d7187e061c62085b1096e0ba460d8c39186a11d62a5894885af0b5c2d9822104362e8c3278691025635dc6828d751af214fc1d08d7c88830f3c2ac43a18ee6159a16bcc33044e1ddc5ad864f0d2204ac61c8c1b186e0b5c61d412b8abe04aa1b9c10106490cae983928e806b007401a8c2f043e2bd201ac03506e60e843b4832a87430dcc01a801d043e061c25b4373806a00741918ab10b66015457e8b010b2e086c0c38a99160e1e941d085670b9a2b7c43481a924e61532195c187160d00d600e832315f20884558401d803a00d419583730b9e11020fac5af1a1e07d46ca444181ba0ddc06b8ba31aca35e42cd83c31afe11046be85af0eda1154360444181ba35e42a28d728657007401a832a86e7173c6aa432b8b9e2be402d8d7484cb1dcc21c40358786173c01a801d1b6236cc13280270b622324421832b06e634440bd8bb30b36404c2e68dad0a8a369a1b9c419044a36a2195c035003a058c58542659b621db46d940678cfe019a01ac3c3006907d629f890282f30e8c1954035803a00d42e780d7075e03741328bd91c2a386c294817905d2381c1fa80b30cde383c29f848103e909963be80dd2ac60ebc1bb83730a521204a73841904ca110446488430b9a14fc7068dff044a34a2220c0270d823762132c4191c263804695822585f609920b5c86910d649cc93b86c1095a374201ac01d044a173c0b18b330ed2058c54f8b2905422cb4599803502d62b92143cae508322cc41438264806b1e94a7382a1007a2cb401a8b3116320f2e34486e50a7105ae0b588b108a649cc1ddc6c11631089600e82250b9e2b3a0bcc5cf1a5d05d62a3853f1691007600e817502f2089c0508b9e82f305d400e822915e905d61e18179003a0eec1138175079602845df43cb81422ef417e868907da4c620bacbb7014303942e185d7042a0f140b78175047601ec22080a087771de46e7417ba64e1ecc1cb81310af205ea0bcc3c3003a058c58b8179161d09962d886890cde22fa0bcc5b107da122458a401d82f20eec00e80d706ee09041e1822717562e845d48bb10dca1dc436088c50f2611d42c7401d8776089c1e5801d04ca2a621e5c16315322bf45808b070f4a165c2d787710742173443492730a02114c1e5454d8d822bda1ddc0dd00a90dce174840106e50e861d085470a9a363a1d0caff0a7e2c021bbc42706360e842924179878605e200ec377003907c60138cc90d822fe20bcc77702f20eec113822903e22aac2cc83ed05421e945aa8b4f16922d0c2d7853f2826397a0f8c227045205e421885b107da1df402a854f006a4c9c0628fd90f6604dc0ae8575089a024481e81f10f6615e42ba80c50f4a100426a93770bca1b642b188931d460aec153872c8a9f2aa42448aa28a5310042eb8361079e54da1ddc4010bae0d841e7814104960ebc1a841798eee089c0bc80d707762e7406e82e917f62fd42d7853f0ace2fb21ddc17901ae089c1dd80dd05d22e5c5ca900f042a14a45c643bb82f2035c11385d72026403c10a83cf078a056c5c0854f060a0eea2a7c54f1186231493b87932a2e163c3728bc48a9f16c4a3a829319910eee5f284ab178d05e6113822902f22bcc55582a10f4a2d3c5a48b4305af16bc29f856682f3089c1148179152e0a843d28aed15d6114c10a852915c505e60bc87a500aa08a4229821502b60b5c3448b4d168212ac66442d780aa09ec17c83e90816063c46188c5118e232c93b87930fea2084a8b82d7265e2c7459f854f167905e602a822704522a8ca8b88b124e6140422983ba81bb157c06e40d7a52a54ec06080bb01ad037606e814101ba05e404c81da8a9f0d942c7452982b610ae37286c110aa163a207c16b25620a4a1b9c3af0ac21b6c18294390e6e1cc418f934c865b504c1b9432b8dea14a2194c5b902ce1b941b842f58b4e0fbc05982f52a2e22c445d880f0f2e0cb217ac67101664a64a8b42dd8132074416e429987e64f7a147c7ef11724a720b8c171275d08ce13d866d04660ca414782f484671fac19592cd053100962158025061e) (ReplayFast.packedGroup 6 0xf9c1314373871e05a20b5c0a102d505de213817682d70f0c0b541e384f6104417a416b82d60dcc11381e30b9e404c70441e386e6089c0b5837f0b9e079408f8dab0426114c6bb8dd303c611c21bfc5cf1c1d0dce0b58bf520262fbc1b985cf17a50dce08f8bb9172a0fbc109845317522f1c1b3c2f904c70e3c18c416ba99a0d9c11385cf023e05ac1b982130bae404c22984071c0234ac6bc82631ba90dce00e8f271b5905ae2d7853f06e605ac229821502b610ac6e88d1b24ce1f1443585cc86e7047c7038d2f275a36ca1b3c5cf08a6084ca66836720262e021b3c16b042a056c1b3842b16ed0d9e29f85af173a2f345ec8bb1071e06c49f1881e848b0fbc5d38bd1178a0be41c7932e82ef05dc0ef852501320c84122406f8a7e01ba14fc53f07b5078e69481e31ba504ae17c8b70823f16640958055064602c408f829f155e2afc55d8da30b5e1e9421f8566853f04ac1938213008104ae193816b023e0a7c3d2953b018202ec1b980b102560cfc1b3837f18e231dc639838b8b5e11d21bfc0a92a2e19c425f88ba86cf530c1b34373827a100c29e83af096e53fa1b3cc2118460cb461542f38b5e0e8214fc0b1011d09f6073810484eb21a4435927324ee1b041dd40b1864e02c4096804084170c8c1bf41f186ce40da058c32702d60ba40c383272a3a01d4058811f03e2305c2d78341116249cca3a8c1883e316bc6158c2d184a14fc261416b8426007208fc5b30436087c110811f02d62b9454f87a500aa2ca4a6883a1166105ae08f82210b66081c0b587a503e234a46ff9517025622ec704833f108615142e641f1840e047c11085b303e20cfc2a584751c0a16cc2b341f1823e0884649416b85e6047e0c38221043e16cc0f8842d0f4a047c5728b2900aa53442b3411f885a1e940f88221023e0b14095816b1a5237fc6e9840f1c1105ae21681f1023e04ac162953b015204f4110820b0b661df433c827502d60dca13ace011c2619c41d0838b21f5082e68d84fd1a55047ea9d80a9075e04f43d28403044216cc0f38d2f1c0e383c162812b2a2e376c70a88b11176104c0b3853f09ae1f2c427884307aa0a7c105811f0a3e4c6c13e862f04e910b60f882f3840e023a0f8c32707f60eb417981f1075a1e941fd85b303ce081c193813d0ede02a4a8e82c5016201d419f84170a8a10b42618cc909fa350c1ea8e2e885b02a42168e4906d63512216c0a9085a09ec1b5829f1c7910b622a8d3f263621bc79841f187f60c9c1d681f105e7387c02041f184360c9ca8e82e9016207c45f98b9505ae2fd20f8c3272a3a02c403a82e9043616cc10381f1085a13b45c282f3113913b6a1f82f7064e5474058841704362e6c3448153172510b6174842d173907c6288821b0a4214a42768bcd116249cc0f84529843616cc10384fd085914865ce8b8d09fb059c215419d8ef60672276c341199113061a0852118ed12de04b8107260d115627e8d3e888331fc29f8c84874b44548ee851723d90dfe1bf8ac51f9e2ad20bac175074910fe55e853f157d0eee58e951715c50dfe55d9517155d0d9e0078352848753cc1218a5f06ce1ed2014c729005104b61d6812c84535314758408d87762cca020c075006a0074020837f043608a454a85110f4a023402082290b32061c1de85af087e17340c383bd10d221ac939927708823dec36084c10a562c8a220c18715b910fe2cc83bd0b5e2d0c5a084551ef50eae06881fc86ff08a45618187158a10fc7bd88c3119249dc421837f152610e455d437f830e10fc2d787a5157a16641b9c53f0b99010611485af0a2201043d2859906e60884594803d1656135c11087a51656100c1128b3107421734572886b018a211c0fe811909da11a4606437384522ab2196c777065908a6114818702c508a6114821f00b6318a195c5af168605d41d08af2850f31fc1a08c24844b1ddc3b98b3083f32ca41438b328377108c1ce4075800607e401a801d1826087c10d807515ae1a445c040759826086c10f841703ce0fec11283ab037601d46a48bf9027a54ec71a80a907a901d6609821f043608940dd832b172e16640c3807486570eac1fd84412a760eac1b94225882e2bb45a68b3f0ee608940c38b4e83771d94a928423037501d616b8bfa800707e401a801d096e000c1d583fb06fe086c0ec82ed06560c3c22483cf060a2e1400181d9043601d42d98b87004e2324421854716fd0cae00183ab03b20dfc10d82ed00ea105c2d981e707f614a45cd951707ee09ec45888bb101e210c189832b0a8e2fca294c003075607641bf821b05da01d42d982e90a522e745ca80271192210c2a3d31b067d14a600181d9043601d420b85b3044a10b6294833e87ab09ec14f437f982e000c1d5837f29060fec1878449084607643b28b57087222c4939802718310dfe00183ab03b20fec176842d07aa14e41bf841108320ab462f4539985630b41fc83f58b6212221bfc1e5085a165c13d80b307ea0dac29088bb0f2e0dfc14f45358fde0c5a14fd51707ee19c414f43d596b22dbc1ea8b6c896f07e425b805504362df41d581d88a53300423a8bf480eb1dcc03a41d9863a04f4a9d80bb018208ec063809703b112de00e8c0e865715740a2832a890f1e441a040d5813203521b5c27b05f60dac1a041f9806a007424381f9096e0884294822716d2))))) (q (q (q (ReplayFast.packedGroup 6 0x34540608d4307e604e469b83ff0762233470f8d450912341a09cc02701660474612821b1729047601381390b66063c059811d07b5063e08f8c90830b06dc70f417f87924a0209cc027016630ac09c80b30182308c1ff811f183a0ec44668e1f185a306c2d885548273009c06080b3023e30745ac812707e207943e8806f1162309c939816d05da307c6168315082a16c4a3a880f031e08ac60d406b80d60f6a066c9270309009e066802701820ffc1d88e1f119a14f4059811f023a04e46e28e4918fe38847178d9307ee106c0f385452a2e09ec72088bd10320c54664817f0a3904e605980c1004e233406683ff0762387c08e826d0cf2166409c83ef067e08bc11882d707fe0ec470f8ca68463079c1f78e311b2a19b41a0827b05f6105c45e8819090e08cc223832f093e484445691f4845f09b46388c81091230e209cc11f00ca371c64a8034804f08ec013822f02720fbc06083b105da166410d8bf517e60b5c3368ba913360c3470f867f036f0f240db4027845e04e41f780c1016608c40f2823b18fe0a1c458927305da05b46408c57004e0c5420a8c39101e063c115c30d045508ee059811d019908c60598b56845f08bc066821b04622fbc2a28bda8463152c29f8bdc845f03340598c130a7e30420b8cb690a7e2d9a09cc0cd0166047c09c8c490a963112066c0c1019a0bb406680c102e209c4059811f055a08bc0f385b304620fbc11d8cab19ea332420b827b26de1f4211dc341074222c4677947f194908c665e83a1196908be60b8c0f124e0e820b8c0b3046205c42d9821b170a0e845be4171983216c41248c0e82db157c1d882d502fe1bec129816d083a08bc04c81711e9a4c02118c0b3023e08c42d9821b177a0e845db4231989e311c62885b1074108ae33f8279036f039c94040cd819a16cc2b38230819b08ec0668231018202cc46681f30b2e10c40cd8c8704e2545c1d088b1191a32144bd8c7f187e49cc26b822b08321d4c0c781b70f9e1b84371868b08da0a8a11dc11f016608c4131823a84e30ffc134c3b11c3d098e2d9811f074232f2124c24907422db2124d3ad074231fa11dcc4b0b5e0e846274231819a08c408f80c1047616641ff82491c5e23341d88e311c3e0b5c6c342498b660f6a11dc5991b7e0ffc46683b11b82387c16b8034846302cc08f8c4718e231cc2d783da819b033410d85b3030b25245c241398b66086c5dc8bbd08ea2ed2066c5990166047c06683ef067e08c445b8849027215ac2d78b6918f60e141cc4139827225246428c7f02d7049c037413996da11d45b340cd98963124627838b1889030606680c1192503f62a28566819b05ac07e80510182033433880b32a2e22e445d884110863344080c139067d03f606680c10166334c66b85af0659033666780c1844203040598c028183088408f80b302d603340808c070abe0cfc0608015012e05f422f81db023230442cb84690a96098a060c101019a157c0b580b3049202a406080bb055608ec06381db2a62061407880fd079e0f5c7c784a9180909260b580b32a9230440b581010b2e02cc08f84690a9609a4aa4824884d34c6c2b581b788fa545a09cc59708d24c6c2b684b8820302cc1108c0e80a304fc41693f100a2117a066c22102d60404059811f027231cc62580cd2a2e06dc62c88bd071e20841388c84827302cc2d7826901da159a080c221023e02cc080844b027222e4420882718e631ec1b9856d097211a419f4373823e02cc08081391176210c2a38c7a8203040413483e90166047c1b9853f0882312417f8139263222f433f882105ea07d462b43739d0e09a217ac40925f509a60598c0e819b0ea4066424990d649dc09cd517049211146234101844205ac0598269027e4fc43be8679018202ec26088b124e602a4110810118ee323464284a90a020a4c61f86df02723172080c2ff0cda04048f34269844202cc643837304d20bd21b9cc7118f631fc196c0ed07410bd6059854684d3112c1f4886b24ee08c2131c6cf0fa24cdc279424598721f4401a4231823e0d043a282870d9e313a0fac4290dea4f520f1c597065906460fa819082d702cc0474139875209a42128171005904ae18a838f024903a62b0813f0b52142428386d727b502ce1e1812b016603a40b59013046215840bb8de51bde347c5e48213027104ae05980e902d6404c1188453044e2f22059c12b042600741f985af01d205ac2b081770166078c1ea81391a0612246914139803a173c0f28459027235920f1c227025502ce6928de91ae202cc1b58df48257084c00e83f30b5e03a40b582310ac205dc5e68ba1178a122466440e982d6404c0748213003a08c409581e30b620fcc1228d391a1212246a44245882a16c40f2801d07e60c54113824505ea09ec2e78d78848b36244578e3483c707946a58e3703c6366a095cb9717ce2eac2e7837317a903a62e78213003a091436088c324ee04ac18a841501d2545c64940e9803a05ac118927704c607942e780e884c7098ca8b93c11735098e5c9834117d50916109801d025605ac11883bb0b9e07946978e0703c635fa09cc27b05e904ae1ae816b046210c41f68213003a103c36082631186232c1139277104209140958138848b09145c9440f871e089c5ce8bed02d22ec21eac5cf1ba10eee2e78bd882ef11841d4817686ff) (ReplayFast.packedGroup 6 0x3dc21f8ab1158a321c04640f785ee000c02a811f032203dc59f845302d503de00181f907ce015408f81f701ee171c0ba80cd02d22d3207bc003023e015410a845302b6054c07b82f303dd07de57f8b01160a14fc0f1c5af03c50646001804100aa4c9c1db80e5281a08520b8c093009e4d2c188416b96862ca41bf8b1c809f013c2e780fc82d30fcc08f81690a7e2d1c2448afe809f013c07ec003023e2ab2046c4c31585013e109804f0006047c00e80fd078602320b4c11f053e2cf2046c003023e00740208055042a114c0ad8195011a4dcc99340fd8006047c02a81f7152a089c0b58b2a809f013c07e821302d24d2c1ff81ed0ef6000c08f805502e105a6001804f0426552a07ec04f0006015408f821315762afc6d1934b155e03f419f408d8cf21df402a811f03de03dc1a0866d1162479c93982ff011903de5a68b3116aa04ac664404f8006015408f801d009e2aec55f8ac3156216bc07b93c111721fbc0b483f309122a4c0d28ac482d30fc42448ac50ef61b1418b8aae81ef000c08f804f15622b0c55d801d1b462adc9a5840b07ce0644557866f0cf23e6c1198168809f000c08f801d0b9e0f0c00180932696013c0a985af01ed07e608f81f915f107de596822715490236046827e83df2bcc5768ae502562b8a0b8cabf297a082a0a9c055023e2c045968aed04ce07dc58f827b0ce20be407540f7823e03dc5a18b3b01fa2bca07bc11f036e09d42e6854515f62b9c5938b1b07ee0d9a059c5650127000c08f8093044e2b3a049c003023e2a5200ec041003a2aca013c1dd03be025c02b40038006086c0138093061e0ff40948d81067e02cc07b856d0b6209b4646838118f103de0138093061e0ff409482691b0202cc00180f7182e054c45888bb24e6210ca3a931b1871054e2cd824504ca133c2a58c7081ef323464081ef18f102ce013809307fa0c3c1d8844907a20ad46c0811d079e04a42b080b302e2077c07b817d190e024c1d88027061e0ff422483d1023a0ad41e780b302a605c62b0809700ae142c36b825901fe0aca0a9c5610126009c18783fd1b0204741d880030b36077c0f080f7023203840be810501520fe408081fb10d61f242e688bd0a8a3e24642866b18e5040693b87c507f23e240fd8665015252ea049c0930436000a049c101004e05c418582f70006166c1e185d72026101c11395631942335c66c889d0d12232442185cd02a6024a0f7c1ef263505c601382bd0203302c11380028167100418240939bee1514700406984820cd2001c02700d20c3c1fe8093170a01a401383fd061e000c049c03f018a07f4170808f820a04c4035c11d0865000e5be8003064e009c03483fd061e3604094806b011e16cc1f98489170d023e5b784ff07e901ae0138069061e0ff41d88449080e04a42cb800300d6045c5d08bb1278216c445888bb24e6210c14987530b9a04745d586df0a7a16ec41a80b308fe119c07b40758d120c540f3930f06520b343ab400396ea009c034811716ee009c034830f07620ff422483cf060a01ac00180750252023c2cb8035012604045c384fd16fd04065b781710795023e0138069022e2f14035808f00d2009c1fe830f076204a422483cf17da2edc03a830509fa2f92047c02701262d92035c02706de01a6034808f020201ac2d980270d224b4c658833f0a863342035c069004e023c062869125a610140fe810119620464632806b0a963182080c08f00d2009c062869125a610140fe81190442040419f8c110a9601aa080c221188e3124627866b073622e445d884110860402060c7cb082e079c18a887f101e0b0c16786b481470fb4a78408f811e01a6013817b16f2009c15e82f72026114c1e1817b012601a46008bf906fe3322034c027012605ec03480c10b2e2e042d782a30a8a1734434887524e62084051889d16e50306013817b01262f9c0608bed0d822f12151cbc317c62e9417e837e81fb16bc07e42878ece0b5a13fc05504fd09e6205852c84e3552ca30426780aa12b2131c5510a91094e34882c484930cec56c424387fe387a001c511000508ee2308376822f0ff408b42318b660b6a117c30b084108ae1858266836f166456c4163806a357a020c327008101d619380748273066c0b1411f83360c8a08ec0bd094d004637b801081db15d423140cd8ece542a064c607019103060138069174e0bf41f388cb10420bd42298bc481672ea42a58ba481472f641f38bb1179a0bf417a409380d20072013c0b3067e0304013811d0126030401387a3019a047c076821b0b662e2c5c98b9d173619ac1f9899b091219fc5c480e7014503b604980c1004e1e8c06680b316b2308c6168c2b087214e42d888b11176306c939884301ce173405185450cfe309c3aa816d082a307a066c59b0b2e2e4a051c41f061a4b7413440938182009c08e80930436030404980270f4602cc08f8b7507de0cfc5c28b87019a166416b85450cda2dcc5c0899b083e0c3413480a30cfe0f241e98e98812703b406084230126009a076c0b3182e03b409c418f84860cfa076c0c1031e009c05981b70b6208ac11780ed182508be18683c9078a1e8c0b680e70b760bac7fd83d884570e8460741b7816630620c7c0c104d204e60598c190b6217c4602411d8846024e1d8877b0ac2024a013c0270166047461285b3023e)) (q (ReplayFast.packedGroup 6 0xadc07a850e82af134ca2f818e826b16ec29984dd0a6e0de409a804904fa4daa09ac53706f216ec29985770f66162c2c485871bc2076c0708ead2a9e10041a1949b1541014e06085bb001e014c00f813505620abc08284c70f0a11940ea855d0ae5014e06085bb0572157c0ed94932a46378402981570aee1eca15cc48d099a0a5a09ac0c1023a04d40168053057104d611e83490b76137418e813503aa04c42d59523079b13142c8431d81820ae62af81da8183047404b80d510660c7401282b8804f047404c80c7007e009c2d5811d01aa137404c80c70572074ca9184c508ca0f341ef80c106910ae607f84dd0132025ca9884eb078e030415c40278aba009a05cc0b91069118e1e38fb685bb072c16e446187da53aa22fc0ef0161116604b930a88ab01f40b380a488970f44222d381024d000e0018eca8887000c2a0433780060cda220c0030a3510fe0018442804b000c012443380061432041c003010510be0018eb2885b000ca19442b80065082210c00327e5106e0018d4c882b000c7ae44138006402a207c0031d29101e0018e8a87eb000c6f643ef80062b021f5c00315dd0f6e0018d0a87b3000c61e43d580062c0a1e9c0030aa50f2e0018e3e877b000c6b643bb80062f2a1dcc0031b490ede0018de68743000c6ef43998006375a1c5c0031be50e160018e2c8703000c63e437f80062d121bbc0031bd50dce0018e0a86df000c6c8436b8006391a1b3c0031a8d0d060018c828677000c5fb4335800638ca197c0031c210cb60018e4a8657000c726432980062daa193c00318e90c8e0018c5a860f000c6264305800631a2180c00319110be60018b2e85eb000c70142f3800637ea170c0031a2d0b6e0018dbc85b3000c58942d78006370a167c0031b910b360018dae8593000c6e542c380063732155c00316950a8e0018b20853f000c5a9429380062a9a140c003166d09fe0018d2084eb000c614426d800634ea134c0031a59099e0018d4084cb000c56c4259800633da124c003195109160018c988483000c5eb423580062ffa119c00317bd08b60018be8844f000c5dd422580062fc2110c00319f9087e0018cf28437000c67d420b80063382104c0031b1507e60018bac83ef000c6cb41ef800636720f1c0031af506de0018bfc8323000c722417f800637c20bbc0031c3105d60018c8a82e3000c71d416b8006367a0b4c0031a9d056e0018e2882a7000c70e414b800636d209dc0031b0904e60018d3482570a0447d92a680631cec39e8030824f0f14a5c40bf816201d60018fa5078601d43be8159017e042208fc0031a8e342c7bd8d4e8227000c6418c8b1ef630f2084c0ef01d102fe0018025017e0af4109866b0cf2479c17f853a80eb000c03a822c81f70be4a9a4075878601d40a880bf80060fb401282bd0426403c7198e3b1b7a34ec6c580bf1bcd01d600180fb17fa392c6e581591ca239142d181e50b6a01d207dc0fb01fb000c67540fb8006158407480ef02ee4e742d283eb004a085415e821302b650cc07b8cfd00061dac07d8671088653aa07dc0031a8e04ac69040f7800632ea077c0031f2503a60018b82818303fc9c040bf8ed60d9a03ac12709ae1f4445888bb102a1e5c03a92628167000c68b87ad1a8102c60018cd4814b000c60a4093827604c405f408d8006331c67e84ab19d501f60018cc680eb167c36784b3096a042411b406f8b3e1b3c4239277046a13c4258823680cb000c7228e47091238b202dc00305b101561e28210803b10141dc4003803a000a027c5cf04e100763b9814b003a086c2e78c16803b00745c2404180fa041200ec04f003a04e41de401d809e015400e80410eca044c3b9806500b6087c5a0405b80b62b6a032cac300b631da02ac0a500b60892027c4df119a052a00ec765032e007201ac0e92a9100763b281ed0901000e0018055023e2b5c01a804f003a10bc00180b2803b007410d804f006a108c103800300aa047c0208065161e2c5454d866b07fe1dec9c59473032613bc5844065823e000c569804f0006007401a806507fe108c1038055023e1dec9c594732592064c33c8adb0cd644f407d820921bd019610d811f06022a64551866b27820fcc45888b90ef61e5406080fc806b000c02a811f15ae013c08f800301620ffc01a830d03da090ca5e8711075a0c1c33c806f162e2c24032862880df013c1c6801d023e000c95e811f011900d60588003023e06dc00e85b3008201bc5878b17162a00d420d8b910aae232457088432696173429f8b1080df000c08f81b7009e00740378afd16862d041f9828700ea2ba42958b1c80df02c4027811f000601bc0498b55160e2bcc195852706d5024e001811f003a0fcc2d9809309122b6a049c11f159101be058804f003a047c001852b26960314049876f023203bc0378b4881df047c0db85b301ee3dec464816927c502c600e821b0006047c0db804f0b660c045558aa302a605ac54d80ef016105ae186866b27820fcc458899b24e619fc3608a9d01ce05fca5e415380822a6426d848881fb555454e40f7964613f45a34093960e2bdc27e8afe811b0b24566404f8006047c00e8221159d007608f8003003a173c556401d803a084c07e401d8006015408f801d02e20f0c55d8abf156e10fc0f18ac2803b000c08f801d0126013c02a81710492) (q (ReplayFast.packedGroup 6 0x9040f28f89116249acab28398808b173c03182cd008a003406f9565073209541b9807381ca01c2031c0450cda173c00680df042600b4099956500c60ee409a85a305b5018eab2840707ee0e5401494eb008f168c10440458cda00dc2e7800d01be084c016813305f20f5416c9565081609ec07582a2806f404c0064029881609ec10081b0801b00942e78213005a04cc20d8679001a1df40ac91e6801b173c109802d0266106c33c8045033600949da802921ce0034023819520d600dc0df81bd23ce475c39491b0805300940d981b5236200a48eb40458b9e099405080be805b00b408180ab0b9e0f0c0ac80330426000413280e105ea0b34120843907e6048445d879703f6175c05480e5078a0f442228104805b00b408e80e50066175c10a83d1030606240318045052d00b62e782130786040c039802d017a030c10a809d016e101c132814504460344076407383c60bd40bb832f090a0902016c1030b9e08542008073012200b40b7817281231004019852f04960d6415940738802043c0168015028209aa016c0330122029c08280730059040e06293270066039410a8477020903b6055877507da53ac335822304590386111877507da02ac0fc822d044e0bf4205866b072a53aa068c393077501ae08f814d16e1015e01992ae809b148c3be403380ae0134019811d00020c3c01284011b461e947ec87b3018a0eac2bb85750ac61bec0c684fa80af0134000830f1b460094200830f009a00cc08e80010f4a3f643d980c503fa04dc1d5857900d6040c1988563091a553c19f841500ae1cac39481430705015e20087c1139a09dc02b4085843a0c9a026c03300020c3c01281730f4a0a842b1403382060004132816302f60094187804d054e0d1c019877d071100ce012817b009a0d1c12682a90f6615d4198800106160c3c1e18179048e02140c98032810b07a4076404d8f66164c2ba8577004a05ec09b811d01a203147ec833108020004185830f010a013404080e1078605e40c7819305ca03b2070c77d02b211ac105404d86621e9417b815d009a00cc18d817906a61df40ac86cb1f42066422181a700061ee2019c415085e416488c8033222d0216062817b023a009406880e10f6615e42ba8577026e3f643d2800106160c3c0be815d009a071c0428ef509aa0e8c5504085810a132c0e48429085e0cfc1319131218a44140e7c2d3049107263b187110ec1071e3be815903320e8c2174199a266098c19f417d82f6047401280d101c21ecc2bc8575026e03147ec833108020004185808109aa05f41e1844d0db20aea0bec18f05ca0e8c076861c82f7009420094e502c70c3c0b1417384ca058e058815b844603a20abc40f03c6105c18240a7850602f405384af077d054e04b809901fe03e422b80d4829708741324133826609a417e83da82930fec137414585fa07e411183d482670bec17f81e2819f033c099413b85f60912067c5cf08a6175c1e18001042a028480983cf078a05643be841b0cf202fc09d9253019e0ebc0a440cf8282033c0a2847b213a128491a4149a60e078209dc1c9039e07341a8909d25d248d4251849724c24f9492441398e32541a099c133042604ea09ac66d07ee102417f8148826704cc22983a1082204d411985cf05e60bf40ab813904f619b4075814b01ae0a0422e815282af04d411985cf05e60fb417e84530742104409987b302f6164c0a982810cd605261c994ea826b173c1fc81e508a60e84208813305e60bf409a813904f6052494e88b10fe6017c407815b06be171479d8652826b0bcc0008223050104ce3ba85cf05e5045e1118b7082031d9c09140f59f16083c9e940d3861a0922060c3f70e8e4a742cf822481271dec110408f8c260d4a046c3ad00b5021e93c8f8880d3176c3d740658cd619b461140598ef6016a024c3bd04aa058a013c259011a0912004c0b1048a0bfc10d40018002002402482bd02a10026004802500d2009c1b086910002054202bc2bb0e3e3ae2013c0c31a61002601f800101320d840a84001801216ec18783fd000211241e881170b9e04742af805703ba077c04b80d3004d015e0be80c702e60264061940b0331002618783fd0002112421180491c3e173c004832906020f641a08175090a0c9a004c30f07fa000422484230092387c08b8231001205fc1db838b077615a41de4009861e0ff40008449084608c422887650092387c2e780570442016436488c324ee002418784510eca1b24462879311860ff422483d1056a059c19f8eeb061e01941fc80e880cb02ac93b83fd0892108c22887650e8a0194365865d023204040db848904590166372833b066a15a4196405782d607dc37281f903de08240b580870871014e1d780be8003000402983af076202fc024c397007e0314202808f03f9002e194830108720c9a004c33b066a10e41964001a02604740cd800102fa072c0e381cf018e05cc024839700a6041415c80e709a2015c974824f031e1c9c32a82e507620024269844102b2479c8e391d323da43a48ee860109ca002a02bc17302fa012402c82b70c2a12ec1fe815080030004029c3af0049000606085bb023a157c0ed8053091a131426682b9047a015c099809309ba16ac27b846500021d9402d815880a703042af81db00a6404c2dd85331bc2137498b813502ae) (ReplayFast.packedGroup 6 0xae10d800d04e2086c0068025006600ac05983048057009420180330836045c01b859f07ee1d1c45c87ef04360ccc11f82bf04ca22dc42488b124e60034023831b050e01c41cf80a706a6046409b86cb2aae00ac011808a805700ac37a832a808f03ac023806502860c12032c047014a01940758117004a00cc20a80dd0786009a032c033008e00dc2cf811705ee086c0068065081e1182023c0eb016203ac019810b006e045c01283e90436081c2708047082a054407e953b0152036425e410b80660912075c037022e009401980d30436003400580eb048a03ec2cf828702e103ee2ce8287044103ce3f788b92a2d002e10d80b300160c9c19482750a6a22e2078c21907b1022e0528b91044100de01280330116008c01b80d30436051c17480250f4a01d610d800d04e100de0458025006603cc03a803701e101d6079837306fe00dc03a40f3875e0ba40ec80dd01e5022e012803301f6042c10d800d0116086c00680f0821700940c380d3004a0eb41fd821b001a045c0198413028e1e9436d82e90856042c11f83530626053c0b4811b0469053e052842b0462006c1fb88ae828f0034133838106d60fdc1f083848217042c5b88329046a0ccc3f68b908217042c00d40fb85d2087a079c22506e608641c0408b81160dfa078c0250f4a368a045c37300eb08741c04055884e05841018575042249fc0c080f3028d00d61d48034807f52042854035876202c41d7803500ea404c0a84035875e009403e83b10162102407b83e7066e072c0e8803f048a03f433880350aee15fc93681ff078a0f2402a80a901e202947c781e701f6092201ac1d1006a07f41e383c901b6022a01ac3af01ee00fc12280fd0ce200d410f823711721fbc01283b1016202a407880bb053a022c12483cf07ae3e3a0a6c4a104150516251820a8283127c1054135893a082a090c49b0415047e24c820a81df125c10540df892a082a06bc49304150346252820a8167173c06b407b88060eaa03ac43100e9019e019837a803b031400e4015802a01ea031c03305a1007e00f814e80a30fbc1118328808f02742078121117a2084004843c8053019c06f4023aa8e008c000802907da050c0778047060e0fbc1ec83950436045c17e932f103a49dc1cd8326808f052c014c02301de16f417686f3059a086c08b800105f200a4274804706e61b3c3e888b71172212442082f50cd60342023c55b09b2132c298402985da0be407781430de6018c0108da28047050c07782ed026a0ab42168157023e05041f68023008e0f6c08b94eb0cda086a011c11701de047c0a082ed028604d41568157085a008c07b82ed055a03bc2168028804702cc0288022805300a410d4143801a086a0a0c43f048903be07783af026b0bb405ec21b001a02f2090c21b0736045c20d82df0709047e17680b081df086c00680ef05da02f2077c2ed01de02c208dc3f9051a4a72077c7d701de076407440bd817a099208bc0e5043500e601c85150a26444a087d10b0072145c8e8410b851e0cca04dc1e104c2099200bc017003e026a081c1af038606ac88640238862008a072c0e50eea02c2076c0011b450396072876501da06ec02d40ed81ca03ae0c3802481cb1d9c11040e3874602541ab40e18186099206fc2a3071e0b6206cc469041500a6336802881af035c1ec80d3083e046a06bc27501ae0c8c17d87a507020fdc2cf802d030e05d206bc0d90eca0c6c1cf827504f60bec3d2838107fe0b141f783270836111ca8b823f116e22e41a9884910821b2c068c2050415033e12d9188818702c41ca80f6818300346d140bd816202de10e80a4814f0fec07140a188660bd204ec3ed07ee09a2045c09705b900c6018808a80e70e9c1868185061a01cc2284091860e085c1134073884a0c3470f83fd07ca1d9433f8325083602ac2e780a50d36266c110407180660c42035d11523ba068c874406787260e541dc4063859a0dcc12a839880bf09541dd404587aa01241b740378b9e02c40728037202609940c5800d059205fc06f82550446064403881b6806f173c05882a102b6404c132402d8cda1d9c1b48746801b173c016803704d20034022805f04820a8422983c305ea0cbc1cc84ab02ed017e02280370b9e00b413483f70426078c099929d11620f0c229817700be0e62022c5cf05e100de3ba8037008a018c033929d044622c493980cf05563dec1e1829e80cf018c0f980370eea084c01683c3083601aa031c02d0b9e084c099800d0eea0114205845300c619b401b83ed00ce0cec1dd83c3046a0c6402f839311620a4c17480c080cf00343d280670b3e168c1c24067801a035c132802d0b9e084c0998775008a102c22980630cda00dc1f68747026a22c41fa92731ef60f0c1c5406387da2dc413f80d704ca106c1368393021501163ba800d005a084c1ed804503f2035c1ea82090b4604d422983bc808b084c11180cf07a900de0228037001a0a843ba82232aca0eec0558134808b00dc336800d019e0a843ba83ed0b9e084c016813305260f540f285a7253a102c13d94eb1162203c3f995650546017c1af829f00ce09e201bc0cf005a0fac006802d0542045a006c5cf042600b4099800d01be00dc02283eb07b609a4170840b072a088c059807316e101162e7800d01be084c1fb866d00c6078c166827b008a)))) (q (q (ReplayFast.packedGroup 6 0x46e4392948101a5018e20a842d0132025ca9d80bb020d010e1ae801d1152001c004802b022e106c33c80912902479c29191c10e4e1c6402191b123c6030c404402f8286064c2178117000e045439387250206442200ec01d005e1c9c046402f80ce0074003872701420074033802f01da182c20280c5010e018a017c007005e101406282b7010f0b9c0fe402f871a03a410d8143010e000c01780f105fa028a043c0e9022e086c0f182f5014e0302033c00713421a6c0a180a5003a0e3432481170436088402a8503118649dc39380b3052a3e2407481ed01dd01560038504803b00743328649022e086c0a1800701260594082806700aa4adc02b82490846022c271822080cf19943248117043619e4152806701d2021c073844080cf019c05e4093803a182c049867902860544031c673050a018a049c00700aa0ff4000807100e901560038451003a199402a401d8286001c05280b3003a114408f8055848a024c0a180a50b72045c10d8007192a092402a8e1e803b007405980b1015e1c9438c80b10166050c0038151017a55440f080f7027e087c3679211086e478a057c117000e02ba059c21b0cd603f200ec0070166114400e8611024102ce00e8611016604863928a87013502ce00e841b022e001c059401d8c92045c10d8143014a03f4335811f01620e6c45c801d0f2a1ae200ec143088200740a8411f800e0004a5d8265018a085c07440ed828603b2040c0e902860202071c2f901c60cba08dc1dd006a076a042c143010900960a18024820f0ebc083933c81df001c3be8009080a0314077812b242d043e08780bc822b050c003842f08b5028e2d1821b022e028a05fc1170cf2106c84e80bf24924c44090856124a50446074814308bd043e00080070121032e06583f103ca0c5409286e50d820dc4461825d067a49dc175929d07b5042e0cd8029072a114c18341098ede55d49b940db85aa036c15684251e19036e1eb832101aa03fc06d4091822e1df4004809081e303c40f1406d850a01b49d540ef818a1014115822f04a207f206cc21f01b203f2075c0ff03f9039610480d906dd038e1b981230599037e10e843b18220d04091830681bb1dec22040d781ae1ca4388803881af46b406b9108807300e408740d78a2a14648d7870f236d02ce00491e6803745dc00391df016603e407f801b21b242f415b821305220f6c16382cb233e4d3c92d40b3843609940729261212e06f42bd87292419006e8bb800723be03e407f90bd056e0a441f58275003608746dc826908ee1dba041c0d7010602cc08f921e81af489492680df2475034e8d591ad01ae46ba02ac0e700a903461fb83e08193032408f81352121032684580d1247502fe84e924901de48d205cc0b92122420c0a09096817302e491280d1245902e60a2814d249902de05b908b2122035c84140b7816e4894090921e816f0534077923a8167020c91640a1822e086c20d86790266479a04ac17301420252053c43911721fbc000831704d1028673586f5075215ba04ac173004602fa048c6790836479a041c14101ae4902006c1f3001902060cd806583e609c2006c00d00ca085c040402d85f600b2040c00d014901c606283c080cb0eec0af832880bf086c132806500be089410b800d18210196006809080bf045c02f81170436085c0068255064501862f581111e1101768e391d301de41b202ac3c527d9011e3b7957502a900a6014839907220b3201dc31f0daa08a201bd3fd09960bba019c45102724ab2015c03320be00ac8a7803701a2454201bc02b229e00cc82f803721fa06b401d9157010645340a682e3229500ee01982e4806f00ac8a7803320be00dc0a6914a806f00dc8a8803320be00ac8a7860f024245349ed84cd01024284863945125ee438c28881b900ba4c443d084e125c60f4a01bc03320be00ac068914e806700ac8a78033229a047c8a880d72902452a019c03b22a200dc2628077092200ac8a7811722b21c9c8a481c104ca02e40a9945f006500ee26591550056453c0a0914b191e454c34f821a806f00ac8a785db0c7245440a089ef229500ce20d9152805700cc8a8803b20be011c8a580df229a1f7c26591e9005600dc0eb914921fa01dc0e990e32a66191c8a18387099a519422a81a0808f00ac01d905f0ac2018201dc02b0066454409a8145229a452c01d855f08e500ee1a28f4509f213d426483cc806f00ac0199151068a3d140e6905f026a05148a6914b25ca4c2408a85db0992131497c8478805700dc8a48729005500de019915104ca00ec8a680df229652c401b403b899645540d390fd261213341da8647218e073c8a140378366438a019c7250057045c8ac4025810a0992005c27b0d12140c46192772582079c20c83f7050e0a6419988a70f0e1d0c2cf803b0d7a0322003c025008e002c129823b0212001a005c265000e011c01280b700aa056a003c033048a00cc20d821b001a00940238037022e167c1fb874711721fbc003825300560afca8d80a100160a1c0ce8171062e08d2015c025008e001c12980330836045c01b859f07ee1d1c45d879711721fbc33c82f701a6078c050824103f60a6c08c823f0512038a003c0330836045c01b859f07ee1d1c45c87ef0cf2001c10d8025008e0c6c17b802b01a6078c0608425080649f41d1809503e1) (q (ReplayFast.packedGroup 6 0x64004800b0002066c0a18011048609c2008c01d00320024005841f002201cc33c80e70002066c0028143000e1ca41be80370036020c0648017009603fc0238270803b0064004812d00150046003839d00b5002633c8009000a045c10d8143000e0c1417a877d02ee02742d191e70022498200cc00b001200040cd8143032e4c4c33c952b00461bd41ad870f088610bc897400b8016004e00480b0801700040408245000e0ffc20d8679297a002c00981a502d5004e08b82092a2e22c4939800102860f641de85a307ee066c002821b000e266c25586c903ee1b7c01080e5008a0cc48e086a72459002e00386790836091408b821b05f6479c3bd80150026002c0b84013802a001c20d81170cf2086c12282fb23ce1dec1ff94bd002603441c5401582860292009c0070836045c33c821b048a0bec8f3877b07fe52f4000819b028603cc0af910f2706004c3d280fb028d004e10d82fb04f600040cd81090152229a007c18700b100260a180a5043a0006132800f0002004c0048018801f001c00a80010cf2106c0078013001202448d8801d03ea10b200ec4030f4a04f4a9d80eb29ae007200ac0010cf2106c33f8013000e005400c91b10026045c10d80b101fa10d498c401982860e3405880a501fa103405140158012004e0078117000e0ffc132801529521e8c000841b0cf20ec4094832507a2004c09880190abe009a00ec005000e477c835814523810066002847b0172025c06a80f90419004e1ff8007025200543b780bb0026157c063811a80270ffc00080072952045c013400f801e099408880e9000e05b409482210002001c0948073022e086c0a1801302264f7413a40138b4e001ca5483e5000201cc124821b050e0f8413640118d4e266a007c00f04ca03a40038011002604440948001083e547470f83c904b201f411081170436050c00386c10b6a230c46492770f9a4a7413a801905c2032c43f40138762014a008c00101d2050c003815102520042007c0e900460994000800f0023086c122824900fa08841fc85a70059003e011810f0762387c1f280e9001e157c15f811702860294110805501563e2421085b9133603d4458867f0f960042007c21b0cda00041224005801e001431d8007002600ac20e8073074e4c2c7608325005e007c02d863b1d824aec00e8264805f1f8c38682728057004c0029251127e004c007804e803b1c9439380ac80270074007801301c200cc002863b022e001c097802b237200240b98405018a043c09582390eb900ae097801d26261df200ec00f0026038401980050c76045c00392bb1dea3b042209067221246e439283dd01ae00fc8d74013800a18ec009925125763bd4760834d0efa0072009c00f000a00d400480310e321df401182650056004c017402b80660c6c0158403045100c601a80090066003c002863b022e086c00380c11f5e46e4201841500760c6c21294c5006100d6a81810e8067003c002863b022e1c9c9828033006a0e8c38a872b27fa043c29b95030012045201ac03329c60012019c0050c764c14393800f022e001c1d983790e5600d401992bb1dea1104184906d007244548ee803f835a0aaa01ac00f0e5600141d983790c764c143938117000e002488a91dd074a09940d6825900d641b414587c28067003c002821b288a08ac060401d800a18ec08b800708821954307805c801f003c073800f1f3a0012007c00f01b6001431d8007003a116408283750f06000405f841b0cf21c9405b401d801e01cc00380011cd60242007c0050c76003c00e83b10e4a03d200ec00f000e526200cc14304ea09fc0b38366801f000400280130c763a4c9fe93d3001201fc0cd8117000e04141ba841b0cf247048e6906b221e479c00c870d013d0016007801d00660d2c0038005075a03fc4e694ba801f001400e803306961004308800f022e086c0038035007e013418d83a3011201b422080c11f5e03141f189cd024d00fe00281170286001c08784152a0611040118066806b00040024033806600d401f872700b500fe01a800500660ff400e800700ae03fc22540358066001c0a483ad02721142019c00501da001c2028070805702543be4005803a22a400380350086001409780630056017c39387250e3246bc8da80750066019403e819f038a439419c84e7007e0b5a032c41d24e252a202fc01d000e018c08b8005025e010c01a91b929321c8439583a7075a017c03e803f0906033a031c0b3006a001c0319499022e04bc021814300ca0c0c011825f085e064c4f8913c80cb086c09d805501d1018e10d813b008603a401a877b0166015608b8143014a01541244005808603a401a800500ca1dec074841b022e050c03180a500ab088402a885280cb001ca4c814300c90016002860b00d21952002c0b3003a22a4003802b008603a401a81170436050c8f391830e321c343bd91e3013e091405282210c0e1aec318836507f2169c4cd82870d020012021c035000e0ffc20d8679297a010c1c6845104861c3404f806323060d9403e4063843604ec1244043806a19e420d821b008604ec031872703da0922031c2430491010e08b800723ce1c9c8d84035803a045c0a180070012010c08780230222018c01a8067822a10bc0c98727221100d608b801d00860444031810f004651a40048007006a) (ReplayFast.packedGroup 4 0xb0a007c003000a000408b836b05ae0d8c1bb400b800600140048001022e086c0a1817506820c1c080836318220c8c005852b0609002e0a180090002066c9a580508007001400480010336045c0a1800b016a0254011934b04ae038c00180df0296009408580a280170024003810d0012540c0118001033600140148143032610bc003844107664422002c0010336050c003800b000a0054220800f0022105400d8023085e4422008c00f00220d3403f8522801f0024007846f002a031400e936d000a002c2208117000e1df406c91c68023002400780c5002201ea00dc0050002066c0a1810f0046064a00ac015000a002c220801b021d0056004800f08de0e34002800b0002066c0a180070efa008c06e8729074610bc0c9910d02ae00f40518084801f0444002c3ad000e003c0a483cf2276009c0088009080200040cd800508a23c1400f801d024e134c33985eb002a085c074846f00f607f43d9834f0aee15d4015848b0e06158c399402b800e01dc0204027875a00240038149003e10041e7913b0002066c0a18451004e041403c83550135009e000819b02864e0c9c8401f8012031400c401d8012100400382b708c6023c25d401b804600040cd81172aaa045200cc0e90286029400bc2170001004608e8008801704b401a80098836))) (q (ReplayFast.packedGroup 3 0x4d2c00683f3001e0f841c5825506d5003e0008117076e09541c2400d800a03da005c017000f000c0a184130012004c1fe80050002045c10d800702ea0c1c193868907e6397c24488b124e620043a886df001603a4a5e8323001a0c541c8844f06da0b04066400b800a004c0a183070016002400081170352008419182551821002e000800b043a002c00280090002066c08b821701d207ac20280c5269607f407181190352005400780110092107c00dc061091d00560028001022e0b3c1fa825507950046001800b0462079c0028001022e086c00784d700222e4487c88c3077201bc1db40118006001400081170246) (q (ReplayFast.packedGroup 1 0x1cc00c81eb018a006c3b74001800a004c001814307b20024000819b022e085c29580e926960112001c0130006002400081170436001c00580e90352) (ReplayFast.packedGroup 0 0x9000a004c1fe8001083e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35651 : (runProg 6 (evenMask 217) (s35651,get4 s35651 0) p35651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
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
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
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
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h62 h72 h80 h84 h103 h104 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u103 (R u72 Z2060 72) 103) 104)
  have u100 := (R u104 (R u103 (R u72 Z2063 72) 103) 104)
  have u112 := (R u104 (R u103 (R u72 Z2065 72) 103) 104)
  have u120 := (R u104 (R u103 (R u72 Z2066 72) 103) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s35651 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,Z6592,(R u1 Z3 1)⟩,⟨(R Z720 u80 80),Z4427,Z7702,(R Z720 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5189 u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2528 49),(R Z5719 u102 102),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3793,Z6842,(R u65 Z129 65)⟩,⟨(R u93 Z1070 93),Z4692,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1765,Z5297,Z1765,Z1765⟩,⟨Z2789,Z6008,Z2789,Z2789⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z4099,Z7319,(R u104 (R u72 Z395 72) 104)⟩,⟨(R (R Z1222 u8 8) u20 20),Z4973,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2179,Z5418,Z2179,Z2179⟩,⟨Z3044,Z6192,Z3044,Z3044⟩⟩,⟨⟨Z550,(R Z4240 u120 120),Z7567,Z550⟩,⟨Z1407,(R (R Z5082 u20 20) u84 84),Z1407,Z1407⟩,⟨(R u109 Z2319 109),(R (R Z5542 u100 100) u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3318,Z6434,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3619,Z6658,(R u65 Z26 65)⟩,⟨(R u16 Z787 16),Z4486,Z7740,(R u16 Z787 16)⟩,⟨(R u93 Z1582 93),Z5211,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2576 49),(R (R Z5770 u100 100) u120 120),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3849,Z6947,(R u65 Z221 65)⟩,⟨Z1121,(R Z4911 u100 100),Z1121,Z1121⟩,⟨Z1833,(R (R Z5329 u20 20) u84 84),Z1833,Z1833⟩,⟨Z2842,Z6052,Z2842,Z2842⟩⟩,⟨⟨Z471,Z4136,Z7355,Z471⟩,⟨(R u93 Z1292 93),(R Z4997 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2215,(R Z5449 u112 112),Z2215,Z2215⟩,⟨(R u124 Z3093 124),Z6238,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z568,(R (R (R Z4276 u20 20) u84 84) u100 100),Z7623,Z568⟩,⟨Z1442,Z5103,Z1442,Z1442⟩,⟨(R u45 Z2336 45),(R Z5583 u120 120),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3355,Z6478,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,Z6688,(R u1 Z44 1)⟩,⟨(R Z904 u20 20),(R Z4536 u112 112),Z7782,(R Z904 u20 20)⟩,⟨Z1641,Z5234,Z1641,Z1641⟩,⟨(R u113 Z2614 113),(R Z5839 u120 120),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3881,Z7029,(R u72 Z284 72)⟩,⟨Z1149,(R Z4932 u112 112),Z1149,Z1149⟩,⟨Z1949,(R (R Z5352 u20 20) u84 84),Z1949,Z1949⟩,⟨(R u113 Z2921 113),Z6090,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z499,Z4187,Z7396,Z499⟩,⟨Z1335,(R (R Z5025 u102 102) u120 120),Z1335,Z1335⟩,⟨Z2244,(R Z5489 u112 112),Z2244,Z2244⟩,⟨(R u62 (R Z3179 u61 61) 62),Z6350,(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨(R u16 Z584 16),Z4318,Z7647,(R u16 Z584 16)⟩,⟨(R u29 Z1478 29),Z5127,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5624 u102 102),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3424,Z6512,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3737,Z6803,(R u1 Z91 1)⟩,⟨(R Z958 u20 20),(R (R Z4605 u102 102) u120 120),Z7836,(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5258 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2720 113),Z5968,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4066,Z7177,(R u103 (R u72 Z333 72) 103)⟩,⟨Z1181,Z4953,Z1181,Z1181⟩,⟨Z2136,(R (R (R (R Z5377 u20 20) u84 84) u100 100) u112 112),Z2136,Z2136⟩,⟨Z3011,Z6142,Z3011,Z3011⟩⟩,⟨⟨Z519,Z4210,Z7525,Z519⟩,⟨Z1364,Z5062,Z1364,Z1364⟩,⟨(R u124 Z2284 124),(R Z5517 u120 120),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3261,Z6386,Z3261,Z3261⟩⟩,⟨⟨(R Z617 u80 80),Z4366,Z7678,(R Z617 u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z5153 u100 100) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2510 113),(R (R Z5668 u100 100) u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3500,Z6554,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3581,Z6600,(R u1 Z9 1)⟩,⟨(R u16 Z729 16),Z4443,Z7715,(R u16 Z729 16)⟩,⟨(R u29 Z1554 29),(R (R Z5196 u20 20) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2532 49),Z5732,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z150,Z3799,Z6850,Z150⟩,⟨(R u93 Z1083 93),(R Z4706 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1791 u39 39),(R (R Z5303 u112 112) u120 120),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2796,Z6016,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z408 1),(R Z4107 u120 120),Z7332,(R u1 Z408 1)⟩,⟨Z1229,Z4979,Z1229,Z1229⟩,⟨Z2185,Z5425,Z2185,Z2185⟩,⟨(R u124 Z3081 124),Z6198,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z556,(R (R Z4254 u20 20) u84 84),Z7577,Z556⟩,⟨Z1411,Z5088,Z1411,Z1411⟩,⟨(R u109 Z2323 109),(R Z5553 u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3324,Z6450,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,Z6666,(R u65 Z31 65)⟩,⟨(R u16 Z796 16),Z4510,Z7752,(R u16 Z796 16)⟩,⟨(R u93 Z1592 93),(R Z5217 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2586 49),(R (R Z5782 u100 100) u112 112),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z247,Z3857,Z6992,Z247⟩,⟨Z1134,(R Z4917 u120 120),Z1134,Z1134⟩,⟨(R u45 Z1880 45),(R (R (R Z5335 u20 20) u84 84) u112 112),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2849,Z6062,Z2849,Z2849⟩⟩,⟨⟨Z480,Z4147,Z7363,Z480⟩,⟨Z1309,(R Z5003 u102 102),Z1309,Z1309⟩,⟨Z2223,Z5457,Z2223,Z2223⟩,⟨(R u124 Z3097 124),Z6248,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u16 Z572 16),(R (R (R Z4294 u20 20) u84 84) u112 112),Z7629,(R u16 Z572 16)⟩,⟨(R u124 Z1449 124),Z5108,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2362 109),(R Z5599 u102 102),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3373,Z6485,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,Z6700,(R u65 Z64 65)⟩,⟨Z908,Z4549,Z7790,Z908⟩,⟨(R Z1653 u80 80),Z5240,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2628,(R Z5849 u120 120),Z2628,Z2628⟩⟩,⟨⟨(R Z298 u102 102),Z3885,Z7116,(R Z298 u102 102)⟩,⟨Z1155,(R (R Z4938 u20 20) u84 84),Z1155,Z1155⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R (R Z5359 u20 20) u84 84) u120 120),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2942,Z6100,Z2942,Z2942⟩⟩,⟨⟨Z503,(R (R Z4192 u20 20) u84 84),Z7501,Z503⟩,⟨Z1348,Z5041,Z1348,Z1348⟩,⟨Z2251,(R Z5495 u120 120),Z2251,Z2251⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6358,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z595,Z4327,Z7653,Z595⟩,⟨(R u93 Z1486 93),Z5132,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u16 Z2445 16),(R Z5638 u112 112),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3458,Z6528,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,Z6822,(R u1 Z101 1)⟩,⟨Z979,(R Z4620 u102 102),Z7847,Z979⟩,⟨Z1723,(R Z5263 u112 112),Z1723,Z1723⟩,⟨Z2737,Z5980,Z2737,Z2737⟩⟩,⟨⟨(R u103 Z341 103),Z4074,Z7237,(R u103 Z341 103)⟩,⟨Z1193,(R Z4957 u102 102),Z1193,Z1193⟩,⟨Z2156,(R (R (R Z5384 u20 20) u84 84) u102 102),Z2156,Z2156⟩,⟨(R Z3020 u60 60),Z6150,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z533,(R Z4215 u100 100),Z7533,Z533⟩,⟨Z1375,Z5067,Z1375,Z1375⟩,⟨(R u45 Z2301 45),(R Z5523 u102 102),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u62 Z3267 62),Z6400,(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4374,Z7683,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1502 29),(R (R Z5160 u102 102) u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2514 113),(R Z5679 u102 102),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3506,Z6564,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,Z6636,(R u1 Z16 1)⟩,⟨(R Z773 u80 80),(R Z4455 u120 120),Z7724,(R Z773 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5201 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2552 113),(R Z5738 u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3820,Z6864,(R Z165 u20 20)⟩,⟨Z1107,(R Z4720 u120 120),Z1107,Z1107⟩,⟨(R Z1815 u100 100),(R (R Z5314 u20 20) u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2812 u39 39),Z6028,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u65 Z440 65),Z4120,Z7340,(R u65 Z440 65)⟩,⟨(R (R Z1249 u84 84) u120 120),Z4984,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2189,Z5432,Z2189,Z2189⟩,⟨(R u124 Z3085 124),Z6210,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z560,(R (R Z4260 u20 20) u84 84),Z7596,Z560⟩,⟨Z1416,(R Z5092 u100 100),Z1416,Z1416⟩,⟨(R u109 Z2328 109),(R Z5567 u112 112),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3331,Z6460,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,Z6673,(R u1 Z36 1)⟩,⟨(R u16 (R Z803 u8 8) 16),(R Z4519 u102 102),Z7760,(R u16 (R Z803 u8 8) 16)⟩,⟨Z1606,Z5223,Z1606,Z1606⟩,⟨(R u49 Z2590 49),(R Z5801 u102 102),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z266,Z3873,Z7002,Z266⟩,⟨Z1140,Z4923,Z1140,Z1140⟩,⟨Z1930,(R (R Z5341 u20 20) u84 84),Z1930,Z1930⟩,⟨(R Z2861 u40 40),Z6074,(R Z2861 u40 40),(R Z2861 u40 40)⟩⟩,⟨⟨Z486,(R Z4155 u102 102),Z7379,Z486⟩,⟨Z1318,(R Z5008 u120 120),Z1318,Z1318⟩,⟨Z2236,(R (R Z5464 u100 100) u102 102),Z2236,Z2236⟩,⟨(R u124 Z3101 124),Z6258,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u16 Z576 16),(R (R (R Z4300 u20 20) u84 84) u120 120),Z7638,(R u16 Z576 16)⟩,⟨(R u124 Z1458 124),Z5114,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2385 45),(R Z5604 u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3382,Z6492,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,Z6748,(R u65 Z68 65)⟩,⟨Z929,(R Z4567 u100 100),Z7825,Z929⟩,⟨(R Z1657 u80 80),Z5246,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z5865 u112 112) u120 120),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4051,Z7138,(R (R Z322 u8 8) u39 39)⟩,⟨Z1165,(R (R (R Z4942 u20 20) u84 84) u100 100),Z1165,Z1165⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z5366 u20 20) u84 84),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R Z2970 u60 60),Z6116,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z507,Z4198,Z7506,Z507⟩,⟨Z1354,(R (R Z5047 u112 112) u120 120),Z1354,Z1354⟩,⟨Z2260,(R Z5505 u120 120),Z2260,Z2260⟩,⟨(R Z3233 u61 61),Z6366,(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨Z605,(R Z4334 u102 102),Z7658,Z605⟩,⟨(R u93 Z1490 93),(R Z5139 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2493 49),(R Z5654 u102 102),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3471,Z6536,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,Z6830,(R u65 Z115 65)⟩,⟨(R Z984 u84 84),(R Z4656 u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1734,(R Z5278 u102 102),Z1734,Z1734⟩,⟨(R u62 Z2754 62),Z5990,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4082 u100 100),Z7251,(R u72 Z380 72)⟩,⟨Z1198,(R Z4962 u120 120),Z1198,Z1198⟩,⟨Z2161,(R (R Z5397 u20 20) u84 84),Z2161,Z2161⟩,⟨(R u124 Z3030 124),Z6168,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z541,Z4228,Z7547,Z541⟩,⟨Z1386,(R (R Z5073 u20 20) u84 84),Z1386,Z1386⟩,⟨(R u45 Z2306 45),Z5531,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3274,Z6410,Z3274,Z3274⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4387 u102 102),Z7690,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5173 u112 112),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2518 113),(R (R Z5698 u112 112) u120 120),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3533,Z6576,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,Z6648,(R u65 Z22 65)⟩,⟨(R u16 Z780 16),Z4471,Z7731,(R u16 Z780 16)⟩,⟨(R u29 Z1568 29),(R (R Z5207 u20 20) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2556 113),(R Z5746 u112 112),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3827,Z6873,(R u72 Z178 72)⟩,⟨Z1117,Z4907,Z1117,Z1117⟩,⟨Z1826,(R (R (R Z5322 u20 20) u84 84) u112 112),Z1826,Z1826⟩,⟨(R u103 Z2832 103),Z6038,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z459,(R (R Z4126 u20 20) u84 84),Z7346,Z459⟩,⟨(R u29 Z1267 29),Z4991,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2209,(R Z5439 u120 120),Z2209,Z2209⟩,⟨(R u124 Z3089 124),Z6218,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z564,(R (R Z4270 u20 20) u84 84),Z7613,Z564⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5097 u112 112),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z5573 u120 120),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3339,Z6472,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,Z6680,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4531,Z7776,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1624,Z5228,Z1624,Z1624⟩,⟨(R u113 Z2604 113),(R (R (R Z5807 u102 102) u112 112) u120 120),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3877,Z7019,(R Z270 u8 8)⟩,⟨Z1145,(R Z4927 u100 100),Z1145,Z1145⟩,⟨(R Z1945 u40 40),(R (R Z5346 u20 20) u84 84),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2866 u40 40),Z6082,(R Z2866 u40 40),(R Z2866 u40 40)⟩⟩,⟨⟨Z492,(R Z4171 u112 112),Z7389,Z492⟩,⟨Z1327,(R (R Z5017 u100 100) u120 120),Z1327,Z1327⟩,⟨Z2240,(R Z5475 u102 102),Z2240,Z2240⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6272,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z580,Z4313,Z7642,Z580⟩,⟨(R u29 Z1471 29),Z5120,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2398 45),(R Z5616 u100 100),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3412,Z6500,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z87,Z3726,Z6768,Z87⟩,⟨(R Z933 u84 84),(R Z4596 u102 102),Z7831,(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5252,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2705 u61 61),Z5960,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4058 u20 20) u84 84),Z7158,(R u72 Z328 72)⟩,⟨Z1172,(R (R (R Z4947 u20 20) u84 84) u112 112),Z1172,Z1172⟩,⟨(R u109 Z2110 109),(R (R Z5372 u20 20) u84 84),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2987 124),Z6130,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z511,Z4203,Z7511,Z511⟩,⟨Z1358,Z5058,Z1358,Z1358⟩,⟨(R Z2268 u60 60),(R Z5512 u102 102),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3246,Z6378,Z3246,Z3246⟩⟩,⟨⟨(R Z612 u80 80),(R Z4351 u112 112),Z7670,(R Z612 u80 80)⟩,⟨(R u93 Z1494 93),Z5147,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2505 49),(R Z5659 u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3493,Z6546,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3767,Z6836,(R u65 Z125 65)⟩,⟨Z1042,(R Z4675 u112 112),Z1042,Z1042⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5284 u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z6001,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R Z4088 u102 102),Z7285,(R u104 (R u72 Z386 72) 104)⟩,⟨Z1203,Z4968,Z1203,Z1203⟩,⟨Z2173,(R (R (R Z5404 u20 20) u84 84) u120 120),Z2173,Z2173⟩,⟨(R u124 Z3034 124),Z6184,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z545,(R Z4236 u112 112),Z7557,Z545⟩,⟨Z1395,(R (R Z5077 u20 20) u84 84),Z1395,Z1395⟩,⟨(R u109 Z2315 109),Z5536,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3284,Z6424,Z3284,Z3284⟩⟩,⟨⟨(R u16 Z686 16),(R Z4406 u120 120),Z7696,(R u16 Z686 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5179 u120 120),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2523 49),(R Z5710 u100 100),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3546,Z6584,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,Z6593,(R u1 Z4 1)⟩,⟨(R Z721 u80 80),Z4428,Z7704,(R Z721 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z5193 u20 20) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2529 49),(R (R Z5720 u102 102) u112 112),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3794,Z6843,(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),(R (R Z4694 u112 112) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1786 u39 39),(R Z5298 u112 112),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2791,Z6010,Z2791,Z2791⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z4100,Z7320,(R u104 (R u72 Z398 72) 104)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z4974 u112 112),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2182,Z5419,Z2182,Z2182⟩,⟨Z3051,Z6193,Z3051,Z3051⟩⟩,⟨⟨Z551,Z4250,Z7573,Z551⟩,⟨Z1408,(R (R (R Z5083 u20 20) u84 84) u112 112),Z1408,Z1408⟩,⟨(R u109 Z2320 109),(R Z5544 u100 100),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3319,Z6440,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,Z6660,(R u65 Z27 65)⟩,⟨(R u16 Z789 16),Z4487,Z7748,(R u16 Z789 16)⟩,⟨(R u93 Z1583 93),(R Z5213 u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2577 49),(R Z5773 u100 100),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3852,Z6981,(R u65 Z227 65)⟩,⟨Z1124,(R Z4912 u102 102),Z1124,Z1124⟩,⟨Z1834,(R (R (R Z5330 u20 20) u84 84) u100 100),Z1834,Z1834⟩,⟨Z2844,Z6054,Z2844,Z2844⟩⟩,⟨⟨Z475,Z4139,Z7356,Z475⟩,⟨(R u93 Z1293 93),(R Z4998 u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2217,(R Z5450 u120 120),Z2217,Z2217⟩,⟨(R u124 Z3094 124),Z6240,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z569,(R (R (R Z4278 u20 20) u84 84) u102 102),Z7624,Z569⟩,⟨(R u124 Z1443 124),Z5104,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5591,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3357,Z6480,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,Z6690,(R u1 Z45 1)⟩,⟨(R Z905 u20 20),(R Z4538 u120 120),Z7786,(R Z905 u20 20)⟩,⟨Z1645,Z5236,Z1645,Z1645⟩,⟨(R u113 Z2615 113),Z5842,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3882,Z7030,(R u72 Z285 72)⟩,⟨Z1151,(R Z4933 u120 120),Z1151,Z1151⟩,⟨(R Z1950 u40 40),(R (R (R Z5353 u20 20) u84 84) u100 100),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2933 113),Z6094,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z500,Z4188,Z7489,Z500⟩,⟨Z1336,(R Z5028 u102 102),Z1336,Z1336⟩,⟨Z2246,(R Z5490 u120 120),Z2246,Z2246⟩,⟨(R u62 (R Z3180 u61 61) 62),Z6352,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨Z585,Z4319,Z7648,Z585⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5128 u100 100),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5633 u112 112),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3427,Z6514,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3738,Z6805,(R u1 Z92 1)⟩,⟨(R Z959 u20 20),(R (R Z4606 u102 102) u120 120),Z7844,(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5259 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2731,Z5974,Z2731,Z2731⟩⟩,⟨⟨(R u72 Z334 72),Z4068,Z7203,(R u72 Z334 72)⟩,⟨Z1187,Z4954,Z1187,Z1187⟩,⟨Z2150,(R (R (R (R Z5378 u20 20) u84 84) u100 100) u120 120),Z2150,Z2150⟩,⟨Z3016,Z6144,Z3016,Z3016⟩⟩,⟨⟨Z522,Z4211,Z7526,Z522⟩,⟨Z1368,(R Z5063 u100 100),Z1368,Z1368⟩,⟨(R (R Z2290 u100 100) u112 112),Z5520,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3263,Z6388,Z3263,Z3263⟩⟩,⟨⟨Z618,Z4367,Z7679,Z618⟩,⟨(R u93 Z1499 93),(R Z5156 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2511 113),(R Z5671 u100 100),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3501,Z6556,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3582,Z6630,(R u1 Z11 1)⟩,⟨Z750,Z4447,Z7717,Z750⟩,⟨(R u29 Z1555 29),(R (R Z5197 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2549 113),(R Z5733 u112 112),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3800,Z6851,(R (R Z162 u8 8) u20 20)⟩,⟨Z1091,(R Z4707 u112 112),Z1091,Z1091⟩,⟨(R u103 Z1808 103),(R Z5306 u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2802,Z6018,Z2802,Z2802⟩⟩,⟨⟨(R u1 Z420 1),(R Z4108 u120 120),Z7334,(R u1 Z420 1)⟩,⟨(R u72 Z1230 72),Z4980,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2186,(R Z5426 u112 112),Z2186,Z2186⟩,⟨(R u124 Z3082 124),Z6200,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z557,(R (R Z4256 u20 20) u84 84),Z7588,Z557⟩,⟨Z1412,Z5089,Z1412,Z1412⟩,⟨(R u109 Z2324 109),(R (R Z5554 u102 102) u112 112),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3325,Z6454,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,Z6668,(R u65 Z32 65)⟩,⟨(R u16 (R Z798 u8 8) 16),Z4511,Z7753,(R u16 (R Z798 u8 8) 16)⟩,⟨(R u93 Z1593 93),(R Z5218 u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2587 49),(R (R Z5785 u100 100) u120 120),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z255,Z3861,Z6994,Z255⟩,⟨Z1135,Z4920,Z1135,Z1135⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z5336 u20 20) u84 84) u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2853,Z6064,Z2853,Z2853⟩⟩,⟨⟨Z481,Z4148,Z7364,Z481⟩,⟨Z1311,Z5005,Z1311,Z1311⟩,⟨Z2224,Z5458,Z2224,Z2224⟩,⟨(R u124 Z3098 124),Z6252,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z573,(R (R (R Z4295 u20 20) u84 84) u112 112),Z7633,Z573⟩,⟨Z1451,Z5109,Z1451,Z1451⟩,⟨(R (R (R Z2381 u102 102) u112 112) u126 126),Z5601,(R (R (R Z2381 u102 102) u112 112) u126 126),(R (R (R Z2381 u102 102) u112 112) u126 126)⟩,⟨Z3375,Z6486,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,Z6704,(R u65 Z65 65)⟩,⟨Z926,Z4551,Z7795,Z926⟩,⟨Z1654,Z5241,Z1654,Z1654⟩,⟨(R Z2649 u60 60),(R (R Z5853 u112 112) u120 120),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z300,Z3886,Z7128,Z300⟩,⟨Z1158,(R (R Z4939 u20 20) u84 84),Z1158,Z1158⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z5362 u20 20) u84 84),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2946,Z6102,Z2946,Z2946⟩⟩,⟨⟨Z504,Z4194,Z7502,Z504⟩,⟨Z1349,(R Z5042 u112 112),Z1349,Z1349⟩,⟨Z2253,Z5498,Z2253,Z2253⟩,⟨Z3211,Z6360,Z3211,Z3211⟩⟩,⟨⟨Z599,Z4328,Z7654,Z599⟩,⟨(R u93 Z1487 93),(R Z5133 u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u16 Z2454 16),(R (R Z5643 u112 112) u120 120),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3460,Z6532,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,Z6824,(R u1 Z102 1)⟩,⟨Z980,Z4651,Z7848,Z980⟩,⟨Z1725,(R Z5264 u120 120),Z1725,Z1725⟩,⟨(R u62 Z2748 62),Z5982,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u103 Z342 103),Z4075,Z7241,(R u103 Z342 103)⟩,⟨Z1195,Z4959,Z1195,Z1195⟩,⟨Z2157,(R (R (R (R Z5385 u20 20) u84 84) u102 102) u112 112),Z2157,Z2157⟩,⟨(R Z3023 u60 60),Z6154,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z534,(R Z4219 u102 102),Z7534,Z534⟩,⟨Z1380,(R Z5068 u112 112),Z1380,Z1380⟩,⟨(R u45 Z2302 45),Z5526,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u62 Z3268 62),Z6402,(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4379,Z7686,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),(R (R Z5161 u102 102) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2515 113),(R Z5688 u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3527,Z6568,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,Z6638,(R u1 Z18 1)⟩,⟨(R Z774 u80 80),Z4466,Z7725,(R Z774 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5202 u20 20) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2553 113),(R Z5739 u120 120),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3823,Z6866,(R (R Z166 u8 8) u20 20)⟩,⟨Z1108,Z4904,Z1108,Z1108⟩,⟨Z1820,(R (R Z5316 u20 20) u84 84),Z1820,Z1820⟩,⟨(R u103 Z2827 103),Z6030,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4122,Z7341,(R u65 Z446 65)⟩,⟨Z1254,(R Z4986 u112 112),Z1254,Z1254⟩,⟨Z2197,(R Z5434 u102 102),Z2197,Z2197⟩,⟨(R u124 Z3086 124),Z6212,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z561,(R (R Z4262 u20 20) u84 84),Z7598,Z561⟩,⟨Z1419,(R Z5093 u102 102),Z1419,Z1419⟩,⟨Z2329,(R Z5568 u120 120),Z2329,Z2329⟩,⟨Z3333,Z6466,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,Z6674,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4520 u102 102),Z7761,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1612 16),Z5224,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u49 Z2591 49),(R (R Z5802 u102 102) u112 112),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z267,Z3874,Z7003,Z267⟩,⟨Z1142,Z4924,Z1142,Z1142⟩,⟨Z1931,(R (R (R Z5342 u20 20) u84 84) u100 100),Z1931,Z1931⟩,⟨Z2862,Z6076,Z2862,Z2862⟩⟩,⟨⟨Z488,Z4163,Z7382,Z488⟩,⟨Z1321,Z5011,Z1321,Z1321⟩,⟨Z2237,(R Z5466 u100 100),Z2237,Z2237⟩,⟨(R u124 Z3102 124),Z6260,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4310 u20 20) u84 84),Z7639,(R u16 Z577 16)⟩,⟨(R Z1460 u84 84),Z5116,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2386 45),Z5607,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3385,Z6494,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,Z6753,(R u65 Z69 65)⟩,⟨(R Z930 u84 84),(R Z4587 u100 100),Z7826,(R Z930 u84 84)⟩,⟨(R Z1658 u80 80),Z5247,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2653 u20 20) u60 60),Z5954,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4052,Z7139,(R (R Z323 u8 8) u39 39)⟩,⟨Z1167,(R (R (R Z4943 u20 20) u84 84) u102 102),Z1167,Z1167⟩,⟨(R u103 Z2022 103),(R (R Z5367 u20 20) u84 84),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z2975 124),Z6118,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z508,Z4199,Z7507,Z508⟩,⟨Z1355,(R Z5050 u112 112),Z1355,Z1355⟩,⟨(R Z2265 u60 60),Z5509,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R Z3234 u61 61),Z6368,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z606,(R Z4336 u102 102),Z7659,Z606⟩,⟨(R u93 Z1491 93),Z5141,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2495 49),Z5656,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3488,Z6541,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,Z6832,(R u65 Z116 65)⟩,⟨(R Z985 u84 84),(R Z4658 u120 120),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1735,(R Z5279 u102 102),Z1735,Z1735⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z5992,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z382 72),(R Z4083 u100 100),Z7258,(R u72 Z382 72)⟩,⟨Z1199,Z4965,Z1199,Z1199⟩,⟨Z2162,(R (R (R Z5398 u20 20) u84 84) u112 112),Z2162,Z2162⟩,⟨(R u124 Z3031 124),Z6170,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z542,Z4231,Z7548,Z542⟩,⟨Z1388,(R (R Z5074 u20 20) u84 84),Z1388,Z1388⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z5532 u100 100),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u62 Z3278 62),Z6412,(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩,⟨⟨Z671,Z4394,Z7691,Z671⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5174 u120 120),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2519 113),(R Z5701 u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3536,Z6578,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,Z6652,(R u65 Z23 65)⟩,⟨(R u16 Z781 16),(R Z4474 u100 100),Z7734,(R u16 Z781 16)⟩,⟨(R u29 Z1569 29),Z5208,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2557 113),(R Z5749 u120 120),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3829,Z6876,(R (R Z191 u84 84) u100 100)⟩,⟨Z1118,Z4908,Z1118,Z1118⟩,⟨Z1827,(R (R (R Z5323 u20 20) u84 84) u120 120),Z1827,Z1827⟩,⟨(R u103 Z2833 103),Z6046,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z460,(R (R Z4128 u20 20) u84 84),Z7348,Z460⟩,⟨(R u93 Z1281 93),(R Z4992 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2210,Z5443,Z2210,Z2210⟩,⟨(R u124 Z3090 124),Z6224,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z565,(R (R Z4272 u20 20) u84 84),Z7614,Z565⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5098 u120 120),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2333 45),Z5576,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3351,Z6473,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3671,Z6681,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4532,Z7777,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1626 16),Z5229,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2605 113),(R (R Z5810 u102 102) u112 112),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3878,Z7021,(R u72 Z275 72)⟩,⟨Z1146,(R Z4928 u102 102),Z1146,Z1146⟩,⟨(R Z1946 u40 40),(R (R (R Z5347 u20 20) u84 84) u112 112),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2895 49),Z6084,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z496,(R Z4172 u112 112),Z7390,Z496⟩,⟨Z1328,(R Z5020 u100 100),Z1328,Z1328⟩,⟨Z2241,(R (R Z5476 u102 102) u112 112),Z2241,Z2241⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6274,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z581,Z4314,Z7643,Z581⟩,⟨(R u29 Z1473 29),(R Z5122 u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5618 u102 102),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3413,Z6505,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z88,Z3729,Z6772,Z88⟩,⟨Z934,(R Z4599 u102 102),Z7833,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5253 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2708 113),Z5962,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4062,Z7163,(R u103 (R u72 Z330 72) 103)⟩,⟨Z1175,(R (R (R Z4948 u20 20) u84 84) u120 120),Z1175,Z1175⟩,⟨(R u109 Z2116 109),(R (R (R (R Z5373 u20 20) u84 84) u100 100) u102 102),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2988 124),Z6132,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z512,Z4206,Z7521,Z512⟩,⟨Z1359,Z5059,Z1359,Z1359⟩,⟨(R u124 Z2271 124),Z5514,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3258,Z6380,Z3258,Z3258⟩⟩,⟨⟨(R Z613 u80 80),(R Z4354 u120 120),Z7671,(R Z613 u80 80)⟩,⟨(R u93 Z1495 93),(R Z5150 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2506 113),Z5662,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3495,Z6548,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3769,Z6838,(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),(R Z4676 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5292,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2785 u102 102) u126 126),Z6002,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z4094,Z7286,(R u104 (R u72 Z389 72) 104)⟩,⟨Z1205,(R Z4969 u100 100),Z1205,Z1205⟩,⟨Z2176,(R (R (R (R Z5408 u20 20) u84 84) u112 112) u120 120),Z2176,Z2176⟩,⟨(R u124 Z3035 124),Z6186,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z546,(R Z4237 u120 120),Z7559,Z546⟩,⟨Z1396,(R (R (R Z5078 u20 20) u84 84) u100 100),Z1396,Z1396⟩,⟨(R u109 Z2316 109),(R Z5537 u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3297 124),Z6426,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z696,Z4418,Z7698,Z696⟩,⟨(R u93 Z1527 93),Z5182,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2524 49),(R (R Z5712 u100 100) u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3547,Z6586,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,Z6596,(R u1 Z7 1)⟩,⟨Z722,(R Z4431 u100 100),Z7713,Z722⟩,⟨(R u93 Z1534 93),(R (R Z5194 u20 20) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2530 49),(R (R Z5721 u102 102) u120 120),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z139,Z3795,Z6847,Z139⟩,⟨(R u93 Z1077 93),(R (R Z4695 u112 112) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1788 u39 39),(R Z5299 u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2792,Z6012,Z2792,Z2792⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R Z4103 u112 112),Z7325,(R (R u72 Z400 72) u80 80)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z4975 u120 120),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2183,Z5420,Z2183,Z2183⟩,⟨(R u124 Z3079 124),Z6194,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z554,Z4251,Z7574,Z554⟩,⟨Z1409,(R (R (R Z5084 u20 20) u84 84) u120 120),Z1409,Z1409⟩,⟨(R u109 Z2321 109),(R (R Z5546 u100 100) u112 112),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3320,Z6444,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,Z6662,(R u65 Z28 65)⟩,⟨(R u16 Z790 16),(R Z4495 u112 112),Z7749,(R u16 Z790 16)⟩,⟨(R u93 Z1590 93),Z5215,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2578 49),(R (R Z5775 u100 100) u120 120),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,Z6989,(R u65 Z232 65)⟩,⟨Z1128,Z4915,Z1128,Z1128⟩,⟨Z1838,(R (R (R Z5331 u20 20) u84 84) u102 102),Z1838,Z1838⟩,⟨Z2845,Z6056,Z2845,Z2845⟩⟩,⟨⟨Z476,Z4143,Z7357,Z476⟩,⟨Z1304,Z5001,Z1304,Z1304⟩,⟨Z2219,Z5453,Z2219,Z2219⟩,⟨(R u124 Z3095 124),Z6244,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u16 Z570 16),(R (R (R Z4280 u20 20) u84 84) u102 102),Z7625,(R u16 Z570 16)⟩,⟨Z1445,(R Z5105 u100 100),Z1445,Z1445⟩,⟨(R u45 Z2338 45),(R Z5593 u112 112),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3359,Z6482,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,Z6692,(R u65 Z62 65)⟩,⟨(R Z906 u20 20),(R Z4539 u120 120),Z7788,(R Z906 u20 20)⟩,⟨Z1647,(R Z5237 u100 100),Z1647,Z1647⟩,⟨(R u113 Z2616 113),(R (R Z5843 u112 112) u120 120),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3883,Z7061,(R u72 Z287 72)⟩,⟨Z1152,Z4936,Z1152,Z1152⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z5357 u20 20) u84 84),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u113 Z2934 113),Z6096,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z501,(R (R Z4190 u20 20) u84 84),Z7496,Z501⟩,⟨Z1344,(R Z5037 u112 112),Z1344,Z1344⟩,⟨Z2247,Z5493,Z2247,Z2247⟩,⟨(R u62 (R Z3181 u61 61) 62),Z6354,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z593,Z4322,Z7649,Z593⟩,⟨(R u93 Z1484 93),(R Z5129 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2424 109),(R Z5634 u120 120),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3452,Z6516,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3739,Z6813,(R u1 Z99 1)⟩,⟨(R Z960 u20 20),(R (R Z4608 u102 102) u120 120),Z7845,(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5261,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2734,Z5976,Z2734,Z2734⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4070,Z7227,(R u103 (R u72 Z335 72) 103)⟩,⟨Z1190,Z4955,Z1190,Z1190⟩,⟨Z2151,(R (R (R Z5381 u20 20) u84 84) u100 100),Z2151,Z2151⟩,⟨Z3018,Z6146,Z3018,Z3018⟩⟩,⟨⟨Z524,Z4212,Z7530,Z524⟩,⟨Z1369,(R Z5064 u102 102),Z1369,Z1369⟩,⟨(R u45 Z2297 45),Z5521,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3264,Z6392,Z3264,Z3264⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4368,Z7680,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,(R Z5158 u102 102),Z1500,Z1500⟩,⟨(R u113 Z2512 113),(R Z5674 u102 102),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3503,Z6558,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3585,Z6632,(R u1 Z12 1)⟩,⟨(R Z771 u80 80),(R Z4451 u112 112),Z7718,(R Z771 u80 80)⟩,⟨(R u29 Z1556 29),(R (R (R Z5198 u20 20) u84 84) u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2550 113),(R Z5734 u120 120),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3801,Z6855,(R Z163 u8 8)⟩,⟨Z1095,(R Z4708 u112 112),Z1095,Z1095⟩,⟨(R u103 Z1809 103),(R Z5309 u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2810 u39 39),Z6020,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z429,Z4118,Z7336,Z429⟩,⟨(R u72 Z1235 72),(R Z4981 u100 100),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2187,(R Z5427 u120 120),Z2187,Z2187⟩,⟨(R u124 Z3083 124),Z6206,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z558,(R (R Z4258 u20 20) u84 84),Z7590,Z558⟩,⟨Z1413,Z5090,Z1413,Z1413⟩,⟨(R u109 Z2325 109),(R (R Z5555 u102 102) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3327,Z6456,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,Z6670,(R u65 Z34 65)⟩,⟨(R u16 (R Z799 u8 8) 16),(R Z4515 u100 100),Z7754,(R u16 (R Z799 u8 8) 16)⟩,⟨(R u93 Z1594 93),Z5221,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2588 49),(R (R Z5797 u102 102) u112 112),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z256,Z3866,Z6995,Z256⟩,⟨Z1138,(R (R Z4921 u20 20) u84 84),Z1138,Z1138⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5339 u20 20) u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2855,Z6066,Z2855,Z2855⟩⟩,⟨⟨Z483,(R Z4150 u100 100),Z7377,Z483⟩,⟨Z1315,Z5006,Z1315,Z1315⟩,⟨Z2225,(R Z5459 u112 112),Z2225,Z2225⟩,⟨(R u124 Z3099 124),Z6254,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z574,(R (R (R Z4296 u20 20) u84 84) u112 112),Z7634,Z574⟩,⟨(R u124 Z1452 124),(R Z5110 u112 112),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2382,Z5602,Z2382,Z2382⟩,⟨Z3376,Z6488,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,Z6708,(R u65 Z66 65)⟩,⟨Z927,Z4552,Z7818,Z927⟩,⟨(R Z1655 u80 80),(R Z5242 u112 112),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z5856 u112 112),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z317,Z3902,Z7130,Z317⟩,⟨Z1160,(R (R Z4940 u20 20) u84 84),Z1160,Z1160⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R (R Z5363 u20 20) u84 84) u100 100),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u62 Z2952 62),Z6106,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z505,Z4195,Z7503,Z505⟩,⟨Z1350,(R Z5043 u120 120),Z1350,Z1350⟩,⟨Z2255,(R (R Z5499 u112 112) u120 120),Z2255,Z2255⟩,⟨Z3216,Z6362,Z3216,Z3216⟩⟩,⟨⟨Z600,(R Z4330 u100 100),Z7655,Z600⟩,⟨(R u93 Z1488 93),Z5137,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2456 u40 40),(R Z5646 u112 112),(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3465,Z6533,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3760,Z6828,(R u1 Z103 1)⟩,⟨Z982,Z4652,Z982,Z982⟩,⟨Z1729,Z5267,Z1729,Z1729⟩,⟨(R u62 Z2749 62),Z5984,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u103 Z344 103),Z4079,Z7248,(R u103 Z344 103)⟩,⟨Z1196,Z4960,Z1196,Z1196⟩,⟨Z2158,(R (R (R (R Z5386 u20 20) u84 84) u102 102) u120 120),Z2158,Z2158⟩,⟨(R u124 Z3026 124),Z6156,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z536,(R Z4220 u102 102),Z7538,Z536⟩,⟨Z1381,(R Z5069 u120 120),Z1381,Z1381⟩,⟨(R u45 Z2303 45),(R Z5527 u112 112),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3272,Z6404,Z3272,Z3272⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4380,Z7687,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5164 u102 102),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2516 113),(R Z5693 u112 112),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3528,Z6573,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3594,Z6640,(R u65 Z19 65)⟩,⟨Z776,Z4467,Z7726,Z776⟩,⟨(R u29 Z1566 29),(R (R (R Z5203 u20 20) u84 84) u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2554 113),Z5742,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3825,Z6868,(R (R Z167 u8 8) u20 20)⟩,⟨Z1111,(R (R Z4905 u20 20) u84 84),Z1111,Z1111⟩,⟨Z1821,(R (R (R Z5317 u20 20) u84 84) u100 100),Z1821,Z1821⟩,⟨(R u103 Z2829 103),Z6034,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4123,Z7342,(R u65 Z447 65)⟩,⟨(R u29 Z1255 29),(R Z4987 u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2198,Z5436,Z2198,Z2198⟩,⟨(R u124 Z3087 124),Z6214,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z562,(R (R Z4263 u20 20) u84 84),Z7599,Z562⟩,⟨Z1425,Z5095,Z1425,Z1425⟩,⟨(R u45 Z2330 45),Z5571,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3335,Z6468,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,Z6676,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4527,Z7762,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u16 Z1618 16),(R Z5225 u100 100),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2602 113),(R (R Z5803 u102 102) u120 120),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3875,Z7016,(R Z268 u8 8)⟩,⟨Z1143,Z4925,Z1143,Z1143⟩,⟨Z1934,(R (R (R Z5343 u20 20) u84 84) u102 102),Z1934,Z1934⟩,⟨(R Z2864 u40 40),Z6078,(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨Z489,Z4167,Z7383,Z489⟩,⟨Z1322,(R Z5015 u100 100),Z1322,Z1322⟩,⟨Z2238,(R (R Z5468 u100 100) u112 112),Z2238,Z2238⟩,⟨(R u124 Z3103 124),Z6268,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4311 u20 20) u84 84),Z7640,(R u16 Z578 16)⟩,⟨(R u29 Z1469 29),(R Z5117 u100 100),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2394 45),(R (R Z5612 u100 100) u112 112),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3386,Z6496,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,Z6757,(R u65 Z70 65)⟩,⟨(R Z931 u84 84),(R Z4593 u102 102),Z7827,(R Z931 u84 84)⟩,⟨Z1659,(R Z5249 u102 102),Z1659,Z1659⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),Z5956,(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4055,Z7152,(R (R Z324 u8 8) u39 39)⟩,⟨Z1169,(R (R Z4945 u20 20) u84 84),Z1169,Z1169⟩,⟨(R u103 Z2029 103),(R (R (R Z5368 u20 20) u84 84) u112 112),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z2976 124),Z6122,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z509,Z4200,Z7508,Z509⟩,⟨Z1356,(R Z5053 u120 120),Z1356,Z1356⟩,⟨(R Z2266 u60 60),Z5510,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3235 u61 61),Z6374,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z607,Z4343,Z7667,Z607⟩,⟨(R u93 Z1492 93),Z5142,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2496 49),Z5657,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3489,Z6542,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,Z6833,(R u65 Z117 65)⟩,⟨(R Z986 u84 84),(R Z4659 u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1736,(R (R Z5280 u102 102) u112 112),Z1736,Z1736⟩,⟨(R (R Z2782 u120 120) u126 126),Z5994,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R Z4084 u100 100),Z7259,(R u104 (R u72 Z383 72) 104)⟩,⟨Z1200,Z4966,Z1200,Z1200⟩,⟨Z2164,(R (R (R Z5399 u20 20) u84 84) u120 120),Z2164,Z2164⟩,⟨(R u124 Z3032 124),Z6178,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z543,Z4232,Z7551,Z543⟩,⟨Z1391,(R (R Z5075 u20 20) u84 84),Z1391,Z1391⟩,⟨(R u109 Z2313 109),(R Z5533 u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u62 Z3279 62),Z6414,(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩,⟨⟨(R u16 Z682 16),Z4398,Z7692,(R u16 Z682 16)⟩,⟨(R u29 Z1508 29),Z5177,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2521 113),(R Z5704 u120 120),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3540,Z6580,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,Z6654,(R u65 Z24 65)⟩,⟨(R u16 Z783 16),(R Z4478 u102 102),Z7735,(R u16 Z783 16)⟩,⟨(R u93 Z1580 93),Z5209,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2558 113),(R (R (R Z5756 u100 100) u102 102) u112 112),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3830,Z6877,(R u1 Z195 1)⟩,⟨Z1119,Z4909,Z1119,Z1119⟩,⟨Z1828,(R (R Z5327 u20 20) u84 84),Z1828,Z1828⟩,⟨(R Z2835 u120 120),Z6048,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z462,Z4131,Z7352,Z462⟩,⟨(R u93 Z1286 93),(R Z4993 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2211,(R Z5444 u100 100),Z2211,Z2211⟩,⟨(R u124 Z3091 124),Z6228,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u16 Z566 16),(R (R (R Z4274 u20 20) u84 84) u100 100),Z7617,(R u16 Z566 16)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5101,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2334 45),(R (R Z5577 u112 112) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3352,Z6474,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3672,Z6682,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4534 u112 112),Z7779,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1628,(R Z5230 u112 112),Z1628,Z1628⟩,⟨(R u113 Z2612 113),(R (R Z5813 u102 102) u120 120),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3879,Z7022,(R u72 Z276 72)⟩,⟨Z1147,Z4930,Z1147,Z1147⟩,⟨(R Z1947 u40 40),(R (R (R Z5348 u20 20) u84 84) u120 120),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u49 Z2902 49),Z6086,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z497,(R Z4175 u120 120),Z7391,Z497⟩,⟨Z1330,(R Z5022 u102 102),Z1330,Z1330⟩,⟨Z2242,(R (R Z5477 u102 102) u120 120),Z2242,Z2242⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6288,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z582 16),Z4315,Z7645,(R u16 Z582 16)⟩,⟨(R u29 Z1475 29),(R Z5123 u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2420 109),(R (R Z5620 u102 102) u112 112),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3417,Z6508,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,Z6774,(R u1 Z89 1)⟩,⟨Z936,(R (R Z4603 u102 102) u112 112),Z7834,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5254 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2713 113),Z5964,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z331 72),Z4063,Z7165,(R u72 Z331 72)⟩,⟨Z1179,(R (R Z4951 u20 20) u84 84),Z1179,Z1179⟩,⟨(R u109 Z2122 109),(R (R (R Z5375 u20 20) u84 84) u100 100),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2997 u126 126),Z6134,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z513,Z4208,Z7522,Z513⟩,⟨Z1360,Z5060,Z1360,Z1360⟩,⟨Z2272,Z5515,Z2272,Z2272⟩,⟨Z3259,Z6382,Z3259,Z3259⟩⟩,⟨⟨(R Z614 u80 80),(R Z4355 u120 120),Z7672,(R Z614 u80 80)⟩,⟨(R u93 Z1496 93),(R Z5151 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2507 113),(R Z5666 u100 100),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3496,Z6550,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,Z6839,(R u65 Z127 65)⟩,⟨(R u29 Z1050 29),(R Z4679 u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5293 u112 112),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z6004,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z391 72),Z4095,Z7308,(R u72 Z391 72)⟩,⟨Z1210,(R Z4970 u102 102),Z1210,Z1210⟩,⟨Z2177,(R (R (R Z5411 u20 20) u84 84) u112 112),Z2177,Z2177⟩,⟨Z3037,Z6188,Z3037,Z3037⟩⟩,⟨⟨Z547,(R Z4238 u120 120),Z7560,Z547⟩,⟨Z1400,(R (R (R Z5079 u20 20) u84 84) u102 102),Z1400,Z1400⟩,⟨(R u109 Z2317 109),(R Z5538 u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R (R Z3314 u112 112) u120 120) u126 126),Z6428,(R (R (R Z3314 u112 112) u120 120) u126 126),(R (R (R Z3314 u112 112) u120 120) u126 126)⟩⟩,⟨⟨(R Z718 u80 80),Z4419,Z7699,(R Z718 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z5183 u112 112) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2525 49),(R (R Z5713 u100 100) u120 120),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3566,Z6588,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3579,Z6597,(R u1 Z8 1)⟩,⟨Z724,(R Z4435 u102 102),Z7714,Z724⟩,⟨Z1553,(R (R Z5195 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u49 Z2531 49),(R Z5724 u102 102),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z141,Z3797,Z6849,Z141⟩,⟨(R u93 Z1082 93),(R (R Z4696 u112 112) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1789,Z5302,Z1789,Z1789⟩,⟨Z2794,Z6014,Z2794,Z2794⟩⟩,⟨⟨Z406,(R Z4104 u112 112),Z7331,Z406⟩,⟨(R (R Z1227 u8 8) u20 20),Z4978,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2184,Z5424,Z2184,Z2184⟩,⟨(R u124 Z3080 124),Z6196,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z555,Z4252,Z7576,Z555⟩,⟨Z1410,(R (R Z5087 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u109 Z2322 109),(R Z5552 u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3323,Z6448,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,Z6664,(R u65 Z30 65)⟩,⟨(R u16 Z793 16),(R Z4498 u120 120),Z7751,(R u16 Z793 16)⟩,⟨(R u93 Z1591 93),Z5216,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2579 49),(R (R (R Z5779 u100 100) u112 112) u120 120),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z244,Z3855,Z6991,Z244⟩,⟨Z1133,(R Z4916 u112 112),Z1133,Z1133⟩,⟨(R u45 Z1879 45),(R (R Z5333 u20 20) u84 84),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2847,Z6058,Z2847,Z2847⟩⟩,⟨⟨Z478,Z4146,Z7361,Z478⟩,⟨Z1307,(R Z5002 u100 100),Z1307,Z1307⟩,⟨Z2220,(R Z5455 u102 102),Z2220,Z2220⟩,⟨(R u124 Z3096 124),Z6246,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4290 u20 20) u84 84),Z7626,(R u16 Z571 16)⟩,⟨(R u124 Z1446 124),(R Z5106 u102 102),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z5598 u100 100),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3372,Z6484,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,Z6696,(R u65 Z63 65)⟩,⟨(R Z907 u20 20),(R Z4540 u120 120),Z7789,(R Z907 u20 20)⟩,⟨Z1650,(R Z5238 u102 102),Z1650,Z1650⟩,⟨(R u113 Z2617 113),(R Z5846 u112 112),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z290,Z3884,Z7083,Z290⟩,⟨Z1154,(R (R Z4937 u20 20) u84 84),Z1154,Z1154⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R (R Z5358 u20 20) u84 84) u112 112),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u113 Z2939 113),Z6098,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z502,(R (R Z4191 u20 20) u84 84),Z7500,Z502⟩,⟨Z1347,(R Z5038 u120 120),Z1347,Z1347⟩,⟨Z2249,(R Z5494 u112 112),Z2249,Z2249⟩,⟨(R u62 (R Z3182 u61 61) 62),Z6356,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z594,Z4323,Z7651,Z594⟩,⟨(R u93 Z1485 93),Z5131,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u16 Z2442 16),Z5637,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3456,Z6524,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,Z6818,(R u1 Z100 1)⟩,⟨Z962,(R Z4619 u102 102),Z7846,Z962⟩,⟨Z1712,Z5262,Z1712,Z1712⟩,⟨(R u62 Z2736 62),Z5978,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4071,Z7233,(R u103 (R u72 Z336 72) 103)⟩,⟨Z1192,(R Z4956 u100 100),Z1192,Z1192⟩,⟨Z2152,(R (R (R Z5383 u20 20) u84 84) u102 102),Z2152,Z2152⟩,⟨Z3019,Z6148,Z3019,Z3019⟩⟩,⟨⟨Z531,(R Z4214 u100 100),Z7532,Z531⟩,⟨Z1370,Z5066,Z1370,Z1370⟩,⟨(R u45 Z2299 45),(R Z5522 u100 100),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u62 Z3266 62),Z6396,(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4370,Z7681,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),(R Z5159 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2513 113),(R (R Z5675 u102 102) u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3505,Z6560,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,Z6634,(R u1 Z13 1)⟩,⟨(R Z772 u80 80),(R Z4454 u120 120),Z7723,(R Z772 u80 80)⟩,⟨(R u29 Z1557 29),(R (R (R Z5199 u20 20) u84 84) u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2551 113),Z5737,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3818,Z6863,(R (R Z164 u8 8) u20 20)⟩,⟨Z1101,(R Z4718 u120 120),Z1101,Z1101⟩,⟨(R u103 Z1810 103),(R (R Z5313 u20 20) u84 84),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R Z2811 u39 39),Z6024,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u65 Z434 65),Z4119,Z7338,(R u65 Z434 65)⟩,⟨(R u72 Z1241 72),(R Z4982 u102 102),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2188,Z5430,Z2188,Z2188⟩,⟨(R u124 Z3084 124),Z6208,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z559,(R (R Z4259 u20 20) u84 84),Z7592,Z559⟩,⟨Z1414,Z5091,Z1414,Z1414⟩,⟨(R u109 Z2326 109),Z5566,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3328,Z6458,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3642,Z6672,Z35⟩,⟨(R u16 (R Z802 u8 8) 16),(R Z4516 u100 100),Z7758,(R u16 (R Z802 u8 8) 16)⟩,⟨(R u93 Z1595 93),Z5222,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2589 49),(R (R Z5798 u102 102) u120 120),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z257,Z3868,Z6996,Z257⟩,⟨Z1139,Z4922,Z1139,Z1139⟩,⟨(R u109 Z1917 109),(R (R Z5340 u20 20) u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2858,Z6068,Z2858,Z2858⟩⟩,⟨⟨Z485,(R Z4151 u100 100),Z7378,Z485⟩,⟨Z1316,(R Z5007 u112 112),Z1316,Z1316⟩,⟨Z2235,Z5463,Z2235,Z2235⟩,⟨(R u124 Z3100 124),Z6256,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z575,(R (R (R Z4298 u20 20) u84 84) u120 120),Z7636,Z575⟩,⟨(R u124 Z1455 124),(R Z5111 u120 120),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2383 45),(R Z5603 u112 112),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3378,Z6490,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,Z6712,(R u65 Z67 65)⟩,⟨Z928,(R (R Z4556 u100 100) u102 102),Z7824,Z928⟩,⟨(R Z1656 u80 80),(R Z5243 u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2651 u20 20),(R Z5859 u120 120),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z321 u8 8),(R Z3935 u100 100),Z7131,(R Z321 u8 8)⟩,⟨Z1164,(R (R Z4941 u20 20) u84 84),Z1164,Z1164⟩,⟨(R u104 (R u103 Z2011 103) 104),(R (R (R Z5364 u20 20) u84 84) u102 102),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u62 Z2965 62),Z6114,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z506,Z4196,Z7505,Z506⟩,⟨Z1353,Z5046,Z1353,Z1353⟩,⟨Z2257,(R Z5502 u112 112),Z2257,Z2257⟩,⟨(R Z3232 u61 61),Z6364,(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨Z601,(R Z4332 u100 100),Z7657,Z601⟩,⟨(R u93 Z1489 93),(R Z5138 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2491 49),(R Z5649 u120 120),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3470,Z6534,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,Z6829,(R u1 Z104 1)⟩,⟨(R Z983 u84 84),(R Z4655 u112 112),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1730,(R Z5270 u100 100),Z1730,Z1730⟩,⟨Z2750,Z5988,Z2750,Z2750⟩⟩,⟨⟨(R u103 Z346 103),Z4080,Z7250,(R u103 Z346 103)⟩,⟨Z1197,(R Z4961 u112 112),Z1197,Z1197⟩,⟨Z2159,(R (R (R Z5389 u20 20) u84 84) u102 102),Z2159,Z2159⟩,⟨(R u124 Z3029 124),Z6164,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z539,Z4227,Z7546,Z539⟩,⟨Z1383,Z5072,Z1383,Z1383⟩,⟨(R u45 Z2305 45),(R Z5528 u120 120),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3273,Z6408,Z3273,Z3273⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4385 u102 102),Z7688,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),Z5172,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2517 113),Z5697,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3531,Z6574,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,Z6644,(R u65 Z21 65)⟩,⟨(R u16 Z778 16),Z4470,Z7729,(R u16 Z778 16)⟩,⟨(R u29 Z1567 29),(R (R (R Z5204 u20 20) u84 84) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2555 113),(R (R Z5743 u112 112) u120 120),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3826,Z6869,(R u72 Z172 72)⟩,⟨Z1114,Z4906,Z1114,Z1114⟩,⟨Z1822,(R (R (R Z5318 u20 20) u84 84) u102 102),Z1822,Z1822⟩,⟨(R u103 Z2830 103),Z6036,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z455,Z4124,Z7343,Z455⟩,⟨(R u29 Z1266 29),Z4990,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2199,(R Z5438 u112 112),Z2199,Z2199⟩,⟨(R u124 Z3088 124),Z6216,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z563,(R (R Z4266 u20 20) u84 84),Z7612,Z563⟩,⟨(R (R Z1435 u20 20) u60 60),Z5096,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u45 Z2331 45),(R Z5572 u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3337,Z6470,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,Z6678,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4528,Z7767,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u16 Z1623 16),(R Z5226 u102 102),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2603 113),(R Z5806 u102 102),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3876,Z7017,(R Z269 u8 8)⟩,⟨Z1144,Z4926,Z1144,Z1144⟩,⟨Z1943,(R (R Z5345 u20 20) u84 84),Z1943,Z1943⟩,⟨(R Z2865 u40 40),Z6080,(R Z2865 u40 40),(R Z2865 u40 40)⟩⟩,⟨⟨Z491,Z4168,Z7388,Z491⟩,⟨Z1323,(R (R Z5016 u100 100) u112 112),Z1323,Z1323⟩,⟨Z2239,(R Z5474 u102 102),Z2239,Z2239⟩,⟨(R u124 Z3104 124),Z6270,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z579,(R (R Z4312 u20 20) u84 84),Z7641,Z579⟩,⟨(R u29 Z1470 29),(R Z5118 u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2395 45),(R (R Z5613 u100 100) u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3403,Z6498,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3724,Z6767,(R u65 Z71 65)⟩,⟨(R Z932 u84 84),(R Z4595 u102 102),Z7829,(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5251,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2682 49),Z5958,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4056,Z7157,(R (R Z325 u8 8) u39 39)⟩,⟨Z1170,(R (R Z4946 u20 20) u84 84),Z1170,Z1170⟩,⟨(R u45 Z2084 45),(R (R (R Z5369 u20 20) u84 84) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2986 124),Z6124,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z510,Z4202,Z7510,Z510⟩,⟨Z1357,(R (R Z5057 u20 20) u84 84),Z1357,Z1357⟩,⟨(R Z2267 u60 60),(R Z5511 u100 100),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3237 u61 61),Z6376,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z611,Z4347,Z7668,Z611⟩,⟨(R u93 Z1493 93),(R Z5143 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2497 49),(R Z5658 u112 112),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3491,Z6544,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,Z6834,(R u65 Z118 65)⟩,⟨Z988,Z4671,Z988,Z988⟩,⟨Z1737,(R (R Z5281 u102 102) u120 120),Z1737,Z1737⟩,⟨(R (R Z2783 u102 102) u120 120),Z5996,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u72 Z385 72),(R Z4087 u102 102),Z7272,(R u72 Z385 72)⟩,⟨Z1201,Z4967,Z1201,Z1201⟩,⟨Z2170,(R (R (R Z5403 u20 20) u84 84) u112 112),Z2170,Z2170⟩,⟨(R u124 Z3033 124),Z6180,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z544,(R Z4235 u112 112),Z7552,Z544⟩,⟨Z1394,(R (R Z5076 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u109 Z2314 109),Z5535,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u62 Z3280 62),Z6416,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4403 u112 112),Z7694,(R u16 Z685 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5178 u112 112),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2522,(R (R Z5708 u100 100) u102 102),Z2522,Z2522⟩,⟨Z3545,Z6582,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,Z6656,(R u65 Z25 65)⟩,⟨(R u16 Z784 16),(R Z4479 u102 102),Z7736,(R u16 Z784 16)⟩,⟨(R u93 Z1581 93),Z5210,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2575,(R (R Z5769 u100 100) u112 112),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z206 1),Z3847,Z6882,(R u1 Z206 1)⟩,⟨Z1120,Z4910,Z1120,Z1120⟩,⟨Z1832,(R (R Z5328 u20 20) u84 84),Z1832,Z1832⟩,⟨Z2841,Z6050,Z2841,Z2841⟩⟩,⟨⟨Z465,Z4135,Z7353,Z465⟩,⟨(R u93 Z1287 93),Z4996,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2212,Z5448,Z2212,Z2212⟩,⟨(R u124 Z3092 124),Z6232,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z567,(R (R (R Z4275 u20 20) u84 84) u100 100),Z7618,Z567⟩,⟨Z1440,Z5102,Z1440,Z1440⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z5580 u112 112),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3353,Z6476,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3674,Z6684,(R u1 Z43 1)⟩,⟨Z883,(R Z4535 u112 112),Z7781,Z883⟩,⟨Z1639,(R Z5231 u120 120),Z1639,Z1639⟩,⟨(R u113 Z2613 113),(R Z5838 u112 112),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z281,Z3880,Z7027,Z281⟩,⟨Z1148,Z4931,Z1148,Z1148⟩,⟨(R Z1948 u40 40),(R (R Z5351 u20 20) u84 84),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2908 49),Z6088,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z498,(R Z4176 u120 120),Z7394,Z498⟩,⟨Z1332,(R Z5023 u102 102),Z1332,Z1332⟩,⟨Z2243,(R Z5480 u102 102),Z2243,Z2243⟩,⟨(R u62 Z3169 62),Z6292,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨(R u16 Z583 16),Z4316,Z7646,(R u16 Z583 16)⟩,⟨(R u29 Z1477 29),Z5126,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2421 109),(R (R Z5621 u102 102) u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3422,Z6510,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,Z6794,(R u1 Z90 1)⟩,⟨(R Z957 u20 20),(R (R Z4604 u102 102) u112 112),Z7835,(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5257,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2714 113),Z5966,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z332 72),Z4064,Z7166,(R u72 Z332 72)⟩,⟨Z1180,Z4952,Z1180,Z1180⟩,⟨Z2133,(R (R (R Z5376 u20 20) u84 84) u100 100),Z2133,Z2133⟩,⟨Z2999,Z6136,Z2999,Z2999⟩⟩,⟨⟨Z518,Z4209,Z7524,Z518⟩,⟨Z1362,Z5061,Z1362,Z1362⟩,⟨(R u124 Z2278 124),(R Z5516 u112 112),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3260,Z6384,Z3260,Z3260⟩⟩,⟨⟨(R Z616 u80 80),(R Z4356 u120 120),Z7673,(R Z616 u80 80)⟩,⟨(R u93 Z1497 93),(R (R Z5152 u100 100) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2509 113),(R (R Z5667 u100 100) u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3498,Z6552,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,Z6841,(R u65 Z128 65)⟩,⟨(R u29 Z1057 29),Z4691,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1762 u100 100),(R Z5294 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2787,Z6006,Z2787,Z2787⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4096,Z7315,(R u104 (R u72 Z392 72) 104)⟩,⟨Z1216,Z4972,Z1216,Z1216⟩,⟨Z2178,(R (R (R Z5414 u20 20) u84 84) u120 120),Z2178,Z2178⟩,⟨Z3042,Z6190,Z3042,Z3042⟩⟩,⟨⟨Z548,(R Z4239 u120 120),Z7563,Z548⟩,⟨Z1406,(R (R Z5081 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u109 Z2318 109),Z5541,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3317,Z6430,Z3317,Z3317⟩⟩,⟨⟨(R Z719 u80 80),Z4423,Z7700,(R Z719 u80 80)⟩,⟨(R u93 Z1529 93),(R Z5186 u112 112),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2526 49),(R Z5718 u102 102),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3570,Z6590,Z3570,Z3570⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35651 ok35651)
