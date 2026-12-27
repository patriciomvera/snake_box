import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s16074 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 16846225422) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 516147) (lf 1657386792662171696) (lf 6346436651858344083484)) (node (node (lf 954848892909928580) (lf 16846225592) (lf 954848892909928580) (lf 954848892909928580)) (lf 1728707) (lf 3211529) (lf 8855220874082240544808)) (node (node (lf 1368103) (lf 1071957876316946452) (lf 1368103) (lf 1368103)) (lf 2056395) (lf 3539279) (lf 1008911881727377460)) (node (lf 1071961176664260774) (lf 16040911047) (lf 123158389948460) (lf 123159665279052))) (node (node (node (lf 872488965) (lf 135250333302804) (lf 872488965) (lf 872488965)) (lf 4362575925) (lf 1135041812513980596) (lf 123158725361692)) (node (node (lf 963870386419851398) (lf 1130533262130511942) (lf 963870386419851398) (lf 963870386419851398)) (lf 1035945575395639430) (lf 3408159) (lf 8855220876281263800364)) (node (node (lf 26940786663461) (lf 135252279590948) (lf 26940786663461) (lf 26940786663461)) (lf 8523603999) (lf 3383707) (lf 900825490804703286)) (node (lf 12282405043) (lf 7449976939) (lf 1144009973803499566) (lf 1135039062526099568))) (node (node (node (lf 4764803079) (lf 1071946881670430756) (lf 4764803079) (lf 4764803079)) (lf 16980091053) (lf 2056427) (lf 963864888860835870)) (node (node (lf 1302559) (lf 747680004065902600) (lf 1302559) (lf 1302559)) (lf 1679561) (lf 3506479) (lf 1008918478260371500)) (node (lf 15772000427) (lf 1925351) (lf 783715955963707422) (lf 109964048318528)) (node (lf 134702322458773) (lf 132507057823917) (lf 123158188548160) (lf 130852286480392))) (node (node (node (lf 25840603750407) (lf 12349300784) (lf 25840603750407) (lf 25840603750407)) (lf 12819292335) (lf 8523849793) (lf 123159664902174)) (node (node (lf 1368227) (lf 134150350864398) (lf 1368227) (lf 1368227)) (lf 999917328870719638) (lf 3506491) (lf 109962840358958)) (node (lf 130303739125925) (lf 15638241445) (lf 123156577935400) (lf 15034024014)) (node (lf 135801968418967) (lf 140203907735787) (lf 131955623747696) (lf 15570526220)))) (node (node (node (node (lf 1335429) (lf 675621316220600340) (lf 1335429) (lf 1335429)) (lf 1548467) (lf 16175177961) (lf 1008900885000323100)) (node (node (lf 1237015) (lf 16846340280) (lf 1237015) (lf 1237015)) (lf 1459221259480481796) (lf 3178765) (lf 1008906383363850280)) (node (node (lf 100617059377319) (lf 747680004737122326) (lf 100617059377319) (lf 100617059377319)) (lf 8389369933) (lf 3309933) (lf 1008918478797242420)) (node (lf 26941189365801) (lf 132506789404873) (lf 109962840096803) (lf 15034122318))) (node (node (node (lf 2483134469) (lf 891797948437413910) (lf 2483134469) (lf 2483134469)) (lf 4094074909) (lf 140204310323415) (lf 1008918477186629660)) (node (node (lf 237595) (lf 129757942603884) (lf 237595) (lf 237595)) (lf 15638012101) (lf 3178789) (lf 900819992575393836)) (node (node (lf 101716168335525) (lf 127555698212902) (lf 101716168335525) (lf 101716168335525)) (lf 14967038111) (lf 878297595318222876) (lf 123158725574710)) (node (lf 16308953267) (lf 9224444023324234301610) (lf 117659825102900) (lf 10401988616))) (node (node (node (lf 4764917767) (lf 137999849750566) (lf 4764917767) (lf 4764917767)) (lf 4362592303) (lf 1139548161054572732) (lf 8855247890182446678046)) (node (node (lf 86441664369572064459407374) (lf 891803990382395400) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1843401) (lf 3375413) (lf 1080958476085739564)) (node (lf 1417261) (lf 1990891) (lf 117658684211230) (lf 1135017070146060352)) (node (lf 9002857884217955877012) (lf 139104127590605) (lf 1144019869408149568) (lf 10401988620))) (node (node (node (lf 1543675923) (lf 108862053597232) (lf 1543675923) (lf 1543675923)) (lf 17114325167) (lf 1024065) (lf 6420241649148895789096)) (node (node (lf 29140078370853) (lf 6124994653782087483412) (lf 29140078370853) (lf 29140078370853)) (lf 1827037) (lf 3547567) (lf 1144024268192858158)) (node (lf 129754989961386) (lf 16443547845) (lf 1144006675268616232) (lf 131955624050800)) (node (lf 9076653869361651925158) (lf 140203907735727) (lf 131955757965424) (lf 138004682096652)))) (node (node (node (node (lf 1335431) (lf 101165002088468) (lf 1335431) (lf 1335431)) (lf 1564843) (lf 16577880243) (lf 900818891990007836)) (node (node (lf 118208171532435) (lf 138004280148036) (lf 118208171532435) (lf 118208171532435)) (lf 8412670170696942895236) (lf 3244303) (lf 123156577239080)) (node (node (lf 127004935774343) (lf 135249996939286) (lf 127004935774343) (lf 127004935774343)) (lf 16980386013) (lf 3449251) (lf 123159530864692)) (node (lf 62125695688745) (lf 132506789388457) (lf 918841538044854318) (lf 139653010145358))) (node (node (node (lf 11074183301) (lf 747687708499165220) (lf 11074183301) (lf 11074183301)) (lf 12953559221) (lf 1144050111280365782) (lf 1080980469271363612)) (node (node (lf 1269907) (lf 16376463515) (lf 1269907) (lf 1269907)) (lf 1053954476615417994) (lf 3326245) (lf 1008911881190506540)) (node (node (lf 101166412513444) (lf 16376070192) (lf 101166412513444) (lf 101166412513444)) (lf 843877) (lf 123156242333724) (lf 1008918478931460150)) (node (lf 1387141674136125460) (lf 62129722466349) (lf 123157517459510) (lf 10402267144))) (node (node (node (lf 13356032135) (lf 891803996086911014) (lf 13356032135) (lf 13356032135)) (lf 8523341879) (lf 14093884496544365527102) (lf 1008911880250982430)) (node (node (lf 1843359) (lf 129754720993288) (lf 1843359) (lf 1843359)) (lf 16309199059) (lf 3506485) (lf 1135030262943416364)) (node (lf 59926672416805) (lf 1990819) (lf 774711505823563816) (lf 123159530963008)) (node (lf 1396149973036613654) (lf 9298240007368016167084) (lf 139651400097918) (lf 90170355646476))) (node (node (node (lf 1946329107) (lf 129752774836272) (lf 1946329107) (lf 1946329107)) (lf 12953575609) (lf 3195139) (lf 8855211866882985787432)) (node (node (lf 125905692598437) (lf 828752501322055700) (lf 125905692598437) (lf 125905692598437)) (lf 1810587) (lf 3293509) (lf 123159530815534)) (node (lf 61026184060967) (lf 7449927751) (lf 864785697394393132) (lf 138553499123836)) (node (lf 101717107974313) (lf 1080995317913796782) (lf 138553499082876) (lf 91269867290638)))) (node (node (node (node (lf 1335443) (lf 127553751908372) (lf 1335443) (lf 1335443)) (lf 1466523) (lf 139104664461525) (lf 8855256896282189807644)) (node (node (lf 819742003734659206) (lf 135253084823620) (lf 819742003734659206) (lf 819742003734659206)) (lf 12027736546106338197510) (lf 3473693) (lf 1135030262674980904)) (node (node (lf 8486285992611741450374) (lf 127554355068964) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 16980353229) (lf 3416479) (lf 1080987067951743028)) (node (lf 62126769446953) (lf 8855486620552901755048) (lf 123156980588590) (lf 139653010849918))) (node (node (node (lf 1105927) (lf 891802896575283236) (lf 1105927) (lf 1105927)) (lf 12685058221) (lf 1040507) (lf 1144037461124431900)) (node (node (lf 10478164998020038606868) (lf 1130534364192292972) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 15906480325) (lf 3309863) (lf 1080973873275338796)) (node (lf 1400875) (lf 1925349) (lf 1144003926019784732) (lf 1080987068085960758)) (node (lf 134702859493557) (lf 132507057873069) (lf 918839888039215168) (lf 138001997414408))) (node (node (node (lf 42334217805837) (lf 1062940781927301158) (lf 42334217805837) (lf 42334217805837)) (lf 12953575607) (lf 1148555359906676926) (lf 1144024267119116318)) (node (node (lf 123158188507292) (lf 101166075904012) (lf 123158188507292) (lf 123158188507292)) (lf 990909030104334484) (lf 3506487) (lf 900819992709611566)) (node (lf 90673421238059478307651620) (lf 6778560549) (lf 864783498371137576) (lf 1144037463540351040)) (node (lf 101717107859607) (lf 1957999) (lf 14362632270) (lf 12349300748))) (node (node (node (lf 99516339626117) (lf 16510050352) (lf 99516339626117) (lf 99516339626117)) (lf 581699) (lf 3482023) (lf 783718699374067752)) (node (node (lf 8412526040113757855906) (lf 101165002260500) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1826971) (lf 3293511) (lf 1144037462332391470)) (node (lf 91276186993368266130636814) (lf 16577798375) (lf 107213927071788) (lf 1144052857240010876)) (node (lf 101717040857256) (lf 1974385) (lf 1144046257687216240) (lf 12349300750))))) (node (node (node (node (node (lf 1106053) (lf 129752774836238) (lf 1106053) (lf 1106053)) (lf 417835) (lf 132507192107241) (lf 1008898685977034780)) (node (node (lf 954862087519248530) (lf 129754721378412) (lf 954862087519248530) (lf 954862087519248530)) (lf 1613893) (lf 3227913) (lf 9297942731852075089960)) (node (node (lf 30239724216359) (lf 134155989057556) (lf 30239724216359) (lf 30239724216359)) (lf 1663131) (lf 3318163) (lf 8855301945472603127860)) (node (lf 130853629149350) (lf 16040911015) (lf 1080971124496269356) (lf 1080987069562355788))) (node (node (node (lf 1409359877) (lf 747682760361295894) (lf 1409359877) (lf 1409359877)) (lf 4362575917) (lf 1103514964915290292) (lf 1080973872201596956)) (node (node (lf 1543675913) (lf 1071965573368102982) (lf 1543675913) (lf 1543675913)) (lf 13490512069) (lf 3440927) (lf 7527082324569524437036)) (node (node (lf 22542605918217) (lf 101166210220070) (lf 22542605918217) (lf 22542605918217)) (lf 15101321431) (lf 3506559) (lf 1008911881861595190)) (node (lf 12148170899) (lf 16040960235) (lf 1144021519413788718) (lf 1144046261780856944))) (node (node (node (lf 2617368583) (lf 134151425712164) (lf 2617368583) (lf 2617368583)) (lf 16980091037) (lf 14020088513050138345532) (lf 1008900885134540830)) (node (node (lf 10551816850382935736334) (lf 891795194289242120) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 1843405) (lf 3522863) (lf 9371864818334892130348)) (node (lf 11745452171) (lf 1990887) (lf 819744752982736926) (lf 116561655889984)) (node (lf 6936804533563976614036) (lf 139104396091597) (lf 123158390112320) (lf 16375832584))) (node (node (node (lf 43433863667727) (lf 12349038640) (lf 43433863667727) (lf 43433863667727)) (lf 12819292319) (lf 1040497) (lf 1080987066475347998)) (node (node (lf 1400995) (lf 90163174998030) (lf 1400995) (lf 1400995)) (lf 9076798001593970114710) (lf 3350935) (lf 117661167370286)) (node (lf 103365704237220) (lf 16443613413) (lf 123158389915688) (lf 131954818023502)) (node (lf 135802505322663) (lf 132507192090799) (lf 138552693514364) (lf 16846225420)))) (node (node (node (node (lf 1597573) (lf 738671711003901972) (lf 1597573) (lf 1597573)) (lf 1548459) (lf 132507124990184) (lf 8855211860285916020764)) (node (node (lf 3691175955) (lf 891820488761327684) (lf 3691175955) (lf 3691175955)) (lf 117111747322053) (lf 3195149) (lf 1008911880922071080)) (node (node (lf 96218610196615) (lf 7305658333195195957270) (lf 96218610196615) (lf 96218610196615)) (lf 6241755165) (lf 3457393) (lf 8855355988668131672116)) (node (lf 35737416622125) (lf 132506789404841) (lf 109962841055278) (lf 15034138702))) (node (node (node (lf 4630618117) (lf 127553751924758) (lf 4630618117) (lf 4630618117)) (lf 4094009373) (lf 140204310323383) (lf 123155771932700)) (node (node (lf 253979) (lf 138004548878444) (lf 253979) (lf 253979)) (lf 127556839325892) (lf 3195173) (lf 963870387358580780)) (node (node (lf 128104447402149) (lf 135252279607334) (lf 128104447402149) (lf 128104447402149)) (lf 17114587295) (lf 864780749122306076) (lf 1080973873946427446)) (node (lf 8929043885775664726162) (lf 1941613) (lf 123157383241780) (lf 85222217662472))) (node (node (node (lf 4765048839) (lf 101166211096614) (lf 4765048839) (lf 4765048839)) (lf 4362592287) (lf 1139548160517701820) (lf 900819991635869726)) (node (node (lf 999903581552459926) (lf 12348424200) (lf 999903581552459926) (lf 999903581552459926)) (lf 1974473) (lf 3391797) (lf 123159530799148)) (node (lf 26941055131685) (lf 1925315) (lf 123158389833758) (lf 1144024269400817728)) (node (lf 11437260579116744491030) (lf 139104127590573) (lf 14362935459) (lf 16844439564))) (node (node (node (lf 10134659219) (lf 138001997414448) (lf 10134659219) (lf 10134659219)) (lf 17114325151) (lf 8389533761) (lf 900814494748737576)) (node (node (lf 88255274378863047984037892) (lf 675621311187435540) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1810643) (lf 3178821) (lf 1008918478394589230)) (node (lf 129754989961380) (lf 16443547813) (lf 783720904101576748) (lf 15034138824)) (node (lf 9076653869361651925142) (lf 140203773485231) (lf 131956429054064) (lf 16510050316)))) (node (node (node (node (lf 1597575) (lf 101165472841748) (lf 1597575) (lf 1597575)) (lf 1564827) (lf 9224480056519836713138) (lf 1008905283046899740)) (node (node (lf 118208171532423) (lf 1062957274601717828) (lf 118208171532423) (lf 118208171532423)) (lf 8412670172895966150788) (lf 3375389) (lf 123159530766376)) (node (node (lf 100617059360903) (lf 135252279476246) (lf 100617059360903) (lf 100617059360903)) (lf 14832804045) (lf 3187075) (lf 1080980470881976372)) (node (lf 62126769446959) (lf 132506789159081) (lf 107214061289518) (lf 15034138836))) (node (node (node (lf 13221666949) (lf 90170355744804) (lf 13221666949) (lf 13221666949)) (lf 12953559213) (lf 1144050111280365750) (lf 123159664885788)) (node (node (lf 1269899) (lf 16846323944) (lf 1269899) (lf 1269899)) (lf 1679437) (lf 3162407) (lf 918844286689706028)) (node (node (lf 127554691580068) (lf 16510287920) (lf 127554691580068) (lf 127554691580068)) (lf 843843) (lf 123158389817372) (lf 123157516763190)) (node (lf 1387141674136010772) (lf 68726792233005) (lf 123158390030390) (lf 12349300744))) (node (node (node (lf 108862792450183) (lf 1130512369261789222) (lf 108862792450183) (lf 108862792450183)) (lf 4228243487) (lf 1148555360443678942) (lf 117661167239198)) (node (node (lf 1581213) (lf 738671705165299724) (lf 1581213) (lf 1581213)) (lf 16309215443) (lf 3359031) (lf 1144037462198173740)) (node (lf 59926672416781) (lf 8929278100447367282850) (lf 774711499381112872) (lf 123159665180736)) (node (lf 11437260579116744491030) (lf 8855504637150434525356) (lf 116561924087884) (lf 91269867290636))) (node (node (node (lf 3557007381) (lf 130852286480432) (lf 3557007381) (lf 3557007381)) (lf 12953559225) (lf 3219847) (lf 9297933724652820332584)) (node (node (lf 99517145063557) (lf 1098968478964285460) (lf 99517145063557) (lf 99517145063557)) (lf 1827027) (lf 3342661) (lf 123159665033262)) (node (lf 61026184060943) (lf 7449927719) (lf 918828892922937388) (lf 139653010751614)) (node (lf 106115288719529) (lf 1144046262788374702) (lf 139653010448510) (lf 137999849668622)))) (node (node (node (node (lf 1597587) (lf 1062934734143586324) (lf 1597587) (lf 1597587)) (lf 1400987) (lf 139104664461493) (lf 900825489059872796)) (node (node (lf 963857191810515078) (lf 127556637646918) (lf 963857191810515078) (lf 963857191810515078)) (lf 1468229558381068294) (lf 3490077) (lf 1144037461929738280)) (node (node (lf 8486322021408760414342) (lf 135250936463396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 16980353181) (lf 3441021) (lf 1135030263480287284)) (node (lf 11216124826914795126824) (lf 1049465172316979368) (lf 123158389964846) (lf 131956429471856))) (node (node (node (lf 1006706695) (lf 1130512369127571492) (lf 1006706695) (lf 1006706695)) (lf 12685058205) (lf 2072827) (lf 6346436652957855711262)) (node (node (lf 10478164998020038606860) (lf 16846340340) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1062970472097464516) (lf 3326247) (lf 1144024268058640428)) (node (lf 3154485291) (lf 1990885) (lf 756694358199435294) (lf 1135030263614505014)) (node (lf 101716973625493) (lf 139104127639757) (lf 105564055650368) (lf 15570526216))) (node (node (node (lf 9887652997285959254020) (lf 1071947981182058534) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 12953575599) (lf 9408965512754617893054) (lf 1008918477320847390)) (node (node (lf 303139) (lf 101166210138124) (lf 303139) (lf 303139)) (lf 1098999269653364884) (lf 3359035) (lf 1008906383766503470)) (node (lf 90673421184014633310388236) (lf 15906709733) (lf 109964250382376) (lf 123158994157644)) (node (lf 135802102669479) (lf 69826572574799) (lf 15033983054) (lf 107762541953036))) (node (node (node (lf 117108525670533) (lf 107764488822852) (lf 117108525670533) (lf 117108525670533)) (lf 1614019) (lf 3514795) (lf 954858789788827688)) (node (node (lf 8412490009117514285188) (lf 134150351093780) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1728715) (lf 3342663) (lf 1008906384169156660)) (node (lf 91277957943850287122169870) (lf 15638257863) (lf 116559776604204) (lf 123158993158220)) (node (lf 105565532897448) (lf 62129856946225) (lf 1144052854756982908) (lf 107762541953038))))) (node (node (node (node (node (lf 1138821) (lf 130852286480398) (lf 1138821) (lf 1138821)) (lf 94905178124558540946620442) (lf 16175194349) (lf 7084324429206577840156)) (node (node (lf 954862087049461892) (lf 130854233006190) (lf 954862087049461892) (lf 954862087049461892)) (lf 1459208065340948484) (lf 3293449) (lf 9371729708147047514152)) (node (node (lf 88858040197222780681601030) (lf 828752501456273430) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9224371956932425629850) (lf 3514795) (lf 123158725558324)) (node (lf 130854635823274) (lf 16577781927) (lf 1144008874291871788) (lf 1135030265090900044))) (node (node (node (lf 2483101701) (lf 85222217875478) (lf 2483101701) (lf 2483101701)) (lf 4362575901) (lf 140204310421719) (lf 1135017067730141212)) (node (node (lf 188425) (lf 1130534361642156102) (lf 188425) (lf 188425)) (lf 128106595147973) (lf 3473695) (lf 1008905284120641580)) (node (node (lf 26940786663433) (lf 127554489286694) (lf 26940786663433) (lf 26940786663433)) (lf 17114603743) (lf 756694358065217564) (lf 109963377229878)) (node (lf 16308936883) (lf 16040943819) (lf 864790095440904244) (lf 1144052858850623612))) (node (node (node (lf 4764852231) (lf 135250937339940) (lf 4764852231) (lf 4764852231)) (lf 1564735) (lf 1139548161054703836) (lf 1008901984646184990)) (node (node (lf 10551960982613777399830) (lf 101166075904008) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1974477) (lf 3178801) (lf 117659287535660)) (node (lf 15772016811) (lf 1892547) (lf 864780749256523806) (lf 123158725656640)) (node (lf 9002857885867424759972) (lf 139104396091565) (lf 1080969474624847936) (lf 16846323720))) (node (node (node (lf 9961448981879698046982) (lf 16845832240) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 17114325175) (lf 1040449) (lf 1135030262003892254)) (node (node (lf 1466531) (lf 129749620228110) (lf 1466531) (lf 1466531)) (lf 1007709) (lf 3375425) (lf 123158725509166)) (node (lf 1062952877763674276) (lf 15906676933) (lf 1080956280485314600) (lf 139651399532622)) (node (lf 135801968320663) (lf 140203907735783) (lf 139652205142142) (lf 129752774836236)))) (node (node (node (node (lf 1138823) (lf 85222083657748) (lf 1138823) (lf 1138823)) (lf 1548443) (lf 16577896691) (lf 900815593455075356)) (node (node (lf 3691241495) (lf 1130512371275055172) (lf 3691241495) (lf 3691241495)) (lf 117111478853765) (lf 3244301) (lf 123158725460008)) (node (node (lf 127005338443943) (lf 1107976777864888342) (lf 127005338443943) (lf 127005338443943)) (lf 8389369885) (lf 3482023) (lf 123157382545460)) (node (lf 62125695688749) (lf 128108608430249) (lf 109962840268846) (lf 131956428636238))) (node (node (node (lf 4630683653) (lf 1062934734277804054) (lf 4630683653) (lf 4630683653)) (lf 8389107757) (lf 140204310192311) (lf 1080949679992717340)) (node (node (lf 1286299) (lf 130857454231662) (lf 1286299) (lf 1286299)) (lf 5302231115) (lf 3227941) (lf 1008906383632285740)) (node (node (lf 128105521160359) (lf 15570763824) (lf 128105521160359) (lf 128105521160359)) (lf 1843423) (lf 116559172567068) (lf 1135017069474971702)) (node (lf 1482805) (lf 68727060930637) (lf 123158390014004) (lf 90170355646472))) (node (node (node (lf 11208417415) (lf 138001058676774) (lf 11208417415) (lf 11208417415)) (lf 4228309039) (lf 9335178535360133824700) (lf 1008906382692761630)) (node (node (lf 1302685) (lf 15569649672) (lf 1302685) (lf 1302685)) (lf 1974497) (lf 3424565) (lf 123159665016876)) (node (lf 24741897609229) (lf 1925283) (lf 1134996726899245086) (lf 1008918479602548800)) (node (lf 1396149973036711958) (lf 139104127393965) (lf 15034024131) (lf 85222083428364))) (node (node (node (lf 12013723795) (lf 15570526256) (lf 12013723795) (lf 12013723795)) (lf 1581121) (lf 925761) (lf 7527046293573482151976)) (node (node (lf 99517413531813) (lf 828744804740546580) (lf 99517413531813) (lf 99517413531813)) (lf 1810635) (lf 3195205) (lf 117659421753390)) (node (lf 1433647) (lf 15369543845) (lf 878297596391964716) (lf 131955758268528)) (node (lf 9076653868811560468630) (lf 140203773452463) (lf 131956429316208) (lf 85222217662478)))) (node (node (node (node (lf 1204363) (lf 101165002874900) (lf 1204363) (lf 1204363)) (lf 2056383) (lf 139104664576213) (lf 8855247889082935050268)) (node (node (lf 118209782210711) (lf 1071964473856475204) (lf 118209782210711) (lf 118209782210711)) (lf 1630279) (lf 3391773) (lf 123159664984104)) (node (node (lf 127005875364007) (lf 828753601907441700) (lf 127005875364007) (lf 127005875364007)) (lf 16980353237) (lf 3219847) (lf 123159665082420)) (node (lf 35737416605737) (lf 1080992019110461640) (lf 116559910821934) (lf 131956429455472))) (node (node (node (lf 13221798021) (lf 101166076878884) (lf 13221798021) (lf 13221798021)) (lf 12953559197) (lf 1112522164304265398) (lf 1080987066341130268)) (node (node (lf 1286173) (lf 16510681243) (lf 1286173) (lf 1286173)) (lf 59928551661581) (lf 3211559) (lf 117661167353900)) (node (node (lf 127555698237606) (lf 129757942841452) (lf 127555698237606) (lf 127555698237606)) (lf 843811) (lf 1080953531236483100) (lf 123159530881078)) (node (lf 101716973740197) (lf 110016382146554406048989228) (lf 109964049014848) (lf 107762541953032))) (node (node (node (lf 1188972292462395396) (lf 127554490163238) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 8523341871) (lf 1148555360443678910) (lf 123158725378078)) (node (node (lf 1843357) (lf 101165002031116) (lf 1843357) (lf 1843357)) (lf 134704470319253) (lf 3408183) (lf 9372026947921477763116)) (node (lf 59926403915789) (lf 7315693637) (lf 783718705078321192) (lf 1080987068757049408)) (node (lf 101717107957927) (lf 9298240007368015970476) (lf 117661435715660) (lf 10402267148))) (node (node (node (lf 99516339626131) (lf 138004682096688) (lf 99516339626131) (lf 99516339626131)) (lf 106115624304824) (lf 3293443) (lf 7084333443002902364200)) (node (node (lf 99517413499013) (lf 828753600833699860) (lf 99517413499013) (lf 99517413499013)) (lf 1827019) (lf 3162439) (lf 1080987067549089838)) (node (lf 25841409253391) (lf 6912794663) (lf 918841537910636588) (lf 1135039060915486832)) (node (lf 106115288703145) (lf 1144046262788341934) (lf 139653010710654) (lf 10402267150)))) (node (node (node (node (lf 7158066364012550996100) (lf 1071941933398343700) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 2056363) (lf 139104664330421) (lf 1008911880116764700)) (node (node (lf 963870386419851410) (lf 138004280164422) (lf 963870386419851410) (lf 963870386419851410)) (lf 127008023044231) (lf 3522845) (lf 7527055302971760164908)) (node (node (lf 8486322024707295297670) (lf 127555698196516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8523604047) (lf 3539325) (lf 1144037462735044660)) (node (lf 11216124835161333661736) (lf 1080992019110232232) (lf 1080971124630487086) (lf 138553499238524))) (node (node (node (lf 1543577607) (lf 127554355945508) (lf 1543577607) (lf 1543577607)) (lf 16980091061) (lf 2089211) (lf 1008898686111252510)) (node (node (lf 85837127663780156267462668) (lf 675621309442588680) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 61028197523471) (lf 3457325) (lf 918828887218683948)) (node (lf 11745468587) (lf 1876163) (lf 774708756708950046) (lf 1144037462869262390)) (node (lf 134702591025317) (lf 139104127639725) (lf 116561118781504) (lf 16846225416))) (node (node (node (lf 9887797121270128132100) (lf 1130534359494672422) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 12953575583) (lf 1040509) (lf 123155906150430)) (node (node (lf 319523) (lf 12348424204) (lf 319523) (lf 319523)) (lf 9003002017000365523092) (lf 3391803) (lf 900825490267832366)) (node (lf 90673421238059478307651596) (lf 16443580645) (lf 918826693899681832) (lf 1080976074177642572)) (node (lf 135802102669463) (lf 62129856700463) (lf 15034122403) (lf 108862053597196))) (node (node (node (lf 117110136348821) (lf 138001998348358) (lf 117110136348821) (lf 117110136348821)) (lf 1630403) (lf 3547567) (lf 963865989043568680)) (node (node (lf 8412526037914533249156) (lf 882806691967041556) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 2056403) (lf 3457357) (lf 8855256909476329340980)) (node (lf 131403384971431) (lf 15638257831) (lf 117659288231980) (lf 1080976068271784012)) (node (lf 105565532881064) (lf 7584210993) (lf 900806797361922076) (lf 108862053597198))))) (node (node (node (node (node (lf 1204357) (lf 138004682096654) (lf 1204357) (lf 1204357)) (lf 1564861) (lf 16175194345) (lf 7527046286976412385308)) (node (node (lf 954862087519248516) (lf 138004682702958) (lf 954862087519248516) (lf 954862087519248516)) (lf 11953940561512599404548) (lf 3326217) (lf 1008905283852206120)) (node (node (lf 88859811084653856798556166) (lf 1107975678353244182) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1810525) (lf 3244397) (lf 1080973873812209716)) (node (lf 130854635823270) (lf 15503777959) (lf 864786796906020910) (lf 1144037464345657420))) (node (node (node (lf 4630585349) (lf 101165137092630) (lf 4630585349) (lf 4630585349)) (lf 4094074925) (lf 140204310421687) (lf 1144024266984898588)) (node (node (lf 172041) (lf 138005085470790) (lf 172041) (lf 172041)) (lf 15638012103) (lf 3490079) (lf 8855247897879028072492)) (node (node (lf 26940786647049) (lf 135251070681126) (lf 26940786647049) (lf 26940786647049)) (lf 17114587351) (lf 774708756574732316) (lf 117661167435830)) (node (lf 12282388627) (lf 16040943787) (lf 116560313475124) (lf 10401972232))) (node (node (node (lf 2617434119) (lf 91269867372582) (lf 2617434119) (lf 2617434119)) (lf 4362592311) (lf 1139548161054703804) (lf 1008905283181117470)) (node (node (lf 10551960982613777399822) (lf 101166210138120) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 16175079625) (lf 3244337) (lf 123156845674540)) (node (lf 8633859947400709554314) (lf 1892515) (lf 109961766264862) (lf 1080973874617516096)) (node (lf 9002857885867424759956) (lf 132507057627309) (lf 1135012670153392192) (lf 16510050312))) (node (node (node (lf 9961593105863866925062) (lf 107762541953072) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 12819226783) (lf 1024113) (lf 1144037461258649630)) (node (node (lf 1351717) (lf 16510287886) (lf 1351717) (lf 1351717)) (lf 1007711) (lf 3408193) (lf 1080973873409556526)) (node (lf 129753983303844) (lf 15906676901) (lf 1134999476013858856) (lf 15034122440)) (node (lf 7010591510958326464662) (lf 132507192058031) (lf 15034138819) (lf 130852286480396)))) (node (node (node (node (lf 1204359) (lf 81372115238932) (lf 1204359) (lf 1204359)) (lf 2056381) (lf 16443662515) (lf 1008901984511967260)) (node (node (lf 30238650327059) (lf 127556503429188) (lf 30238650327059) (lf 30238650327059)) (lf 8412634141899923931268) (lf 3162383) (lf 1008918477991936040)) (node (node (lf 100616656707719) (lf 101165136478230) (lf 100616656707719) (lf 100616656707719)) (lf 15101305045) (lf 3252619) (lf 1080962874132250676)) (node (lf 35737416622121) (lf 132506789388489) (lf 109964250431534) (lf 138553498501198))) (node (node (node (lf 4630814725) (lf 1071941933532561430) (lf 4630814725) (lf 4630814725)) (lf 8389107741) (lf 135805189939383) (lf 123159530668060)) (node (node (lf 1302683) (lf 138004683096174) (lf 1302683) (lf 1302683)) (lf 15772262603) (lf 3309861) (lf 900825490133614636)) (node (node (lf 128105521160357) (lf 129754720993328) (lf 128105521160357) (lf 128105521160357)) (lf 1843421) (lf 117658684194844) (lf 1144024268729729078)) (node (lf 11363464594523139899412) (lf 68727060930605) (lf 864791194952532022) (lf 91269867290632))) (node (node (node (lf 13355901063) (lf 882796796832153638) (lf 13355901063) (lf 13355901063)) (lf 4228309023) (lf 2089087) (lf 900825489194090526)) (node (node (lf 1581215) (lf 15570763784) (lf 1581215) (lf 1581215)) (lf 14430150867) (lf 3473717) (lf 1080987067414872108)) (node (lf 26941055082509) (lf 1990851) (lf 1144003926154002462) (lf 123158187851840)) (node (lf 1396146124410372118) (lf 9298240007368016167116) (lf 138551888470140) (lf 85222217662476))) (node (node (node (lf 1220629) (lf 16846225456) (lf 1220629) (lf 1220629)) (lf 1441187619047702576) (lf 3162371) (lf 1008900885805629480)) (node (node (lf 95119098552453) (lf 738671705970737172) (lf 95119098552453) (lf 95119098552453)) (lf 2056413) (lf 3227973) (lf 123156979892270)) (node (lf 26941189316623) (lf 1892455) (lf 810742501865848876) (lf 131956429357168)) (node (lf 106115288719541) (lf 1144046262788374758) (lf 138553498820732) (lf 90170355646478)))) (node (node (node (node (lf 1335435) (lf 138001058529300) (lf 1335435) (lf 1335435)) (lf 1466539) (lf 139104664576181) (lf 1008906382558543900)) (node (node (lf 118209782145159) (lf 1130534361507938372) (lf 118209782145159) (lf 118209782145159)) (lf 1468216364241534982) (lf 3440925) (lf 1080987067146436648)) (node (node (lf 127005338427527) (lf 101166076002340) (lf 127005338427527) (lf 127005338427527)) (lf 14832803997) (lf 3375485) (lf 1080981570393604148)) (node (lf 62125695672361) (lf 1080992019110461608) (lf 117659422449710) (lf 138553499222140))) (node (node (node (lf 107763146588293) (lf 882795697320525860) (lf 107763146588293) (lf 107763146588293)) (lf 16980123837) (lf 1024123) (lf 1135030261869674524)) (node (node (lf 10478020865789331144716) (lf 1071986464089030764) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 12249124504285601153036) (lf 3227943) (lf 123158725492780)) (node (lf 127555698237604) (lf 1892581) (lf 1134996726765027356) (lf 123159665098806)) (node (lf 134702322573477) (lf 139104396091627) (lf 109964250579008) (lf 108862053597192))) (node (node (node (lf 1006739467) (lf 138004279902246) (lf 1006739467) (lf 1006739467)) (lf 8523341855) (lf 1148555360443547838) (lf 1080973872335814686)) (node (node (lf 1843393) (lf 134150350864396) (lf 1843393) (lf 1843393)) (lf 1098999269653364932) (lf 3424567) (lf 1008905284254859310)) (node (lf 90671650296583557193433100) (lf 7315693605) (lf 878297596123529256) (lf 1135030264285593664)) (node (lf 105015777091751) (lf 9298240007367613317292) (lf 123158994116684) (lf 16844718092))) (node (node (node (lf 117108525670547) (lf 16375832624) (lf 117108525670547) (lf 117108525670547)) (lf 565315) (lf 3350935) (lf 900815594260381736)) (node (node (lf 6641602578041397330052) (lf 1098969578475929620) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 2056415) (lf 3227975) (lf 1135030263077634094)) (node (lf 61026049777679) (lf 16040927463) (lf 94568939372588) (lf 1144046260170244208)) (node (lf 105565532897460) (lf 1144045712696983726) (lf 1135039058432458864) (lf 16844718094)))) (node (node (node (node (lf 1089541) (lf 134150821675028) (lf 1089541) (lf 1089541)) (lf 9224227824150015983770) (lf 1135041812513980628) (lf 117661167222812)) (node (node (lf 963870385950048390) (lf 1062958374113345606) (lf 963870385950048390) (lf 963870385950048390)) (lf 1035937878814244998) (lf 3359007) (lf 1008901985585709100)) (node (node (lf 1384489) (lf 1062950678135930916) (lf 1384489) (lf 1384489)) (lf 6375989279) (lf 3359103) (lf 9372026952319524274228)) (node (lf 3691421747) (lf 1080992018976014504) (lf 1135014320159031342) (lf 139653010866302))) (node (node (node (lf 2617319431) (lf 1062939682415673380) (lf 2617319431) (lf 2617319431)) (lf 12684992669) (lf 2056435) (lf 7527046288075924013086)) (node (node (lf 990895282651873428) (lf 747678904554258440) (lf 990895282651873428) (lf 990895282651873428)) (lf 12322920488879339945998) (lf 3457327) (lf 954875282731925548)) (node (lf 11611234443) (lf 1876131) (lf 878296495940796446) (lf 918844288031883328)) (node (lf 134702591025301) (lf 139104396091621) (lf 117660630409280) (lf 129752774836232))) (node (node (node (lf 25840603750411) (lf 134151559929894) (lf 25840603750411) (lf 25840603750411)) (lf 17114341567) (lf 8523849841) (lf 123159530684446)) (node (node (lf 1351843) (lf 129754720993292) (lf 1351843) (lf 1351843)) (lf 1108007568553951430) (lf 3440955) (lf 1008911881324724270)) (node (lf 90673421238059478307602444) (lf 15638241477) (lf 117659019796520) (lf 1144026468960944204)) (node (lf 135801968418983) (lf 69826438094895) (lf 15034122435) (lf 138001997414412))) (node (node (node (lf 810733704834072708) (lf 15570763931) (lf 810733704834072708) (lf 810733704834072708)) (lf 1663171) (lf 3178761) (lf 1008901985317273640)) (node (node (lf 8412526040113556504708) (lf 1062950677062189076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1728667) (lf 3457359) (lf 900825490670485556)) (node (lf 104465350082726) (lf 16577847527) (lf 123156846370860) (lf 123159531061324)) (node (lf 499755) (lf 7584194609) (lf 1008893188418813980) (lf 15570526222))))))
set_option maxRecDepth 524288 in
private def p16074 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x44c0bf411d823a04d2464c2cf05c1230e1e284fe878f0f1c0b4447988f20afa460c0730171140612d818488fb11f428044df89be12623bec36b01f11b5601880f68d9304240bf462d8d420f7c36a404986c203e2023c6c90efa0164316403d807a011c02580491181011e01e88c9008e230a01ec03d007e010448549e586b226924f1c375020d2706211841f03422702255c4ab134927464e8821e93c309ac195845693bf101c1cc4485890a12e24eec3490845276e02b810500ca023c23849d980460a22148c36d0521275e20380a0939700c44e549d5809a076408d49d380620dac0e080fc85270db401a829293a30e9c0a3433986920ce421149cf804200ec02a4291806a0a424e6c1bb00fd268e1b989a2939704bc1b089c9837603f24e3c373089526de1b98021136d27161548398855f0abc1d449bf89e6121c02a49b782ee01544d3c997020d2696014814f131d267e1b080fa93170db407e4989842205a213bc36d01f500b60168276930f012414d497f818203624b0c25904e9019e022829902e6019a4abc1a905a120ee0a2835290730d5402b802b02a601744ab82868e4f0ddc1ad8403072d194e1ad83968a43099410f45198ca60234393451582de041a289c379137d144619882868a1b0cac06544fb907220ec18244bb931213ec25d81068a07012c4d244fd870a267a27cc265130d13a6070896089c70fec4db444b807e269a221c43b131510de225897e817302a405c40c38156030a063c0ab018d0a1621b8442817702a405d40bd815202f205bc0a9016d09de13b8284819302ac06440c581560312082c0dd0209041e06e810688a310e4228429784f20a5a24ec4e90939121e271848688eb140c23a44e18a0613e226fc50d09f9133628884cc88df146423744d38a42134a245c515091500062898000840b138410244dd89be0812237c4dd04090006237800088eb11d400049a186920f4214cc0450531266e06f89a085a310fc16840eb86ae03aa4c4c04b133511ce21d847293070c7c4c1497986fa25e2209c43f0825051e071814688a710f42294457887a115a08cc0e102310ac613f82b0817f02b405f40ff81be03fa07ec0df01f903e606f80f881f7037c07d429384f60a4a1d4c4410751112621d8448888f10ec2234445887611120d5c0e5035503de06f80f6819702bc065444d88761132147c27b051d25be132898888b310f422c495980a22562282c27b12dd05ae10b821103d1059e0b3820b02d5126e24d82050a0a138225dc4e30975270e0ea821e935f03844d74947928e09ba14dc27905350a2613b8288938308f410f411d809a03840f2811c934703744d149af870a26ba242c503090a0152247c513091d26de0a98355056a26da26dc52109b608124d3c0dd024a269a4dfc40d086126f615e8067053126ee1ad83a308060f4a14cc371057a0a6227ac06309e913de1198162852309ec14843d78532019e03383d709ed26e61bc8396898b0e5c1a9814507c60612259c4c5096526de1d083b4936b0d141a3801c83c7103c10f41df83be078c10f49b3880626b208dc0e1023526c61d183d2935f076c08d49ad87460fc24d5c495094126a60a2821e934f05bc08349a584f20dd414d49a382e2041a4afc05112bd143e281848489230d741cd43d78a1e12421afc00301350286154835f0729027617782e904ca115a007c0a1001e02721eac3d706720f5225ec50d097926861b680fe83cf09840f3406b80d6026a4a7c365129d03ae06d802902aa03aa08ec3850239135e28884d6933f10cc21881e505c10b461688412933b038c09f801c89eb010427a499b86ea0a6613c8298933303841c18352932f0fd423f44ab80aa12ac28a8480898f143c26344c58a26131227ac2790532015427a851308fd265609e817e93270ddc1cb428784ee0a1a4c8c51309e9263e06d80ea931b05fc1f8498b883a112222cc32b04d611624c4c43d064e10b422b498788aa076c0c349858156093c04680c4930702ac1298063018d260620c841506a5112e21e825f064a115c1bf82370622112c1d1808692ff0c944bec43d04be1162239c3190895021e21d8449089610341b183528107020c003808688e30004239847092f709a422d497986c204ac1cc497784ca11524bac1a9043d116e21e845a92e709ec06f8035003925c609e8162900f201c402830492df0db401a828e89e3140c278496d8a2a12aa4b5c40d086912c6153837b053d11de23b84b0853f09f414f495f84fa257a4b4c31f0d8d259e12d827488f311e42524965887a11624b1c3a307dd258621e811d07060e1422d495f870e0a7a03dc06b013101de03d80770039257609e818492b70c4c16c42a184fa0a824acc0e1070e04724abc4ef091b143c24645078a1e141a27fc43b089513b628a84ec88f311e427f495586320aea4a9c4cd0a22125a22ac43d08a925460748918929f0e8c1e8439f827a06021cec39d066e0e7a4a6c33706720fba285c4790a15252e07180e5043d252609e8168928f139c24ac51909292516076823902c5132e28c84ca928709fc1408304928306d449fc13d0472087a261c0a9061a02e21fac51309650fce1f9834107e911f623e84c2897f143425f493d859e0b6a49dc4e5093f148424f49398a46129e28284a68a3f148428f49378472059223dc47b0935) (q (ReplayFast.packedGroup 6 0x11c13680ad015e0b3406c4047815a0be4109804712ca18b2030c20d043605a4049848700be167c00f87d10f4e0d5c093898f09520fd403084f10fa600fc4d144f18fc204b43ec4061841a086c0b487c90cd1017e2cf88410f82017c06d87e7003e0c0c05682f1015e049c07585530cd2180431d84af00c2207401982bb112a11d615a866c80c31f9c402805700c201c423a405f8fce047c07584ad091a017c01987c1014e207202fc7e7003e0c0c17880af0576225415a869d0c7e0c0c17c82f105fe017402f8806890f024c106821b02d20c0c05880ad05e202cc4b980310576121c44a87e70f82207415a81530c0e13c407980730d4513c6336812510b622b425ac37d0231121e1788303016602c44b982bb012600c4106821b02d212d427887db0f4e1f341aa84870fa604641be87e0890f049424344f182a613c415a869d0b061a7417c821302320e1422d86c307be1af2278c1530f6a13c4427811906fa223a278c171024a19a225ac3fb016602c44b9801f023e12d40a984f10f6a142442784b382e20dcc01f819b0966041a284c0b3016225cc50544f1856a0d54271c4e30a1213c414344b5823e00c405980b112e61f6c3d387cd06aa121c2b687d2890f05c41b9803f020e12d427689d88127083410d8169060602c410982f10166024c2b980df01ce25cc2ba8487003a0aec29f852902a628243f387d303020fec0b887e10b3a0e4c2c7452985e20c0c15d821b015a084c3f288b71426060442c81710b220164294453f841a086c0b48573090e024c109853f116e15e40c2856a8af305cc401453f841a086c0b482f1060602cc058857312e60aec06f801d090e039c04982131412060429f45738126083410d8169042615cc2bc81850b3e02c4059856b0ff614fc45b883f02e22164070801d068a046408f8a0c8a7f15ac05880b30b06038400e827b0a7d1fee2b587e70f9305cc3e4459f8b3e281c3f245798ae6024c106821b02d20c0c058821305e202cc15d827b003a03840c085830ad6167c2bc87e48b3f053c0a9883e8b07160c0b9816f10b5160e18182f905e20bfc3f88171100d15ce049820d043605a418180b104260bc405988710faa21cc419857302aa0aec13d801d01c20604423856b0aef05dc3fa4093841a086c0b4830301620bc405980af012621c43ea8487106605542b982bb04f6007407083470a7a211c2c1811f054a03ac43484a906ea012c1fa81070aee018c3fa4583868e0cfc4368407138915ce4198155016202cc2b982b510ce09ec00e80e1067e211c14782a90f6204cc0918550890f1f54438820d043605a405880b301be25cc2ba801d10ce047c13e82b506aa00ac434828709e61ec42438a0e8af31f4c3e487d102de05442b54575816202cc2ba40939422083410d81690b0602c4059809302a2054c3e880df003a054c05980b102a21f444b982f106060aec3e9821b042605fc3e4857902de0ecc2c845798fa6086c106821305e205fc3e4816f09fe167a2bac0fb01be0cf400e4093841a086c0b485831422024c1788303057615e22b9c0b1016615cc2ba801c8af3086c0588213016602bc0bf856b0a7e00742bb853d0ff615ca29fc0af0af215d429f87fb80c61fec15a87c88127083410d81690b0602c4059827b12e6007450a80929433286409081270f5d286641881250f59285615481330aa220f409088548127083410d8169016602c413d801d12e6160c0498a150aa204cc1a3833f143528561a3833f023e04844ef8854812702cc0588973106202cc058827b003a25cc10980930fde05bc2b54a11841a086c0b48583016202cc3f28859142a007406f833f068e20fc0a781210aa228444498a191152286e20383949433037c1548132854b0a7c15281329423083410d816910b2037c41f81210fca053c2a889e509520fd4508889f096204ca508c3750096284250ac20d043605a42c188590fca09ec13e8893113e00ac1ba804b143220fc0a783590242263c50a84a89433216413e889f00960dd413d889300560cf407d811f0f7e285e02a847f142b0fd4508c5151005160e05880b301c2007419e85830fca284441f80fb142704ac4544a11941a049c3df4a0d84f6224c1ac802b04fa227c50687be941f010402a458385e20c0c13d82bb141205442ba8a0f0fc205442c14a0f82a209ec15a888f0b07101c1ff8582941b01042554a09867a09ec50481530aea0ad441b80fb141704ac4474a098fa203ec2b6c1290fb115ae05880b30ada15ac00e4a0782a21f42221c315047a110a502c1bd01f1280e02c80ba940311041d2c3a50609024e07180e102fd02460488093003927fe16782d893f307044fc49fd828606121a1c3bf076e0d4a0ffc41708360d4a0afc343066e108a0adc15f03fe056a4d8c405136127ee121844893db0c6c4f6415d8446062c0ae49f986d603fa0c3c32708ad060e0c382110305057609d815c93ef0fa44fac26912c9277611b84fe92a30c9c4be447d844e03a40d942bf86ce03ea0bdc06302f611f415f493986c627741e941d9832e254203dc1d9009a01ea064c45112720322260c4c102f527ce1b380f88983129c26049f186d60d9c22649ef827606340ae430987660c2414249ed848613fa15bc2ad056d27ae1b189b093cf09044f349e981da04c24f3c3111185249609189249217) (ReplayFast.packedGroup 6 0x28600f80ad015e0b0c06c403d86fa04640968274803f00dc204820d05e20f54224803708120d6c1e9834108ee00dc204835b07a60d041cb8487054e00b410982f9006e10244b280b301620d6c1e9834b069a00741a0834901420bc417f801f0866144c27e82e103ba04c401880f313fe108a00fc213090e0a9c01b8409016602c41ad83d306960d3400e80a1050e00a410680ad015e0b2400f827501b1007e17f82f905be007c05880af025a04bc04d803d00aa12044b687eb113201844224487806e10241ad83d306820e5201dc03b07f7121422540a188120d6c15c83d306820282143c029005a00dc3d3835b050e1ecc0978a050f850a7e1be829e850f10241fd828688ef047c1cb43fb8f6604b44d787c6850f1eb40a787c10436084c3d7818102e20ff4350402d806e101414383fb0059009601280210fa10fee1ad89b106ee0b041ca4061824e2792016c037050e024c01487e10f76223c0108061005a20f41ebc9e5095e0e8628789cf0ffd00b63dd802d00761ffa016c36713620acc0308093111e015424084ed11620a8c0168818854700c44fc42a183fe1122030c3a3023e04940938855107a21fc070838306ce15d4030800b06a50a1e01b8029043608340b1828705460a8408f812510aa21fc1c189d5014a20aa150c3a3080a0d9c05980b112e6037c10d8213116a0dfc15082ab06ca05fc458840d06a6156c094887e85430dfc13e82a106a610941f74365880a26b21abc37707dd0a8e1bb8037080a083410d816306ce0e5c095840507460ddc10d821313190a1e01b820d0436058c14387ba853f04ac1cb428786ee0d9c2028283872e04bc3d9409386ca024a033c057057a019a022c04507ad024e15c89b080bf0e8c4cc405b86ca016a014c02910d9016e15c828e80531f5405980b100b600a400e827b10ce00ac13e88690696017c01b835b04360834204809302c620cc1e9835905660a1c275899110c20e5c0968503108d024e1cb812f10c100a63ea80df106600a4106821b02c60d3402d805f006e0d6c049829f07260f4c15980df10660aa4153886710d20d6414184eb050d0a7e1ad828988120e52049c0930f610a0e070884700960dd406dc9910535024e3ea80df10660384423820d0436058c02d805f006e02b409185510a4a024c02c82c10ab9017e05880b31369016e01b835b0faa086c106805f023e1ec420480db033a0d041e981630062016a0cec4090ca5036e204835b01b60b041cc40db86ee0df41bd8873108e21a401f87f500ae05dc4de407b90ee103443c405f80f6219c3d8801f0faa017c018883306b2036c075c48109da0a2206dc9cf0fe9024e1ad804788120e6201bc093008e00dc433807b8f6200cc02d4037808e1f544388093006e0554419803100bf1ec402dc0a7101900de178830305060aec02387d510e20ad4049820d043605a401b803110c221dc40681bd09e21a8a01bc283008e1f544388093003e20cc3d8803710c20ad40578355050e13cc23b80eb0246211c03d80a51049011e02387bf008e024c02f88930fca036c41f803100b5036e09389e5095e143c4e7880280e3016c3df405f8f7e00cc02dc0a71035011e023805b0f4e017c15a87b507f61eea02fc05b008e024c106821b02d21e9c06d8153003e067402f8071095a12343d4828d80ae01720cec30305e20a0c15d86b281b7016c3d3830305e2067414182b50576036a0cec7b505521eea06dc09300b6083410d81690f4e054c3d483b50f6a0a3435f407181ce03ac08f8a1907061eec24887c280b7016c3f0805b00e212c43ee407180b6011c04987e106ee036c00f804100aa1204276896d033a1f441ab8070833b02c4059897300621f6c3e6835513b1036e3f080930012002c106821b02d2084c08f8125024e1f4c3e8819d02320d8425940718b3e263c3e8405b808e024c1d0829f0ffe010413c8153003e015c1da888f006a00cc41e881901b6049c07584a9095a0004246807100b50a7e44d8381053e0a8c3ff83b5111d11d64cb89ce87430e840938357134a12bc2878093003e12c425589cf00821ff21fdc37713ad0e8602381530126083410d8169060602c417880b307420fec23a8973006203cc09782bb090e1312278c0ad00e6181a262c0ad0c0e1a8c0398812890f0ad443d4475803e20c401f811f08ea0ddc20380a1106e0d544df828688eb0ddc15a89d7106d0fee1d08153008e083410d816908ea28641fd447582a6011c106821b02d20c0c05882f1016625cc1b082bb08ea28142268487024a217a243c66d0ce60eb4203867088eb054c425887b024a11d21fdc40707fe19c21d0c3fb02560e821fdc04706ee024c004800b041a086c0b482130232121c1b083fb09670d242624487906a26bc42243fb801602c4059897306c2266403087f910f60ed615a883880c3086417f89af00c1067610c82ff0fa21f843ec836106fa26bc1a98061940a104a02fc7b5006a1eb2023c21b04260614049820d043605a4243859f00be0fec02387ad00c206742598830833b121c0238061041a086c0b4809300be167c0ce883d074304b441a419d8cd205cc3f74061823e286408c837d1079011e2438047023e2864093811906fa1eea023c061041a086c0b48093090e017c1d0859f07f60d5c07584ad0a0e0ed4263819d0566167c106821b02d2))) (q (q (ReplayFast.packedGroup 6 0x15406d847e80f70a54047858313c50176000805300ba00b41ad808b0812016c433802710d2010417c82ff003e015423f807b10f226441bc8503072e211c087804d05c210d202dc2a900b501763fa821304fa014c06e821b02fe211c01f802d06f6022c00087d5136e26cc43940538006007a028c375097500b6016889b003e00e4045886d0fc21ffc010805508fe0fd4028882b009a21541ba844a80a3000443687ff0fc2007c03388ad00a200b40448053070601740b6836480bb00040018067115a0e0c1d1803906ce0044009805d029203ec20280a182160fc202ec0010746015c010808b041a0bc402a84810906122c263805d03360acc45a83f9010e0f3a028c02d003e00e4045802500aa11fc4c8889b10da20f43f084ab06620a6a016c01f00a200b4109821b02fe022c000809310aa22b4012801f0072121401bc373134615dc083402d8426007c10d805102fe00e40018001006e04d4049886d01161ffc016847f07ea21544e388ac805b01544e7802c806f21b400f800300020d9c07d80fd0426086c028817f0116028c2c180370d0203ac0778683077a028414e867c81df022c33f80d708d619d2050c0110026000410682f1014103ae161867e8147084c00f821b00a205fc000809387460e0420283f08117000401dc11f011600cc0498367003e000c43f80fd037600ec0268819014620aa049c86d024e20f2045c08b023e0d6c20489b88117022c08f8033003e013402787270126007c01c808f024a1f543fa817700ae26f4434408f825a211a045c11f0066007c04588250f9e0494411872700a220bc41480670fd9022e17882ff0116047c019808f06fa03ac1ad801f000603f40de8219042607b417c837b05c6083405784490a320d041ad838905820f3a075c84b024a2182047c11f0339022e038811f06fa0672038ca19108e20cc09187b0808b0af40224065822a07b2017c37f07e100063df8065112601c441f8359005e03ac000889f008201944498071107e00bc02a812710e1000600082a7115101c645480711396220a032c001055222a2000c0651126007c01c80030436083405780ef0f7e0004028804d1006227c416827910e205a43f28021139e015c240847f132203cc087808f0a8e192c045847081e719ac13b859e811f09e401c810f0216023c238833509ea1622047c08f0db2018c14b4001900621643df80ef003e0004416804f113e0dd443887e508ea112a000c8590f7e03bc00f803910e21f940b78021139e015c000847e81df1efc454801f0006047c10d820d10e205a4093899f107d019600f887101de01343df882d01e6049c454883f00ca220a079c01f01de1efc01388711006014444f803900aa120423f896d13220a6445b80f3066222a42038979107e167c4c740f3803e03bc028889f0f7e009c01c805508fe26440268987105903be438801f007221643df8027024a03cc077889e81e721c442c87bf024a009c00f8039009e200c416816f00aa11fc00080570fc903be1ba8a1681bb02c405980e100a20072032c9cb0146206a000c0dd091e0fd4083810500ca0ccc0478000814f119434d409390e6049442d403b90aa04944364037841a086c0b48213003e01440bf84050b060b3433f40338f521ec400f80330f6e01443d7816f0426086c0bf87a7041a00dc0b487bf02a600ec1ff86a080770b3434f40378f760d6c01987b706f60a9c1444033803e00dc3d7804d05f20bfc14a82e10f4e1ec410d820d015e00cc0b681730f8200ec0b487bf02a6190403186c480770e0c1b24033803e00dc3d7804d0f560be417f829505c200cc089803b0f4e1ec410d820d015e05a43df81530d560234320403b8436084c0c2801f021601343d387b10072000c053803b029e0afc3d6403b81260be417f829505c21ad401d89bb0555029e10d8213030a10141d1801f022e042c3d380390022000c009820d05e205240b1836701fa00ec050c2a1079d00ee15982b90f6a00ac1468489091a26442778511053500ce00f804d05f20bfc14a82e100661f0415e86ec80671eec1c1801f009a0be417f829505c21e9c3d880330dc500de3d8801f0006040401b811f14321eec3d9836101fa06f43e14037803e1ec41ba80390a2a12e4270829a80670aa420387b5135a0ed43df402d816202b40118025139a1f32014c841110a272c40e401f805200b400f87e1115a1eec01b803b00662154092803f13460e8425c403384fa02c405980e1003a00cc018888f107a049c1eb403b803e1eec0538818806f007c44d801f005a22b401487e100ce1ffa00fc037043608341ad8409003e058c01d828306f21f1a01dc029043600b41098185016602c4106801f02c625cc01e803708120c0c17c82f105fe02841b7837d06f60de42c1812d01de116c092803b0d0a1a0433c83db100d0286014821b005a084c0c280b30162083400f816312e6037c01b840906b60bc417f80a101de04642c180f3003a00c416c812d024a19ea096c7d310b6214403387f081e7160c2ab8593024a216c42882bd0fe103be01680290436084c0c280b30162083400f816301be03bc095801d0b06163c164859a8143037c05880b304fa0a9c00e80ef073100f601080270fb5007e016821b04260614050802d005200f42c1801e807b0834109803c803f007c16082c30dc9) (ReplayFast.packedGroup 6 0x1522bcc03f00ab049402a44e3856a00ac27144fd89fa1c622bbc0e9122d15ce12f85728aeb034c0404573846209d22b6c237088d15ae187893c8ab70bfc4d580c48aaf08dc143455384d21152157c3bb055d11e6031847881bb051406e421b843600041d5820d02d1014611580508a5314a425040bb845602ea1c3c38706a5113611e844c8a8f037c2a3423b8636113203ec23b00f90c0e181892c8a8f038c0b2436584720d9229fc23d03fe1132181c303119d148606f8520851f0a3c0048352820b08e40824529892a02ea290c0e10261146621e81a10a41104e48e89290246233a109c49f1309066e4a5819b043d027e2098212801b003404f40c384a602ac0614515869e0cf4211445b84d6116a029c0590762014a289c0d30c2501b6057806d01950b8603089eb13d9013602682e08a2303a40cb88ee89770bc425d808a8a1b0c544c0844883971324114817580e606c2061c49f09a6136c06181750395075610f81d502fd13ae2418736881f13ac20742a7849e0a9a285c3f112f9069e1b5842080db01b410f4015802a069c4e841e183ba07da036c1e100d9116e057843d1296116a036c06d082206aa284c0a9015617fa283c0bf13a6058a281c0730c5d13f634b80e90d9d13ee3be89f300ba0bee36a82fa89eb1df44f98446829b05340d744f385420a9e25184d7054d122612782570e7911be09d822708dd0a9e0cf82a6875b0b9c4c2419d833a1e1436883b10f41067624483ad0339122624486ce881f103c07744f18482087a078c0f102cd13be0b183a306ce0f3a14bc26b087a02bc4a584ff077a0a5a276c073045202a425681af05ca12c224dc19f093512b61148073095a0282275c34f003606aa270c4650e0100e61208038898f0f0c22244c588ca1c72261c46d0e311306206843289770eac4ee44b3862a1e5214fc265053d0e8612c81f304e90dee1bd835284c7119431c422d84c60e82029c9ef045a014a258c4cd09b90a7638c84630e39012e12b832104b604240f9804b094e148c13a820b053a0602025c1f304ae0c840628089009600f2257c9830d8d012e10b804a8297052c1024035806a262a256c497099a06ba09cc13909b512ae15089ab012503be1f580ee8953119439e448f88c617b2245c32104ae031217dc31305760bec16e448987661e0a243c24704dd121628584a489070234330434986920d0421a428b859e0a2c4ad448193ea11541938477870a10d20aac92f122e055446e40fb8386104c07d43d186ce0f4223ac10d030511c622089a888d70b3c189828b05ad0a26118896684ef0a2413b875688b70c6423983bb052d104e0e1836b038d0e6609d8398880f118c333440588c61b4a1fec96f0f350f5e472815511c50ca619480ca86e30a541b843a186520254065439f849a095439e439987ba04b20abc22d02ad0e2612f827486fb0ba416c437585fa0bbc16c429588ca0a521b9c919124a23321b8c3590ea90d9610b81b7836e059214bc43b13c21164195837f052d070611c81c1017d0d662318758866b10ec11c80f302ca0bc40de844c86670d141a583ee866308e420d83cb088d0c5e33384630cc50c261e2840a8607049449442ff845e130a17cc32713e90b8e1d180f2857f07d413a42b989a6124a0b6c26902d90a9e04681cc80fb0c5c03e42a186422612144c46905110a7e216845a853b0f64228416d87da0fac0b6429b88da198a14cc3c513d90a5e4a18086852b11b43d1428988da1e82143c3c308e50a0e09e827984d20fa40c241d38882050410f417982f2080c0e9427788ce1d520aec15d045b12f424c4219809a0462109c41f038d007603a80790039080618f898483cf0e8c0b241d189ca127c0e7c9830f1906ee10b820b0436042a0dac1a50825068e2f585ed06a506761d786c08337068c00e416d847224fc4a581a506a504b64c18253098103ae21580ea822f09a421e842b084e042e4a5883b043d041e12482470db5041610f894b02820d4a079c23901e5027e00a809e820304f411c80011282058a07ac0f502cd03ce0b281b5043d01f603e80be81df0fb41a940eb884e0d4a06ec3eb055d036e0208646818f050c01e40b3827a0592051c3e307ce0d4a050c2291181010e0218514812708ac029408f86d6281203dc22d061101a601a827680c30c6c4fd405d806a266a02dc26907da04341cf40538616280a028c30b128e280a027c50502c5012e08481e680830fa422c403d84c21b2201cc3cd08e500de13483e908a900ce18f845708a609141ec8479018d00b6135850c80530d8c02f402583a208040e74001800200ca011c04b00a1000602e8053000200b4045821b0162084c0598409007a008c13e80dd054e05fc04985830b161b9c00e8039009e084c10d817f0b0616242c68055090211fc1fa848f07fa0c0c17c82f105fe1f9c42d880713b620ba011c2f900460bc418182ff000200b4029805b11161f7402e803d0116007c01c8055090225b403084fb08fe0fd4204835b0082228c01b829f10a1008e01680290042008c01287cd13961f6201ec05b007900a6000802d005201061bb83a30806086c109898d0e4e0ddc20183a30142007a014c0410116015423f83f50902007c13c805d005a0c0c17c82f105fe01ec026808f06620cd41b887e7100e20bc255805708e201a4014408f8082)) (q (ReplayFast.packedGroup 6 0x17b40698012801717b4005801388da170a005c34f067a0d141a5800b034600ac23185f50bce0c9c285400b808e02d400d800b00fe004a022c2cb0b99004e02b80450056011c2d680130b66067c04f401382e60d1419e8013001607cc2b180fd0232046c47d88f7024223ca08dc33d069e108421180fb862a02ce1e289dc813f011c2d6822902e606c4266851b09a211ec02385ad02e6027c17f80a10be20c1c4ee409f80ae011c2d6822907560f142f8830d0509015e022802b0b36011c2d68229016a02a40b9833d0036002c2c080ff0276015c0f9807f0b66067c126809f0362132426884db08f60b94407814f0179027e40584b1035d015e19e800b01fe16042cd85ad02e6006c2b180e9031201fc4774045808a17c411b804700ae027c1e2844713ba0c5428a409f8056166c02380b502e60d2c1a2833d0036002c1a781a30bb60fc41ee807f1201015e02285f1046e00ac2cd858100ae0d3c19e83450696068c0c682750bb609741cc854a80af00ac2cd813b008a17c411b80470b5a08a40548557071209d42eb85f5048a09640498439093616ca022c5db0056166c0b982ff0926127c4c180448057027c2fa802b12de179a015c0b5008e015c067801b00260264015409f813e11742f8409f889e10e412d80470b5a08a405a80a902e60d1400d834f087608dc04f8563074216cc0d5843300ae067c1288821043e04e40e5409f846e011c2d680b502e60cf400d800b023e03f424785570bae027c2c080e900b201fc469409f878a02ca02bc01b001601fa023c23100ae158c0fa8967013e17d402b856303ea08c405a81730036004c005859b008e0e842d980cf0a960264190808d0ab617c4221808111d9027e02b80670ac5015e0bb80b50036002c040805703de033c1a2811f0026046c2d981730036152c04c808d11d223ac09288bc80af047c0b9801b0026015c2d980cf0a96026404688ec80af05cc409827b11fa205c118833d00160d3c0d0825900ae270404f81c301f6058409788d511fe0ad42eb417782ee110c2f8417782e60bfc249849f0462033c22e854b0bea0e242ed81ef063e26142d9417380de06f42b181a70a66177c03985ad02ee05cc2e1417782ee17c411881f504ea097c22e85f482e714cc03981730b59069e03780bf034d085623681a2837b047c1a2833d04fa09ec0de85cc817f0c6c12180be83af0c6c05f41c783de25820d3c5f101a6069a0b9c06f0bbe05dc0b941bd85560b2c1cb41a788d2170a0bbc27b0502107418a82dc82e711a42f84135820624aa097c27f04f60f344aa4057834207bc0e3404380ae0b1c021405780ae0d1419e82c90729015e13e827b0556010e02180d70b6d010e009801f065e015c021843b0ba211842e7412b84b62652015c27d04f6177c01585e682530c9c18240698466259a033c1f50ae5015e13f8281065e0cb41824055827a08cc0b2404784a60116067854a808710f41928942807f075c4e14035866e0d041e9402b859e0df4464402389fe27b418880d88043008c0108035007e06f4015850500d22202015c021007e008c01a81bd005500fe011802106da0bbc17e803f00860b6c14882c1052500fe09a802080570aa44404027816a0362010c021005600fc01388a6807f008443e402b825200fc457889100560d5443784e30fc500fe220843d0702011416583ee80570084023888d11421f7c015889d10d60d9c09784090f7200fc42982c112f100fe220843d024a00fc2bc847f07ea268c1ab88a4808f110421f80df04fa04a444888ab06ce1f8c02a835310de00ac42b836f070222bc0b887bd024a00fc4d38578808b257c1c64021804222cc1b581a6808700c44e4402186c200841658023034e0e5c1bc88ba8043008c1b0812b042a08740c280210fae1fa43e58173057a1b82010c02306c204ac10a821d030a0aec2208301087e083c17b82ef05fa037c0108169133e002c0018353096a0dbc0228875100e225c1da88b88043008401183610256085410e818508820c0417b82ef08760bf4204812f008e0f444bc82b306de0524022887510ba201c0928042808b019c42487f700ae05dc022406780ce1fcc09281710ced0aee3e28361034f008c21f843b13a60dd420f412f888210ec20483ce82570ddc4ef4069873a008c18082ef025601a420482ba8257087410783c68253037c1b0833280ab110421f827d070d008e011812b02522202013c43f087606f40d34023804604bc43787bd10ae009c25b836f00aa12e4225880080ab00fc02a402787b6008c09787bd10ae00fc437811f0882087410a843d1122009c0bf880107ee0dbc1fd43db804604bc3de811f10ae00fc43788af134612e402ac50f00aa1f8a1c6c441043a085421e838102fe0fda1bdc74708ce1d22199c441087e09f41bd4135896e22041bc8888804704d42c1887d109a047c10e8215087a037c1b0886506660e2c1c683770302221c0b880230dd20f6c373433390ca213408f8441043a10fc10a843d06a60ccc0c0888702e2008c2d1858f07b60e4c2ce4333887610f419983930b9e11742e84333887a0cca2c1c441087e037c13e888106c20dea25bc441087e037c13d836d06a5008e0b88022891b092c110819f04de030c272439980c60e620b6c43d02d90a3611c893f03a60fc2021c043051a123425b40558042) (ReplayFast.packedGroup 6 0xa5a0ddc21d03750abe193897b055e0aea199c3270576115a197c327064708dc12f82bd857a25f2112c24104490c4e07180e5087a097c10f4305887613c2180c269043d049e11f81628243038406f80430242049c463427188c61722112c3c50a8d05c607080e302e1075e0fd8412839306fc0fb41c388da15920dcc4650a71069e232846d0bf105fe112830b017104d609a85a482e309a40b841358b5604c6166825c8137038c06f81628103119423485fa8003000406a80810a42032419f8351013610840fb830504ca026604c85c08137000406a80c90b82000406a81ab0a4202040dc8001037e075a03dc18b04dd0006040852101920cfc1a88001084207c404d80c101b204c42b885c7026a01ec16185b8826b16bc28b849f130a0c7c2dd4131867e0d4420f81a70841026e04d83010a89026e09a80d1035500060bf81c90a92070c290800103e209c40e4817f019215f412580190022026c06c831304ca0984098818b04de139424f89830bb10c4e1a380e106a203940f68431064a25942368313031617a41f485968627092c06f826f09ce125429785a90bd2014403983e90baa02dc2cb85d90786018c1eb4001838605fc0408521019207dc0dc841d0192000406c41c9838605fc04085210192036400581f103721074000c1c900461194236843b075600044a58313059a14d2189c57b0626165413485e48627062c0eec0510bc20a1c2e941c382fe032406c82c90b69002e19f800900320d44211807f001505fe06480d10b8202bc0408521019205fc0e1826b065606e422b81f703ba032a0bfc0d1013311942f9408181320204066831300120064068817f0afe16ac298807f0b3201cc0c588fa8627020404c80d10bba110c0d542a58632131a0e4c24b048e150a0b8c3e90301020604080d5013201840d540818132032406c81710102069e234846d08860b342fb40818012006407280df0102072411e84690bc505c6004801900fe069c0b8857b01be23ec479814f11ad069e00c800900fe032406c856b0592172a04cc5210192002400c83010b82035404c81f100fe0c4c2de40998022006404c85bd068e038400880df061e16fc0d38323054a2322189c56b0b7d0c0606885c082ff0384071826702fd09c611082230add0976234846d0bed07162348536838710f4135894a835711a42f741718626169a09ac4690a9904c623285a081930c04138813104b6096412f825d068e004400c8351086603242c2854f0b4204d404c80e1126607d41978568826b06242b481f50a4103261a8813104be09641a38433060209c412d825d048a03840088019026a07d404c81c303560c840e28555011a24340b781710191071607080df011a241c090890c838707140e1432f8206023448441c581c2249c4888103011a15020e1c53b011a244209ac3510262097c12c8347086624cc06f8131040e09c407281c3038a0d4412f8259068e10cc180825b01c21484199832f026a1542199c0e101be1554495812112410cbe004801903120cbc20e8574860304c412c834084e304c4138813104ba0ccc12d854104b2097c1a1834706a2034c219830111cd0d0e12c825f04e20d1c49884c112650cce098825906660d0606b85b08667006412c801104ba02641a8825f068e10cc046827112250c0600c800900fe038406f816f11ea0c0448a814f11b504c606b8131087a0ccc19ec45d0be50cce09880d7087617ba197c45d0acd04c6071801101ca04c411b801f043d04c6098832f067e0384071835101ca037c10f827500e2035c2b081f508420064056800900fe037c43b881f10860544180432f800204c44a54235923e24bc0a788de826308c4098832f04e608d411880e101be0ccc02181239196048c491433381c2037c0218019001201fc07080e90242049c18088be865f035c2d5413181c2037c098832d81ae1582098c27302610c4e039852c80170c3c1a68347067e0d4416782d905860b240054305815a10ec121894a860315bc039852685fb11942b4856105ef0c944fb42f586420c7c3c842ef88ca16120e6c19f03990bb61db82ed12ca0ba417a84ff04160ea2176c207042213fc17683a885bb03ac4bb418588520ad202fc18500be05fa155c2ab09250abe0a282ae85af035439c42bd8526115a15dc429084a071a0bbc13d12ba05fc4a4817702c50ad619384528557127c4c142a9864a0c4422b896505270dfc27f83a3010d0a3e1d18381038d002e005828e820b002c0824291801614fa0cdc00b03350a06005850c803b002c00e40ef801603ba0b6c00b02d9042e005810a8377002c0dd40eb801603aa08bc00b022d017e005805e8053002c01440a38016028a048c00b012109fe005834283ff002c0ff4077801601da13ec00b133909ee00589808397002c21b40878016021a0e3c00b06a506f623784e6835714ec2a081890a79069e16782d68347085c10581c282b703a40ad417780160d9c02f4007800e0d7a08dc25f023505ce48f88d1024e24ba096c25f08a9049610e812c8087245448b81251189002e021800a82c308c40e3412f92d6115a096c02102c9014e1158052823708dc13a411984160e2204fc31305b9015e4c182ad08f1011e1e189ec808b09041e2844680570904461400b808a002a00dc0e9032a245a009c13b00c604b2005c00b0a66)))) (q (q (q (ReplayFast.packedGroup 6 0x5606f83e5002a022c038820d010a051a125c11b046e04d44fb803705d207e411f8012848b04d41f489f704960ba41df82d7081507c609a80b3078a01140f3c09d001a020208cc3e904f213e408c41a3827606240ac4167826a092c1df84fe801b0dac0b34005801a00b2001c0050006079a0c6c045026a278422c837f0085043e121803d047e051404540c7818e063200ec1f101da25140d1813f003a043c4f4415b832e056a0c6c18d00c108fe1f38474837306e4122810d888606e408a810d03f1049611f8124848b0f9c0c141ab863627b401a81ec828710ec056824304c2068410f81430226079a01dc243017e00ec1f383e3011500ee130818313fa044c01d418d8076106420a811302f701fc0c1414184d20c9c4fa8457084a0fb409e8241048a05a2092c13d0521040619a83ab020100fe09e897104360a44010803e81e7063409d8253055a0f740bd4097864e097c22b8429084a03941788097048a0504079402f864e097c22b8429084a0394178897d12de03ac11b8245005e15b2026c32704be25f4092896f01ca046c1f281ab06d60d7417581b503f2013409940f1864e03c44be418781d223ba078c12504660f041c480f103f100be01782a7030e03b419c4175845205d212ec24104b906d609a823d03da010c1758447077e01c405181b484e301cc2ad41ed847a010c22441d3827e050415840978662028a03cc0ad04ca10b4193829f087a068428c807900ea0a3413e8383012e07b20dbc9e1084a10a422c826b015e0904138821d048a111c0178315074e0ce40db81d284e309ac09a8271008a0dac07142a9847a106c223427184e2059a0f3c01d017d03fe07f8031017d025604a802c830f061c1f84009887627b418d8008824b0f840f3400980120912079c125046603cc13a42a784660fcc21e825f04ea00bc0fc814105c5079e12f80e2830f05040f3402f87e600bc0c342a589fe111c18a815e825310f4094429393a6059a026c32709d22564026429182d20d9c0b1428f826a028c00583e5056905d60cf817480670ab4031803281230c640484281810e038213fc43d027a0c0213dc3bd067208ea138c26b07720f0407141ed834207b2042c005010a02fa12ec3c5129100fe01f820d00fe0602125c081006d09161e583bd001508960ef841108ed085619d89a08163040c058420d887e25d2103c30d014107fe18f878a83c70c7c0eb41dd848202620ebc3dd00ad072e153898481930dfc21d802f051a06841a4409b8136032416f41c7864e081c10689651402038a0e2c327059e0c5421d844509fe1064103820d01c60e944b241b9846e022a0d5c3bf0ad9069e18a80190889066e0f7828882e30c54224844504120f241dd808101be0b44043416f85a606d209ac3e105d901b603689e0826327b403083b70032048e1f2818481d70c54075412182060092082c0a105720732000c25f046e0c6400040ef81a21962000c001057903ae000832281cb000419740e380020cca070c001055d037e00082dc8193000414740a380020aea04dc0010525026600082a881230004148408b80020a0200ec0010039021e00080ee81030004075407f8002028a03bc001012101c6000827e808700040ff403b800201da00cc00104f5005e00081ca80270004043400b8002071a004c1e308910006009826d0012002c000811f068e0cfc07080e301be0e5c20981fd03f6069c11e80710a31004e00980e101be000403880090246171408f80e303ae00640fe82390a3209c2009c0090002047c1a3833f01c2037c1cb841280230f7c00940098002010c00582250032038406f800100e2032408f80e303fa07ec11e851905de0024005843b044a0324000811f03fa08f4071801101c2037c0388017033609140fd8519088600641fc8195013203540ee81b880330004064800b023e010c0fe84430b79002e00580c9046600042a383ab01160c4c0b780d70017002c00c8001023e0d1c19f80e306a2039406f8081087a04840d5817103f607f413281310b0e06242b8893700760412005c00101c2037c00584128033000407080df06e6002e000811f068e0cfc16381208003048c00c800b000201fc112821480ff048400cc0190016026c000401981ae0cfc1a8824b084204d409885a501aa002400c81c500fe01cc47d424b8016038c4a28000826b048c09a416f867a17ba09ac00b000204d404dc241013504d60058001067e0d440908081035605c409880d5049608e409a84210a56161c0708009003201fc03988f702de2382125c00b01360002005c00b01a215820e1c07311f1002e005832d0ab1002e29d824b04ba0d2c292856103860bf411285550aa2062c028855d050e0a9411e800b0abd0d2e06a856084bb0cb42ac81310ac1048e07180df09ee0322040c1230102171a10ac5c1069a0d1c19f83510429057602c815d012507160e2852a83af047c1a3833f01c2037c1cb81d6835709742e284670b8d048e040845d0b9104860d585c08087038406f80430242048a11dc24304750b5e1ae835b08890b1e1cd82c7072d05de120843b04c204f410d897502ed06a613082170352017a107c18d073106ee10881ba83ab0b5c30c4125841e04920bcc26103a902c61268178802b02c400a434581ca103a1a1c23f0a0d0d061348480852f093c279421d8482) (ReplayFast.packedGroup 6 0x1c6436780dd0f4608dc21d80d3019e18d4331807304ae0c843ca879b062a042c37a8275097611244ee8363082a11f4264849f018a02240bc81a900ca06ea085c18904dd039604280010eaa1c6406e87a301ca1ce4081c29701e7033c33140e5810a00043aa82370741037600080850eaa1e6c25980e48003021400080dd019e1ac2070c6ef02061a4206ec001019e037206fc22d0ea5037604280dd05821d1206ec001010a1d3406680de804f254c23e40018002009c2024065885e0192013c0270002101a013c463004e00042218798804f009c00084630e7a1c7417a81ca80a71b6c14b86d6804f009c0b08052810f024c3bf4053804e00040298463010d024634780930c05021e11b86390e3a021c3c3847307420f244f9869b032e03a40ec89b91235021e064879080a7034c013c08506b200060138001006b110c3654001804e110c32f80270122110c12f80d3006a037419389510002115c1ec842500a6021c08d82a903ea0eac070877f01921e22070c6170c56180c18f8197080212144c2405380a6038206ec027016b110c3c94091804e021405a86df01ba02443a640dd810a037406fc2ad0c390376042807d80fa1d4205ac0850ca2083c3a74035804e00d40f7811a806b009c04280350e9e194410786df012302443a94035810a194401381a104ca08f43a6874f01e6032436f810b0c39009e0428035004e1ac418c80e50d99009e01a8319010a009c05a831901ba0394330831901ca034c31982af0e6e1284265817481bb06043284027806a0c640428027016b1c040728714804f00d418c822701be009c11b89dd07420eac27a80b50c7a01cc0cb80e90366133c25e81590276197c06e8644816b0c6411b83a101ca02d403982a701ba020c288869481bf00d418c811701a608dc4ee83a107760f2430184f501be264c0ec4117810a25bc3a94035810a00d435886c10c861a94069860912d20c2c0508493093e2614356896f0d9900d601a814d022e056c11581710ef61cc418f8985036212820b8c30b01921ccc127808d0209045e08b814c82b70a7c32d414d8e1203243864117810a045c4b7823707421e041d8809300b2032424c8691097a056a08bc2ad0e9900d60428117029a00d40d5861702e218aa0d5c085022e00d40a680d303031c8c3a78171863e072a0a6c5130e01045e32880d30bfd00d6042896f029a18cc4b78265087602b412182e113da01842a9803506c624e420a8117037608940c0414d8566034c04ac1af0e99021623681ab012a11b436780850f060aac39c81710cc603340168635011205341588718829b02a41238223033e01cc0e6810509aa135c1728495099613740a680b68117091c111808a82e31e3418f879b0122072c38c40dd81ba05c41dd83c9082a021c06f409588da025439c86cf0dea088c0e88663019a18d403d84e7036209e204ac29508da0aec33180950f350aee23686cf0dea07460e8807a856308f422d41b180e6067c0d8416f8c521c24398808b80e6022c0cf816e850309b40fb82bb0e2905be0d884e681c3196c15886ea81bb03740b881a708320fb406f409181220eec1e482810146105c0b740918632113406e809108360fb407041b1899606c2159c60f041e18aa153c6f3041e1e2a05dc0a9044601cc05d426f80221e32109c4e505ce084a029c053054d021623681ab057211b439c82470d9e021433180cd0c6a024c24984d3005a02240e6827883ab110c3ca41ad83ee03fc09b41ab88ca1e8a042c29505660ae4042846d0d9e1ce438c878d063e2614250849f092a1394049807b0f3618d437a82f907d606aa085c0ad08e206aa042c29504da030401382b9035a0acc21d808504d211b431a80ad048627b4030826f0f3600d41b1841505f20d140854085835a11b436786f5010a0752157c73704021e2a0eac0ab03aa0eb415742bb8de61cdc366800f09d6209c0b642b985560a5207fc243063627c407f42ab88da0ff210bc00d013a191a0dac3c5026a00ac02282e9062a1c4402183e50369079e1558732834b00ac18a81ad008a0ce41e281e680bf085c0d2805e81b7036c38e42b787d200dc15b838503050ade09a803713ee0ba4009421f88ca1b4a106c0110c5507b6249849f095d06d6106845280e304d40d38019077e087c038416782ce1c320c6c0851305048e09181b4813b04d40f6809d08560632158c20f0ef50abe37a86cf0e3205b439c42ad81921d3a0d7c6df0297078c3a740bb8616016405d8497099a11ec0cf81af02960142153c60f0c1203cc315426f93da24e40304185831e09ba04dc09b03090a7e32180c90cb9014e14f805301921bba14fc6c703c61a7a146c2e7018906660cc81930cfd09e63ca84430e31094e35880590c39087e0408956813308f404c420d86f2102a079c31f01e506f6431816c82af01640ab809282db09240cf81bd00f5059e155809281930c2c1d880590126137c15b40b184d611644f080af066205b40db80c8802b27b41df8299063604d412180ad087a09940f681670029018e03180b0800b2784002843483db04d40f68147866e051a0c6c427010201c4154414787ca037a045c22104dd021649d807b8446092403d400d88b20f941f089e1078a01140c681a7081a0034211400588b20f8402089e104d602bc21e840d0822011410f8005028d)) (q (ReplayFast.packedGroup 6 0x27b4000827b0636090414a806102be004c4d682b5001500460008011006a013436f87010e9a1944066800d0c3a1d643a7830b01420f7c18e82550926147c228404d88ca00d40088001009a085c38e404d8022000401583150f3206940004035802225fc016c2990001006e37c87a30f22078c3c3401180220ae406f8650802b033414d4011857202543aa400b8f1607fc379879b03ae1e02002c17700030004005823d050e002c01a8011001600140b080cf08860054115877f0e6a197c18580590a520a8200ac00b000a110c069862e8023002c00084430022048c3cc4011816a002a002c00b002a119400584430022000400d8799047a116409183e50009006e0058443000202743cc401588861d42008c01101b201f400540118016000400a801108ca110c32f8799024618bc15789ab010d004600a801108ca002c000801b0886018420d841700fe1e641a0818280371be409186f28023119400580010886018420d841700220a3c03d84e5093e0abc32f401581b2005400580610836105c23280010016027437c814302f50056000800b013a1194008c0650ccd002e000800b019e005432180110d5a1a9400d804d052e1b4a00dc6cb002b006c000800b0aae033c00880d3005a013400a86130c8e1c24255871c802b005401d81750992134424f847b0542024c32d40158c72010400a404d862a27741db82370892006408d80eb07ca07e4179812d07160e14099805d05460b62016c0d30aae033c01687990e2200ec0438041892e13340ba403b852e17fa016c0d30106033c2848557049601343178483001e08ac043871108f6067c37885030276093440482048037000400580110df6155c39880cf0c9a08dc069861700e6024c2498497093e133439a831513ba11241db801908fa1a243998983047e1b6a005c0010016006c01686b101b2087c04086cc805b1b2c00dc00b0022000400d87010e22036423280c10c261bec12382230e3a036c01d86d707560f0c0c5815d02dd006e00d800b0c3a0044391802d044e00040fb875100a20104133875904a21d4c1948089039a06c426a40518c3a01cc0548723033e089c00086df0276093427680e701d21a2c02887590872136c2498057016e1d340a783c302a9014622c803b080604da00dc02d0016004400081f700e2119402880850116099c02082470f3e0ca40448091058a006a048c2e50209022e0208262810b0214045818b08ca1be404086f2810b18cc1318081826a27840e283bf0145014630b8051008212a2028c1070db6062c0288731078600ec25440718106140c40888150e6a05b43788041008f11943cc403b826a278422c837f034d00b600580d8803718e405d8786802b18e404987868017090c00580150d62000423282b70da50056005801100020334358864301561194369828102621b2a005c01101fe090c000800b019a00b415b8015048607dc06682b7008e006c39182970eb1006e00d80a6805b002c00881f701fe00b402380ab00761b7c34581890aed011e05e86508077006c0428081037a1a22016c00b00221c0434386d70c8e041c1118185005a139200ac4e10e39002e0008011002a01844f68419082a0edc005838b0359005600080ff002207dc09b83930ecd0046000843b002208dc12c83a104ea005401d866f097605e40a281b90d9500ee11b825904ea0e8421d803b0d0e12ec0bc814503721c4201dc23704b209d401d831513ba11241b183b7082a04340bd403b807603a411380d30aae140c3178087092e13340d9403b846e096413a83a10d260c544ee83b7037100560008011046e033c2ab83a109ea034c00a86a50d3e190c3608609061607b4050401581a6155c06780150dae184c32381670e1100b624f89830e1900560698557044e00b4074803b062a00544ee83ab008e01cc0d984cf09a212f423d809303461baa023c0cf0c1e18e42ff8189041900ee041807103121bc2016c2370742034c2ab80cf0cfe18f40488493093e260c3484011805a004438080470d16000401d82c50e9900ee30e86b100e6009c0494011805a0004008803b0ea100b60008011048a00b410f40718a06061a016c00100220914262804703fa00b40008011048a029c0ca801b04c61b540e1402d80020044122804701fe07f4053801b09890046016801101be036200ac135028e01c2008c02d0d62011c36f8001002a1d643458189019a1944008874e810b06540c5867e81031b5c00d867e805b1194042804703fa03740008135028e01c44f08081018e00b410c83030d25031e1c78766810b03640008015019a119404240bd8c7a006c32340858df21b4c0428666808f02f406f8001008e02f406c810f0ea102f623280470002091405e822d0f3d02f606c804708ca000412280bf018e1e6202bc61d04a60c2c05e4047808e0364072846501bd011e06680e50002040c36f865106421d3c1ef804700ae1d32081c46501cb0004072810b0eb21be4369824903160214081410b802a03644f081e10059039600080e501bb1be436987590316092400080dd0207199c066863900a20b143c340e5826a005406c89e101020e4408e802c81bb000406080d9002a1be436980858eb201960c687908003019400081d480cb019400087390e3203743d1808502061d52032c08500021d5412c80e50d2e) (ReplayFast.packedGroup 6 0x47c0a489f300921b5449a88d502a623e2003c19b00021c6c001800703ca076c00a86d101d200d200ac23312e1001e000800702561b42003c001000e1e84231803b0f39001e0cd80010e36034c31b8073004e024c16287848007035c00080150006034c31b400381ae000400a819b000e07cc01f87a100061b44014800b88c61e92001c7a10d321c6c0a4819701d2000c3cb87850016246a01fc0d7002a00de00082cb0ee10076139825b007d00560cd8007002a010c00e830d045e07cc0398207092e1274266851d08ba1a6c23e81b3050a1b4c07383ab00a9005600e8007006e00a40f9819b002a01cc020401588ce0052020c22f05fe125c2668467003213f40d9401d81ae034c00e80370073117431c401d81a60072014c13d0466086c003843d02f1001e003826104ea082c280400f804e081a003c26101a6066c0348275019e035c104823703d207ac08480890052003c00383e90072010402280e91241011638d804388ba1c72020c6d10046190c35286d312d2095c138403993e6012416589350ee21adc1d9875a800f035c067803901ee03e4003896f129900e61ea819d02e500a604486990c061a1c31e82070926127c245869b0232119c34b400f84c209d410481e9022a042403480410086066c1628275041207ac0f4823701ae033c069800f09f60b043b3400f805201ac4b78963001d00a6023896f08ae0bcc02686cd008a03a42bb8215129e00a44788197013e00e2026c71b08ce0062023c963008e011438d801908be1c72022c0e90aee05cc47883ff0089003e0b98047001e1c6c1d78018808f1b44367845f0da50116039863480870984485404182fa05aa007c00f0aed00ee4b787a48073006403986308027004c3a4845d0e9500d648280a5118900c63c182c90eb900be00087a0805700041fc80cf04ed009600086d0804700940118604804b0094015400d811a0034109848c805711b43054025859a1822011c0d70c11007623386348037000413b40198e320064068864880331c4c38c80150e06006430a830f0e2e0b3c16482c30e161c3c18f801b0e3e25bc37e898509421254049817f0d4e01bc10d82d905b604a41b481d3038e013a00dc01508ca1c0a00cc0d50e31005606b8718802711942348778802304f42778948801f08d40a8815311b1003611084868017017404789f305f5002613482390012086c13f4009847204f40b4829100bd001623581bf0515000e113830b02ae080c2564001800200e400180cf0002000c0028241088600241e2804500560d9417480f50f2626240578305019604fc03b4009800a000400180b106e1000e00280010876000c004813d0512096c0804009800a002c001800d0002002422187350cbe0bd44c284a70a46128c26b808d09121e64012845101c20f7c378400d8002110c04b8792801309040fa827504222512001c001000a000c09e80d9063601844a2834280070364001800b03f6000418d802b001a00241b880010016018400289ed063607041de83310022049c487821101c6003a001c001000a002c06c80ed017e000c4f6806100ea049c1de81c9008609f408889e8802300041e2800b011a0042005c005000205dc0b0800a801b004c0cc86f5031e1a5a005c00b001a0362009c6df0eaa0644345400d800a00041b883c5017e0074149806080170364002809d0002090405f80790016002614d8650800b00240678001001a0974002871908c61c740a08714800b004c0028009001a000412e80d3002a00c40068001027a1e1c39e830b033e006200ac617007618e2009c005001a00040a0866103fe072c39b4005800a0032008c6db002a1932006c0010012003400880fb0e22000407d801b019e1e640178013073e000407d80cf0f3210e40598307078a090401a819f004500d6183864d03ce0282009c00101a603ec06780130f31006e05982e904820f14152804501e2097c097401180220a7400680090036033c018c4630e720a5c331402f80a6191200dc00d0022002406986f90c721e1c39e839f0616033c0cf86390452199c050808d0926127c14680c2802700ec30b401180020024067802f0021003600080090482004c00683c501f6011415283a106720fdc022830905961242006c009019e004c14e8013001a1e0c2318786801b004c18b800901a6003418580a10926127c00d8463005b073c37a401b8026006a00cc001048212b407381628027000400480cf12de07c4008c00b0cc1003631486350c1e17fc0f1862a80130004006825d06e200240068269000204f4120843b01b20cac0364009801a0dc400080bf027a049c018812501fa02b4120805b04d20022006c01100261b7c3a68019005a187418587010e4600b430e8001078a067c1268241001a1d6421c802380e608a405484ad0172039c249813902c9003600083c50482003401140198022004c36f874d00321c8c30e830b0e0218740398229008202e200cc755019a052c32840138026130c26281b50001005639c873103c61cca009c00100260a6401583150032011a009c0010026005414a829b043a0c5400cc00101b206dc3c9401592fe004e00a8001017e0c6c066801103ee0904009804d052a27b403083bd05aa006420a8035064e026a026c3cb083208ea01ac6f30f36064c00784eb0e6e1bcc413848c8027))) (q (q (ReplayFast.packedGroup 5 0x1c3a280d1001a001c00c84430dfe004c00b80150e7e0c2c0508493093e193c008801d04021d0200cc00d000e1d0a00ac00d000e0b0c3a24011801a001c3a28013002e0b3416187410e8e1cfc0f180c90dba05dc357400781ae004c00b80110e0a00043b88207092e133400381750039001e003896f0ed5001e00080070ee1004600a83f90022001c00a8161003a033c32a8761063e261425184d7011a019c34680190d6e0a0c09086e48033004c00b801502c2007406786550ec20c7c4c284a1092a024c162875a802b000400a87708027034c00680d50e8900362368023001a0b343b4400d8036009c009802300520c9422182cd05861b9c06880190cae00c43b1800d006600843b64029804611941668776804f004c2328023059a0b0c373877700621d8c0c583250d72006c0ee8311048209ac27f865707960ef401980a30ed9006e01182cd00350086216801c802711b4011801305ee009c3b1831f002609a401182f700421c1c04c801a8043004c01182f7004e072c00e896f0ed9004e0098029005a11943bb875f00461d940648020805b0b3401140298586008a013c465004e03bc01140278046034401182f708da195a009c465004e1aec1368013004611944f3846d0eed009e01182f7004e11b435c402788d2008c13481dd05ee11b43ba4023800211a43b8402181aa005e31080210052009c3128621002e186c236862305ee279c3068023031600b400e861f0246184400680d10bf900b64b7861e8053119431340278c4211a4010c0d70c35007600e8721004211a43964021803a1c8439480d10c960084013872b13ce0bdc35486d9031a1c92013c01d08da1c82010c01d0e421194397401d81ae1ca200dc4690ee90056233800e802300dc007c02f001e1ce400e8663011a093c00d80110f1a0c7c1388014803b033c00dc02f08d21d52008c01900360044118802f03ea09d412f801e8023003c39c80cf0cc6093c01780d30c6a0074118802104b609d400f87950f1a0c7c06284a1092a1dbc3cd800105f20014008803101261b3a010c6970dea003c39c80cf0cc6007409084d9094e00b200ec00f0e720234079400f8002003c3d0401581a618d2007c3fd003d001e22e87728007035c0698021000600540038027003a003c01c401d803a01a2007c45d00e61a6c00786d2804f000c003819b008500860018007003f119c22e87a28007001c001842d0232119c3cd40158742082c01e40078002001c34c8003019e199402587a5085a1e72003c00101a618dc0cd871b0006047c0398007002a04ac3be80490daa240a00ac0210226076c00f80150da208cc09e81de802b) (ReplayFast.packedGroup 2 0x1cea002c00b04be08c415f800108ce1e3c015800108ce1994005825f02c21cec04680d30c6e08c413a8699063e261425284a3097e135c002800d00121bdc0c88062800b000400380c90f0a1e5c002879c80231e3c10786f680170fe4000801f001500362338024800f0034003874500220b341bd4011801a)) (q (ReplayFast.packedGroup 1 0x25bc3ce4009805600042338665000a1e3c18f871b000607cc00440038056000423386650016097c002871b0f1e0c7c13a8233004a004400180098396) (ReplayFast.packedGroup 0 0x705920b2c00783f9000209dc001846700120014005800103f2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16074 : (runProg 6 (evenMask 217) (s16074,get4 s16074 0) p16074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  intro h12 h44 h60 h64 h72 h80 h88 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u43 := (R u60 (R u44 (R u12 Z2252 12) 44) 60)
  have u42 := (R u60 (R u44 (R u12 Z2258 12) 44) 60)
  have u48 := (R u60 (R u44 (R u12 Z2261 12) 44) 60)
  have u36 := (R u60 (R u44 (R u12 Z2262 12) 44) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u64 (R u60 (R u44 Z3058 44) 60) 64)
  have u58 := (R u64 (R u60 (R u44 Z3064 44) 60) 64)
  have u52 := (R u64 (R u60 (R u44 Z3069 44) 60) 64)
  have u28 := (R u64 (R u60 (R u44 Z3071 44) 60) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s16074 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6148 u52 52) u71 71),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u29 Z1473 29),(R (R Z2863 u40 40) u52 52),Z5073⟩,⟨⟨(R Z507 u76 76),(R (R Z6512 u28 28) u52 52),(R Z507 u76 76),(R Z507 u76 76)⟩,(R u113 (R u65 Z1705 65) 113),Z3352,Z5336⟩,⟨⟨Z936,(R Z7244 u28 28),Z936,Z936⟩,(R u109 Z2325 109),Z3688,(R Z5603 u48 48)⟩,⟨(R Z1196 u88 88),(R u113 Z2613 113),(R Z4352 u48 48),(R (R Z5802 u43 43) u48 48)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6226 u59 59),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u29 Z1501 29),(R Z2994 u124 124),(R (R Z5152 u36 36) u48 48)⟩,⟨⟨(R Z563 u76 76),Z6584,(R Z563 u76 76),(R Z563 u76 76)⟩,(R Z1817 u103 103),Z3462,Z5427⟩,⟨⟨Z990,(R (R Z7520 u28 28) u59 59),Z990,Z990⟩,(R u45 Z2398 45),Z3881,(R Z5653 u36 36)⟩,⟨(R u93 Z1281 93),(R u49 Z2682 49),Z4418,(R Z5864 u48 48)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6386,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u93 Z1535 93),(R u109 (R u93 Z3151 93) 109),(R Z5216 u43 43)⟩,⟨⟨Z724,(R Z6766 u68 68),Z724,Z724⟩,(R u104 (R u72 Z2069 72) 104),Z3542,(R Z5476 u48 48)⟩,⟨(R u93 Z1077 93),(R u113 Z2511 113),Z4198,(R (R Z5709 u36 36) u103 103)⟩,⟨Z1353,Z2773,(R Z4534 u48 48),(R Z6014 u68 68)⟩⟩,⟨⟨⟨Z317,(R (R Z6450 u28 28) u88 88),Z317,Z317⟩,(R u93 Z1590 93),(R u64 Z3268 64),(R (R Z5298 u43 43) u48 48)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7050 u58 58) u71 71),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z2237 u108 108),Z3595,(R (R Z5543 u36 36) u103 103)⟩,⟨Z1128,(R u113 Z2552 113),(R Z4294 u48 48),(R (R (R Z5763 u36 36) u48 48) u103 103)⟩,⟨Z1402,Z2815,(R Z4658 u42 42),(R (R Z6078 u52 52) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6171,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u93 Z1485 93),(R u104 Z2878 104),(R Z5097 u48 48)⟩,⟨⟨Z512,(R (R Z6528 u28 28) u59 59),Z512,Z512⟩,(R (R Z1736 u36 36) u42 42),Z3372,(R Z5358 u48 48)⟩,⟨⟨Z967,(R Z7320 u88 88),Z967,Z967⟩,(R u45 Z2337 45),Z3816,(R Z5620 u48 48)⟩,⟨Z1202,Z2660,(R Z4381 u36 36),(R (R (R Z5818 u42 42) u48 48) u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6258,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u29 Z1506 29),Z3042,(R Z5160 u48 48)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z6654 u52 52),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u104 Z1856 104),Z3488,(R Z5444 u36 36)⟩,⟨⟨Z1017,(R (R Z7582 u28 28) u52 52),Z1017,Z1017⟩,(R u109 Z2421 109),Z4136,(R (R Z5667 u36 36) u48 48)⟩,⟨(R u93 Z1293 93),Z2731,(R Z4446 u43 43),(R (R Z5958 u68 68) u71 71)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6404 u88 88),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u29 Z1555 29),(R Z3207 u128 128),Z5243⟩,⟨⟨Z750,(R Z6809 u68 68),Z750,Z750⟩,(R u104 (R u72 Z2074 72) 104),Z3563,(R Z5484 u103 103)⟩,⟨Z1095,(R u113 Z2515 113),(R Z4230 u43 43),(R Z5715 u36 36)⟩,⟨Z1358,Z2777,Z4550,(R (R Z6030 u70 70) u71 71)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z6458 u88 88),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u93 Z1594 93),(R u64 (R u60 Z3277 60) 64),Z5313⟩,⟨⟨Z894,Z7175,Z894,Z894⟩,(R u109 Z2313 109),Z3620,(R Z5550 u36 36)⟩,⟨(R (R Z1145 u70 70) u88 88),(R u113 Z2556 113),Z4310,(R (R Z5770 u36 36) u42 42)⟩,⟨Z1408,Z2822,(R Z4678 u43 43),(R Z6088 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6189 u28 28),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u93 Z1490 93),(R u113 Z2934 113),(R Z5117 u36 36)⟩,⟨⟨Z551,(R Z6548 u52 52),Z551,Z551⟩,Z1762,Z3385,(R (R Z5392 u48 48) u103 103)⟩,⟨⟨Z972,(R (R Z7341 u59 59) u88 88),Z972,Z972⟩,(R u109 Z2358 109),Z3861,(R (R Z5633 u42 42) u48 48)⟩,⟨Z1208,Z2667,Z4388,(R (R Z5831 u48 48) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6350,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u93 Z1527 93),(R Z3046 u124 124),(R Z5174 u42 42)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z6662 u52 52) u58 58),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R Z1920 u103 103),Z3496,(R Z5459 u48 48)⟩,⟨⟨(R (R Z1036 u68 68) u88 88),(R (R (R Z7640 u28 28) u58 58) u88 88),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,(R u49 Z2490 49),(R Z4170 u48 48),(R Z5675 u48 48)⟩,⟨(R (R Z1330 u28 28) u58 58),Z2750,(R Z4494 u48 48),(R (R Z5982 u68 68) u88 88)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6414,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u29 Z1566 29),(R Z3237 u59 59),(R Z5263 u48 48)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z6834 u28 28) u68 68),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,(R u109 Z2115 109),Z3569,(R Z5501 u48 48)⟩,⟨Z1108,(R u113 Z2519 113),Z4254,(R (R Z5733 u42 42) u48 48)⟩,⟨(R (R Z1385 u28 28) u59 59),Z2782,(R Z4588 u36 36),(R Z6046 u70 70)⟩⟩,⟨⟨⟨(R u12 Z460 12),(R Z6474 u88 88),(R u12 Z460 12),(R u12 Z460 12)⟩,(R u80 Z1638 80),Z3319,Z5323⟩,⟨⟨Z922,(R Z7204 u28 28),Z922,Z922⟩,(R u109 Z2317 109),Z3639,(R (R Z5567 u42 42) u48 48)⟩,⟨Z1155,(R u49 Z2587 49),Z4326,(R (R Z5781 u36 36) u48 48)⟩,⟨Z1441,(R Z2836 u103 103),(R Z4704 u48 48),(R Z6118 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6210 u52 52),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u93 Z1494 93),Z2989,Z5134⟩,⟨⟨(R Z559 u76 76),(R Z6562 u59 59),(R Z559 u76 76),(R Z559 u76 76)⟩,(R Z1788 u36 36),Z3455,(R Z5410 u48 48)⟩,⟨⟨Z985,(R (R Z7506 u52 52) u88 88),Z985,Z985⟩,(R u109 Z2363 109),Z3875,(R Z5643 u48 48)⟩,⟨Z1219,Z2677,(R Z4402 u48 48),(R (R Z5846 u42 42) u48 48)⟩⟩,⟨⟨⟨Z88,Z6366,Z88,Z88⟩,(R u93 Z1531 93),(R u45 (R u29 Z3121 29) 45),(R Z5186 u48 48)⟩,⟨⟨(R Z694 u16 16),Z6676,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u104 Z1962 104),Z3505,(R Z5469 u36 36)⟩,⟨Z1042,(R u113 Z2507 113),Z4186,(R Z5698 u48 48)⟩,⟨Z1346,Z2764,Z4518,(R Z5996 u68 68)⟩⟩,⟨⟨⟨Z267,Z6430,Z267,Z267⟩,(R u93 Z1580 93),(R Z3261 u128 128),(R Z5276 u36 36)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z6948 u28 28) u70 70),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,(R Z2184 u108 108),Z3578,(R Z5522 u36 36)⟩,⟨Z1117,(R u49 Z2532 49),Z4270,(R Z5746 u48 48)⟩,⟨Z1394,Z2787,(R (R Z4626 u43 43) u103 103),(R (R Z6058 u28 28) u70 70)⟩⟩,⟨⟨⟨Z502,(R (R Z6486 u59 59) u88 88),Z502,Z502⟩,(R u49 (R u1 Z1675 1) 49),Z3335,(R Z5332 u103 103)⟩,⟨⟨Z931,(R (R Z7227 u28 28) u88 88),Z931,Z931⟩,(R u109 Z2321 109),Z3649,(R Z5580 u48 48)⟩,⟨Z1169,(R u113 Z2603 113),(R Z4340 u103 103),(R Z5788 u36 36)⟩,⟨(R (R Z1463 u76 76) u124 124),Z2840,Z4718,(R (R Z6126 u28 28) u71 71)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6150 u71 71),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u29 Z1477 29),Z2867,(R Z5083 u48 48)⟩,⟨⟨(R Z508 u76 76),(R Z6514 u28 28),(R Z508 u76 76),(R Z508 u76 76)⟩,Z1712,Z3353,Z5338⟩,⟨⟨Z941,(R (R Z7280 u52 52) u58 58),Z941,Z941⟩,(R u109 Z2326 109),Z3756,Z5604⟩,⟨(R (R Z1197 u71 71) u88 88),(R u113 Z2614 113),Z4356,(R Z5807 u48 48)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6242,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u29 Z1502 29),(R Z2996 u124 124),(R Z5153 u36 36)⟩,⟨⟨(R u12 Z567 12),Z6586,(R u12 Z567 12),(R u12 Z567 12)⟩,(R u104 Z1845 104),Z3463,Z5434⟩,⟨⟨Z992,(R (R Z7567 u28 28) u88 88),Z992,Z992⟩,(R u109 Z2409 109),Z3885,(R Z5658 u48 48)⟩,⟨(R u93 Z1286 93),(R u113 Z2708 113),Z4420,(R Z5865 u48 48)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6390 u58 58),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u93 Z1536 93),(R Z3183 u58 58),(R Z5217 u48 48)⟩,⟨⟨(R Z745 u16 16),(R Z6770 u68 68),(R Z745 u16 16),(R Z745 u16 16)⟩,(R u104 (R u72 Z2071 72) 104),Z3543,Z5480⟩,⟨(R u93 Z1082 93),(R u113 Z2512 113),Z4206,(R (R Z5710 u36 36) u42 42)⟩,⟨Z1354,Z2774,(R Z4536 u48 48),(R (R Z6018 u58 58) u68 68)⟩⟩,⟨⟨⟨Z320,(R (R Z6451 u28 28) u88 88),Z320,Z320⟩,(R u93 Z1591 93),(R u64 (R u60 Z3269 60) 64),(R Z5303 u48 48)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7083 u71 71) u88 88),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2241,Z3613,(R (R Z5545 u36 36) u43 43)⟩,⟨(R (R Z1142 u70 70) u88 88),(R u113 Z2553 113),(R Z4296 u48 48),(R (R Z5764 u36 36) u103 103)⟩,⟨Z1404,Z2817,(R Z4666 u42 42),(R (R Z6080 u52 52) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6179,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u93 Z1486 93),(R (R Z2888 u88 88) u128 128),Z5098⟩,⟨⟨(R u12 Z515 12),Z6534,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1749,Z3373,(R Z5368 u48 48)⟩,⟨⟨Z968,Z7323,Z968,Z968⟩,(R u45 Z2338 45),Z3829,Z5621⟩,⟨Z1203,Z2661,(R Z4382 u36 36),(R (R (R Z5823 u43 43) u48 48) u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6270 u52 52),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u29 Z1508 29),Z3043,(R (R Z5167 u48 48) u103 103)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z6656 u52 52),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R (R Z1868 u68 68) u108 108),Z3489,(R Z5448 u43 43)⟩,⟨⟨Z1019,(R (R Z7586 u28 28) u59 59),Z1019,Z1019⟩,(R u109 Z2424 109),Z4146,(R Z5668 u36 36)⟩,⟨Z1304,Z2734,(R Z4450 u48 48),(R Z5966 u68 68)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6406 u28 28),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u29 Z1556 29),(R Z3208 u128 128),(R Z5248 u36 36)⟩,⟨⟨(R Z776 u71 71),(R (R (R Z6818 u28 28) u68 68) u88 88),(R Z776 u71 71),(R Z776 u71 71)⟩,(R u104 (R u72 Z2075 72) 104),Z3564,(R (R Z5489 u42 42) u48 48)⟩,⟨Z1096,(R u113 Z2516 113),(R Z4236 u48 48),(R Z5716 u36 36)⟩,⟨(R Z1381 u28 28),Z2778,(R (R Z4566 u36 36) u43 43),(R (R Z6032 u70 70) u71 71)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z6460 u88 88),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1595 93),(R u64 Z3279 64),(R Z5317 u36 36)⟩,⟨⟨Z906,(R Z7176 u88 88),Z906,Z906⟩,(R u109 Z2314 109),Z3632,(R Z5554 u48 48)⟩,⟨(R (R Z1147 u70 70) u88 88),(R u113 Z2557 113),Z4314,(R (R (R Z5774 u36 36) u43 43) u48 48)⟩,⟨Z1409,Z2828,(R Z4694 u48 48),(R (R Z6094 u59 59) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6190 u28 28),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u93 Z1491 93),Z2942,(R Z5122 u48 48)⟩,⟨⟨Z556,Z6550,Z556,Z556⟩,Z1763,Z3451,(R (R Z5398 u42 42) u48 48)⟩,⟨⟨Z979,(R (R Z7351 u28 28) u59 59),Z979,Z979⟩,(R u109 Z2360 109),Z3866,(R Z5634 u42 42)⟩,⟨Z1210,Z2673,(R Z4392 u103 103),(R (R (R Z5838 u42 42) u43 43) u48 48)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6354 u88 88),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u93 Z1528 93),(R Z3047 u124 124),(R (R Z5178 u43 43) u48 48)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z6664 u52 52) u58 58),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1924,Z3498,(R Z5464 u36 36)⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R (R (R Z7641 u28 28) u59 59) u88 88),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,(R u49 Z2497 49),(R Z4172 u48 48),(R (R Z5682 u48 48) u103 103)⟩,⟨(R (R Z1333 u28 28) u58 58),Z2754,(R Z4496 u48 48),(R (R Z5986 u28 28) u68 68)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z6416,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,(R u29 Z1567 29),(R Z3258 u128 128),(R (R Z5271 u36 36) u43 43)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z6903 u70 70),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,(R u109 Z2121 109),Z3572,(R Z5502 u48 48)⟩,⟨Z1111,(R u113 Z2521 113),Z4255,(R (R Z5738 u43 43) u48 48)⟩,⟨(R Z1386 u59 59),Z2783,(R Z4594 u42 42),(R Z6050 u70 70)⟩⟩,⟨⟨⟨(R u12 Z471 12),(R Z6478 u88 88),(R u12 Z471 12),(R u12 Z471 12)⟩,(R u80 Z1644 80),Z3320,Z5325⟩,⟨⟨Z923,(R Z7212 u58 58),Z923,Z923⟩,(R u109 Z2318 109),Z3641,(R (R Z5572 u43 43) u48 48)⟩,⟨Z1158,(R u49 Z2588 49),Z4334,(R (R Z5782 u36 36) u48 48)⟩,⟨Z1444,(R Z2837 u103 103),(R Z4706 u48 48),(R Z6120 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6214,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u93 Z1496 93),Z2990,(R Z5138 u36 36)⟩,⟨⟨(R Z560 u76 76),(R Z6578 u52 52),(R Z560 u76 76),(R Z560 u76 76)⟩,(R (R Z1789 u36 36) u43 43),Z3456,(R Z5411 u48 48)⟩,⟨⟨Z986,(R (R Z7510 u59 59) u88 88),Z986,Z986⟩,(R u109 Z2365 109),Z3876,(R Z5645 u48 48)⟩,⟨(R Z1224 u8 8),(R Z2678 u124 124),(R Z4404 u48 48),(R (R Z5853 u43 43) u48 48)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6368,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u93 Z1532 93),(R u109 (R u93 Z3141 93) 109),Z5193⟩,⟨⟨(R Z695 u16 16),(R (R Z6704 u58 58) u59 59),(R Z695 u16 16),(R Z695 u16 16)⟩,(R Z1975 u70 70),Z3506,(R Z5472 u36 36)⟩,⟨(R u29 Z1044 29),(R u113 Z2508 113),Z4190,(R Z5700 u48 48)⟩,⟨Z1347,Z2768,(R Z4522 u103 103),(R (R Z6006 u52 52) u68 68)⟩⟩,⟨⟨⟨(R Z268 u8 8),Z6434,(R Z268 u8 8),(R Z268 u8 8)⟩,(R u93 Z1581 93),Z3263,(R Z5280 u48 48)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6960 u28 28) u70 70),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z2185 u108 108),Z3589,(R Z5527 u48 48)⟩,⟨Z1118,(R u113 Z2549 113),(R Z4276 u36 36),(R (R Z5756 u36 36) u48 48)⟩,⟨Z1395,Z2795,(R (R Z4632 u48 48) u103 103),(R Z6062 u70 70)⟩⟩,⟨⟨⟨Z503,(R Z6494 u28 28),Z503,Z503⟩,(R u113 (R u65 Z1695 65) 113),Z3337,(R Z5333 u42 42)⟩,⟨⟨Z932,(R (R Z7235 u58 58) u88 88),Z932,Z932⟩,(R u109 Z2322 109),Z3651,(R Z5593 u48 48)⟩,⟨Z1172,(R u113 Z2604 113),(R Z4342 u42 42),(R (R Z5791 u48 48) u103 103)⟩,⟨(R (R Z1464 u76 76) u124 124),Z2844,Z4730,(R Z6130 u71 71)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6154 u71 71),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u29 Z1483 29),(R u104 Z2869 104),Z5091⟩,⟨⟨(R Z509 u76 76),(R Z6518 u28 28),(R Z509 u76 76),(R Z509 u76 76)⟩,(R (R Z1734 u36 36) u42 42),Z3357,Z5339⟩,⟨⟨Z957,(R Z7309 u28 28),Z957,Z957⟩,(R u109 Z2328 109),Z3763,(R (R Z5612 u36 36) u48 48)⟩,⟨(R (R Z1198 u71 71) u88 88),(R u113 Z2616 113),Z4366,(R Z5809 u48 48)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6246 u88 88),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u29 Z1503 29),Z3037,(R Z5155 u36 36)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z6588,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,Z1847,Z3464,(R Z5438 u48 48)⟩,⟨⟨Z995,(R (R Z7572 u52 52) u88 88),Z995,Z995⟩,(R u109 Z2411 109),Z4126,(R (R Z5664 u36 36) u103 103)⟩,⟨(R u93 Z1287 93),(R u113 Z2719 113),Z4426,(R Z5868 u48 48)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6394 u59 59),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1553,(R Z3205 u128 128),(R Z5230 u48 48)⟩,⟨⟨(R Z747 u16 16),(R (R Z6795 u28 28) u68 68),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u104 (R u72 Z2072 72) 104),Z3545,(R (R Z5482 u43 43) u103 103)⟩,⟨(R u93 Z1083 93),(R u113 Z2513 113),Z4210,(R (R Z5712 u36 36) u48 48)⟩,⟨Z1355,Z2775,Z4538,(R (R Z6020 u58 58) u68 68)⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (R Z6452 u28 28) u88 88),(R Z321 u8 8),(R Z321 u8 8)⟩,(R u93 Z1592 93),(R u64 (R u60 Z3271 60) 64),(R Z5305 u48 48)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7113 u71 71) u88 88),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u45 Z2300 45),Z3614,(R (R Z5546 u36 36) u48 48)⟩,⟨(R Z1143 u88 88),(R u113 Z2554 113),Z4298,(R (R Z5767 u36 36) u103 103)⟩,⟨Z1406,Z2818,(R Z4670 u42 42),(R Z6082 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6186 u88 88),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u93 Z1487 93),(R u113 Z2921 113),(R Z5105 u36 36)⟩,⟨⟨(R u12 Z518 12),Z6536,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1753,Z3375,(R (R Z5377 u36 36) u48 48)⟩,⟨⟨Z969,(R Z7330 u59 59),Z969,Z969⟩,(R u45 Z2339 45),Z3830,(R (R Z5627 u48 48) u103 103)⟩,⟨Z1205,Z2664,(R Z4383 u36 36),(R (R Z5828 u48 48) u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6274,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u29 Z1509 29),Z3044,(R Z5168 u103 103)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z6658 u52 52),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u45 Z1873 45),Z3491,(R Z5449 u48 48)⟩,⟨⟨Z1024,(R (R (R Z7637 u28 28) u52 52) u88 88),Z1024,Z1024⟩,(R u104 (R u80 Z2470 80) 104),(R Z4162 u42 42),(R Z5670 u36 36)⟩,⟨Z1307,Z2748,(R Z4452 u48 48),(R Z5974 u68 68)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6408 u28 28),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u29 Z1564 29),Z3209,(R Z5253 u48 48)⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R (R Z6823 u52 52) u68 68) u88 88),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,(R u104 (R u72 Z2076 72) 104),Z3566,(R (R Z5494 u43 43) u48 48)⟩,⟨Z1101,(R u113 Z2517 113),Z4246,(R Z5720 u48 48)⟩,⟨(R (R Z1383 u28 28) u59 59),Z2780,(R (R Z4572 u36 36) u48 48),(R Z6034 u70 70)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R (R Z6470 u52 52) u88 88),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1606,(R u64 (R u60 Z3282 60) 64),Z5318⟩,⟨⟨Z920,(R Z7177 u28 28),Z920,Z920⟩,(R u109 Z2315 109),Z3633,(R (R Z5560 u43 43) u103 103)⟩,⟨Z1148,(R u113 Z2558 113),Z4316,(R (R Z5775 u36 36) u43 43)⟩,⟨Z1412,Z2831,(R Z4696 u48 48),(R Z6106 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6191 u28 28),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u93 Z1492 93),Z2978,Z5123⟩,⟨⟨Z557,Z6554,Z557,Z557⟩,Z1765,Z3452,(R (R Z5403 u43 43) u48 48)⟩,⟨⟨Z980,(R Z7490 u28 28),Z980,Z980⟩,(R u109 Z2361 109),Z3868,(R (R Z5638 u43 43) u48 48)⟩,⟨Z1212,(R Z2675 u124 124),(R Z4394 u42 42),(R (R Z5843 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6358 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u93 Z1529 93),(R Z3049 u124 124),(R Z5183 u48 48)⟩,⟨⟨Z671,(R (R Z6666 u52 52) u59 59),Z671,Z671⟩,Z1943,Z3500,(R (R Z5467 u36 36) u43 43)⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R (R Z7718 u28 28) u52 52),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,(R u49 Z2498 49),Z4174,(R (R Z5688 u42 42) u48 48)⟩,⟨Z1335,Z2757,(R Z4514 u36 36),(R Z5990 u68 68)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z6426 u52 52),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R u29 Z1568 29),(R Z3259 u128 128),(R (R Z5272 u36 36) u48 48)⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z6906 u28 28) u70 70),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,Z2172,Z3574,Z5505⟩,⟨Z1114,(R u49 Z2528 49),Z4258,(R Z5743 u48 48)⟩,⟨Z1388,Z2784,(R Z4598 u43 43),(R (R Z6054 u70 70) u88 88)⟩⟩,⟨⟨⟨Z491,(R Z6480 u88 88),Z491,Z491⟩,(R (R Z1654 u88 88) u128 128),Z3325,Z5329⟩,⟨⟨Z926,(R Z7216 u28 28),Z926,Z926⟩,(R u109 Z2319 109),Z3642,(R Z5577 u48 48)⟩,⟨Z1160,(R u49 Z2591 49),Z4336,(R Z5784 u36 36)⟩,⟨Z1450,(R Z2838 u103 103),(R Z4708 u48 48),(R (R Z6122 u71 71) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6218,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u93 Z1497 93),Z2991,(R Z5143 u48 48)⟩,⟨⟨(R Z561 u76 76),(R Z6580 u52 52),(R Z561 u76 76),(R Z561 u76 76)⟩,Z1811,Z3458,Z5422⟩,⟨⟨Z988,(R (R Z7516 u28 28) u52 52),Z988,Z988⟩,(R u45 Z2396 45),Z3879,(R Z5646 u48 48)⟩,⟨(R Z1227 u8 8),(R Z2679 u124 124),Z4408,(R (R Z5855 u43 43) u48 48)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6378 u52 52),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u93 Z1533 93),(R u109 (R u93 Z3147 93) 109),(R Z5203 u48 48)⟩,⟨⟨Z696,(R Z6748 u68 68),Z696,Z696⟩,Z1996,Z3531,(R Z5473 u103 103)⟩,⟨(R u93 Z1070 93),(R u113 Z2509 113),Z4194,(R Z5701 u48 48)⟩,⟨Z1348,Z2769,(R Z4526 u42 42),(R (R Z6008 u52 52) u68 68)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z6436,(R Z270 u8 8),(R Z270 u8 8)⟩,(R u93 Z1582 93),(R u64 (R u60 Z3265 60) 64),(R (R Z5287 u48 48) u103 103)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z6971 u28 28) u70 70) u88 88),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2187,Z3591,(R Z5532 u36 36)⟩,⟨Z1119,(R u113 Z2550 113),Z4278,(R Z5757 u36 36)⟩,⟨Z1396,Z2797,(R (R Z4654 u42 42) u48 48),(R Z6066 u70 70)⟩⟩,⟨⟨⟨Z504,(R Z6500 u28 28),Z504,Z504⟩,(R u113 (R u65 Z1701 65) 113),Z3339,(R Z5334 u43 43)⟩,⟨⟨Z933,(R Z7238 u28 28),Z933,Z933⟩,(R u109 Z2323 109),Z3675,Z5594⟩,⟨Z1187,(R u113 Z2605 113),(R Z4346 u43 43),(R Z5792 u103 103)⟩,⟨(R (R Z1465 u76 76) u124 124),(R u64 Z2849 64),(R Z5063 u36 36),(R Z6134 u71 71)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6156 u71 71),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u93 Z1484 93),(R u104 Z2872 104),Z5093⟩,⟨⟨(R Z511 u76 76),(R Z6520 u28 28),(R Z511 u76 76),(R Z511 u76 76)⟩,(R Z1735 u36 36),Z3359,(R Z5347 u48 48)⟩,⟨⟨Z959,(R Z7318 u59 59),Z959,Z959⟩,Z2329,Z3813,(R Z5613 u36 36)⟩,⟨(R (R Z1199 u71 71) u88 88),(R u113 Z2617 113),Z4378,(R Z5810 u48 48)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6251 u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u29 Z1505 29),Z3038,(R Z5156 u36 36)⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z6592 u58 58),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,(R u104 Z1850 104),Z3465,Z5439⟩,⟨⟨Z1001,(R (R Z7576 u59 59) u88 88),Z1001,Z1001⟩,(R u109 Z2420 109),Z4130,(R (R Z5666 u36 36) u43 43)⟩,⟨(R u93 Z1292 93),(R u113 Z2720 113),(R Z4442 u42 42),(R (R Z5954 u68 68) u70 70)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6402 u88 88),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u29 Z1554 29),(R Z3206 u128 128),(R Z5242 u48 48)⟩,⟨⟨(R Z748 u16 16),(R (R Z6807 u28 28) u68 68),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u104 Z2073 104),Z3547,(R (R Z5483 u48 48) u103 103)⟩,⟨Z1091,(R u113 Z2514 113),(R Z4213 u36 36),(R Z5713 u36 36)⟩,⟨Z1356,Z2776,Z4546,(R (R Z6022 u59 59) u68 68)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z6454 u88 88),(R Z323 u8 8),(R Z323 u8 8)⟩,(R u93 Z1593 93),(R u64 (R u60 Z3275 60) 64),(R Z5306 u48 48)⟩,⟨⟨Z883,(R (R (R Z7126 u28 28) u59 59) u71 71),Z883,Z883⟩,(R u45 Z2304 45),Z3615,(R Z5547 u36 36)⟩,⟨(R (R Z1144 u70 70) u88 88),(R u113 Z2555 113),Z4306,(R (R (R Z5769 u36 36) u42 42) u48 48)⟩,⟨Z1407,Z2820,(R (R Z4676 u43 43) u48 48),(R Z6086 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6187 u88 88),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u93 Z1488 93),(R u113 Z2928 113),(R Z5110 u48 48)⟩,⟨⟨Z524,(R Z6546 u52 52),Z524,Z524⟩,Z1761,Z3382,(R Z5385 u48 48)⟩,⟨⟨Z970,(R (R Z7332 u28 28) u88 88),Z970,Z970⟩,(R u109 Z2356 109),Z3854,(R Z5628 u103 103)⟩,⟨Z1206,Z2666,(R Z4384 u36 36),(R (R Z5830 u48 48) u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6278,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u29 Z1510 29),Z3045,(R (R Z5173 u42 42) u48 48)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6660 u52 52),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u109 Z1905 109),Z3495,(R Z5454 u36 36)⟩,⟨⟨Z1030,(R (R Z7638 u28 28) u88 88),Z1030,Z1030⟩,(R u104 (R u80 Z2476 80) 104),(R Z4166 u43 43),(R Z5671 u36 36)⟩,⟨(R Z1328 u28 28),Z2749,Z4470,(R Z5978 u68 68)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6410,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u29 Z1565 29),Z3211,(R Z5258 u36 36)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R (R Z6833 u28 28) u52 52) u68 68),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,(R u109 Z2110 109),Z3568,(R Z5499 u48 48)⟩,⟨Z1107,(R u113 Z2518 113),Z4250,(R (R Z5727 u48 48) u103 103)⟩,⟨(R (R Z1384 u28 28) u59 59),Z2781,(R Z4584 u36 36),(R Z6038 u70 70)⟩⟩,⟨⟨⟨Z459,(R (R Z6472 u52 52) u88 88),Z459,Z459⟩,(R (R Z1627 u16 16) u28 28),Z3317,(R Z5322 u48 48)⟩,⟨⟨Z921,(R Z7203 u88 88),Z921,Z921⟩,(R u109 Z2316 109),Z3635,(R (R Z5561 u48 48) u103 103)⟩,⟨Z1154,Z2575,Z4318,(R (R Z5779 u36 36) u48 48)⟩,⟨Z1440,(R Z2834 u103 103),(R Z4702 u48 48),(R Z6114 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6192 u28 28),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u93 Z1493 93),Z2979,(R Z5133 u48 48)⟩,⟨⟨Z558,Z6556,Z558,Z558⟩,(R (R Z1787 u36 36) u43 43),Z3454,(R Z5408 u48 48)⟩,⟨⟨Z981,(R (R Z7501 u28 28) u88 88),Z981,Z981⟩,(R u109 Z2362 109),Z3873,(R Z5639 u43 43)⟩,⟨Z1214,(R Z2676 u124 124),(R Z4398 u43 43),(R (R Z5845 u42 42) u48 48)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z6362,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,(R u93 Z1530 93),(R u45 (R u29 Z3115 29) 45),(R Z5185 u48 48)⟩,⟨⟨(R Z692 u16 16),Z6674,(R Z692 u16 16),(R Z692 u16 16)⟩,(R Z1948 u40 40),Z3501,(R (R Z5468 u36 36) u48 48)⟩,⟨(R (R Z1041 u68 68) u88 88),(R u113 Z2506 113),Z4182,(R (R Z5693 u43 43) u48 48)⟩,⟨Z1342,Z2762,(R Z4516 u36 36),(R Z5994 u68 68)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6428 u52 52),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u29 Z1569 29),(R Z3260 u128 128),(R Z5273 u36 36)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z6914 u58 58) u70 70),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,(R Z2183 u108 108),Z3575,(R Z5516 u48 48)⟩,⟨Z1116,(R u49 Z2529 49),Z4260,(R Z5745 u48 48)⟩,⟨Z1391,Z2786,(R Z4604 u48 48),(R (R Z6056 u70 70) u88 88)⟩⟩,⟨⟨⟨Z492,(R (R Z6482 u58 58) u88 88),Z492,Z492⟩,(R u49 (R u1 Z1669 1) 49),Z3328,(R Z5330 u36 36)⟩,⟨⟨Z930,(R Z7224 u58 58),Z930,Z930⟩,(R u109 Z2320 109),Z3645,(R Z5579 u48 48)⟩,⟨Z1167,(R u113 Z2602 113),(R Z4338 u103 103),(R Z5785 u36 36)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z2839 u103 103),Z4714,(R (R Z6124 u71 71) u88 88)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6222 u58 58),Z35,Z35⟩,(R u93 Z1499 93),(R Z2993 u124 124),(R (R Z5151 u36 36) u43 43)⟩,⟨⟨(R Z562 u76 76),Z6582,(R Z562 u76 76),(R Z562 u76 76)⟩,(R Z1814 u103 103),Z3460,(R Z5426 u48 48)⟩,⟨⟨Z989,(R Z7517 u28 28),Z989,Z989⟩,(R u45 Z2397 45),Z3880,Z5649⟩,⟨(R u29 Z1255 29),(R Z2680 u124 124),Z4416,(R (R Z5856 u43 43) u48 48)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6382,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u93 Z1534 93),(R u109 (R u93 Z3150 93) 109),Z5213⟩,⟨⟨(R Z722 u70 70),(R Z6751 u68 68),(R Z722 u70 70),(R Z722 u70 70)⟩,(R Z2001 u40 40),Z3540,(R Z5474 u42 42)⟩,⟨(R u93 Z1076 93),(R u113 Z2510 113),Z4196,(R Z5708 u36 36)⟩,⟨Z1349,Z2771,(R Z4530 u43 43),(R Z6010 u68 68)⟩⟩,⟨⟨⟨Z314,(R Z6438 u58 58),Z314,Z314⟩,(R u93 Z1583 93),(R u64 Z3266 64),(R (R Z5293 u42 42) u48 48)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6987 u28 28) u70 70),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z2236 u108 108),Z3593,(R Z5537 u48 48)⟩,⟨Z1121,(R u113 Z2551 113),(R Z4290 u43 43),(R Z5760 u36 36)⟩,⟨Z1401,Z2807,(R (R Z4656 u42 42) u48 48),(R Z6068 u70 70)⟩⟩,⟨⟨⟨(R Z506 u76 76),(R (R Z6510 u28 28) u52 52),(R Z506 u76 76),(R Z506 u76 76)⟩,(R u113 (R u65 Z1704 65) 113),Z3351,(R Z5335 u48 48)⟩,⟨⟨Z934,(R Z7243 u28 28),Z934,Z934⟩,(R u109 Z2324 109),Z3684,(R Z5598 u36 36)⟩,⟨(R (R Z1195 u71 71) u88 88),(R u113 Z2612 113),(R Z4350 u48 48),(R (R Z5797 u42 42) u48 48)⟩,⟨(R u29 Z1470 29),(R u64 Z2855 64),(R Z5068 u48 48),(R (R Z6146 u52 52) u71 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16074 ok16074)
