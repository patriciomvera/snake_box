import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s23387 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135039055815114819) (lf 57349) (lf 57349)) (node (lf 3691421747) (lf 9150548936441364922432) (lf 3691421747) (lf 3691421747)) (node (lf 1843401) (lf 1062963868517138452) (lf 1843401) (lf 1843401)) (lf 136905775538359)) (node (node (lf 112710479126669) (lf 1135019265948090444) (lf 112710479126669) (lf 112710479126669)) (node (lf 12953559221) (lf 138004547862536) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 9076843027138708570180) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195157)) (node (node (lf 1581213) (lf 1080959579355742254) (lf 1581213) (lf 1581213)) (node (lf 44535120437257) (lf 1062939682415673380) (lf 44535120437257) (lf 44535120437257)) (lf 136905372803303) (lf 3391829)) (node (node (lf 33538124849165) (lf 7527082325669036064814) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843418185) (lf 114354578161672) (lf 62127843418185) (lf 62127843418185)) (lf 7584211025) (lf 10603749406))) (node (node (node (lf 1204363) (lf 918820095554846748) (lf 1204363) (lf 1204363)) (node (lf 103366241173668) (lf 136352864600136) (lf 103366241173668) (lf 103366241173668)) (node (lf 1827019) (lf 7674638258362913259556) (lf 1827019) (lf 1827019)) (lf 8121131113)) (node (node (lf 11745239183) (lf 95667980976156) (lf 11745239183) (lf 11745239183)) (node (lf 12819292335) (lf 1071941932861472780) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 9076861048134287851600) (lf 7315726437) (lf 7315726437)) (lf 3227941)) (node (node (lf 10773348923200854310916) (lf 918844286421270600) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15772262603) (lf 1044931880975925296) (lf 15772262603) (lf 15772262603)) (lf 7449976939) (lf 3228009)) (node (node (lf 8707709976289488437388) (lf 136351119769646) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132505178579089) (lf 127550328602632) (lf 132505178579089) (lf 132505178579089)) (lf 132507191877809) (lf 783720896249823267))) (node (node (node (lf 107763146522757) (lf 900814493138354220) (lf 107763146522757) (lf 107763146522757)) (node (lf 135252212596902) (lf 9298276022413756923988) (lf 135252212596902) (lf 135252212596902)) (node (lf 15101305037) (lf 9076861025044543668262) (lf 15101305037) (lf 15101305037)) (lf 1139548161054572732)) (node (node (lf 29139004465171) (lf 131951865233436) (lf 29139004465171) (lf 29139004465171)) (node (lf 1613893) (lf 1107970730014720014) (lf 1613893) (lf 1613893)) (lf 15906676901) (lf 3309873)) (node (node (lf 10847144912192639614982) (lf 8855220876281263800364) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912724082885) (lf 1071964473856475204) (lf 114912724082885) (lf 114912724082885)) (lf 139104396091621) (lf 3309941)) (node (node (lf 8781505959783715651750) (lf 8265096207105371308084) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308438262509879316) (lf 1098992666072973320) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2007157) (lf 918829986595848227))) (node (node (node (lf 1188989884648439812) (lf 12080775220) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1548459) (lf 85221547401228) (lf 1548459) (lf 1548459)) (node (lf 1843297) (lf 1044943972181000248) (lf 1843297) (lf 1843297)) (lf 3227907)) (node (node (lf 1269899) (lf 8265042151815214858270) (lf 1269899) (lf 1269899)) (node (lf 12027736542807803314182) (lf 108862053597206) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040927463) (lf 3195205)) (node (node (lf 127554691580068) (lf 8855337969871575646252) (lf 127554691580068) (lf 127554691580068)) (node (lf 16040730823) (lf 1130533264412213352) (lf 16040730823) (lf 16040730823)) (lf 1648379043718709350) (lf 95668451541038)) (node (node (lf 132503030849709) (lf 136351656640566) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134471) (lf 8707745985290935238668) (lf 14430134471) (lf 14430134471)) (lf 139104664461525) (lf 1080973874818842696)))) (node (node (node (node (lf 548871) (lf 1135043453861691459) (lf 548871) (lf 548871)) (node (lf 12282388627) (lf 9298167925027583557696) (lf 12282388627) (lf 12282388627)) (node (lf 778333) (lf 936838887815544854) (lf 778333) (lf 778333)) (lf 1117028513516142774)) (node (node (lf 7527046280383705464964) (lf 14362476630) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12685058221) (lf 698136016963354636) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 8560226107782356140102) (lf 1876163) (lf 1876163)) (lf 3277079)) (node (node (lf 1843393) (lf 1008905283852566580) (lf 1843393) (lf 1843393)) (node (lf 13490512069) (lf 792724804284579878) (lf 13490512069) (lf 13490512069)) (lf 132506789388457) (lf 3359067)) (node (node (lf 90673421238059478307651596) (lf 8855301942174068244526) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1513271053890756680) (lf 108856348950536) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 62129722695729) (lf 95668787241006))) (node (node (node (lf 872488965) (lf 10604380190) (lf 872488965) (lf 872488965)) (node (lf 1098981675319574692) (lf 117661435084876) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1663131) (lf 8560181053094384680996) (lf 1663131) (lf 1663131)) (lf 136905775554793)) (node (node (lf 97316511015053) (lf 7822284264148849655836) (lf 97316511015053) (lf 97316511015053)) (node (lf 11806208975238779568176) (lf 85221680791566) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852630117) (lf 9076861061328427384936) (lf 7852630117) (lf 7852630117)) (lf 3162407)) (node (node (lf 95119098552453) (lf 1080976072030158924) (lf 95119098552453) (lf 95119098552453)) (node (lf 15772246155) (lf 1107982275759226928) (lf 15772246155) (lf 15772246155)) (lf 9224444023324234301610) (lf 3539307)) (node (node (lf 34637904994319) (lf 7822284277342989189172) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839167571) (lf 1044942872669356040) (lf 5839167571) (lf 5839167571)) (lf 1085498367919587536) (lf 900814494413422636))) (node (node (node (lf 2617319431) (lf 1080958478233501740) (lf 2617319431) (lf 2617319431)) (node (lf 66524279136309) (lf 131955757547606) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832803997) (lf 8560172052492199690288) (lf 14832803997) (lf 14832803997)) (lf 8389599329)) (node (node (lf 10182981059645083369476) (lf 1008898686111711262) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 97926681115941660810297348) (lf 10402332692) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1892455) (lf 3178809)) (node (node (lf 100616656707719) (lf 8855247897879028072492) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912724033677) (lf 1044943975603830854) (lf 114912724033677) (lf 114912724033677)) (lf 139104396091565) (lf 3277175)) (node (node (lf 8781505959233624260750) (lf 123157382692916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916741) (lf 1108013059601661960) (lf 14295916741) (lf 14295916741)) (lf 68727329169461) (lf 1116991671687995444))) (node (node (node (lf 145140366778372) (lf 12214992950) (lf 145140366778372) (lf 145140366778372)) (node (lf 1564827) (lf 85221680726024) (lf 1564827) (lf 1564827)) (node (lf 1843421) (lf 1107999865461932088) (lf 1843421) (lf 1843421)) (lf 3449251)) (node (node (lf 10478164998020038606860) (lf 136350046027806) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 118210990497927) (lf 130852286480406) (lf 118210990497927) (lf 118210990497927)) (lf 16577847527) (lf 3342661)) (node (node (lf 3154485291) (lf 8855355984270085161004) (lf 3154485291) (lf 3154485291)) (node (lf 16040681671) (lf 1071986464089030764) (lf 16040681671) (lf 16040681671)) (lf 16175194347) (lf 109964250185800)) (node (node (lf 132504104607919) (lf 8855337980866691924032) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568553951430) (lf 9076861010750892507148) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9298276040563618513076) (lf 1117004870861127756)))) (node (node (node (node (lf 1138821) (lf 16912449603) (lf 1138821) (lf 1138821)) (node (lf 29140480991253) (lf 136352327729216) (lf 29140480991253) (lf 29140480991253)) (node (lf 778323) (lf 1062957271447273494) (lf 778323) (lf 778323)) (lf 1112522164304265398)) (node (node (lf 1171471) (lf 16912613500) (lf 1171471) (lf 1171471)) (node (lf 4362592311) (lf 747682759690207244) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 8707908146763358076998) (lf 1892547) (lf 1892547)) (lf 3440925)) (node (node (lf 319523) (lf 954863187835650102) (lf 319523) (lf 319523)) (node (lf 15638012103) (lf 1044926383417786406) (lf 15638012103) (lf 15638012103)) (lf 136905372803241) (lf 3375457)) (node (node (lf 97318390243469) (lf 8855337970971087274030) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432081) (lf 1062939679260966920) (lf 14027432081) (lf 14027432081)) (lf 7584161841) (lf 109962437656643))) (node (node (node (lf 2483134469) (lf 109962438246472) (lf 2483134469) (lf 2483134469)) (node (lf 65424767508519) (lf 9298276018015710412876) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321741) (lf 9002947946860493013028) (lf 6510321741) (lf 6510321741)) (lf 136905708437736)) (node (node (lf 11879456909) (lf 8855337961075482624028) (lf 11879456909) (lf 11879456909)) (node (lf 565315) (lf 85221681070094) (lf 565315) (lf 565315)) (lf 7852564517) (lf 3309863)) (node (node (lf 6641602578041397330052) (lf 1117015864165466208) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 59928820162629) (lf 127553751547960) (lf 59928820162629) (lf 59928820162629)) (lf 110016824881924623630630956) (lf 3162479)) (node (node (lf 105015240155303) (lf 9298023803242437673012) (lf 105015240155303) (lf 105015240155303)) (node (lf 16309215443) (lf 936857579513495560) (lf 16309215443) (lf 16309215443)) (lf 1085498367650955440) (lf 918841537910636588))) (node (node (node (lf 4764852231) (lf 918829991159496750) (lf 4764852231) (lf 4764852231)) (node (lf 1405189058262908980) (lf 131956428636256) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 9298167940976408625308) (lf 9002947953457562779696) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 8389402689)) (node (node (lf 10256632915856606773254) (lf 95668115193886) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 117111747289221) (lf 127553751547924) (lf 117111747289221) (lf 117111747289221)) (lf 7047274535) (lf 3391803)) (node (node (lf 8486322021408760414342) (lf 7527136367765052981292) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8117504253868195217548) (lf 1044949473161969744) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104127393965) (lf 3219847)) (node (node (lf 62126769446959) (lf 138550545711156) (lf 62126769446959) (lf 62126769446959)) (node (lf 134705007206597) (lf 936825693675880460) (lf 134705007206597) (lf 134705007206597)) (lf 139104933028083) (lf 900827140072210486))) (node (node (node (lf 1155085) (lf 1116998270368809024) (lf 1155085) (lf 1155085)) (node (lf 9224227824150015983770) (lf 91269867290632) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 942181) (lf 8707755023276515573828) (lf 942181) (lf 942181)) (lf 3260681)) (node (node (lf 10551960982613777399830) (lf 900814494748966956) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1646665) (lf 882795697320525860) (lf 1646665) (lf 1646665)) (lf 16577781927) (lf 3293511)) (node (node (lf 15771984011) (lf 116559775957036) (lf 15771984011) (lf 15771984011)) (node (lf 1071978771065159878) (lf 1108015258960576620) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 16175194287) (lf 1335440)) (node (node (lf 106114751766673) (lf 8855355995265201438784) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950551) (lf 8707908115977032499214) (lf 16711950551) (lf 16711950551)) (lf 9298276040562678857908) (lf 1117009263874179139)))) (node (node (node (node (lf 1138823) (lf 810733704497758236) (lf 1138823) (lf 1138823)) (node (lf 64324987297813) (lf 116561655005256) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810635) (lf 1062963868517138454) (lf 1810635) (lf 1810635)) (lf 66528440393785)) (node (node (lf 1215997189164187654) (lf 7379472334386467536924) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 4228309023) (lf 891797947766325260) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 8707908152260916215888) (lf 1925283) (lf 1925283)) (lf 3408159)) (node (node (lf 1466531) (lf 12215189558) (lf 1466531) (lf 1466531)) (node (lf 15638077641) (lf 96767425577008) (lf 15638077641) (lf 15638077641)) (lf 8855486620552901755048) (lf 3309923)) (node (node (lf 8707709976289488486564) (lf 116559910174766) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101206673) (lf 1044931877552914440) (lf 15101206673) (lf 15101206673)) (lf 132507192107217) (lf 131954482937968))) (node (node (node (lf 4630814725) (lf 783720902826508332) (lf 4630814725) (lf 4630814725)) (node (lf 93696104730989123407855638) (lf 9298167936022699835476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820701) (lf 8707745999584586399782) (lf 6241820701) (lf 6241820701)) (lf 2072701)) (node (node (lf 936845489248256140) (lf 9298113862040845713436) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1614019) (lf 1044920335231418382) (lf 1614019) (lf 1614019)) (lf 15638241477) (lf 3457327)) (node (node (lf 8412526040113556504708) (lf 16912810108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344237589254090412032012) (lf 936856485035114564) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 132507057873101) (lf 3342703)) (node (node (lf 131404458746023) (lf 9150485879449511854132) (lf 131404458746023) (lf 131404458746023)) (node (lf 51132995510293) (lf 1098987168514752520) (lf 51132995510293) (lf 51132995510293)) (lf 16577896691) (lf 1116987273641484332))) (node (node (node (lf 13355835527) (lf 819754097892048948) (lf 13355835527) (lf 13355835527)) (node (lf 1007659) (lf 136355548954736) (lf 1007659) (lf 1007659)) (node (lf 6376054815) (lf 1044942872669356088) (lf 6376054815) (lf 6376054815)) (lf 7584096321)) (node (node (lf 253979) (lf 7379562407478526738462) (lf 253979) (lf 253979)) (node (lf 8412670170696942895236) (lf 90170355646486) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7986798663) (lf 3375425)) (node (node (lf 128104984289447) (lf 9298023798844391161900) (lf 128104984289447) (lf 128104984289447)) (node (lf 8707854109071898083468) (lf 1071971070926241872) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9298240007368015970476) (lf 11275624592)) (node (node (lf 1369155863667154990) (lf 112162400469046) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 65427317907479) (lf 891789696731381772) (lf 65427317907479) (lf 65427317907479)) (lf 139104933028069) (lf 12885450816))) (node (node (node (lf 9887797112474035109892) (lf 1080973871396290632) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4094074925) (lf 108862053597192) (lf 4094074925) (lf 4094074925)) (node (lf 942183) (lf 8707800059272789360708) (lf 942183) (lf 942183)) (lf 3195149)) (node (node (lf 1302673) (lf 810743601713020974) (lf 1302673) (lf 1302673)) (node (lf 57729796874311) (lf 936838892849070116) (lf 57729796874311) (lf 57729796874311)) (lf 13282160193960349040712) (lf 3457357)) (node (node (lf 33538393350181) (lf 9298239971626505338924) (lf 33538393350181) (lf 33538393350181)) (node (lf 1071978771065127054) (lf 76969572139016) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 62129856946225) (lf 878297595318222876)) (node (node (lf 132503030800529) (lf 9150539929242110165056) (lf 132503030800529) (lf 132503030800529)) (node (lf 15101239497) (lf 1062957271447273492) (lf 15101239497) (lf 15101239497)) (lf 13798705064518622036022) (lf 15033720928))))) (node (node (node (node (node (lf 90117) (lf 16107462768) (lf 90117) (lf 90117)) (node (lf 12282405043) (lf 9298122889031309770816) (lf 12282405043) (lf 12282405043)) (node (lf 2040033) (lf 1098992666072973332) (lf 2040033) (lf 2040033)) (lf 136905775440055)) (node (node (lf 112711552868493) (lf 13691387980) (lf 112711552868493) (lf 112711552868493)) (node (lf 12953559213) (lf 130852286480392) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 8781713136357328388164) (lf 1892581) (lf 1892581)) (lf 3277077)) (node (node (lf 1843357) (lf 900818892795478068) (lf 1843357) (lf 1843357)) (node (lf 57729259970569) (lf 1071946881670430756) (lf 57729259970569) (lf 57729259970569)) (lf 132506789404873) (lf 3424597)) (node (node (lf 59926403915789) (lf 98967723868206) (lf 59926403915789) (lf 59926403915789)) (node (lf 62128917192781) (lf 127550328307720) (lf 62128917192781) (lf 62128917192781)) (lf 7584210993) (lf 13087522846))) (node (node (node (lf 1597579) (lf 954848892573876252) (lf 1597579) (lf 1597579)) (node (lf 1098981675319574692) (lf 138551887888456) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1826971) (lf 936838887815708708) (lf 1826971) (lf 1826971)) (lf 8121131065)) (node (node (lf 11745353871) (lf 8264952078723155656732) (lf 11745353871) (lf 11745353871)) (node (lf 12819226783) (lf 1098963530625744908) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 9076897076931306881104) (lf 7852597349) (lf 7852597349)) (lf 3260709)) (node (node (lf 10773348927598900822020) (lf 1117002670025932872) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13758980235) (lf 1062946279485440048) (lf 13758980235) (lf 13758980235)) (lf 7315742795) (lf 3260777)) (node (node (lf 1433647) (lf 138550143057966) (lf 1433647) (lf 1433647)) (node (lf 132505178546321) (lf 129749620293640) (lf 132505178546321) (lf 132505178546321)) (lf 132507057856721) (lf 783720904101576748))) (node (node (node (lf 1105927) (lf 918828891647868972) (lf 1105927) (lf 1105927)) (node (lf 135252682399910) (lf 136353669906516) (lf 135252682399910) (lf 135252682399910)) (node (lf 16980386013) (lf 936845484885475376) (lf 16980386013) (lf 16980386013)) (lf 1139548160517701820)) (node (node (lf 46731190509587) (lf 136349911810076) (lf 46731190509587) (lf 46731190509587)) (node (lf 46734412161093) (lf 90170355646484) (lf 46734412161093) (lf 46734412161093)) (lf 16443547845) (lf 3424565)) (node (node (lf 100617059377319) (lf 95669054717996) (lf 100617059377319) (lf 100617059377319)) (node (lf 130305886871749) (lf 1098986071620747332) (lf 130305886871749) (lf 130305886871749)) (lf 132507057823949) (lf 3211639)) (node (node (lf 8781442908838841073806) (lf 116560312827956) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308434414017740820) (lf 1107999865461932040) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 68727597867093) (lf 918829986596020270))) (node (node (node (lf 1188989884648439812) (lf 864791193677463606) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1548443) (lf 96767426125872) (lf 1548443) (lf 1548443)) (node (lf 1585320401457348688) (lf 1044949469739221048) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3318163)) (node (node (lf 1286173) (lf 8265060166213724373022) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 114359611818006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577798375) (lf 3227973)) (node (node (lf 127555161366694) (lf 109962706092076) (lf 127555161366694) (lf 127555161366694)) (node (lf 14027382927) (lf 1071984265065775208) (lf 14027382927) (lf 14027382927)) (lf 13503521126143666995246) (lf 98965710602275)) (node (node (lf 106114751783081) (lf 138550679928886) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967038151) (lf 8560181039900245147660) (lf 14967038151) (lf 14967038151)) (lf 139104664461493) (lf 13423370312)))) (node (node (node (node (lf 286739) (lf 16643981379) (lf 286739) (lf 286739)) (node (lf 16308953267) (lf 123158187999296) (lf 16308953267) (lf 16308953267)) (node (lf 761939) (lf 114354578456598) (lf 761939) (lf 761939)) (lf 1117028513516011702)) (node (node (lf 7527046286980976582794) (lf 15033565280) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16980091061) (lf 85221546557452) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 8707800060372300988486) (lf 1876131) (lf 1876131)) (lf 3326231)) (node (node (lf 15101075601) (lf 1080962877890625588) (lf 15101075601) (lf 15101075601)) (node (lf 128106595147973) (lf 882796796832153638) (lf 128106595147973) (lf 128106595147973)) (lf 136904835899561) (lf 3440987)) (node (node (lf 90673421238057828838834188) (lf 9298023799943902789678) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027432137) (lf 114354578178056) (lf 14027432137) (lf 14027432137)) (lf 7584194609) (lf 105564391891008))) (node (node (node (lf 1409359877) (lf 94569275457580) (lf 1409359877) (lf 1409359877)) (node (lf 134153036538020) (lf 9150593979034708475980) (lf 134153036538020) (lf 134153036538020)) (node (lf 9224371956932425629850) (lf 8560226089090658467876) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16712130805)) (node (node (lf 11879456911) (lf 7896071240443822080028) (lf 11879456911) (lf 11879456911)) (node (lf 12953575601) (lf 738675560569667598) (lf 12953575601) (lf 12953575601)) (node (lf 7315693637) (lf 9076870070726705397868) (lf 7315693637) (lf 7315693637)) (lf 3211559)) (node (node (lf 99517145063557) (lf 13691584588) (lf 99517145063557) (lf 99517145063557)) (node (lf 1679437) (lf 107762541953080) (lf 1679437) (lf 1679437)) (lf 1941613) (lf 3195245)) (node (node (lf 61026184060943) (lf 8265006135112823734324) (lf 61026184060943) (lf 61026184060943)) (node (lf 5704933395) (lf 1062957271447273480) (lf 5704933395) (lf 5704933395)) (lf 1085498367919587504) (lf 900827139401121836))) (node (node (node (lf 4764803079) (lf 11543904300) (lf 4764803079) (lf 4764803079)) (node (lf 66524816023607) (lf 9298276023513268551766) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353229) (lf 8707746005082144538672) (lf 16980353229) (lf 16980353229)) (lf 8389599297)) (node (node (lf 30238650327059) (lf 7379472335485979164702) (lf 30238650327059) (lf 30238650327059)) (node (lf 97926681115943859833552900) (lf 107762541953044) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7449944167) (lf 3211577)) (node (node (lf 127005875314855) (lf 9297969755648862617644) (lf 127005875314855) (lf 127005875314855)) (node (lf 130306960629957) (lf 1062958374113345606) (lf 130306960629957) (lf 130306960629957)) (lf 132507057627309) (lf 3342711)) (node (node (lf 1450033) (lf 131953475846196) (lf 1450033) (lf 1450033)) (node (lf 134704470319301) (lf 1071986461069115400) (lf 134704470319301) (lf 134704470319301)) (lf 112434676557187077582389300) (lf 12080144436))) (node (node (node (lf 1006739467) (lf 900825488254632000) (lf 1006739467) (lf 1006739467)) (node (lf 1466539) (lf 10402037768) (lf 1466539) (lf 1466539)) (node (lf 1843409) (lf 1108015258624950328) (lf 1843409) (lf 1843409)) (lf 3178761)) (node (node (lf 85837127663780156267462668) (lf 138549069316126) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15503909063) (lf 747687708499165220) (lf 15503909063) (lf 15503909063)) (lf 16040911047) (lf 3162439)) (node (node (lf 11745468587) (lf 9150503889449974857772) (lf 11745468587) (lf 11745468587)) (node (lf 13624729743) (lf 1099008061853302892) (lf 13624729743) (lf 13624729743)) (lf 132507192090799) (lf 116557896908835)) (node (node (lf 132503030849681) (lf 109964048269376) (lf 132503030849681) (lf 132503030849681)) (node (lf 15101255893) (lf 7674584203072756809742) (lf 15101255893) (lf 15101255893)) (lf 9298276040563618382004) (lf 13691543628)))) (node (node (node (node (lf 1204357) (lf 16913031292) (lf 1204357) (lf 1204357)) (node (lf 31339638464533) (lf 138551351017536) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608356753915930) (lf 936857579513495574) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2039929)) (node (node (lf 25840603750411) (lf 86871887822876) (lf 25840603750411) (lf 25840603750411)) (node (lf 4362592303) (lf 792718755963994124) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 9003056051943247773766) (lf 1892515) (lf 1892515)) (lf 3473693)) (node (node (lf 1351843) (lf 1008906383364194358) (lf 1351843) (lf 1351843)) (node (lf 14027399365) (lf 1062940781927301158) (lf 14027399365) (lf 14027399365)) (lf 132506789159081) (lf 3408225)) (node (node (lf 130304007577765) (lf 109962840309806) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948553) (lf 1062940778772611080) (lf 16174948553) (lf 16174948553)) (lf 62129454063665) (lf 112161461657676))) (node (node (node (lf 4630618117) (lf 112161461502028) (lf 4630618117) (lf 4630618117)) (node (lf 65424767508503) (lf 136353133035596) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389402717) (lf 9076734923155465437220) (lf 8389402717) (lf 8389402717)) (lf 2072827)) (node (node (lf 14026940557) (lf 109961632350236) (lf 14026940557) (lf 14026940557)) (node (lf 581699) (lf 882790748645785614) (lf 581699) (lf 581699)) (lf 6778560549) (lf 3326247)) (node (node (lf 8412526040113757855906) (lf 15033761888) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535388872717) (lf 129752774836280) (lf 44535388872717) (lf 44535388872717)) (lf 110016382146554406048989228) (lf 3244399)) (node (node (lf 97318524477583) (lf 105565196386356) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134419) (lf 1044943972181000200) (lf 14430134419) (lf 14430134419)) (lf 1085497268139327664) (lf 1008913530458210348))) (node (node (node (lf 2617434119) (lf 1080959577745129518) (lf 2617434119) (lf 2617434119)) (node (lf 1405189058732695606) (lf 9298276029010826690656) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1826911) (lf 9076861030542101807152) (lf 1826911) (lf 1826911)) (lf 8121098337)) (node (node (lf 10256777044238822162438) (lf 8264952079822667284510) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8412670172896167502018) (lf 129752774836244) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7986864231) (lf 3473723)) (node (node (lf 8486322024707295297670) (lf 7822284272944942678060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707800064226900869260) (lf 1130531063778312272) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9298240007368016167116) (lf 3416479)) (node (node (lf 62126769446957) (lf 8265006136212335362102) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098999269653364932) (lf 7674584201973245181964) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 136905641320629) (lf 900827140743299136))) (node (node (node (lf 24740957888523) (lf 12886081600) (lf 24740957888523) (lf 24740957888523)) (node (lf 4362575925) (lf 96767425511432) (lf 4362575925) (lf 4362575925)) (node (lf 827459) (lf 9002902928456405270596) (lf 827459) (lf 827459)) (lf 3293449)) (node (node (lf 10551960982613777399822) (lf 918828893258481708) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 44535120453701) (lf 891802896575283236) (lf 44535120453701) (lf 44535120453701)) (lf 15503777959) (lf 3342663)) (node (node (lf 1417261) (lf 117659287601196) (lf 1417261) (lf 1417261)) (node (lf 999913480043151502) (lf 1130538762238869612) (lf 999913480043151502) (lf 999913480043151502)) (lf 16040943791) (lf 1179715)) (node (node (lf 132504104607917) (lf 9150503900445091135552) (lf 132504104607917) (lf 132504104607917)) (node (lf 1843415) (lf 9076861011850404134926) (lf 1843415) (lf 1843415)) (lf 2023543) (lf 14227767363)))) (node (node (node (node (lf 1204359) (lf 819740903752515612) (lf 1204359) (lf 1204359)) (node (lf 93089501971846011145191444) (lf 123158724870216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 2056413) (lf 1098992666072973334) (lf 2056413) (lf 2056413)) (lf 8121147497)) (node (node (lf 96216999387275) (lf 7527046286976412385308) (lf 96216999387275) (lf 96216999387275)) (node (lf 4228243487) (lf 936833944040112140) (lf 4228243487) (lf 4228243487)) (node (lf 1990819) (lf 9003056057440805912656) (lf 1990819) (lf 1990819)) (lf 3440927)) (node (node (lf 1351717) (lf 900825489865244736) (lf 1351717) (lf 1351717)) (node (lf 1044949476249747652) (lf 882802294390292528) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 9150634525732254580904) (lf 3539303)) (node (node (lf 8707655931444491223180) (lf 117659421818926) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16174948497) (lf 107756703383560) (lf 16174948497) (lf 16174948497)) (lf 132507192107185) (lf 138551552704636))) (node (node (node (lf 11074117765) (lf 810742500590780460) (lf 11074117765) (lf 11074117765)) (node (lf 104465887019174) (lf 123159530176596) (lf 104465887019174) (lf 104465887019174)) (node (lf 6241755165) (lf 8707800042780114944038) (lf 6241755165) (lf 6241755165)) (lf 8389566573)) (node (node (lf 1204243) (lf 116558702215196) (lf 1204243) (lf 1204243)) (node (lf 1630403) (lf 1062934733740933134) (lf 1630403) (lf 1630403)) (lf 15638241445) (lf 3178801)) (node (node (lf 1368103) (lf 6641611587432091074604) (lf 1368103) (lf 1368103)) (node (lf 100344827885064449117683724) (lf 1044942876092203076) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 132507057873069) (lf 3482023)) (node (node (lf 131403384938639) (lf 109963242962996) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 1107994367903711240) (lf 64327135043605) (lf 64327135043605)) (lf 16443662547) (lf 11543273516))) (node (node (node (lf 13356032135) (lf 864790094165835828) (lf 13356032135) (lf 13356032135)) (node (lf 94905178124558540946620442) (lf 138554572243056) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843423) (lf 1062957271447273528) (lf 1843423) (lf 1843423)) (lf 3162371)) (node (node (lf 1286299) (lf 7896071241543333707806) (lf 1286299) (lf 1286299)) (node (lf 8412670172895966150788) (lf 91269867290646) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7986798631) (lf 3408193)) (node (node (lf 128104984289445) (lf 105564659515436) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027415751) (lf 1098992668690514000) (lf 14027415751) (lf 14027415751)) (lf 9298226494919463764140) (lf 94568939913260)) (node (node (lf 1369155863667154988) (lf 9150593966940080570422) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 65426780905495) (lf 936825693676175372) (lf 65426780905495) (lf 65426780905495)) (lf 139104933028053) (lf 13087801408))) (node (node (node (lf 9887797121270128132100) (lf 13422952520) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4094074909) (lf 114359611817992) (lf 4094074909) (lf 4094074909)) (node (lf 843843) (lf 9002947964452679057476) (lf 843843) (lf 843843)) (lf 3244301)) (node (node (lf 1581215) (lf 900815594260594734) (lf 1581215) (lf 1581215)) (node (lf 44535120453641) (lf 936838890701586468) (lf 44535120453641) (lf 44535120453641)) (lf 13282196222757368004680) (lf 3178833)) (node (node (lf 26941055082509) (lf 131952938975276) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978770662473870) (lf 1062926485121237000) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 7584211049) (lf 954870333855924252)) (node (node (lf 132504104607889) (lf 9298113881832055013440) (lf 132504104607889) (lf 132504104607889)) (node (lf 1843413) (lf 936857579513495572) (lf 1843413) (lf 1843413)) (lf 113038991888536552793096246) (lf 15033172035))))) (node (node (node (node (node (lf 155653) (lf 16107044931) (lf 155653) (lf 155653)) (node (lf 12148170899) (lf 117660629778496) (lf 12148170899) (lf 12148170899)) (node (lf 2040009) (lf 1062977062656868372) (lf 2040009) (lf 2040009)) (lf 136905775308983)) (node (node (lf 6346382602072256233604) (lf 14228258900) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953559197) (lf 134150821412872) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 9003074065242245660740) (lf 1925349) (lf 1925349)) (lf 3293461)) (node (node (lf 1581201) (lf 918833291304992820) (lf 1581201) (lf 1581201)) (node (lf 57729796874249) (lf 1098968479434702884) (lf 57729796874249) (lf 57729796874249)) (lf 132506789404841) (lf 3539285)) (node (node (lf 90671650296583557193433100) (lf 7379517380278345973806) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 62128917192777) (lf 129749619998728) (lf 62128917192777) (lf 62128917192777)) (lf 62129856716849) (lf 94569275613228))) (node (node (node (lf 7158066364012550996100) (lf 10470162460) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134153036538034) (lf 116561923440716) (lf 134153036538034) (lf 134153036538034)) (node (lf 1728715) (lf 7674728330355460833316) (lf 1728715) (lf 1728715)) (lf 66528306077753)) (node (node (lf 6420178585566483398790) (lf 98966515908636) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1581121) (lf 1107970729880502284) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 8781713156148537688168) (lf 7047258181) (lf 7047258181)) (lf 3309861)) (node (node (lf 88255274414894044026257412) (lf 13423149128) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1925323) (lf 1071953478740197424) (lf 1925323) (lf 1925323)) (lf 109412288176133265261412394) (lf 3309929)) (node (node (lf 26941189316623) (lf 8264961099116549947444) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353681) (lf 891820483057057800) (lf 132506252353681) (lf 132506252353681)) (lf 132507057856689) (lf 783720897659125804))) (node (node (node (lf 1006706695) (lf 954857688666898476) (lf 1006706695) (lf 1006706695)) (node (lf 1107989974220161190) (lf 138552693194836) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832804045) (lf 7305793455477668479024) (lf 14832804045) (lf 14832804045)) (lf 9335178535360133824700)) (node (node (lf 46732801187861) (lf 138548935098396) (lf 46732801187861) (lf 46732801187861)) (node (lf 97926090784102505085681668) (lf 91269867290644) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16443547813) (lf 3359031)) (node (node (lf 96218610196615) (lf 7084360466799689891884) (lf 96218610196615) (lf 96218610196615)) (node (lf 121510062301381) (lf 1107993270875504708) (lf 121510062301381) (lf 121510062301381)) (lf 132507057823917) (lf 3228023)) (node (node (lf 8781505959783715651726) (lf 9150593965840568942644) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762974726246480931749908) (lf 1062977062656868360) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 68727597867061) (lf 918841538044854318))) (node (node (node (lf 1188989884648439812) (lf 900819990696493110) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1564851) (lf 129752774959212) (lf 1564851) (lf 1564851)) (node (lf 1843423) (lf 1062963868517138488) (lf 1843423) (lf 1843423)) (lf 3326211)) (node (node (lf 10478020865789331144716) (lf 123155906297886) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14430052551) (lf 127553751547926) (lf 14430052551) (lf 14430052551)) (lf 15638257863) (lf 3260741)) (node (node (lf 127555161366692) (lf 7822338316140471222316) (lf 127555161366692) (lf 127555161366692)) (node (lf 14966988943) (lf 1099005862830047336) (lf 14966988943) (lf 14966988943)) (lf 1648379043718709294) (lf 109960827043875)) (node (node (lf 97318524493969) (lf 7527172407557188288576) (lf 97318524493969) (lf 97318524493969)) (node (lf 16577650887) (lf 8560226075896518934540) (lf 16577650887) (lf 16577650887)) (lf 139104664330421) (lf 1080976073842098252)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16644595832) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1482805) (lf 131954281152576) (lf 1482805) (lf 1482805)) (node (lf 761931) (lf 936856480001851414) (lf 761931) (lf 761931)) (lf 9150697582724241866934)) (node (node (lf 7527046286980775231620) (lf 16107307120) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16980091053) (lf 85221546573836) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 9002947965552190685254) (lf 1925351) (lf 1925351)) (lf 3375389)) (node (node (lf 1008911880251736208) (lf 12080971828) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 14027399367) (lf 891803996086911014) (lf 14027399367) (lf 14027399367)) (lf 128108474212521) (lf 3539291)) (node (node (lf 97318390292645) (lf 105564793733166) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206733) (lf 127550328324104) (lf 15101206733) (lf 15101206733)) (lf 62129722499121) (lf 109962437656611))) (node (node (node (lf 2483101701) (lf 95668787085358) (lf 2483101701) (lf 2483101701)) (node (lf 1499191) (lf 123158993305676) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 8707800041680603316260) (lf 1810525) (lf 1810525)) (lf 16712130793)) (node (node (lf 14026940559) (lf 105563585773596) (lf 14026940559) (lf 14026940559)) (node (lf 12953559217) (lf 747682759824424974) (lf 12953559217) (lf 12953559217)) (node (lf 7315693605) (lf 9076897092324469669996) (lf 7315693605) (lf 7315693605)) (lf 3227943)) (node (node (lf 125905424130181) (lf 14362673238) (lf 125905424130181) (lf 125905424130181)) (node (lf 44535388921925) (lf 108862053597240) (lf 44535388921925) (lf 44535388921925)) (lf 68727060930637) (lf 3244397)) (node (node (lf 61026049777679) (lf 8855301945472603127860) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430150867) (lf 1098986069003108360) (lf 14430150867) (lf 14430150867)) (lf 8892402629997261095088) (lf 918828887084204067))) (node (node (node (lf 1543626759) (lf 864786795630952494) (lf 1543626759) (lf 1543626759)) (node (lf 66524816023605) (lf 136353804124246) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832738461) (lf 8560181059691454447664) (lf 14832738461) (lf 14832738461)) (lf 8389533793)) (node (node (lf 47830836371475) (lf 7527046288075924013086) (lf 47830836371475) (lf 47830836371475)) (node (lf 112713432342661) (lf 108862053597204) (lf 112713432342661) (lf 112713432342661)) (lf 7986815079) (lf 3277113)) (node (node (lf 8486322024707362447522) (lf 98967589650476) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 121509793800333) (lf 1071965573368102982) (lf 121509793800333) (lf 121509793800333)) (lf 139104127590605) (lf 3449251)) (node (node (lf 35737416622125) (lf 9298276004821570879540) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832804037) (lf 1099008059235991560) (lf 14832804037) (lf 14832804037)) (lf 112434676557187077582258228) (lf 13087703092))) (node (node (node (lf 5033287691) (lf 954868683783176256) (lf 5033287691) (lf 5033287691)) (node (lf 1466523) (lf 10402054152) (lf 1466523) (lf 1466523)) (node (lf 843877) (lf 7674737355146901635140) (lf 843877) (lf 843877)) (lf 3211529)) (node (node (lf 990895282651873420) (lf 783720904437121068) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14430036103) (lf 792723704772952100) (lf 14430036103) (lf 14430036103)) (lf 16040911015) (lf 3227975)) (node (node (lf 15772000427) (lf 9298077842039919706156) (lf 15772000427) (lf 15772000427)) (node (lf 14966907023) (lf 1108015258624950299) (lf 14966907023) (lf 14966907023)) (lf 16175194343) (lf 131951059927107)) (node (node (lf 97318390276241) (lf 7822338327135587500096) (lf 97318390276241) (lf 97318390276241)) (node (lf 16711868629) (lf 8707745986390446866446) (lf 16711868629) (lf 16711868629)) (lf 9150688575524852891828) (lf 13690830915)))) (node (node (node (node (lf 1335429) (lf 774704907478728732) (lf 1335429) (lf 1335429)) (node (lf 64325255864357) (lf 8855355999663247949896) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827037) (lf 1044943972181000214) (lf 1827037) (lf 1827037)) (lf 8121147509)) (node (node (lf 9961448981879698046982) (lf 900812294920405020) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4362592287) (lf 85221546852364) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 9076843028238220197958) (lf 1990891) (lf 1990891)) (lf 3522845)) (node (node (lf 1368227) (lf 1080963977402253366) (lf 1368227) (lf 1368227)) (node (lf 128107132035269) (lf 1071947981182058534) (lf 128107132035269) (lf 128107132035269)) (lf 9150666052579048063176) (lf 3473761)) (node (node (lf 130303739076749) (lf 8855355985369596788782) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399313) (lf 882802288551657480) (lf 14027399313) (lf 14027399313)) (lf 7583965233) (lf 112163273637964))) (node (node (node (lf 2483200005) (lf 131952670802032) (lf 2483200005) (lf 2483200005)) (node (lf 65424633159703) (lf 138552156323916) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321693) (lf 8707908128071660404772) (lf 6510321693) (lf 6510321693)) (lf 2056435)) (node (node (lf 114910844559501) (lf 7822338307344378200092) (lf 114910844559501) (lf 114910844559501)) (node (lf 614467) (lf 891797947900542990) (lf 614467) (lf 614467)) (lf 15906709733) (lf 3391789)) (node (node (lf 8412490009117514285188) (lf 16107503728) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928820162573) (lf 130852286480440) (lf 59928820162573) (lf 59928820162573)) (lf 110016824881924623227781164) (lf 3285391)) (node (node (lf 131403519221927) (lf 7527172400960118521908) (lf 131403519221927) (lf 131403519221927)) (node (lf 8929188018558074372242) (lf 1062958370958917640) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1990771) (lf 1080958479508570156))) (node (node (node (lf 4765048839) (lf 1116988374764159022) (lf 4765048839) (lf 4765048839)) (node (lf 1405189058732695604) (lf 136354475212896) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 6510338135) (lf 891820483057057848) (lf 6510338135) (lf 6510338135)) (lf 8121098305)) (node (node (lf 1269787) (lf 98966650126366) (lf 1269787) (lf 1269787)) (node (lf 7822338331541218279556) (lf 130852286480404) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7449927751) (lf 3522875)) (node (node (lf 97318121824421) (lf 7896071249239915102252) (lf 97318121824421) (lf 97318121824421)) (node (lf 8707854109071898132620) (lf 1062963871671484496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9298240007368016167084) (lf 3383707)) (node (node (lf 1369129474381430828) (lf 105565330604086) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1761367) (lf 747674507715854348) (lf 1761367) (lf 1761367)) (lf 139104664576213) (lf 918841539252813888))) (node (node (node (lf 42334217805837) (lf 918844284810657864) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362575917) (lf 10402332680) (lf 4362575917) (lf 4362575917)) (node (lf 827427) (lf 9076689904751377694788) (lf 827427) (lf 827427)) (lf 3326217)) (node (node (lf 999903581552459918) (lf 1080958479844114476) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729259987013) (lf 1130512369127571492) (lf 57729259987013) (lf 57729259987013)) (lf 1908841) (lf 3162443)) (node (node (lf 26941055131685) (lf 8855446056262632734764) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071971074081079438) (lf 1099009161364930670) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 1080995317913796782) (lf 1597584)) (node (node (lf 132503030833297) (lf 112163071557696) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761481) (lf 936838887815544852) (lf 1761481) (lf 1761481)) (lf 66528440148023) (lf 14228676692)))) (node (node (node (node (lf 1335431) (lf 864776900026302492) (lf 1335431) (lf 1335431)) (node (lf 93091568025198314593337380) (lf 131954818023496) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810587) (lf 1108015258624950294) (lf 1810587) (lf 1810587)) (lf 8121147449)) (node (node (lf 9731956875) (lf 8264916049926136627228) (lf 9731956875) (lf 9731956875)) (node (lf 12953575607) (lf 1044920335097200652) (lf 12953575607) (lf 12953575607)) (node (lf 8929278100447367282850) (lf 9076843033735778336848) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178789)) (node (node (lf 10773132750418740527108) (lf 1080969474960392256) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12175328511995280900106) (lf 891809493645049904) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 9150666052579047833768) (lf 3178857)) (node (node (lf 8707709976289488486540) (lf 123156980039726) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724066449) (lf 108856349229064) (lf 114912724066449) (lf 114912724066449)) (lf 132507192074449) (lf 1376419))) (node (node (node (lf 13221601413) (lf 819749699845537836) (lf 13221601413) (lf 13221601413)) (node (lf 1107989974220161190) (lf 9298239993616737894484) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8389369885) (lf 9002947947960004640806) (lf 8389369885) (lf 8389369885)) (lf 1139548161054703836)) (node (node (lf 1543675923) (lf 117658213859356) (lf 1543675923) (lf 1543675923)) (node (lf 1663171) (lf 1071941932995690510) (lf 1663171) (lf 1663171)) (lf 16443613413) (lf 3211569)) (node (node (lf 10846928735012479320070) (lf 7379481350381815316524) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 100344827939107644646129676) (lf 1062957274601717828) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 139104127639757) (lf 3195253)) (node (node (lf 131404458745999) (lf 8265060178308352278580) (lf 131404458745999) (lf 131404458745999)) (node (lf 12544308438262509879364) (lf 1044949469739221000) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16577880275) (lf 13087637548))) (node (node (node (lf 108862792384647) (lf 900818891184865332) (lf 108862792384647) (lf 108862792384647)) (node (lf 1564861) (lf 138555109113976) (lf 1564861) (lf 1564861)) (node (lf 1827031) (lf 1107993268392067128) (lf 1827031) (lf 1827031)) (lf 3195139)) (node (node (lf 1302683) (lf 8265006123018195828766) (lf 1302683) (lf 1302683)) (node (lf 1630279) (lf 96767425511446) (lf 1630279) (lf 1630279)) (lf 6912794663) (lf 3547567)) (node (node (lf 96768366002340) (lf 7527172396562072010796) (lf 96768366002340) (lf 96768366002340)) (node (lf 14027415695) (lf 1107999867945271376) (lf 14027415695) (lf 14027415695)) (lf 9298240007367613317292) (lf 94567664214060)) (node (node (lf 97318524526761) (lf 123157516910646) (lf 97318524526761) (lf 97318524526761)) (node (lf 12618104422856248672326) (lf 1071933684510556172) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 139104933028021) (lf 918844280247222307))) (node (node (node (lf 112709673787531) (lf 954875280852942924) (lf 112709673787531) (lf 112709673787531)) (node (lf 4094009373) (lf 127553751547912) (lf 4094009373) (lf 4094009373)) (node (lf 843811) (lf 9076734940747651481668) (lf 843811) (lf 843811)) (lf 3162383)) (node (node (lf 1843359) (lf 918829992770109486) (lf 1843359) (lf 1843359)) (node (lf 57729259986953) (lf 1130517866685792292) (lf 57729259986953) (lf 57729259986953)) (lf 13282196226605860044872) (lf 3211601)) (node (node (lf 59926672416805) (lf 136350985551916) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 1062927584632881160) (lf 1712209) (lf 1712209)) (lf 62129856913489) (lf 10469531676)) (node (node (lf 8855234388183685070992) (lf 116561118134336) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1745097) (lf 1044943972181000212) (lf 1745097) (lf 1745097)) (lf 13798705064517816729654) (lf 15033983072))))) (node (node (node (node (node (lf 90119) (lf 16107724912) (lf 90119) (lf 90119)) (node (lf 16308936883) (lf 9150593972437638709312) (lf 16308936883) (lf 16308936883)) (node (lf 1117015867253227720) (lf 1108015258624950292) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 1117028513516142806)) (node (node (lf 7526974222789667537028) (lf 1080981567977685078) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16980123837) (lf 135250333057032) (lf 16980123837) (lf 16980123837)) (node (lf 1990885) (lf 9076861041537218084932) (lf 1990885) (lf 1990885)) (lf 3162391)) (node (node (lf 1843345) (lf 954862088324022324) (lf 1843345) (lf 1843345)) (node (lf 114912455614661) (lf 1107975678689460260) (lf 114912455614661) (lf 114912455614661)) (lf 136904835915945) (lf 3424599)) (node (node (lf 90673421238059478307651620) (lf 7527091332868290822190) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1513271052884082760) (lf 107756703105032) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 7584194665) (lf 107213927809068))) (node (node (node (lf 1089541) (lf 900806796556959774) (lf 1089541) (lf 1089541)) (node (lf 134152566751396) (lf 8265105227498765598796) (lf 134152566751396) (lf 134152566751396)) (node (lf 1728667) (lf 7674737337554715590692) (lf 1728667) (lf 1728667)) (lf 8121032761)) (node (node (lf 9731956877) (lf 100066027552796) (lf 9731956877) (lf 9731956877)) (node (lf 4362543153) (lf 85221680775182) (lf 4362543153) (lf 4362543153)) (node (lf 7047258149) (lf 9003074085033454960744) (lf 7047258149) (lf 7047258149)) (lf 3326245)) (node (node (lf 99517413531813) (lf 954875282463555660) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663115) (lf 1098975076504469552) (lf 1663115) (lf 1663115)) (lf 16040960235) (lf 3342697)) (node (node (lf 61026184060967) (lf 7527136372163099492404) (lf 61026184060967) (lf 61026184060967)) (node (lf 8855446076609772716176) (lf 936856480001851400) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 132506789224625) (lf 878297596391964716))) (node (node (node (lf 1543577607) (lf 1008900884195442732) (lf 1543577607) (lf 1543577607)) (node (lf 35737953558581) (lf 123159664394326) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353237) (lf 7674728336952530599984) (lf 16980353237) (lf 16980353237)) (lf 8389599345)) (node (node (lf 10182836931262867980292) (lf 783718704742776862) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 97926681079912863791333380) (lf 96767425511444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15369543845) (lf 3424567)) (node (node (lf 127005338443943) (lf 7527082324569524437036) (lf 127005338443943) (lf 127005338443943)) (node (lf 130306155323589) (lf 936857584546742342) (lf 130306155323589) (lf 130306155323589)) (lf 139104396091597) (lf 3252619)) (node (node (lf 8781505959783715618958) (lf 9298167918430513791028) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308438262509764628) (lf 1099005860212703240) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 66528305913909) (lf 1080971124630487086))) (node (node (node (lf 145140366778374) (lf 918834389206007862) (lf 145140366778374) (lf 145140366778374)) (node (lf 1564843) (lf 85221546491912) (lf 1564843) (lf 1564843)) (node (lf 15101305041) (lf 1098992666072973368) (lf 15101305041) (lf 15101305041)) (lf 3350935)) (node (node (lf 10478164998020038606868) (lf 131951999451166) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 15503794375) (lf 129752774836246) (lf 15503794375) (lf 15503794375)) (lf 15638257831) (lf 3293509)) (node (node (lf 1400875) (lf 8265060173910305767468) (lf 1400875) (lf 1400875)) (node (lf 16040730767) (lf 1108013062084804712) (lf 16040730767) (lf 16040730767)) (lf 1648379043718676526) (lf 109962102702152)) (node (node (lf 132503030849705) (lf 7896107289032050409536) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804116164807) (lf 8707800028486463782924) (lf 135804116164807) (lf 135804116164807)) (lf 9298276040563618513108) (lf 1117004865827602499)))) (node (node (node (node (lf 1106053) (lf 16912769148) (lf 1106053) (lf 1106053)) (node (lf 31339638579237) (lf 9298276011418640646208) (lf 31339638579237) (lf 31339638579237)) (node (lf 1007709) (lf 1044942872669356054) (lf 1007709) (lf 1007709)) (lf 1117028512710705334)) (node (node (lf 7527046286980976582788) (lf 16644178040) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16980091037) (lf 738675560435449868) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 9076734941847163109446) (lf 1990887) (lf 1990887)) (lf 3391773)) (node (node (lf 303139) (lf 900819992307105846) (lf 303139) (lf 303139)) (node (lf 128107132035271) (lf 936839992360697894) (lf 128107132035271) (lf 128107132035271)) (lf 136905372803273) (lf 3318163)) (node (node (lf 103915728511141) (lf 7527172397661583638574) (lf 103915728511141) (lf 103915728511141)) (node (lf 16174948557) (lf 936838887815544840) (lf 16174948557) (lf 16174948557)) (lf 7584161873) (lf 109962438402120))) (node (node (node (lf 4630585349) (lf 98967321968692) (lf 4630585349) (lf 4630585349)) (node (lf 31339772698647) (lf 131955086458956) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321749) (lf 8781587017975575740452) (lf 6510321749) (lf 6510321749)) (lf 16712114409)) (node (node (lf 114910844559503) (lf 7527172387765978988572) (lf 114910844559503) (lf 114910844559503)) (node (lf 106115624304816) (lf 792718756098211854) (lf 106115624304816) (lf 106115624304816)) (lf 7852564549) (lf 3260711)) (node (node (lf 99517413499013) (lf 1080987067146436704) (lf 99517413499013) (lf 99517413499013)) (node (lf 51132727140421) (lf 114359611818040) (lf 51132727140421) (lf 51132727140421)) (lf 62129722466349) (lf 3309933)) (node (node (lf 91277957943850287122169870) (lf 9150449850652492824628) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295916691) (lf 1107993268392067080) (lf 14295916691) (lf 14295916691)) (lf 1085498367919390896) (lf 918828892922937388))) (node (node (node (lf 2617368583) (lf 900815592649981998) (lf 2617368583) (lf 2617368583)) (node (lf 1405158271937331252) (lf 138552827412566) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 16980353181) (lf 8707800048277673082928) (lf 16980353181) (lf 16980353181)) (lf 8389533761)) (node (node (lf 47832447049751) (lf 7379481342685233922078) (lf 47832447049751) (lf 47832447049751)) (node (lf 117111478853765) (lf 114359611818004) (lf 117111478853765) (lf 117111478853765)) (lf 7047274567) (lf 3309881)) (node (node (lf 8486285992611741450374) (lf 7527091331768779194412) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707854109071898132676) (lf 1107994370387132486) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104127590573) (lf 3187075)) (node (node (lf 62125695688749) (lf 136351522422836) (lf 62125695688749) (lf 62125695688749)) (node (lf 16443416773) (lf 1108015258624950280) (lf 16443416773) (lf 16443416773)) (lf 112434676557187076642734132) (lf 878307492667850806))) (node (node (node (lf 9597722763) (lf 1080969473349779520) (lf 9597722763) (lf 9597722763)) (node (lf 1400987) (lf 90170355646472) (lf 1400987) (lf 1400987)) (node (lf 876645) (lf 8560181070686570725444) (lf 876645) (lf 876645)) (lf 3227913)) (node (node (lf 1302559) (lf 864785697729937452) (lf 1302559) (lf 1302559)) (node (lf 8486466154191170060422) (lf 90170355810340) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16577781959) (lf 3260743)) (node (node (lf 11745452171) (lf 112161729380396) (lf 11745452171) (lf 11745452171)) (node (lf 16040648847) (lf 1108015261108060268) (lf 16040648847) (lf 16040648847)) (lf 132507192058031) (lf 1179683)) (node (node (lf 132503030833321) (lf 7896125303430559924288) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761493) (lf 8707800029585975410702) (lf 1761493) (lf 1761493)) (lf 9298262528114529304756) (lf 13691805772)))) (node (node (node (node (lf 1597573) (lf 783712106733486108) (lf 1597573) (lf 1597573)) (node (lf 64325255864341) (lf 112163608428616) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810643) (lf 1044949469739221014) (lf 1810643) (lf 1810643)) (lf 66528440393833)) (node (node (lf 1215988393071165446) (lf 918826693429919772) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 4228309039) (lf 882790748511567884) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 9076861042636729712710) (lf 1925315) (lf 1925315)) (lf 3359007)) (node (node (lf 1400995) (lf 1116992774421282870) (lf 1400995) (lf 1400995)) (node (lf 15638012101) (lf 1098969578946330662) (lf 15638012101) (lf 15638012101)) (lf 9150666052579048063144) (lf 3195235)) (node (node (lf 6936768500368374268044) (lf 112161863598126) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16175079633) (lf 891809487940616200) (lf 16175079633) (lf 16175079633)) (lf 132507192107241) (lf 131952670957680))) (node (node (node (lf 4630683653) (lf 1376400) (lf 4630683653) (lf 4630683653)) (node (lf 93696104730989123407855654) (lf 9150593983432754987092) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241820749) (lf 9076861023945032040484) (lf 6241820749) (lf 6241820749)) (lf 2056427)) (node (node (lf 14027202705) (lf 112160655638556) (lf 14027202705) (lf 14027202705)) (node (lf 680003) (lf 936833944174329870) (lf 680003) (lf 680003)) (lf 16443580645) (lf 3457325)) (node (node (lf 8412526037914533249156) (lf 16644374648) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 59928551661581) (lf 891820488761327684) (lf 59928551661581) (lf 59928551661581)) (lf 139104396091627) (lf 3309935)) (node (node (lf 131403519221903) (lf 7896107282434980642868) (lf 131403519221903) (lf 131403519221903)) (node (lf 1744981) (lf 1071965570347876360) (lf 1744981) (lf 1744981)) (lf 7986913395) (lf 1080971124496269356))) (node (node (node (lf 11208351879) (lf 11678122030) (lf 11208351879) (lf 11208351879)) (node (lf 417835) (lf 138553498501216) (lf 417835) (lf 417835)) (node (lf 6510338079) (lf 936856480001851448) (lf 6510338079) (lf 6510338079)) (lf 8120967233)) (node (node (lf 237595) (lf 8264961087021922041886) (lf 237595) (lf 237595)) (node (lf 8412634141899923931268) (lf 134150821412884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449927719) (lf 3350935)) (node (node (lf 128104447402149) (lf 8855301941074556616748) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854107422429315212) (lf 1130533262801600592) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8855504637150434525356) (lf 107214463729699)) (node (node (lf 1369155862660497452) (lf 8265060179407863906358) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 65426781003799) (lf 882782497342423052) (lf 65426781003799) (lf 65426781003799)) (lf 139104664576181) (lf 12886237248))) (node (node (node (lf 9887652997285959254020) (lf 954873081829687368) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362575901) (lf 107762541953032) (lf 4362575901) (lf 4362575901)) (node (lf 876647) (lf 8560226106682844512324) (lf 876647) (lf 876647)) (lf 3178765)) (node (node (lf 1302685) (lf 11544100908) (lf 1302685) (lf 1302685)) (node (lf 40136939708425) (lf 936838887815544859) (lf 40136939708425) (lf 40136939708425)) (lf 13282196226605860044900) (lf 3440973)) (node (node (lf 24741897609229) (lf 123156845821996) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978771065159822) (lf 1108016360619688046) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 1974385) (lf 92369916755996)) (node (node (lf 132504104607913) (lf 7896161332227578953792) (lf 132504104607913) (lf 132504104607913)) (node (lf 2040023) (lf 114354578456596) (lf 2040023) (lf 2040023)) (lf 13798705064518622167094) (lf 14362894422)))) (node (node (node (node (lf 1597575) (lf 900805697045331996) (lf 1597575) (lf 1597575)) (node (lf 93091568025198314593337364) (lf 9298276015816687157320) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827027) (lf 7674593222366639472676) (lf 1827027) (lf 1827027)) (lf 66528440295481)) (node (node (lf 9731956871) (lf 8855220867485170778140) (lf 9731956871) (lf 9731956871)) (node (lf 12953575599) (lf 1062934733606715404) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 9003074071839315427408) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 10773348927599370608674) (lf 12886278208) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1679563) (lf 936845489918836784) (lf 1679563) (lf 1679563)) (lf 9150666052578913616040) (lf 3211625)) (node (node (lf 8707709974640019669132) (lf 131953073193006) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132506252353741) (lf 114354578456584) (lf 132506252353741) (lf 132506252353741)) (lf 132507192074417) (lf 1597608))) (node (node (node (lf 13221798021) (lf 864785696119324716) (lf 13221798021) (lf 13221798021)) (node (lf 135252682399922) (lf 131955623329876) (lf 135252682399922) (lf 135252682399922)) (node (lf 15101305045) (lf 8707908129171172032550) (lf 15101305045) (lf 15101305045)) (lf 1139548161054703804)) (node (node (lf 115460667555987) (lf 123155772080156) (lf 115460667555987) (lf 115460667555987)) (node (lf 1728707) (lf 1130534357884059662) (lf 1728707) (lf 1728707)) (lf 15906676933) (lf 3244337)) (node (node (lf 10847144907794593103878) (lf 7527055302971760164908) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100344827939109294114897932) (lf 1130533261996294212) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 139104127639725) (lf 3277173)) (node (node (lf 7010555477762724118670) (lf 112162266251316) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544200348022960848916) (lf 1062963868517138440) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 9224480056519836713138) (lf 900827139535339566))) (node (node (node (lf 145136138895364) (lf 918833289694380084) (lf 145136138895364) (lf 145136138895364)) (node (lf 1548467) (lf 10402881544) (lf 1548467) (lf 1548467)) (node (lf 1826975) (lf 936857579513495608) (lf 1826975) (lf 1826975)) (lf 3219847)) (node (node (lf 1269907) (lf 105563719991326) (lf 1269907) (lf 1269907)) (node (lf 12027664485213765386246) (lf 107762541953046) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 108203214782563847118569510) (lf 3178821)) (node (node (lf 1044931881915957412) (lf 7822320301741961707564) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14966988999) (lf 1062977065811017832) (lf 14966988999) (lf 14966988999)) (lf 1957999) (lf 107213927612460)) (node (node (lf 106114751783085) (lf 131953610063926) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104422856248672278) (lf 1107962482066391052) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 136905641205941) (lf 918844288233209928))) (node (node (node (lf 112709673787525) (lf 1117004867438575692) (lf 112709673787525) (lf 112709673787525)) (node (lf 8389107741) (lf 129752774836232) (lf 8389107741) (lf 8389107741)) (node (lf 942187) (lf 8707908145663846449220) (lf 942187) (lf 942187)) (lf 3244303)) (node (node (lf 1286289) (lf 963865989043896366) (lf 1286289) (lf 1286289)) (node (lf 57729796874309) (lf 1044925283906158628) (lf 57729796874309) (lf 57729796874309)) (lf 13282196226605860028488) (lf 3244369)) (node (node (lf 59926672416781) (lf 138550008840236) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750395977) (lf 108856348934152) (lf 53331750395977) (lf 53331750395977)) (lf 62129856913457) (lf 13087506460)) (node (node (lf 1466419) (lf 8265105220901695832128) (lf 1466419) (lf 1466419)) (node (lf 2040021) (lf 1044949469739221012) (lf 2040021) (lf 2040021)) (lf 136905775538391) (lf 1117024657037197379))))))
set_option maxRecDepth 524288 in
private def p23387 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb1e27282bb06220bbc1f283f71866366c51041d583aa307c6118c2709ba012c6998c0883ab30ac0ea8c271b2a18b426c41d5984630ac27381151a5a365c613804b056612d46ca80630cda19cc3a8870f0dc21cf43608da5045a05440a98159034630846d58d21184a0b1c19584d9034608b46d48c310c1212542da85570aa605cc31c81d5048e172a6d5c5771b313696613804b1b2a018c339870f0d9e19b43a886e11b2e0acc6d284d89b5316e43044da59b2a12d4128820d1b3e30c410b8bf49b3f16e46cf4d97984e365c6114da389ba34ea6cbc04b1b2a018c33a86d70de636940258d9500c619cc38786c10d9e19b43a886e10c260acc25a811509ce365c116824b02a2054c0ac81a3184207540ec81730aee348461282c70656155c2938583185d365e6d184b50c26139c6cb851702b230846ca82b31b51365e6ca82b30b4a308430e8da9186534b66158dab1b2d17f634786988bf334b437044798bfa11e42fc4dab9812011c033866b0e9e1a1c27282bb06220bbc1f28c33181236ac6d6c233184536ae27282bb06220bbc604804707aa034c05e8bf49b3718746114d97985a309c6118c2b0096365403186730e1e1ac46cd822d1b4e307c6cb86cf0cea1b5c379866d0ea21b841598c091ad630cc6ce84d5185e36346108da98c26188c1538c31049e12dc2dc820d1b3f17b41db83cf1b3d369e08884dd0281366e0258d9500c619cc38786c10cea1b5c3798d9b1b4b34dc60f4da38c3a30ca26ccc3309b234ea6d0c2a710e1367e1648c249b2f365c60f804b1b2a018c339870f0d821b3c6cd822d1846094c6ce84d5185e36341538c209b3b365469d4d9b89ce04540a8815302b2068c6108c230b16366615381d89b2f012c6ca8d8f9b1e018a6cac02b17e934ce088822f1a66019a6c9c1a5027d364602580671b1f19d436b86f31a6d36360da8d029ab308bc3128217081a35626c5c00f003e130c1e782d89b1319ac0324d878e1e1ac26c2c4950ae9360e27d8d8185c235fe68d871c9afb069c09f4d7b8cea1b5c37982e09af3085c0644d7785660b7a6b8cc09186608cc1ea8b8f008e35c40138d7597ea02f406986891ae71cd4338805e9ae33024619823307aa0aec1f782d9093e130c25c84bf186230ac61685b70c3213342fd87490e6a1c8c2c384f69adf16e4261849c845735ac11580d2997b0ae465e4005808e034c00280649adb0bc418484fb094a3092377c02d00522f4a115c22b0ddd35ae26c83db05c535a66a78d6780963596392806504871c3c3394241848209941214d63896e18bc28d4d61809a01ac00645e5821e17926acc1111ab1357e356867f8e8e19fa6aec111027e356e69880649ab3134402981409aaf044405e822f0282355606986af04571cd434442278456097c1134cd380b6334a6a9c315097214522f8c9330ca224e22f5c31f06e515762f884870bd515662ae84850ab11ade39d86b69aa317142e389fa9a9f133c27d4d4d898e04e26a5c06f01093526150823a9a8f120c6a2c4850ae9350e36b87268dd71d3c37582e08243043c01881830241183e03780888c17182c247860e9a830ae421f844105b51b5612d86dd0da91b1e3a686c69a7f01bc0434d3d81c2036c0434d2385c2348c0334d3b8096349269cc231028134de26e82e185660b8239fc7350e7d34d608a84ed093934ce0a08d31997219aa697c0630d3f1a7c696c7510cd91c8639086bf8e8e1afa695c4f9027e32e438e4d298e9e1aea693cd1b0df5349615982e100c6348e375874f0cd51c0e3a687029a430c5c28a4d1f89c2145a68ec2b1058d346e3a786ea9a33107421483509a2f043c09046698c6a19a2364c2b1094a0bfc16346698b7610aa2f2c213094e00d4091440d84a21aa43a786c8811f1794320408b81160044047433f8bc2175424e433b8676103419f43df87be19a434d4d15941629443278a568c87112c3214d138c66190432185b9097a127232fc00d0cbe1972688c4b905a5343e25d81570a3134362bf84cb09f9342e25381209a13169c187851c9a0f0f9417743cb87960f442154d0588c20432681c11509ce05640a74d018bf611c427d4cff85760c3c27282ee99fb33ac3654cfb8e6a1b3267cc3e1085533de15c8113007e009267ac4bf06960b4a679c445085533c63a886808e831c74398c74f0e61198e3318740957f2afc55e842a99df33ac38f4ced898e00fc16b46e78e1e1b9a675c7510d3d33a62dc860c8d4f0f9430646678cce1a9a672c36319d11a5e672869699c30a7c6704ce986c20712673c11502a533963aa871099c70454279815299c30a0c1574cdf8dc619ee3a3867a8d071a0c0644cdd8e6a1a0a396c7470e59336e2dc85e699b3110c1458cd78c66190a66ac7510dc1334e27981508013002400084ab0a660b1c39687470dc5334634787128d6b1d4c35a46698cd21c1a667c1e3055d3336373870f0d49332e361874d0d21332637087510e3d147e27185148a3b1474241851e8233045c08c8270997f32fc43c4cc784c20702662c6db0d1f1d4c3474cc3824e0a240cb4769857a0afc21547678ed21d9c0124cc187520f020b5c20302d60a241384cbf83a6210265ec4c305b132ee34e8cb98e9e1aa235cc73b0d711b6636c8cb78eaa1a5a65ac289033132ce06b843504ee039a658c321069d32be294826f0855) (q (ReplayFast.packedGroup 6 0x146c28a815d0aee167c2d28c2f185a135c0d6852105be0502129c00b183e308c5c78c2b00f2139415d801d05e20bbc1ea8cf505b230c4129804909b6186469642d980f200741788c2b09ca308c0058c1f19ea2e3c0248111096e146c28a815d0aee167c2d28c2f185a135c29081410d661b5c39c856084a712a4619400b801601e461584e5003a0bc415d805b0e79002e5c78c2b00f2016c61184e5003a0bc415d82ef07aa12a46198c090466011c1298c211b4a05646c686390a3a358c6178c250b4a30c41588c2d0b6e1864269800a84a7308c615807900b6302402384a9186608cc6ca861d054e017c171825282a718744f04079971e01e40a9800f003e309c00e82f118560bdc61284b907fe0b6203ccb8f02a6010c613801d05e230ac17b8c251b1630c45fa807909ce138c60f8c331846103610b8619081901e6613801d05ee309461584b905e201e428a43798ea21caa03cc153003e003c6158c27003a0bdc61284b905e20b6416b844517ea362c6188afd1846089c10b80790b4a30b431e863b0c46273203ccc23184e054c02185fb00ae30246b580791865054e0a98613184e30ac316862f0d9a2e3a1bac37508420de2366cc311866308c0258d9517ea089c10b86cd184210343a18c1e881b08c420686088e8730ac0ac890c8d9b0a9c12a8d730d991cce04c87178e9e19f2372c7470e651a160bf84ab066e36c2331c04b017a08d41ed8d551b4d054e0a98b8e80cf127c3728067042e1a1433185ce85bf158c35986d70e71054e6138153183e30246118d9500aa0b7c354c6a90e9e1a06335805e8cbb05fc19b807a80cf12dc61884b9184a1b9401b80668bf7307c6118055003a0bc461582f702ba309425c851b09c630cc6b58c0882a7054c0258b8e82a730ac273801d05e2054c0ac851b0972309417b8b8e82a7308c60485fb1812054c5c7807997d6308461584e7022a308c159801d05e20bdc6ca8c2500be0ae425c8d210cda1d4432e86790d02356c16c8d11007a0cac5fa8bd3017202f40358d6100f601e43b5817f018a30b43b185391ade089a171c2e30d99054e6118c0902a617ee6198d6b171d002e29085fb0e861d2c3a886d70e2e1a2c240800b01a535ae11983db1b2a35d2344c68905c71cd433841539842302461584e7022a308c00e82f1171e0bdc6ca8c25057212e4690851b00be19b4339866b0ea21c3c3a786810d821a1c6ad82d900220b8c1168153034636aa171cc0917ea02f46118c2b09ce007417880d301a20f54077840705c630c41138107042e21640a180a49ab70edc1e78bf51862019e05e8d78803b30ac033801d00b6307c02c8beb171e010c6118d5b1b2a18b40328c330ce6361c3044d5b983e308c604822f15f230846ad84db09ae30cc617859f1ad5172e27285ca9ad7139418883e50a2a121c3034d5b845e04446ad814095f304440d280011a6204f200ec067003a30aa4dcc1111b2526de2dc86068dcb12e425b8af918491a0e25a85270b2e155a115c46d05c100765c78c271812007461180431b2a0c5c20283f507fa30944db8d9518460acc02184e717ea02f43418c3307b608cc115468397ea308c4dc82e30dca30c439a821707761a0a4dccbf505c630c425783bb05910b8e25b85b90bda179c30682030516088200ecc09171e309c00e8c230086365417189b7983e019469882de85c7308c2738d6318622fd4113821705c618b41fb8c3307b626da171c62313710b7e1178da6803b010c60482b3171e365403286750dae1bcc6b58c330c5a19cc38786b10cda1d4434086e11846007400f8bf5017a0b8c06483b705be010c1ea840701fa041c41380cf10ca369c0a48c1e85c718b42718d950566083410b8c31096e16e428a8d9f0bd2127429b82e280cf019c5c74dbf822a334a696c6090b6e17ec69686b29b7b0ae416c46ed813219fc3764d299a521aa26ddc4b70a3536de3a786869b4b139424f81591b4a18e46db4db9845e05026dbcc2d095630926dacd951a4936ce18f83768c1304443044d5b9b2a356a6d8c5210a6536be0238c089a0706cc6814dad8922124c01246f19b0e1bc26d4cd951b2f012c03245cb8972172a683c45d085533d61178c0895f30eec61844a98576138c1888d06858f365403241d589aa0b82033cc2b03aa11d42368da91866019c27384a9185a0b1c6cb8c2705762bf457c83110c5e0bbc618845d07c20fb42578c251a2233d41a1842a9b5318b41634d9b80960b82254c2c7095218bc6184067983e012403386730e1e1ac40a08231184511ce1538252858f11bc236849f08e60b1c6cd4da582b2169428b42c789ca0c4428a85770b2e3024617804700ce19cc16385609b3b11b469d4d9b984e012c2368d229b2f11b46ce4473985a12ac61282b908e6139418582ef07aa0f945fa8c091866011c03380bd0cd61d3c3438dad01a511ce2398c2700960b8c2718c331b2a018c33a86d70de6365a171cc2d095630942548c31093e11cc236804b0572365418b83cf00c60b646888675002a00f436b86f305c60f54203844106aa0c846b78c331b2f35ac6044d3986161462696c6d70e95054608a81508e7b0fdc17747378cda018231cc4e5061612e428d400380060262163c70f0e6d075661582c703a9182626d8d3880d3149c2ab400180ce000403445cb8616145226cc2a704a9) (ReplayFast.packedGroup 6 0x1c9a3a9c7530e99034605e80d08df716541c346ed853a0aba115c03306660e1c37e86fb19aa346c115456388de158a212c05103aa06ac376441f883e10941bb45638356158a610c4cf094a360a60fc74d066613fa604c4ab00d600cc0bf807b19be34725fac4e1096a165c28b46c986621b2227fc4ff070d2fae18f834e97a7110c1da4b8f819a197a1b6c2e10afa0db257ecd1b0dc12bee2ca8d27070d1d36019874c95ef15dc1c344af895e0b2257accb902812446488809893c312e416b4923834a1cd2378c22f0de1081610280be922f138c31489b6922b0454012491388da3472488c67f0019243618f835089ff1b4c37144fd89fe11b427e476b95e62bd4215476386663472115c22b1a391d5632d86de8ea733243a74743809e1d0a3a8c4d1027d1d3e25284f88e0f13ac17746f18dc21bc4383474d86661b223a5c72b0dc11d26285862d0c5e1d1e2df849c8e7b107c21283728e771b8426e81a50e551cd604c8d5f027d1cae379840d027d1ca60da872789da053a386c4150e191c6e22d85ea8e3313cc177470f89ca0bba049c0930cbd1c3620c83728e170bf46b443d789a20f5a03cc4a100f11c2631b8cae8d0f0ae434346ff808a1d0a342c5790d091b7602489b88daf043c685408f8c66023a079c4b91a41039e06b80e681b30364079411f821e047a092c10f02490476087811c8247043c09140e981ae03a2075c0d701d5039606b80e4858b0ac416242cb85620b2a078c0d901e104f6088813c827f044409f46958dba1a52332c6d70cc919d636b86748df31cec37c46c38e9a1b0a330c7530cc11b463aa86d08d8b1d5436246f58e6a1d22369c7470dfd19e63a88678863b1d3c18e465b8e9e196a292c7290a49137e38d84de89031c6424044138e1a104a368c70908250c7637a831c84b71b4c12d46618da2096a006c6610019196e32d800c8ccb199400641d580a20752383c0551b4d1c060898d4c824312b409046e180aa34da321c6330c851b3e15c8d108c83139c68740bf81be02fa2dfc6350b7d053e08a814e829b04540a640ed81b603b209cc113027104de08981368267044c0994135822604d216ac2b905a90b6e15c82da8a5318dc294463f8c66190231ec6330c7d0ed6319863c85df0aec17742bf857e0ed2098c113026103d606e80f48c8b18cc32242d785720b5a169c2b905a51b3602b8d028d67016c671468b857233b2343c34905ad187e13582670479068623785628337066c13081a088f310641bb416b854205aa206c6d70d650f6618f835487af04440d3857f1a550ee66c084f886db35fc27c400b863e0dc2002cb8f1b5e308c5c78bf5000a0bc40058303184a0bf4613861f181202f41b683d507ca30cc11980d30d161b5c3a5847886db0014178800b171e0bf46138c2317ea0c0c6128c0906da0ae427a82ef099213bc2798c330482307c0b08233081a355c1dc83d707b2100c1ff8913122210bc23183bd0e2619f63a987008c3f0ae400586250c3e30c46198d8b07ca13bc1774673815602922dbc02f00c91116077810c80db33141544005971e002c2db806d07aa0f946198c091846187c1198005099a11122c3c111035a04fa164c2b105910b1e2bd84f880db01b46d78b8e80db308c03682c7171d01b65c78daf00d90506088814080db19cc38786b10cea1b5c39385b70576002c604873d0b0e307c02d84f300da0bbc61984cd1ad9161e08884d11b7101b62db84ef0e7a19d436b8727057601b4610800b00b60bbc6b6846d099613fc6178577036a15d42938587185916de6138b8f009616dc36b86751b5116de379800b08e7133c17044458e4e1d2c68040058dae19d434580048843108433942d9822235f2036c06d07ee0b62210c70f0d9e11ca16cc06d088a0b645c78bf5080a00ac61186130576002c0e584f51812011c2108303184a0db417784ef09e613ac6198241185e08cc2bf85b11229108615d800b00ca19d433986d70e1e1c9c3588d0d084230bc27582ee8843002c02d8059183e1d0c5f5406d971e002c0368303184a0bc42228c2308420f946b84421971e002c0368303184a0bc422282d917ea0ee661182bb001630241b682ef09de13cc61982410c3e08cc48b436d8016016c6c58c1f1ab230c2036cb8f05b211145fa8c2300161cac604802b0016011c03286750dae1c9c0368c330c3e0db4491406d8056002c02380650cd61d3c343867d0cea1b5c393866d0ea21b8405e82dd15f62bdc2f984ef0b6e1b3460f8beb022a334c210805b029e08b418481a301a60344612845905621294164809907520ee403683dd87ba104c383874d0e1516de00584d10cea19cc36b870f0e4e1ac436685b68e8713444dc473d8c4e002a395c3f507ca248c30f8c328d9b016415d800b05de0c241b78c25185e17ee25284cb0afe13e22dbc9b917d511166138b8f0096002c17e84cf1b691086005862712450db600584cd0c3635b2171c6751a8613e216cc1cb001613d40b242539a8619d203cc58909f1019e02f817f0ce6075c38786c0803b0db421540038006017a005c00b183e308c6158b8f003a019c61980490c5e01e46184067985618b400ec067003901e62068bf480cf30ac25a8c2d096e30c46118c090c4618ec0338bf4803b308c5c7807904a630240058c1f045e01645f58049022230ac272801d05e2))) (q (ReplayFast.packedGroup 6 0x19ac1218cb90e4a1314620874b835a1d42183c30718651abe27c86258e4a090c00044fb920634ea262ccab000632a4265819102aa04d424f84c518d613ec3128cac8acb240c5e7436d979e240c688435989960db20b5c4b9062a30ca001c5650006314c6558bcf16e62dbc1ac8c9700961d2c35782f717d2321c0148c07185e19b43358ceb19720b64620805702d630dc0bd811d042631aa617cbcf0c722fa23a5ccab06b2325c0018c53185e1d2c6204c2f985e321c6558359192e13545e7856516e62dbc02b816b186e00b469d416b807e05aa619c03d0d0d30be6558359192e13545e783d1805e34ea1accbcf06b20eb60238c1c86b3000c6298cab0aca0d8c650858500b213945e78b7316de301c015805f0cd619bc65c8db70d7e0b6462083ad05e20d6418083d5190e0f8425c8c1d003a02f406983cd045a36f4673803d007e068c5f48c3702f6075a1d6ccab0006314c5e78c070056017c3358cb905b2310433786d30cda33ac2b283631942161402c8b7316de0eb46438d0f17d20f4461b803b02d50f46259803718d50eb633786d30cda33ac1b18ca100b22dcc5b784b906161c3c1b5838706561b3c3458d07075a30dc01e83d117d232b42588cde925330dc0b5c15702d500761b5801c85b3135c16c456597e61594635490f870e242e369866e8acb2f3c2b289038056301a2b3c215121515960018c53195606ac5e78045015e19bc35f85831b3111de2b284770acd02be02f8bce800732ac0018be9015e05646358c4109ae2f3c014890f1a6e017a12ac4b31a39063626b80291a4102be001818d04aa2fa45e78ca1015e30dc014890f180e240c17d8c6b192e084c272805f1ac619b46568ceb121712c40914903800606346038be9179e02bc61b80291a22325c2728d6318d6089c109890284ab06340578c37179e000c5f480290b4e14743178c6b195a085425881230d4633ec12a476389aa0c8617b82e084ab31ac61b8cad042a184c113890b04aa100c32c8908831b02bc61b8321031a3282190c2f1179e000c5f48029121e32ac031866d19aa063c1908c86831f12cc3b1418d85e2063a057cbcf00062fa4014818d015e13242728c97121e06c66928bce815f12ec0578ca10b4e14640578ca1031a063e5e7800317d200a44878cab061e325c26a8d24815f063c64380af00062fa4655837d06660d4c41981f50b0224a20c7c18d015e12ec0018be919562f3c0c781b106430c2c6808c96836314640fa8830831f06340018be9179e13242728cf5192d0636057818d031e12ec0898bcf05e206c464382b9007e1a2c09b8dbd079e08941038321093a139464b82fb1942169c1ff851c86430c8429441b185e22f3c18082f7185d02be25d81350266003c0578c4109ce053c0a881b10d57080c11f40af897604d401f8cab09ae321c0018be9121e1aac3358cb9027e068c0d68bf3015e32841a981fd866602ac41940af8b4e02bc0fe46ab979e18e6014805e80072f3c3558003004e00b46648c36800731ac00186ab0b4e02d44878cab179e30cc62084d719fa19ac03282f10d5e325c27283630a322fcc25d81ad186e18e409f4cfd9956135c001890f1972346c09f81ad17e60d8c64b86af05c130ce63580030d56169c4878cab179e139c3668bf31866019433586711a3633ec0ea8c97061e34246df86410a32184c1168c37096e094410a8cac9867139c17886af0a3a190428c8c970c2630dc24f84b71b7e32b411682150246309e67e8250921f2f3c024804518821b345f940c9984e0322355ccab02b2310426b8bcf0092056c61b802d18d6000c2d380b50c7204fc0d68bf306c6325c3578d8e8c732f3c01686ab0d6233ac121806505e218e2357cbcf18660bdc01e8c868c7311ac1d38349190e12cc01b8c06800732ac5e78ca10006056c0ac8c3718d6310401684d70c720bc41808c87007a12e46de8c07076e307405e821319a6032466e86ae8c7332ac00181591882135c5e7804902b630dc0168d4318d5000e6508003188218e45e786cd17e601142738cab121e321c01780630cd6346c0ea8c9706222492487c03d09720c5c6de83ff0a3518e65e782f106020bec6438c97007a12e46de863900b634aa001ccab179e012426b890f17e606b409f86ad0d6219fc1218002921f32ac26b8bcf009231ac685890f1a5a325c1858c87005e350e0328d378cd632e46698c1c9a5b1bc460e490f827631ac60e8241045e243a685cbcf05e20c0417d8c87192e00f425c8dbd1a160164695c3ed0e1d349e25c8c869a4306b46ae4d1199562f3c26a8d3a9a1f161419983868e671ccc3354c2f992e32842728c2e9a172f3c31c8d09190e0c046504d0786160b5a681c4f3029d340626a8cf5809600a46924c33979e0bc417d82f7186533260c88cc899db164c17c84f899c70ccc3a6859309fd2bf657e8c4099bf00c40bd8d16806f00dc109812299a7014c11781408e43075c39084fc999312ec09a4caf99d61c7c27c43ad875a341a615c5930afe30ac6504c339942321c25c868682d7139c25d8151029e04dc0b581349863131c09b400d8cf60032617c5a70a3130b6263813498570d846554c2799ba1a8a612c62709f5308e1788309061a321c650857d0e9d0d6617883050e1e32a21a9c35308320d623a5c4dd00aa069c3a541bb837613b467347278376) (q (ReplayFast.packedGroup 6 0x18fa29dc5450a7612721d7c28d075d1ae619683bc8d3712fc6de4695888618fa307c6c70d350ebe22184fa817f0ebc05f45b78d2a1c122dac12704451496175849c89f7152466b44df89d2181a257c29f0389120613c843700ea03ae06280ea88e7050c0df444d897604ca209c4b319bd0f7625c8d3886db159c10a8c268363011402f4131806e01be34f800080072f3c4818131000601bc1b78c97179e0d9c65082fb06da018a098c00300de0dbc64b8bcf06ce328417d836d036204c4336866b19d6346c37082e1188211b40ab8c3718d600b44948122879b34bc66f436d800601bc1b68bce836301bc0018bcf03620db602583dc836301bc00183dd179e240c5e78ca905fa133c0d841bb80ae06ea14bc4a7005a19b43358ceb19721b5c091875104f205a40d7425b805a34bc0d441af89a201243a881af028104c6037800306de04c20d7c201052e06bc35c825a860f1344253859309f104c60988bcf079a30dc016800300de0d7c62080491b12325c1b6813180de000c5e7836f192e0bf4654800309c22f3c17d8131060d0f360378003179e0f34178836f192e0bf417d8ca91942138425d859d0a310f36001806f079a0f761b78c96879b2f3c603802b000601bc1af8da318810eb61dd84ae86db000c0378afd06bf015c39340d186c20d52037cbf3179e01140378c41180e00ac635805f183a024e3358db7197219b40888cd3045e02f423d813d01260342197c21302390766263836c829b090c02f41318b3a3282057c4b10432017c34f812280df0534654813117e601bc629800309da02bc6438c6b03b230dc18b864083b324a40ec40af829a32a40988bcf17e601141978cad18d62f3c0178003015e19b46758567186e12ec32081570b6d0cbe0a68ca902622fcc0378c53000613b4635832f02ae30dc0ec8131029a32a41978157186e24a4635432f800613b425b8d1f080a1462107c62f0a2907665e7802d008a017c3368ceb0ace32b425b867119f619ac68d812308da12cc64381d90a2a184c26c41d9979e011418582f106bd0536001814d192e0d840a68c9703b22f3c5f9804500de314c1078c87005e018c12187251942164c19784fc869b11541d483dc865f189c635420f8006053464b805b03b204c40378c5316e62dbc61583090e3221e41b08369019202e41a683cd02eb00f416a414d979e0bf42678bf3008a35ec226413197e601bc6298131029a05d464b8bcf099e0bf427d8bce83b3000c2398bce8353129c66f4179898e00fc16d417589ea000c1b085b2829b15dc5e7813b008a000c2af8b6d16e232a4289859d0a1214440ab8ca1186e31ac087802d054e02bc336866b0cde090c66a8ceb1a361afc369856703b60764656817502f605e40d48be9029a321c158830109660b240918d1d076e0834107832f065a17b436a85b50a4a120426f8d77071211541d48412829b00f41d641318aee2fcc0378c530006183c654859d194231ac5e7800309da0114153874b001e016c64b82fb000219bc33886bf19f607640ed81a302e60534116824f041a04c461b89298426301a3a5cbcf000613b45b98b6f029e068c0ec86c1048602bc013802d1251183e00184ed0c1e15c40a7460f979e011402d8c9705fa133c69145ad899e0bf401684a706811596030866d0cd6346c38b82e11aee025c23e8b8e80df000c0da84ed00de32a40ac859f0aca16b42dbc4051a3d16b6001859f1a89159600184ed036a05642cf8d450a310c1e5e782f105ee349c28c406f80062fcc5e7806f060e0c1417e8ca106c2325a183cbcf008a13145f48307186e00b40324307979e05540c8803b026a131c2db8c8680df000c0da84ed179e2fcc022866b1a360c1c61b815500dd11ce182836119410c1e3368ceb18d61794603406f829e016c64b82fd08e5000e0018ca919560c1c0378c37094e132c16383070c4a2f3a2b1c4a7099615fc6578cde898b00a4022806280df32ac0018ca90af613141218725060e01bc5f48cab000632a42658bcf0e9e13e4643849f094600fc6568cf5079e325c6118dbc898b0c1c226c001179d0f8e0148062875b0f3c6de436d807e36f21afc2e1192d0d1601484cb0afa0d061718062860f000c6548c1d068230dc253830686832f3c178800319520c1465082fd192e0c0c6438b7316de131c345803f06820d146de83c906be10aa183c06f17d22f3c014804700be2f3c0018ca90606321c17e8c97060a3284178806f17d200a45b98b6f0cda19ac6758cb902460c1c1b683ad06b603221d6c345079a0b4c2618c07043232b2183c003195232ac02d8059060d0db65e7800319520bf464b830519420bc4655871906c60c1e620874b17e503261f18cf880df000c6548bcf00de0bc418282fd0606328464b8c87007a0d24183868b05aa127c2618c37076e32b40168c07183a086405e80bb8192048a037cbcf075a000c654806f186e129c2b28cab09962f3c03282430e4a0b1a037c565179e01bc5f9804500ca01bc5f98cab000632a4265866b04861314398872518a615fc2b184f880df029c01d836d192e0aec089805900de009405d8c070aca2f3c1b1836b0b5a314c0c8860f1a96038c226834f0e02083460e804700ca031c66e86708b5b32ac0018ca906c632842be84cb179e072c2d688790c4a308a262cbcf008a00ec0018ca91956) (ReplayFast.packedGroup 6 0x148407080df19ee009c54b8a67095604d45488157153a0c0c2658c4100f22a6c38f8cd50d9104d60d384d700920b7c09f40d184c609bc0ce842901be09a420e80e101a20c54089811b19ee04d4375802506ae0aec24d825302fe1e9c5508a9715322a441eb81c10af2069c54e87c70a26299c17b87be84a70aec20e842906ae09bc06d8269153e2da459e8b4b04a6070458981a70f8a01d43bc425389aa00cc0ab8a7f16be0bdc02580630afe094c3a7449b84c609bc0ce831501c2037c0898025083a10a467b83570dd6034413487af09362a7c5b48b3d06661d7c5aa86d70f4602b40e246d7835602b455d449b84c609bc0ce841d0852038406f831519ee0d5c3d78113004a1bac08d80d104d21e9c0e087b718d50c56068826304de067406f826901c20c5424d8aad0dae070408a87bd00491b5e55687af01be03843d18c6b0f6e2da458081a71626045436b80248f6f1e8c3d7842901be108c0708335066e325c3db8b5906e2069c15d8915161d325e21480df084603843d88115004a0aec1bd47b781be038406e80a507360e543db802509161ed416b8c968f6f0ae43db8c978af22d02635c7a301be038406e8a9f154215e40d381ab15222a2408a80a5004a0ae43db839b19412ab65568c6b153d126e18a80d104c609bc0ce842901be09a420e80e106aa0d5c15c8025022a070439d87b10f462ab424d8a9e955b05ec0bf8b008f631ec40d581a516291ec62148423083a109c55681a7157d1cee07080dd0e750c56068826304de067421480df04d2107407080dd16462a4c5928aed062a060c1aa83570572009408a81c116121e8c0d68aaf0e770e4405240d184c609bc0ce842901be107407080d116462a4c3758aed03060c541aa8357057232a4012431595da060c06f80e10f5e0cd419b8b1f16360ae4012811509160b5c18a815f0f091bae5498b2301be03840898cf7004a2c6c15d8337095600cc58e812d1a3a1ba453983a58cea365a096c2f714e50346131826f033a10a406f8269083a03841d28c97025a06fc068811319ee00941ab82bb0dd62a445448a971532013c39d82f714cd1bae0bf86eb0f450346134826304de06741d2812d037e325c21480df083a038424d817f01a21e8c01282b906ae1bae3d7833716160694559449b95222a2454781a502fa1e8a068c26304de067464b817f01a2126c654817f09161ebc19b875b072a0e6c16b87b50b122cea24dc17f0b3a162c3da40d184c609bc0ce8c97025a0e943c2848b0852108c20e835506e61ebc0688ca0826b037c0708134825b325c131826f033a0e94214841d06ce0d541b7836701be0384096817f0f5e328419a82b919ee2c3c5a38025000a137402a848b02420b5c34e82f10dd504b61b380df01c22a6c2c687b1151e05f43d78ca10572009424d848b092612643c287b5025a0b5a3d8c36f15320d9c54d80df01c2044c67b8025152e328417987950fca1f7c289831a826b04d4089848900491ebe06f80e10f5e1ec40124ca199420cd41988a9699432a6c19b8b38992f098c137819d074a037c0708a9f1626325c012811309162c040bd878519422cf40688b4b09ba2a7c0898b010062122c65582d705e234ec53f4cab953e044c580817b085210741aa8ca987221d6a068c429083a32a406882d699530c2c0af4ca184c609bc0ce8b1302262c0454f817b08521074160841306ae1a743d78cb906662d5465083611695328626e80551941325e131826f033a0e9464b8a9e994326e41b38aba992f2c4c15d8b4b09ba0ae459e803314fe321e17b8d3a874b037c0708115004a0ae415d8489074a2a7c59e8b4b00661b5c580813502ae29fc5af8c7786061ece2678d3a8daf0ae459e84b300660aec5a58a7f05ee1eca1d2c41d08520ae41ab82bb0f4e05f425687b1074a2a5c54c803918ee2a742c484cf05ea32bc36b4c77883a10a415c835702fa1ec41d28a97066231dc54d43a582fa0ae40188337066a2ce41d28b3b18ef16742c587b68f67012c1e643a582fa1d7c15d82b9166e12b42c484cf0dae1edc3508ceb074a1afc38f87b303b6195c27b47a789120aec15c87a702fe1ec419b833516722bc459b875f026a055c53b8b3b05fa16243d583a30f6d1e9e54b8a99151e12ac09a815714ce2a740178303009616241a0c4cf06810f5e5508a9f0942098c137819d1526037c13480e1152207040d387a302fa2a3c0898cf7004a2a5c15d8a9900aa0bd41eb47a381be03843d387a3004931ae0be8a8e98a7038406f8cf7152e132c08a8c41004a0aec54c82f51b36299a620c0e101be33dc54b802714ce0c0c27c8725048601940d8804b15120d8c54c408f888e0a2c0474c3780ea03a22a1c14302c504b6289815f02260094096849c8a7314e42a1849c822f045c08a81be9867150429b849c985f175c2f1849c9857123c24185ec9847151c1ab4c1d871e36ca603c31f06ad2fce63b8bbd05ee3222034c59900d12fa617983011739112622485db179f0a3c31f4705889e1c12363c1f90d8d2dce13a81cd16e5071e0a4815c8387071c13381c2971f02842b881eb03892dce0b4818896e3151c1a74b6d85da17aa57ec28719ad24a60e781690a5e01d40c449039b7e0dd23a8c48f1b091d2e2de82be8e4f05a40e781888e0b0a3c66b46d5873615c405083768d8f14440b245458bba)))) (q (q (ReplayFast.packedGroup 6 0x19ac66a8ceb197210841a08157152213744dc4421951e12b40a64341804e037c0708cf7152e2a2c2558d1d075a32842908aa285bf009c1718a9d06ce2a6c17d804b00c634ec336846d09ba33ac548835f02ae05365568d17151d01e600480d1004e01e416f8421029a0b8c1b38ab885c7012c2c484a105fa0d020a6c04b004e0b8c24d8b3b007e2bfc090814d0d49126e17b849a85c7162425082fd099e0b8c2624421804e0d845a484210cda0d9c0d88ab48843128421480df0846107421380e119aa33ac090876b19ee2cdc19b83031a390b7e03c800901a2009c16f8421066a32845a88b47007e00142b9c1a90d4a090c1b781b1156d108616f8429083a0d5403c817f00120344131826f033a210c05c842102fe17a44ae857306de0c6a2f4c30506de2d222b9c03f06de2bcc5a4806f80de06a216fc429083a0d5403c817f01a2098c137819d05be15cc2c685b312d115ce02582dd01be03845a885890b5a0bf4002895d19ee0c6a16fc04b066a32845a8803f0b1216b40024079801203440138079095a337c352824305be17a42568cdf0d4a090c350867b02fe009c02f8007008a01ec19a857285bf01e400480d106c216742568cdf0d4a090c01382df0bd3012c02f45798b1618ec4bc42df84c605fc137819d04d20abc16f8b2c8ae72adc210c36f168d0b7e2c58135854e255a03cc00909c205fc068802704c609bc0ce842901be10740708079026a057467b84bb02560d5c16f8421066e32845958b0b0b3a012402f866b197218245a286290a670c6428a442184c6107466b84208a5b036c44d80c507fa2592210c0db1136251c4b68421018a25941fd862f12ce19244b54421928e09a41368ac90c5e25ac2f482490b7208f44a742df883a10a41ab826301b6109c32283d305be251c44d896d12ca17240628ad685bf0cdc6508b2b16862b2c2ce8217129214b44a5413582fe0024131826f033a10a420e81350b1623d42ce8355000a0cd4479413584c609bc0ce842901be10740708cf706ae04d40bf82df165504d60bf826304d20abc15388ee80f305fc004826304de067403c835f105602e42ce858b11e901e600484e102fe03440138015002e09b4213815708422aac09a807900d615e42ce866d0cf201ec19b8af10e92354a210c5330cde0d9c1b786d3000a2bcc2c6833505f60e1a03cc079001213840bf80d1004e2aac09a806b0b3a15e4336867900f60cdc5788d53084215cc6734579804e06c2210c613045a1084299407980f2055c577407980121384068826304de067406f80e106be053c5778cf700f215ac32082f115622cac24dc337181104d6131826f033a10a420e83550172001419a884280f30d7c270801701be098c13680e119ee12ec2268d3515622cac11283370ba63024178851a801301e40d180d100122a0c09a8a6686f333ac35e41358af205fc0eb86bd06f233ac342812100cf29dc01f8a6e801309bc1348079038a068c068802700122ab409a84ad1a2e1a8435f858b03ad0026137826900f207040e280d104c6067421480df083a038467b835701c2037c67b81a3004e002424d85790cba019c360ca9705ee1b0232ec57901c2037c67b80630cda19ac3378cd51a361afc0eb817f152e2a2c25583ad1a3a2a8c6508c53153a055c27385218632358a24dc1a315422d040bf833711e604ac0a18157128e253c59a8b630492162418187208013038406f8cf7000e126c000866d0cf20024550865d1681002602385790a422a3456f817f066e002224dc04b000e1b0424d8b41169a0c041b18b588d832a5c54c830106c62a6a24dc57902fe075c35e83790cf21a1403d8b3706c6328209ac0270852108c20e8427155a2a3c581857903ae1af436086790486017c003804b00f61dac19a8363000901e603c849b14de034409a8579155a2bbc299866f0daf1afc15381da8a67009c02f804715b114c657882f715e5126e256849b01a201e409a85790a422ab407080dd02421a8439686bf0a660d6419a853114f61b5c53445318936034403c81350a422ab42bc84ad02421a843968533066a1afc29886a503b62ab406880270dce1bae121805f008e2b8a373c26304de0674373826304de06741cd884a8dcf21241cc865112e91b5e05680a48937098c137819d00f22ab424d46c983622a2224dca95151e098c1368a8b0442084c4a643598356075a09acaad16062a8401381210d421a9433d82431506094c5ac83350269094e2148423083a109c0d8805f157e012c1b18b4c826b01ec003805e80f30344131826f033a10a406f80db083a038467b835700f22d045508ad5066e05fc44d884311e604ac4a380c512ca04141ff895112d6093459a4079883a10a407080df19ee0d5c068826304de0674290857900f2094c54b8a67095604d4548814f099213cc2738a99153a0bdc0258c4106b22a6a129c17f04a60b7e19b88f284a705fc2bc8a7704a62c2c0a784f309ce2cdc59d804b05fa12841a288f111ea20ac1d18b3884a7069c47640798af2038406f8cf7004e04ac129817f05be29dc03c8b0b034e135c02481d71a5204fa03cc0e101be33dc0ab8b3b09960f5c312807887af09a413682f105fa2cdc18ac6b30e320f9411f42df82fe036c19b84ab0d0a24fc44d89470e5e069c3738d1d059603145628a6b02ae0c0c56842538af2) (q (ReplayFast.packedGroup 6 0x2bb41698421041e048a0bfc0d1164204b45498a73000205fc58c4181894a129c58d803f15d905fe12187250cda33ac66a817f163612943a68b1f184a132c2678b2506c22c720bfc03f15da17945634177825a002425f84c1008104b609680d10012038406f817702fe00920bbc009025a05dc58d80d116422a4c13782630226065c0c0830314e50606089811501b6057c3c787850eee01d43ac839d0f2505fe590817716360aec58e84a5152600cc5398b190c4e1c2a0bbc4bf06260d1c16b412d81a22c845318a93001209bc06f80d504c6038458f812d004a044c08a848b0932065c5768b090062129c268817f05960eac27c871f0e3a1c946758cb90486345c091818102ee108434d830914e62c7468084c5035d10861e78ac704322c9a1d5c30514e50b2e0688b210b1e2c7a0bfcb1f152610a420e8b1b06a20bfc3a985770aad04b658f80d116422a4c214841d05720aec58d835105fe0ccc18d87de81a32a4c004842901be107407080d102fe009415c82bb16362c740968b1f06a20bcc539804b0756165c1658b2487572a4c15c8b1b0666125c25a826304d210742a987e50c7e18bc3f48655055e1f52096c0e101be03440bf802505c600242d182bb163a0ae458d8497096a09bc1318269083a09b418c831d01e618b431f8b29163215540cb8641025a2c2411e834184621f420bfc0d105c6002425a826f04c610740898499032e05fc2d183190aaa0cde079863e82ff2a4c214841d163e05fc58d835106661faa0bfc11315da00c418b8ac7022a2c240bf8a72866b176c31f42e381be03846d642cb8b0208aa127c48d0ab504863748675000103460688b1b004e048426484e5163a321c539412181a22c6c0138009096a2a4c06d8ac70242165c293824f05e20c4418c8b1d163e3464539804100960ccc2ab8063025e04a43368905112e335406282c482432b1c0688b1b004e002425a8a93164a0b2c53982e3063a2c7c1808d01163a0c4428d812102ae2c2218ec4b50b4614ca171cac71636098c20e826d084e18bc59383d3163208941dd821713850b2e02080d1804e0024137826304da00fc0cb8aed14e62b1c18b80d102662c7c0bf8b09049e0b2c1718b190442084c18e83cf0aba151c367431d964e188c4e742e38c2618bc2888b2702a22c64116836c85972c945638aed04c609b40798b27045208642c089ca849f005400b84b504da109c2cb85270a2a1d2428c417f82422c7426e82fb1a7504ce18b8263083a168c1a380f30c7e1562090c0490e1e12a456e83d5165202f416f82350d12034a068cac714e6139c27284e31612093c58e400981a200245918a9302662c6c01f802715da0484352824302fe29ca127cb290cc62b72107c6a5048605fe16f8adc826700245498b2301a2098c137819d0852107416084ab066e0d5c099818315da29cc013817f041e34743748675000229ca107c26f04d209b418182f706022c8458e8b1f089a0d84254836302ae33945928b29048a2abc58c8b09035a08c44c3417f94e6098c136812b02fe0c0c17b8b21163a1394107822482ff29cc0138d1d0dd219d4030804715b904ce20e842905820d5c0048a9316460cdc068826304de06740998a7302fe251c09588f2841f0bc46b1417f958e036c44d852d018a25744b2830305ee0fbc590870f163904ce160804101a100260048a7f0012098c137819d01a205fc59e8a9f004e04cc5af8303049e31dc5a5836f16d215fc2658753041d093e004826304de0674068817f167a009c54f813316be0c0c55d84c50cda19ac1218cd519721c943a6874316aa2c4c2fd8b69049e0d8469d8b4a849f13342678b6f16960f94186871882672cf409982f706022d2c5aa836106c62da455d8ae700d606ac022873305bd04ce59e82cb160212ec56982e30cda19ac3388cd51972346c67d83ad16d60c7419a8b4b0dc22c4c0ab84e7026605441068b33045a0a9c12743358976139431783110952146c001815716261824599431d808e2b9a165c4130d4a090c00081b105ee0c04165417f804e00fc5568b0114fe2b4c0bf82e395ce0b7e023805e85972aec5a5820f86c62d520bfc66d19d60cbc599414d84c6036c136889b12ca0314110894680f301ac03d400984c609bc0ce80d1001201e4533817f004e10a420e814d06aa29ec2c68335108602e4165806714ee12b416f895d06de083c53c86a105f21cb453e85350d9e0f3c31d8a8485bf12b418b830914fa29e42678ced19de0482165c17f066a163425582cb05e20b7a165c95d06de0bcc53c414d80f2098c137819d01a2002452f8a6702fe009c21480d501b6107406e837d029a0b0415884ab066e0d5c3d6889b119a11ac1b3896714d2115c21a846300d61c4403d86770cf60d843718a7905960b8c32d83ab0da2148c18e414d81a2002403c8a67004e019c087820f06c229e415982e306ce29a4035814c85c701441b38a68841f12b466f414d94d61a7432d80bd14d903ce25b820e80f3002403c80f31532034401380df01c20d8454d858d029a33dc54b8ca109560c0416fc4ff1a39053603c80f3153200240688027151e12b40a686a504860dbc36440f380f20024068802704c609bc0ce841d05be2a241718a9d09c20d0417b82fb152e2a6c01f859d01e62ab431786450af22a8a1a0c02705c62a7402580630cda) (ReplayFast.packedGroup 6 0x6ac03b87a10f4a24ec060865e860f00a433686bd05be0d64554417f805210a4211841d084e1dac0d486a504860b7c57041778242014417880d10012299c5418a6f0afe132c0bd84a703521a8467586bf0e3e0d6427b8a6906c629e417a8a77097e0d1c16983cf0c422a12090c05101a209bc06f826901c233dc0908a67150629dc2bf82f514f20d8c53481c50356038406f81130576009406d81771202214c44f8129128201d41c8899482ef038406f81130576009406d839b071e20b440b8851025201d441c412181c2037c67b80d104de09a418182fd152e2d0459b84cb06c60714559806b008a248c1eb8b0a80df19b402f405181a201440378177024200a40bf83070f660cb2183c17f00a20344037817701c2037c67b830704de09a41b18ce5000219ac1218cb91b6e1c941868389157a011437f8b1509e61c641ea834c871315fc2fd899103562aca1a6cabd15aa2ba437f80bd162a034c1168ce6865b038406f8cf7169a2cdc31285fa82ff0144068806f02ee048401480e101be33dc00484c102260c1c293817f035e0ac4252836706c22ad40358045098a19b43358cd50cf232e438b82c91a3a1bfc04c832b161a068c2ab84ed029e05cc094812700ee009456680c3018a1d5c32f417f80a201bc0bb84a10243038406f8cf7152e04840bf8aa08243038406f8cf7152e1294068857f099617ec090871d1532346c6cd417f805e0cb20bbc06f01a201440bf857f02ee2a3c550802d065b0d843d98a98830312fc0c0417781a205fc2bf806f00a200a429080d10852108c20e842706c205dc581825b008a02b455f417f80de0c1c0688051001205fc014832d09fe098c137819701b60d8418681771162258403a839114290cb6267804b084a018c121872509f21d3c24f84a315e22c141898347062b0f3c169417f951e129c0908a99099e012c1dc412186c22a8426586ae80df0c1c0688051001203540378a611536164c24d84ab05ba2a3c253802d000219b4337824319aa1b4c39284f909961334550817f07ca1c1c184836f152e0e241c380b9059210bc196834d110d01be068805100de0c542c88120862b10a420e80e101be01bc67b83510012130408980d1060e0aec01283150a4e155c0948591059620d218ac0d100a201bc18a859301c2037c08982bb004a10a420e8cf706a20c1c00484c9168218942658d0d09f2184c2518b43095a20d40838105125e195c48e44ad898204ac0948557092a12342f683fd07de0bba18ac0e101be33dc5ac8b390afe1322037c0d100a201bc0688051094213fc131826f032e13d40028593062a2c0c265875315e20c2427e431581a200142c98051094213fc18380010cda33543a68af106120b2c43c430781a201440048577062a0c1c01484ad024214863d984ff8852108c20e84270ed6096c1cec04715c1048601480df01c233dc09087b3166d04860148121168e133c025839c824304843a644ad801203440288315060e13d425685b089fb00a406d800115862b640b2866b008e02f43c8878d11e22254039865a89c712542ad44c98c4a17ec60f8b58895b15dc03782bb0052037c070852709d60004336824319aa1c9427e84c90226130467b84ad093a138c3a6874f075a13345ad85b916b9138e30d8621168a16e45a144c9800a186c3a6817f15e20f9418482ee895b037c0708cf7159e1d3456543078aee2a6c24d82bb09562a3c253802d000219b41218cd519d61c9409183071522045425684f9152e132c2668309154205fc1f28706895b15dc27e8613041a2a3c01684a704c6107416485fb0e9e0edc2e38aa109921334551852702fe344c2ae44ab89360aec06f80e10226130467b8025152e009c54580010cda090c66a8725075a17ec3a78aa3154213342688527154a2a442dc8d348937037c0708a990936133c0258cf7152e00bc1cecd650e9d0c560288315001216642bb80d10852108c20e8427073a126c250876b0ac62d32250c0290f65126e5478a99084b012c2d6439d8012166406880df01c233dc1ce8a9715422a640178d670bf50e7607080df19ee15dc1ce8b41169a133c212439d81c2037c67b85770996109459b839d08422aca212c0290e9e1c9412184c500c6012c2108ab4862b00242cc839b02ef0d8c18680d104de09a413681c5109e0c543d8405181a209bc13480511506109424d817708420c3453481c503560e6c427417780a22a0c068857f02ee29dc5338c1f14f5126e2128051150603442bf817714ee299c24d8ce314f5126e1868363150609bc1348a69038a06ac4c8442581a201445418a6714f20e7453483ab0843098c06d826901ba02b423582af02190eae214842306e10e76035842485970dbc05c40518012149c533817714ee00cc25280d104de098c20e859119c629ec1b0859914f2133c3a7871f19aa33ac1648d1d03520edc1958a6f022613042ab85530c7e014431584e91a2616e42f68cc30f310146543861b06ce30840288a6882ef299c06880df01c233dc53781a90ac633ac541871f02ee189c53a420f859a00920bbc0e101be33dc53784a709fa353c0bb41af86c22cda0c0c34700d105fe5528b0704b6158c025804516ee2d3c1b78ac082ef29e42c9836114f504b62938d3481a30344590812d030205dc013800902fe0bc45398303060a2c6c58f803f068e))) (q (ReplayFast.packedGroup 6 0x2b1456d804705be02bc3368b1719d603cc31783cf023a0b4c10685470ab908c60c082bb012e13940e780990052012411884a900be2ddc574866b09b608d457a409981c2037c67b809709ca026400442318052074406841cf85e200a40688069085210741a881ab039e074458783011615074602486a905b1073e5ac8301168106ae00484b504de037c13180e10a4e165c2ab8519032e04a4089802483030344034809709ca002425a82bb085209bc06f8263083a03840c083510356149c2cb85570aa6065c0898025093a04a45fa81af8ba218fa0d5c02909ca06ac02480630cda19ac3378cd519721b4c16c8b5916822b5419983ad16ea0c4457b80f283572c3c58a8b0b0b0a0ccc4878000835333340c7418181a201a404b800904de037c13180e119ee0c2c0cb8133030201240238ada8303038406f8cf70052018c335873103022c3c58a8aeb0b0a0f34237846d0ac1060601480630cd632e407080df19ee0b64581817b02ba23c2099c4e50133165c0ae83dc812f01a402880d104de037c13180e1153a29f45a88b11012e2d8c04c8b3b19ee065c57f815f02f60b2c4154099812e2d8c024802906660c04031866d0cd6335465c8d1d08da1b740d44097809200a406f80e10b0a069c16c86ad0d621afc12181d700c605ec1808aff19ee2cea034c0d100a2025c53e813300d20d8c54e8ab900d62d8c0d580450052026433f866f036104ce028809714fa2a74034800901be03845a4813316c62d2426a8a7d0052321c59d4133897e33dc1a3813302ff0c4c18a413395a22bfc0258029015e2d9204bc13300d210a4211809709ca0dea04bc13304de01a41318097032e00242d184b5035e044c06f80e105760c3c01281290a3104d6014802f152d04ce070826304de025c0cb80090b4601a413480dd015a02940bf81c0812f01a40048133012e04d41c585a301a209bc1348181038207140e780ad06c619041c681d10d8214c40bd8847107e196442441d1997e21aa0c0c26304d20abc0c041cf84c609a415741af8852108c1bd4181826a00242d180d1072206040d7883f039e21ba0d7c1cd03a221220c0c8390302214a09ac0090b46098c20e8559026a18fa0c0c1d3109904d618c80090b4612d42ab848d01e504ce2d184b5068e155c2468132812f01a45418a670012168c068826f04d204d42ac809714e2070426b873b14d201ac0278922812f03440348009096a168c53381350ab215542468a830716146453380d102ae025a09aca830b4612d41378269026a06040e084b50b46060453881a714ea098c13482af0b060a9c4c4418184c609b427381570a2e11342ee8224826b2a0c2d1809794de05ec53a826304d20abc2c1813480df32ec09f4069812e01bc00485270b3212d42aa84e100d20bc40bbc263083a0cda090c02d00522a3a034c009096a01a41c580090a4e166425a85550242045427080d104c6107428a863f0aaa098c13485d1055e12743d587d303a61f82090c4e102ed01be0048097030201440688a9d14fa2cec014806f15fe104c25986a5048604841e684c5009608c2090c2f7035d01be53e85990a4e1304037812100960114118cb4903530dbc55c4121898201a419581811676018c3368cd51a3a11b41b08d3b1691025e00485990a4e0144068826f04c6065c260806f024206a404b8a9c835f0d845a4409781c2037c67b8b3b06c22d2415880290096018c33587171a3619b41b38ab91a7635dc035809708fa197c0668ae48353098c13781970012166429384e102ee05fe18c864082ef09bc134857506ce06fa090c0d100a20024293859904c609bc0cb84c100de29f427084c102261664293826904da109c18e83190c5a14643208a8714ea08f43a4834114e101be07080df19ee044c131826904da109c178836100ee29f427085190a2a1904316874914e229d411e82af00de2a1a03bc2f10226098c134826d084e01dc17b8b4909c2146428a86410c5a1d245868b2d047a0abc0378b4e80ef0bc4089826304d209b42138b3b09c2146428a86410c5a1d245858b2b047a0abc5a2806f84620a9c3e74051801209bc06f826301c201440378077024233dc0cb818082430d84090830305fa06ba090ca7905ea29da03bc00900de149c02882f101a209bc06f826304da109c0708121057212fc67b819700ee299c5378a7b02f600c40d482f90d4229e433d84eb06de1c1c53480b907ca01e43ad832b093a0b4c2ad85d50b7d01de07080df00a2048467b806f01a20c1417e8a9b0dde00142b98b4680df014406f80e100de01dc67b812182420c0c1828b38824329ec17f8a7680ef01bc02882f101a201dc5338a8314de29ec2bf84cb02f6129c0d482f90d4233ac53c86bf0e3e075c27b81a714e21c641f2861b150d01de1828a9b0dde00140d486eb0d4901be02882f101a2002413782630242065c0bb830305fa01bc5478a97153200b425f834705a60d8c54583cf15122a8c02280ae80df00a40bf806f160606a4352824304a501be1b1806f0afe2bc403b8ab280df15fc1b1826304da12fc1a382d3079e08a40378ac3154e01de0bd81a906f20d62037c57f04de09a41b181c50052036c03b817b155601ac02281ab065a01d44c0830700dd0cb640b839b113d0c1e03a80c10f821f0c32f40778afe00a4183867919d606a4555806b008a) (q (ReplayFast.packedGroup 6 0x1a4214842306e2098c137811b032e299c068817b00120144034800d00c212d406f80e10a4e165c27086830aaa34640c082b9012e0b3408e8024812f057428c4067896a025a000c00901a20144034800d00c212d413780df04c6038400082f105f60c0459b8cf7032e019c5a680978a4e165c27081770aa9019e21484230abe0dc2000c0d100d20144006806100022a6402580df01c2019c5478cf7026a2a5c031866d19aa367468e40678096002425a80d104de098c08d802d032e018c336866b0cde335468d86d304aa2a5c04b8aa10a4e165c341855503021b84548400181a20144034800d00c20024214826f04c610740148099023601e40cb800106a22cdc3418d0116810006034806701a20264131826f0236065c099800d00021ebc4ae82cf029a068456640018572098c137811b032e03440348051001a018406f80e1000200943d48513023b16543da400184c609bc08d819701a200a400680db059a0b4444c895f03422b3406280010d3e04720d0c02900960102099c0df01c21e14479878711e2083c68c409981a201a4028800d00c20024214826f04c6108c20e84270132065c3b5804b005212d46808063160619ac29385970d06346c0d0409980ce00a4068806900a20034030842901be10740708cf706a202640d38157161a012403181330cdd069e07080df0226036c4798921112e1e54012812f159a241406283fd124d02660688afb013104ce36986fa8133012c03480e101be33dc01480d100a2003403080630cda33540998157013104ce2148069083a0d440068833017210a421186e105c211b41b88d1d06be2c2a04cc6e105c2244c58540978b0a0e1a033c0990cd6346c65c866d01a205ec0b9802900d20024028800d00c212d403380971a0204cc58185270b2e1a0c0d0c5551a3206043708aea83030ae427080df04c6107407081151a6a009416681af0a2904ce0b9842901be108c20e80e119ee0d44094c68306e1025e66a817b02e610a406f80db083a03845798cf706a22cdc34182b11a3a2d3423a82d9161a055c566889700e6025a033c00d00cd026600683e300cf012c1ce40618852037c06d841d01c22a7453e8b51169200a417d82b30096019c030817b15fe33dc1a8831b167622bc3ee807315a21cdc04bccd50cbe030c1624061953a29f45a88b4900ce012c17d80290852037c06d841d01c2025c57f811319ee0d4418d8b3b115e25743ef8025025e2b444da80c500c217e4162409780960bec014804080cf012c17d802901be03841998b3b19ee2bfc020cd9d0799003602880d1012e010453e800d153a038406f8cf715fe05ec15d8115004a2b440138ae505be19b4675832f16610036068805100d201045a8800d16c6161453e8a9d01c2037c15d8097022a00940138b3b06020ccc0338ae4801b03440348051008229f45a88a9d01c2037c15d8097022a009401384f3001210a420e800d06a22cec199807915fe02641af80b91065026629384c11a6a04541318269083a04a42ad8b31055e344c31f82a716ce174430e89f280f30c040d48412801b0024293805100822a7407080df0576025c08a802509e601a4068826f04c6107425f8cf71a6a065c57f810f02f600342ad8d13057609b421385bf067e0c24169400d95a229f454e802701b60cac168836f01722ae442288150eba0114035807901860032020c0e101be0aec04b8115004a01a4004826f04c609b421384b50082149c2cb8d350132055c0cb85570aaa346416685cb0e3217fc069c5d10b7d026625a82bb0a4e34d42cb84f30852107413684271b7e0f745fa860106a216fc2e8855280cf011c1c3890b00c1010604b804102ae04cc6df4041812e019c07080df05760454020802480cf0344034809704c609bc07080df19ee065c033830b0e320f5415d8115004a009c04c8a8b09522a945468047017a0b7c3358db701a608cc54a4099884610a41bb80e101be0aec08a802519ee009c04c8005159e05ec57182df0cda33ac1978b2e81330264359813384d209b4254823e8133038406f8cf701420264581817b109502660d180e101be0aec08a802519ee009c06d8585109605ec5618ad9008e02f43b98477104a1dbc39c80730cc9019e07080df0576045401282c1004e299c53d8a8300ce16140bd8a6b14ea0cbc36b86a0812f01a4068826f01be09a407080970302299c53d8a710132070454181a709ae16140998cf714de00c40bd81d70d7a1aec67587310342345a099ca7114f6299c2148269083a09b41a88a77066612a4543824514da08d44c3409982660bc4034809709ca0aec0d580991a3104ce034809709ca0aec21480df083a03840e7813319ee0d4411e41338012025c0e785970a4e01a425a842904de098c20e819702660d442ab41cf830229c40348a7b14ce025c068826f01be098c13480e103822a0c0d38585039e33dc185819714de05ec49e41cf94f6299c214841d06a229dc19988fd131e144c4ca418181a201a404b84e5057610a420e8181152201240e7823106a204d4031866b19720b64550823d862206aa118c1cf03022a4402480d101be038467b809902422a840318d3105b1073e0c08a9100d22a6c06880df01c20c0454b8cf7013204840e88aa08303034404b84e5001212d415d80df01c200a40c082f1039e33dc1188aeb02f6) (ReplayFast.packedGroup 6 0xbc01b80d116260264589805116aa09bc06f826304d209b407082bb06c60d842728abb16d207240d68789004a00ec6b18b0115a62dac114821911f1034601b805116aa01840b58b3d04de098c134841d04da109c273814f01a20aec67281210b4e00ec28c8b0115a612dc5b5822907a608641dd890681a300dc0288b5500c205ac59e8b4b05ee02cc418403780a22d54030816b167a00bc56980d1160212cc59980370d3a1a9468d824303622aec1b1836716962da4025876281a301445aa816b167a00bc06f80e1022600ec0ab802516260aec04cc04916960bdc6c7409781b603840428391011901ee259803715a501860288b55153e00240308b4b06c60d8455d8b6900d629fc022807b02b20264589407b80a22d542728cff0012169c214841d07ba14741ab80b700a22d541f883a680c301445aa8009153e038406e82dd00f62c4c02a84dd00c21b8437980b7081a19d409f81a3014a2aec2628a7e80c3002416e807b1626015453f809705ee2cf425c806080f710a421186cd1b1a0dea030c0e101be33dc580826304da2ccc110805f0cda19ac6758cb90ace18245b58b6f0c5616e41e785ec80a32ccc06882b900a22a7c01e811d02422c4c53f807b157601140308b01005a2b9c569809300bd048606f80e1022a016c012411d80f6108c214837d06e503460308b01167a12cc53f830115a604c4599407b80c22c040288a9f06fa038406e807b164602a403c8173023a016406880a5167a068c0db81b3007212cc5b48b1309ae29fc024806f80de345a08ec051153e01ec59180a906fa047402b8b13169629fc17d8ae70de22cca08ec4290846038406e80a5036e0dc2068c051153e00f415c837d00f62c8c054807901be038406e8059014a009417181b703c207745b483dd16be15f43cb407b80c2014454f837d04de098c0e58199014e01e621480db083a03840458085007a0d3a030c051153e037c070811300760184589807b00f233dc0128b3d05762d2c53f802f1b4501e653f8061162601e45a5807b1b2101e6021807b00c22c4c0288a9f00760df421480db083a038402c8a7f15762b9c03c8b3d069e00bc046819116460694031866b1972034409e407995ce016455d8a7f008601ec0308b1300a22a7c1be826f04d2037408e807903222c8c0df81a5118e23ec17488ff019e2be208ecae700f60184589811d16be13446998b32823b2b9c55d8b1304de09a4136830b02b62c8c0df8b3304760694117898480f70184589807b008629fc17d8b4b15ce016455d8ad300560b7c0498b3281ab089409b407b80a22a7c01d811301be038467b802505762cf41798b4a80c30df4214842300c2015c0944079807610a406d841d01c20234616834e80c3014454f803b02260df421480df0846038401282bb06e6014454f80e100760df420e842901be33dc1a780a71a7901461be807100c22aec03c80d500a22c4c02b800902aa01ea06ac07914fe0df4214841d00e20d5417883010d162cf2028c07914fe018455d837d08521074038835501be038406a8b5f00a2002467b815b03fa2cf2028c0490276016402840d594fe00a402480630cda335403c837d0852107403883550e9a2cf434583fd02f101e653f802900c2299406a8b0100f22d7c18284a7023a2c4c024834500c6096c14b411d80c22aec03880e101ba015c00481b30ce501ee0d980570e5201ea03cc061157601c403c8b130d9a015c0004079960201e459e812104de01c4131819f0239048625c82b914fe0df4214841d00e20d54211826d084e0bc417d812105ae1b3c5a58709001e005427284a9079e1d1a08eca7f009212e4014806115760df4214841d00e20d5406d80630cd6346c08e82d7000e003c0558008823b0c2c3708b4a80f329fc014806115760c0403c818f16461ba4366867516260124031406194fe02441be842900e2108c08e8061000204a602d837280c302441be842908460ddc599811d005201ac038812100c205540ac84c516022d7c3368ceb0bca2b4a030c1b5008a01845a58ae70566159208ecb13008a01ac038809916d204842628d31023904861be8429083a0d5417882fb060a0c045a58b5f167a12e468386cf001e0024383859f07da172a08ec06b008a2c4c57381110052131433680d1028211ec32f80bd15a503461178b32813306b426b8734812b044438b8cb9027e04f404a847b0196196a03dc429084601841b84077911601a643980678cae223a030c05b1a0501465898ae716962ccc5aa84dd05f634ca020c2bb06e10036302823e800f21d440f807510810006034800114f600345a3804b012e034454d805100c210a4211837106e6001c6d18b0f00f60104002400780d200340008b4714f603440288061001209bc06f826301c20bc417b8067167233dc0cb4001801203440288069001a018425a842904de037c131842301c200041958007012e0dc41b985270b2e1a0c0cb8cf700ee01ec04c8333166e368c58540999532368c548409781be03840908cf70269001e000832b01a20144034800d00c20024214826f01be098c21180e114ce0ccc53b8cf7032e04a2000c00901a20144034800d00c210a406f841d01c200045338a79012e29bc67b835114ee0eac34181730b2a001a03dc15706bd001e1798033070e08ac37e80070cf201ea04bc001001a))))) (q (q (q (ReplayFast.packedGroup 6 0xde1a1834b085500ce25e812c80630f9430540298432048a004c0390966345a003c05116aa001c004831916bd002653f800700a22d54004830d16950026267804b00122cf4017800705e23624025800901a22cf2004c05116aa0c4c003c05116aa001c0078009167a00c40198abb00b22d2c53f8ae705fa2d7c0b584b91b162a7c6de8ad316d600dc01483b7017a2c04021c4b1043202ea019c03315cd00de25c816b04c609b406a826f04c609b40ad819d044a1c02019c009167a001c007805116aa00cc53f802d00522c0454f84c70d0d00ce0288b5500122cf40248131153e01ac04880371626001c0218a7f00ba0154335803301290156003804300bd012602480371626002459e80070086003c0288b5514fe015454f806b016e2c8c0d280950d0101560b58687016a131c0af4049806e001c048805d162601445aa826f04d2012402a882d06c2072202ac05116aa00ce0d680328093018404880371626002459e8007001e01445aa826f04c609a459181bf034a20b4059819d185a2ab447640378062002459e80070086003c0288b5504c609b402d8b4b14fe0bf45af816b0972139c6c58a9f05ae2b4c5b58029006e146459982250742085c417403782ae02bc580403180122cf4003800f00a22d54137826301ba29fc018805700b62aec5a58ae7006e02dc0598b23033a2a7c01484c500d619b43358d1b00aa051402488cf1196073408288d880ab23c46168aac80930acc02180490cbe11f469d4049819a35da01bc0070062016c5a582b315ce015c55d8a7f00122cf4021805116aa03740988a9f0052131403588270eca20c433681490cbe032c4324031800e2c4c01b8abb00b200c4024403795ce02445898a7f000e010c0288b5500ba00dc05b80b316462a7c0d28029098a01ac04a866a806f29fc0048b3d000e010c0288b5502622a7c0c6803386c22da2004c007006e29fc01780331646015c55d805b16960024021800f00a22d54137826301b60384031866d0cd633546758d1b03aa2da402a846d099e34745af832b0b3a190458081991a2e02345564055800e00dc02d8b4b00120f4453f40378066001c01b804980a22d54210805c806f00cc5918b1314fe00bc0048007008601445aa826f04d2016455d81bf15ce0694031884f0cd602cc04a806b153d00ce53f8b33000e00cc589805b1696015c55d802f00a22d5400480b70582010c00780db083a0384032866d0cd633ac68d81d516d2168423583a7180e021403d8191160100ce0048031827601445aa80b704d209b4599823b15ce08bc4324009800e003c00f805116aa09a41368a7f06060bdc0178b5f169613940908b1315ce002458084b30062169c0798b3304762dac117836d0c26186428a8b6f090e1a9a018c007003e003c0908b1316022b9c02c8abb008609bc1318b23033206940188a9f00d6337c04a869c8063001c0078051012e2d52004c00715ce007c00781211626016455d84e5008601445aa800916462ccc0d2822f036234c409e40098976169c0ad8518800f00dc5af8031167a030c0378a9f006e2d7c004809900622cf40248055157601ac252803305621074214835704de098c06d8a7f000e207c3b2819f025e2b4c42e80c501820b24022875480ab01445aa80e101ba0d8c0528b4b0366133c17a8b1300aa04a2024c031167a00dc5af804901870c0c53f40498132037c0708766806329fc01b8b5f01c2037c15c8031004a045458984d1013201bc004805116aa01240618abb06c62d2c17e81288187038406f82b90062009408a8b13013200dc5af805116aa09bc13480910ece0bf45a5836116d207240d68760806301bc54f80e101be33dc5808031006e2d7c0288b5514fe2b4c08e82d101862d2c1b18abb008a2ccc02f869f0bc9030e01b8b5f00de2a7c018810f0132002406d82b3099e0bf40258129157601ac262881f10ee19b4061865e8253038406e8128823b038406f8cf7006e2d7c53f826f00de098c0cf8099153e036c08e8b4b05fa001a094c0a5034606cc170872b16250476569826f00de098c07080df19ee067c5808099153e00dc5af805116aa036c136836116d2132c08e84c316d608a410c8819107601d442f411d81c2037c67b8b01006e2d7c56984a700de2a7c018809900a22d540bf8b6b0432048c675871f08d60e9c2bb862109ed026604c806f80a22d54059803716be01445aa80db01ba04c459e84a5023a2d2c1b08b6900de009c53f830302663474195808b025211ac1d381f3021904ce265805116aa04c459e84a519aa1c7c163406f806e2d7c0288b55023a2d2c1b08b6909960aec0988b3d094a037c06d80e1010a0484012836302e62c4c0898abb1602013c0d6803900dd047601b8b5f00a22d540988b3d094a036c070811d026604d41958137010a05cc0c88b010072095437486671a2d04de099805116aa04c459e84a5004e347453f83a50dd104d6267805116aa04c459e84a501b60384043808b004e00ec0b98a7f1602012c68b80d10d3904c601e813082670bf453f4131869234f208ec03716be01445aa812906922cf417a805116aa04a41a48b3d065600dc5af8a7f094a133c017811d1a3904a6137826301b60384043808b0076066208ec04b0dbe034668d832081330024030c051016e2d5201bca7f00a22d54030816b167a) (q (ReplayFast.packedGroup 6 0xaf415d8373014218cc0db801f0ed2110c0de80cb01460c3408641e388d611f420982870922125c2ba829f055e078c3cf447d88421ff2057c27d015d117e22b878281470aec15e845f01460dca1cac2bb05720e5418d447b87a209ba23bc435085e1dea17ac2bb057211dc5f982f508f30bf45d3447785760ae463681a1191110a637c8714819b10a406644758a8e1c12239c4390b8e3302236c28d0a9218f2233c28d09f5033602880cc88530e84076c44b08510226147844f002e008c04480ec86bf09bc2db83c0847308e41af8ba088b3111c226c54915f910f614780ec86df112c118423986de0bf41818c5481b7080412485f50471032e31980db089e1da202fc05f019508ee101829d047510a615e82b916e1007e00f80171a7a0002213c80d0c8e201a212c1cb0b5d108640386590fb5104e3fe88070c9a204a031c1e50142018a020c45b0081068618181a0881b0a040da43678d221c0c1df428986ce0a221f3c5f1123d0b1631b863505760b121f1c46701910f7e18f8cf287bb09b4134823a87af085463d43d384ba097c02d823a85bf0b7c15443d199a2118a1e6c2870c790ee62a3821087670a1c0ad43ad886a20921bdc37b06e90d9e1b3830305fa31120d4c1f3035109fe13b827e84f70a3413d4029806a00a2016c02d000901b613e806c875713bc4db43a784fa03a21d2c37f13d509fe13e827e873b10141fb82ee87170064007808c8713115c414438780b60dd2042c019001e02121bdc0d105dd05c60b8852886f31d0427b436f97360bd45ce436798920bdc626435f98b20bdc63041a3893a05b40d1428997322e5417a8b968333120c177412f85120664097819c84ff09fc4ac435984ee03a21abc431085e27b21a7c1d906a50d36441837f10f508161d98204869712e46de4349886610bc4fd4347886a10c421788b4822b121c271411382260452127c07f00490296241824e8023004400780a4868b10cc21a842f1171045608a815c86831a3c0604337897e0b4a078c69701e10cd6117836c865f16e426185e6865b0bbc24782be8523123c24185e6846f0a4411b432584de0c862fe811c8423111c108431d852a2392057c0750a5e02ba18cc447067e18fa18ac5c704b506fe0a180a1037d0c4625a84bd0c610b8e18882e3138d0c462e2831080c7050c30f8062862702d409c84c1069d0086010801b014904b63b4812d085509ee2a785d90c7904ae095815c84730a6411c40eb84f610e407543118b862702187c20104b50c3614382ae86170a1c16e421f84e6087a184c16904f21982183c5070296058a178c6690bdd06be14681ae8263091c09842e9898617b20cdc50903350b9e288816284b709ec12d826e85c7171c51c42cf83be3382129c25313560b3c4d2425385c60b3c12942e3940e09244e9421d84020872170c41508f10146146805085bf331413742dd888e0cd2166c3930599096e062825a85b3151c1da42cf848e092c4e24253849a276a066c2b9057a094c06642c788960b1a166c5130b650b2e2958afc85930a7c66742c78a9a17641da42c589ca1272025c44b0a8e012a0fec44b0a8e0c7c0fe42118bb60ed2057c727028202ba0c2c21103090ace031826b01310a8e1048098852f0fbc51d41a78ae2069a137c27b08720314073411d8532047201fc03f186108e606784590472183c07841b583d206d202ec05d00e20d4a12dcccb043d09562e784710b99061e13a818682cb144c0b242538046005c04242458726140c173831a8487240c0e1423f892a1234306423d840602620e4c501039108d614081b484630a2c2a241218242295a06ac51301a908ae1d9842a84530ddc1ba83250a49083e192855a8243048450541cf863e0e3c1bb8569039d06260a0818883fb0f641a7803d1a9507860af8a0a83bb14442d941d7828206120eac29b11c9073e1c783770ada127429c84c3069d0726278863080df0ea422c806e836b0a7c15741b383be0aba0d8c4ed0ae906ae14485e30a9e18f20d4c5490b55069e1c785ae834714ec09a849c83430bd45d8419f882a10641bd419b8a0a12720cbc28b02b5065613b8275113906462a48060831f17740c6c28b044906062ee80ba82ff049c113417b8a96066a0bbc5490e0905ce095822082d7092c52a415f94aa1954528415b8a8e190a0abc571071e16c20aac5110b55054604a810c829f0fdc523414d88ba30720a4cb7302831adc349412f825e34fa09fc51303ce150a09ec07116e504de10385be826b0c9429440578382015c0e24079883a10a403c835480af015c0a84133890e120c3064041857a0102098c6d9055104b62de849c8253116406c41218c96295208ec0cf08b203c207ac6010c061272079c5690ada127206ec11b02c903561c985b081a311741bb40938ad615bc24e405380a6024a032c29f00c900a62588028819b112c61140cb851216d2061c035065d030613e80ae80c30a2c030405d84fe017202ac44100a9025622f80948093130402440bb889e2f3a02dc05b0e3102d601f8700815f10ec61b406d887601b461b40998286352204bc6010c0614e204ac2a3014603d203dc4ef07ce0bba037c3df01e101960f48cc7055d018e150847280c3177431e405f84d6097c093819880bb10f40744055863e0e341aa40518aa2190a025c38f07b1012601d81950271) (ReplayFast.packedGroup 6 0x16cc0fd8772861f2044105830e8787112c2a68cd6876315041e6433d84160b143ec86571015082e10581050ee50bd6082876c84170bd43ec40d38416034a17ac2c505ea0b1432c880507fe0cf219cc2c5061a09bc06286910e060ce219ec30d056e1fcc1e187bb067a1fb4225854704620ec41da43c3861a0adc23681910763170412787ca867b0c34162843505620ad403a80c10d261a4437c8703067a0ce429580c500c21f2a155c7bb00ea03041558692873301c40254373861a0adc1564315876204da124c20104920c5219cc2b1056e10bc1df41c783f2071a187c2c50c92202a186c77d01fe1dca162c2c50ff50bd6328881085c72014329880a853b0ac415b82b5086e0ce414e83be85ab00f465e419985aa0b4c007819885b70b4c19b84c307690b160838772855b171c12742ab8df20cf20f1c3c308160f1a090c12103c6194432b8a5c83c704840f18a1283e313941ba41e38c9228420c6c2030319073e141837283870e3438d405980b21c3a0dec2e3138a28dc2e48a52836715242d7400b88b60e340054015802a078a074c01501d106be00a81ae80fb005403e419b802a0b1200bc015002d04b600a812c82ef00540e74131802a070a08cc015037903ce00a80f2812f005404b4093802a024a07ac01501e9045e00a81b2822700540cd40ed802a05da066c01501d902de00a80cc804b005401240438a1e36f201ac0350085005600a8112815709cc09840158ee21264245830d083a00542aa81f105e9005620e87710c6600540558107084d02ae15582ad0231005600a8771083a02ac05b84990926108c6d9857503ca1e7200ac41d061a104c3b88499091600542ab82d705b6045c0f883f9061d0c361cc87710162108415e844b083610843b880b1057a112c1cc830c88431dc41cc84130916005416d8421088e0c3420d44218732107420d8afd0879107621087708733104c3b8848b002a0e646a080b107b2107416b430d83f60c32209c771082610860fc879c88271084219843d05560ab42098afc887b10f4213430f861e078221ec1070ee110ce17a87710216106e20d87f888431dc405b8771020e1dc421081f503e2109e18787f888431dc40588771015614ac24c848b0842155c3b881fb03f207ac3c487850f261e2c0a480ff0eed052603a81490181108624c848b121a112c170859b0aa910761fc82da861b0c343fc441b901e193440144138836107408c430d861a1f5a035c5b10a4e16ca026c04d00d62442021c0bd00850e5625b84b5076900fe01f83528543031423941a185fe06820dfc2a1037d05ee0fa817a837b11740de401781e6005a0dfc1e5037d0dce0fb82ae81a30c7c1c880d086bf082c2df417b810605ea17ac2f50fad04c614a81310239087e1238201043d0c3e18787d6867f0ea41274319839a0aa216cc44b05b10c3e32c8802861b1944407411382261e7217ac80f0c9e200a08bc49909160b74108828d0aad03861098c270bc9021e123830e8003037c07080250002045a00cc019001e021a15ec39107b10aee227843c85731ae4368428f851618fa127c439018a0d7a114c62309b106be14681af04f6335c29f80cc81d313a466b852701d1078e29384eb019901160228638834714442d840f188ae03c42314017802e068a0e7c0170631070e00b81ce837b005c11440f3802e03ca04bc017012d00ce00b80328127005c04940f5802e03d20d9c0171865066e00b853882ef005c61740ed802e0cfa074c0171a25033600b849c804b005c01240bb83d6070a059c0170226066a045c0b301150226241860680fb005c03e824e803f27d432b8a32802f007c3fe81bd01da02241ff8016811303a43f14017803e1ff43fa842f011203343f781bd0842078c15c8783052a117c1bf84630eea1c4465b80d90122005a044c01f0ffa06f415e842101da0a3c05d817702b61fbc044862f073606ca15cc0f90ee90a7638186f681d303a420087fc81d306f420280ec819b06f421080cd0579032e14e86aa802f005c15d839b06e901760fb86ec808302840e1402385f20c145d2401f802e11ac02040178eea005c08387fc802f032c02e801f0fde1dd417a801706fe1f8c011859f0729008e2d9850f0045005e00b8023820a03b200bc30d0b66124428785111ac603a43f7801700461c14030821108da1dfc04687cd0fea1ef403a82b8861b07e43cf42f5803e01743f780cb0b2e06f40d9c0ed080a06ca15cc0c517a106ce3f1837f05e903b63ed86571019032e3ba839b003d017600f838f003e03b4065880d080a0dcc00f80ed0f36007c07687e3061a032c40681b3057210cc3bf83f70fee115423182f50e26165c347805c86e7007c07680cb101a06cc288837305ea1f8a1b9c0cb080a2032186c01f01da040415ec8130ca21f6a0d9c01f036619440f1c7db037b04143ba41b386fa03b440940e99026194408287da8197192440940018156029c000408188ae118a00fc807003e124424b857503c60aec15e82b901961dd4050870d06e60d44229845b00e2020404187fd080a0ffc23b87bd0efe1f8c13e838507a203a2065c2bb057a1dd4050837308b61ff4329880c803f007c0658403084e204a065c01f0825028e1ed8c16803f125c248801f08b61ff420a85750842125c244829f050e2bf40d98556803f124424b857503c6))) (q (ReplayFast.packedGroup 6 0x27740b580c100ea038c499868d196e04745238693011e0e6c102828b0d6e1a343628275011604ec0a28147000208dc2f9809b0ad603b418a81170c79026e14580a7015a05cc04d40ad83d602ec2d784170a6e0fa408b40a783d609941358207038a045c05685ae8003051c0a2828b03d618cc0ff8173000200940b782710372029c2eb80ed022e04ba053c1ff04ae0a2c111863c811b14ac158408b947607ac095815d02c605e4282851314360b0c5eb838b0116029c0468571064e0dea036c97712660a84106825304e607ac06086910d8601b44ee8a3b0166097417240b3888e335c31f85370b82175410e80b301b901b64ee817f14a9009e05782dd004e24cc01dc1eb0a22150a013c0af05ba0a8452a8027139208f4499402781f225dc03a831d03d60834126806d126604fc0a185431436057428480b50272009c01d8bd716f22f5417b830103a22f645ed836117b90b7616e899c82cb046c0b2433981f2235a16ec0af05420acc16e8976864303e446942dd85ba2722183c0f911c90b7614581490a56067c31e85d7061207e449942b392ee0a4c0e6816904ee01b40eb824d023629543638932854303fc45f421f82361b1a0f6c1f905cd02be0578a2c837f079415940eb81d616dc150409b813600920d7c24d126105fe06285c7043d02be68a80af07ee0782057c0af01fe03e445f81af03c20b7447289dd1476291c19289c90bba05fc49941af948e059e47289dd064225da057c0ff03c2294450588bf148e02bc4bb816701fe22fc16e8a3b037e1a4438183a9051a10ec062893303da0c1c0d7841701a60ce431e85c1078106fe1378167831a2722057c27703a602bc297899d0312059c0df893286430c8406040a587520ab202bc057014a14042d5437780b20dda24cc5c9049d125e2eb8116817707ac145863f19ae178c2eb8093022e16c427380ba83bb07e40ee41d780ea075c060444d8462105420c86d4863309d4149831880d707ac22640338a2207e42d885b300d6150407a86310ba200cc0b14049809202e2249c2b71405124641180c1108906362ee818c891f0e144f241e7886e21ba0aac1e702a912364ad865112fd068e0f581a28917256c32c897a848722b432888c482e305c44ad41a38ae2068c121444d874615bc226424383d60284121448991be1964473448591be194447544298852195c32c8a5884cf099c4564477915a195c46142438736090a1bac28703690b961308b8e850703041bf83d081d30b9414d80d901220dd423b80e9050506ae0d585d706130e6c07985ae8313030403a818883670e6c236827b061206ca23ec37f087911ce1bf83831439113628185b087d303b409b4393904a01d442540178726005a00ac75100290bd60f382f4865310cc68a4269824e2222069c60101a500061348000856b134c2b042af942e0e14517413d8a5604f2141c45d07d1099e060895a823303cc08c419f8516178c31e41718cae25f2097c32902e100566a38014824f0fbc239844d03e60a0c15a82af0202099c23c80510a9211b40c881ab025e049c2eb80f307ea067a15ac473050611340f986ed08f20ad41fb888f110a2184412824910d111e61fb83cc889b0fdc175c88d0ca6223a0d4c88d0706220a0cfc44d08da06a40cf84b705d6146a0ddc1bb02c511de172870c88e711841fb807688bf21c440e886310da092442d444f88c2048221ec43508f510de32c888c886710cc32c865114b510ce506864d142510a65068653142107be0f781dc884f21941bf8866884710d421788a8884327f44d9826f115910764e88a4504de231220dc9cf148609bc4614371863e0e3c1b8422b86d2032206fc0df0455104e4dd88b3018a28621f4c73d07d1049e09381ef1969102e20589af141e17244fc440b9aa226c42e189a887f32fcc0d0847918d90f7e5188a1f058629021e6c88f0c9222421e3c8910c9a22321e1c8730763194444843738ada16c216ec28d05b90cf600d82ee82630c7c3348130867710c4161846308520cea184c5d101e5061635a8273052605a40c283088673153c29f80b6861f281432c8a48861b13c430842f5828a0b9a040c5c107890136040804c85c7020432f42c587920f7a11ac5d30bbe03ca010c021057d077e0ef8234856f194450242b5889e1132111c52b04460ac608d818a802f11b42a481ab0bae03cc00b85030b510aae09386c6853b0a3402882d3066e130c31e420b89860b4a0bbc501022d0206105880b01020c3c0bb833d05c60ecc3f682ab079a2bf422387f306e61f2c2eb80f281030b8c19e830f07660c34162843505620adc3f682ab079a2bf42e084470fe60a741de81f301f619f42d787810e260df404042ab861a0b1421a82b1056a14ac2a482aa85c7082c17182c4853b0c34162843505620adc3f687f30f760ef42db80c082ef0c3c14e848509060cf414383b102ee03b43f983390f950a762428483067a082c1e1828702ee0f1c3f8829d079a03b419c87c8853b12141e18483067a0a1c0bb820b078e1fc417a830d0a9e13042a684bd0f721f9c03a829d018a089c3e443c7858a194c40243c387860b1217ac2c5078e0bd41e1c3c30c92194c40043c384160b14404864d0ffd0bd61e3833d04160b1414382f50ffe0e0c1e187e685eb0cf41e382c50ca60bd21e3c37d067a0c3c2a083b1096e) (q (ReplayFast.packedGroup 6 0x39a072c4f1136d034e2e98235017d02ee05d8087020a2222043c0bb010e0414033806301a611e205ac0b510f5034e06982810202049c412884b08ae10c419580c10d1a1a3c65b871308c60df4074834c81a7041441440878176021c0828883020a0ecc23c4087820a220c04383c6817f16bc2d88501022502ae1d0851103ba02ac08940bb80c6019c05f80d301ca222407680bb023203fc07a828b0bba064431e852b12e6052445e411981a6039451440bb91b627bc22b8493051617740c88181011e18f42028955115627dc29580bb13cd03b607280ed0cae2932076ca0501cb0fdc06980bf00c61184072811b003e03b409084770232026c134411984ee0a2c14d845700d205c40b481cd01820624346852b073632dc0cf863d01b2175c04881188237039406980bf00c60fbc23080ed0236048404d8068823711840908357003e01a4145839b08ae099c346868f196e1c4c07483a508c503b607f806881cb019c072865711d1039603388de81a7034c072836f01da03d63288a4e81db0dbc24940e581a602fc07286570ca2065c52540e581a602fc5008649032e280a069c0bf07ee034a071c1bb0b61034e0cb844e817f10a41fb830e81670e0c24740af88ba0e445b64063930602bc031407f819e03c2031c0630ca22632031c0ad0166018c0c8807e816702b41ff80ad00ce02cc468806308ae0a2c2ee863f00c2112c2958405017e228203fc07f131902fe4a18999132e264c05dc075016b0dfc19d40b3815a0604031c063131502b605680af820a215a056c9a10cae2632033c0f900cd01f6219844b00f902662fa886880cf03ec0338872811710144f540878516112c0ad823105d5020e32c89ca8103020c2a5834f02f501f6118843280cf03e403383b100fa21840c8843680ff19644cf407d90ae0ec443080f7104a0dbc030852b1096052444140638ca2268a01fc3a10106152c01f817a804b0e6c0d14015874214440ee80970c6100060408001002a020c2a8844b0579005651682a50115000600a80010516056c012404187360b841cd80a10175009e0f585710081000600a800100c6009c021c54708960ed42e883b9058e0e840258beb01e601fc02185a8804f04144d580271379018e00083ff002a0414012844b08ea151c1da85c100c622fc0438a0a80c700540008025074200cc4994025820a282c0138a2c800325dc4e4810501f20264000802511ba274c50380db00c500060128099002a00042a383a1015a07ac03e40ad94aa03fc45f80ad1339000605a80011456238c06d83ef144d01f622383b50b5e17842ea8092804b01f400a8099088e2674057854712660e840f581430546150c0ae80250a12003c09c407d8542035c00a809904f2111c0718a07039a0acc51583a100960c7c038807f0626034c05f86db00fa0c640e380b281c702b415040bf841202fa056c0d704f2005450580af039a093418c80ad0db50266082809881bf05a4068c27d031102664e4809901fe22fc52a89dd049228ea04cc9c901a203fc50588bf14aa28ec4ce824d0b8e096c49981ff0131034607c80ff01a1037622e80df00f903460ea8279141622fc52a8a3b039a093416f40b593a600044eb40af9416000451640ad8732034a055c39b06e5009603e8024814f09f4494409d826608fc2ab4015802a02060828a0a80c70fbc4ff401594a225dc00a8306804b0d4c1aa82d10646009200ac2a5015e112c06e8063002a0a94057844b0c660204229831f0722028406f85eb05da01f449981e5017102060318015052a03fc0ca88bf139202744ee80810122036434c868f04de28ec1ff815e813b0a540e98247055202b436d4063854a02bc22580dd00c502060df893280c70a8400a82a5015e074c0318a47139202ac4ee40638722057c16383ff148e272451d826f087203141d4869112661c0c031808101e9005605a82a5015e112c07f81950c6622fc18f839108ba037c00a8091013a027c012807d07b20d4429582c105a2029c14a81d301a21024208899d147605a413780c50d261a4434786b70e061b6c0c383c5042a0aa2068c29501b21a64056c68f04de0a5a00ac45d072203442f5801505da02b205ac295054a02bc22580ff148e22fc07189dd016a04a434c868f02be0ffc11889c904de28ea071c1d30156029a05ac2a5015e112c05a80dd8462057a05ac09101fe291c45f82a5015e27240af83ff0169034e34783a701ca103c0c240b594760e441378439018a0ea434889330e060b1c04080f50482052c0d880b7083e034a040c44b0a7a32c41da82c1010102ce0d78908815b01f41ec40a782be08c44e4408b815e009c04581f50736152423685af0ada15a407689c8813715240fa81ab08d9021e4ee80871475022e05780270542119c223846d0a9224cc2e081f514760b34062826f14361a44161870303c501b661589b6804f02bc16e8027000201b404581eb06421774030818f0a8209941358207022e024c0e481c08117022c0778167029d022e07f844d114501b616e80af0002009c036808b048e0ce2045c08b01f22322045c1eb05ce051c10686c7016a144417a8405073a08e407c88e080db02bc013800101de09cc4bb89dd0402091c07f88bf02ce24cc0608a470d8e1a441f6811b0d8628ec062821a800325dc05782dd004e01b418382a11392) (ReplayFast.packedGroup 6 0x9c019818d011e03fc00a88c101f212245068295147e01d44ef4033810626b2013c3ff01fe0054460802708aa03e42448a0d052a28fc03a826f13be1a3465b80d9012206fc49a4027820a009c00a80ff08c200cc32c8137133e2304149803f147e03e4244807513be01440c6808280a30ea421a8461026e115413780c50d261a4434786b70e061c4c1df846305820df4035844b00a224345f5813d091501d621a8461026e0c94067808301e201f4035c405027d00fe00a846107fe04da019c027002a11840198137007e0ffc07f801508c204dc03589f500fa01260248385011501ae00a8461026e03fc1c1818d009100fe00a80f9091203fc230813707fe275408e8cb70e221a6434788ad08c204dc210807d007d0126456843508aa0f44210403f886a11542318405016500ce00a8a0c804f10cc00ac105002a009c0cb8033011e03fc1a384550092195c23b8a43075201d404786571486065c00f828b011a0304510868f07461c4c231806b007e18f420a84190a561b540a480ac8093005401381970066023c07f834708aa27f445683a9009201d604d81708093023c4fe8197003e09f40468075018227ac349868f07461adc3898463009201ae06086910e061a3406b85c10bae178c1de82b901e60b041988259048a034408b842480930a2c31f863d082a106429586d5015a05a448f818b03f20592019c015004e00cc0c8818d032e11541ea840501ea063c103830d03da24ac47b808d124900ce00a8027031a023c07f8197068e115445b88a7080a22cc1bf84630e2232dc08e8144804f005401980270a8e0b642f085d5009602c41844027804e0054019844708ce05c407f8477086a115400f80c10d1e1c4c024837d08c5012601980150092009c07f8477003e1154223846702e2195c0468a21007e1754040852b022e052403589a0810317842ea80f3088e335c2d482610a0604d4066403f8c7e0ed412e82610a562e3c0a489a08067012407f802708ee10d432b89cf002a1154521841b07520cfc06286930d221a3c2e086b70e061c4c23683bf08c605c416c837d0cae290c00f808100ea0cc45108b73134207ac2b880d5126d009e1ff802707420e8c1be80ff002a0124049843508aa025c23181f504f60a342368549053a1c4c2e085d10d1e00cc1ac8071033a05b405b85010b5613ac14482a70471009e00a8043004d00ce50c833f1375009e00a80ff0092024c202814b08aa0f5404b803f06fe28944b789bf04de009c34789970db60c64123892b0066276201fc43507aa285c50c89bb12c60ea401f8027066205244c94097886a118c389868f1966104c04b89bf011a253204bc43d025625c2049c39b114a010c45d83a908aa22dc040840511650206217837f0586118c389867d077e0ef410c8217000a05e462b404980920ff400a8049088e119c040817101fe22b422a89eb011a007c1d0844708ce05c4046801f0a8e0ed42ea85e102b60984025830901e604d405485a903e20332046c435050502061ff8049802a03fc024844b0a8e0ed42e089fd115a0ea40464049802a03fc02489fd075222b4040817108da1704046c24f1365020602480ff115a27f400f8075136603ac5084049880a03fc21180150102052c22a80e70d1e1c4c231837d011a07e436380330a2207740718048811b246c1bf89f4810303fc456403f818a0d9c240401588c204841ff8461024200540bd84610242005410680810ca20f54246803f146a0e8420280e90252009c0318185039a07b4363851100b6076414440278ae2009c0508386807f03fc121816f01810056230812107fe020432889d101fe090c21a8461024203b420e83a9018a1a4438183bf002a00fc51a82c302d5005607680ff0486020432889d10752093c2e0846102e628d400a80f909090056090832513c600541f3408188c204841ff8461024205fc202808102ee05fc1d08461024202340f58571004a02840d38093017e107c04b835e811b03fc121827f091a11840bb820d02fe03e4242845500c602bc055868d0d2632dc35b80d9012204a40b483a1024202e403883e70d8e02340ee412988c207e41f340ab81fe090c2468461024205dc0bf83a1086a0e9c038818503f2144405581290ba60054071418588c20f9a0bfc0ff0486118409089f502ee05bc060848d02f70aac1f3416f8d1e1c4c07f8243086a1184090845502dd05de07f8243136605dc076846107fe04820bbc3a9049e1724509417381fe090c21a8455091a0304347871308c204840b7c46306fe05ae20280e882cf0ea424c416380fa26ca01fc3a10a9607bc01f40b3816627c41bf89e882bf03e446f414f81f223a20a5c1f50365051607c889280fb01f4214414184fa075a09fc473055d04ee19581a881030e84040413788520782057c295026d021e1ea8086813f027c05740bb841a02ea09bc29b131904be1c781fc814f12040a080a681cf039c4a9826f1289039e06080e713da03144d3412b8d1e0304512412983f202e2093c3931105046e632817d188503961c980eb111d032e11d80cb01ca0892086c1810219044e089834482330d04433411382020d2207ac28b0bba18fc20b863d0c6204dc0bb40c7879200da061c49110f901ce0638073018503b64fe8651148903a64f586511445024e2ef85d3012602fa073c27d086a)))) (q (q (ReplayFast.packedGroup 6 0x24444440799122223c325887280eb01d45f48b9b05f63152011c31b0046010a024c2c3008500ee1d7839f0a8e01e416c844308b600ea021c049020e21ea00fc9cd0086007c20540438212010a040c04f197201da03fc4870111009e220831f004d01f6319803280ef135c2c3407598ae317c17b8b9e80cf193c518402380ce0fe40d0802280e317d448c406f81920cb2035cc6917be0ccc62e4069945e191c4f9406787f2019c18082f31765019e5d482fb18dd0196083888c80c7110c147406188822faa02ec10500020ca2006c4d3001a17dc23f847106f20ad2006c4d30e8a1bd43728723056a11bc27b4001801a0002021c00d037900fe00689328067010c01f803280af00340838a0880a318d431b80b680970dac0644049801a286a021ca5d1422193c52c40419272192c48f403f8c96191c50640339426195452d402788b610aa00fc64b139d005e08180159116003600b8015001a009c0198488802b010400b801508c201dc00f819106de0604030808f0a5600fc1fb840511121154093808a8083003400b8027090a00ce04a8066804f005c006801508c203bc0138433026e00cc08680828067003401380171366118409b8433030200ca013c017002a11841e18077003e06441b7818d0302023c02583f7111203d42f98026806700542224027853200540244017802e005407d8828802f009c0208015003e0604412801703be0dbc44184570065005e00a801f002e009c020836f0352009c00f801500820034031818d053602ec118842d00fe21a2020c017002a0baa013c015078e005e00b8027001a10340338080804f009c00bc0410766003400a801f011e103405d806302020a6c00b818d032203d420285f3068e012440d8427008620f2024c11d019e1a64037868f0185010e22b846301e21c4c0678118802f007c2068041001a021c04784610086005c2034043803e0104206810100ea0ecc021800d010e02ec00a804901821a3465b811d10d20a1c10180ca8083007c00a83cd081a02ec140800d07fe00fc152811300ce20a4031829b008207dc288805d10d21014067806f01e217cc1be806b01a618c2020c015106d009e07d800d11a9007e006801510c1003600f8015001a1964439402589ce0902006c01f001a00540f3401f8202010400a8287003e0b2441b401f802a003402082eb104a0c2c01f83ad003e0094441804904d204ec0134025802a0094412401f802a003402082eb061600fc0128883003e215a012c041001a0054175830b007e0a1c225863f0b82009200fc0a711190036006805700a2007c07b84750892005401f838900e1007e00f8051002a11840a84057802a01a4028c01f06ea0032024c0151095010e00a8882801b0234049801500a2003400f81e901260b24142826304c20a7c0e785110086083423083d50ae2055c03281550b6212bc2288147028604541b2835d0c2218c418882f0801b024c00f829f002a06d403e825f04c20124444800d03d20a7c2b8845d00ca015c6df83708093010c080801500922092049c0150799023600a83c280fb0b3c00f4033909610140468032807704bc098401f803e03dc020801f00fa03ec01d801508c201dc0288015110601d404b803f04de1a3c38986910e0603141d6845507520cfc23183bf0b820cc423680931095025e00a846107fe01da049c883029221ca048c099111d01f6020801508c211d41d9854705b201d403b82110b8200fc012c33f00a1007e020801508c20e2403e802500ee007c224803f00e31c14295801508c201dc20282bb00e2022e05a8882803f007c012c10100820094185807d002a0e244418825110a11f4202887a804b040400a804100fa00ec040802511120e240458883104a221423e83f510f5022e00a804100fa00ec040802507de2222012c1010049020600a8828804b0a1c00a80810116005401286ed03e62094072888481030a1c22c844705960054040808b911e036c4344081802a1bb40e58883104a037c4254025804a208203ec0150712010423084750766151c16c8077105208442e085d90ba202bc01f8075067e09bc444868d196e036404880f3029901d600a88248097005443440418082012a035c0150699012e00a83cd009601461fb8888809700544128043009300fc0b38890808700541ff83cc8083005408083c2807f0054442403b802a215a019c01510f5009e22a847a804b21fc052887c803f341400ac105002a118401281370242009c32b8a4d0076009c01280150cae29341f78025004e195c00a803f08c2048409b801f0066273a01fc457029d007e0138657004a0054526801f01fe230c521847d07ea2882013c02508c204dc0908015140a009c01dc44b0c66012c18f809f01b9009e00a802508c2048409b8027136600ce05d80a10ae20102013c015004a007c502803301fe0fbc45689fd055a10440134033804a2842013c47d07ea27aa012c3f7004a0054187402587ee009c00a892d00760092013c3f7002a00cc0218026806700540138033133628a407f88bd007e052c4b9403f839a05a40a0821f125900ce00a8a04804f0adc527401588c200540138105026d009e082801501fe115421980270cb222b421a803302c626cc4fa818d070627542318711196e04740af403387fe03fc0138659041a0122013c0150866) (q (ReplayFast.packedGroup 6 0x3ac01b869b005e004c007806e803b00740218b88803b007460a80871825001e003804518be021c6304045813602646314043971a025c5c5403d815a00f45fe809917fd00f605680e7010e2fea01ac05d193a2f2404c8c94805f0d0c19b400d8af60032014c09f0172010c0438c0c802315c4008401d8132026c60b4007973e2e7404b8ba08007001c0018049006a0344367834b007a0152003c0490006001c5da8bbf012e2f12003c007010e026464840079932026c64540038092001c00180b5016d001e0248003003a023c003401d950202845ab40078006001c5df82c1003a033c3878093018e00645bd83331105001e0678003000e012c0508bef183200bc160801d00b61c3c61d8093018e00640598c0117ce014c022401d811a02545f54003800e00740148003012a000418f8069011a0b1406480ea80070074001802996c22cfc25c819a80070074003800306b6013406b800701021a2c1b1836100b6017c014404d800602c400e8c7f09ca022400a400381d2000c1b5836917da033c05f8c83003a31fc608805b0e1e30e408881ad17f200ac05e80e3009a312c5f080a5002e0062001c0e9003a31fc2728069000e013c02d870f00b20ddc61c801b17da023c215808901a2005415f874b0b3e15c42dd80031896031c6428615034a2152027c007011e0322014cc3517e2329461f8ca7180a013c65d8028817f00745d58bc5097202fc16982d7001e034c38740bf89722a040038055004e00f41e48dbc803b02fc00e8baa8103082c034835b0795007654084f5000e007406983e5019a000c040820b179a01240478617177e08ac2c785a914b1020600e83e11502001c013401d9502001c076805b17262a04003868b03322e445c280cb079e0f24034801d179a10ac5be802906d21a740408bca817f02fc043800701d201245ab80ef07c2009a077c00701d201245ab80ed81d60f2401340eb80aa009c01e8dbd090e120c19e82be81d303440678198817f021c0248c78815b02fc5c0405d80ba2eec0438c8e815702ac05680a1013231d2073c09b012e2e02072c4e10029027e5c58b87013e2e32071cbab187207446414061852236ea000c0610001037e66c800080ef01dc000403b8076000206ec6950001009e01380008017002c00040db8386000206ccbd30001035e1f1800080ab015400040d5875e0002069c3eb000103461fd8000819f0fcc00040cd87e20002065c43f0001031e0838000818b100400040c382120002060c0fd000102c61cb8000812b0e34000408f88d20002046c44100010226201800080d311940004067818e1a6a032c06500ce2f0c04f8bc880cf010c0508c9c80cb32045d7808718f9017604b809b1785015e000838d08b617ac0db800a809311ac000403f8092220a00ac51d00121452000c05d007e000402b80148003000400a405787ee0e6c28881ed00ae1b1a02fc70f001e278202bc3ff080a023a024c0891119000600081050241009628e80090072009428a40398a3a002428f4035811a019a004c50900ba11ac02b84b9096a12dc284850d006a01945e98061001231946338c570b1618ec517804907f628f2004c509096e12d425d8057006a019425c849f0212072c0028009193e017c10a86a319f608a2004c1cb000a05f400486a10d7e0a9c2c581da806b12ec02b8005097212d425b8509007200d402e403998ca31e464f8c4f0072188c0ac8c3b066a306201ac4b9096e12ec02b800500d2319c62b8c0b006a2fda034c4b50972018425b8bd30976015c002850d0a16127c0348159016202542b380c10245025625a84b9096e2f4c25d8057000a142c04a8c7b0c76085431182271399025635184bb00ae001425b8095042a03061098c02812b33ec25a84b900c212dc5e980570a1a142c06080950c7630f460d822f04a1030602b84b9096e143428586230c3a02a465183e500fd02561fd83de80d3311c62880090c4618ec10a86a307be1cfc1db825480130024034817d188d01a6004811f07ae315a02fc00918ae31e46238c7b0b1605f4153821500bd002601c80090236159c628817d193d019e0338c78806b0eec01a4067991602545df40658a12017202bc50900ba12d425b8bd309721434285806900ca0df402e806101122204033810b00ad01a6285850d0a1212d425c837d00ba018406080890c9e191c034810b10fd0306284806500b90236060808d01322eaa060cc7101422ed205fcb83012e2dfa05dc0bf0176028404f8ba0817f315c5cf804318c502ee5cd808718b102e660b80a1181d029608380a4815302a46468bc1012a31ea05bcc9901422f1205ac09f00862efa059cc651746028462d40b1800a00b401c8ba6815302a46398099175902a605080a880cf195403340af8b720ba2025c04b00b102b65d7808d177502ae63e8c8f012a2f0a054cbb9011a2f02031c49700c5023e02d808e80e301c449b40a7978e326c04c8c92814b01740fd81f900020f9a021c303008502861808042813f0bfc021409b85fa010a04cc2fb0085025e17c8042812b0bdc021408d85e6010a043c305008501de18b808c807711d401d404f809e01da031c063010d024e07f801680a30144096408f83b2008a02fc9cb00be255a046c3fb0d9d022e126885880eb01d402140898702010a043c0010029017602e80148107) (ReplayFast.packedGroup 4 0xf41058c9b043200b409286a319f6318c00482508077031c64480cf00750106067808916a62d44013800b008216f426f40419912033c64e80c70077028c444401b80f6006c3a5403180da18fa00ac4e50029007e10b801e8033038400240018002031c044888e802f058412080708023029c008809b012e2f02008cbb9010e3232007c0891b41000630980c5011e033c06880490002004402d801700321394387800f0062031c0618078806303541ca8043076a04e428d85a502b9006600b8001018a033c06880490022016c061808f00d2184c01d84ef00fe00c41e9860707ba18fc24a805106d216a42d8820f0326010200bc001018a033c0688049002203a406180c7002e00640678613075600ee06280e900990066008805b11121c3c2728019122e090430980910c2601e401d806b110500ee021804a8023002401180750c46187405489170155002610586cf0089000604780c10186012406780c7002e0314068803b0002036c0058009002232f41a580448003016c01d800103b20104387800f069501060b0804080032434000854b010a0bbc38784ef009b02ec30e80648097184c22f824b01150026309802300ea002431180610151011600386270c46029a004c613004601d4311861d001202a466d80aa8087018c06f402f811a))) (q (q (ReplayFast.packedGroup 3 0x1a40328035033200bc5b38b5d010e2a1a001c0cf018e222406280d10012000c00580cf018a022402480090006016c1208029017608cc0a9400b80b602240ec80168007002406180cf018e2224024806901820314000808900fa03440038023003a00f430e81d907b608cc05e800f0006002c5d98c29008e00ac087821306da094400886cb05aa33c467582e300e62f8a005c03f010e003453c8b97176e17ac01380570ea20082001c0d1018a008c0ec80190005002606380c50002022406780250105001600580768007010406880c500460b4c067808900763274099833700060764002817517ca060c5de849f045a) (ReplayFast.packedGroup 2 0x36406f80ae8013019c01b80130e95001e01181d9007a001c1978226800f0024003400581a2031402480010112000c01c802303b209b41318221000900262ae8011008a007a002c003011e034406780890186000401880328007012406280010186022403e80d1019e000c00480e5002a001405540098092)) (q (ReplayFast.packedGroup 1 0x374131828d07a6009c04e400789de335c06c83d319d1001606280010112000c01c804900d2023c061807d01a2033c0118005000e002c00482da8017) (ReplayFast.packedGroup 0 0x8089019e0314061807d011e000c00280d1003600cc2778007136e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23387 : (runProg 6 (evenMask 217) (s23387,get4 s23387 0) p23387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h20 h63 h64 h76 h80 h103 h108 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23387 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4715,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1255 29),Z5740,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z7267 u74 74),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3029⟩,⟨⟨Z288,(R Z4874 u8 8),Z288,Z288⟩,⟨(R u93 Z1527 93),(R Z6012 u68 68),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),Z7757,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3413⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z5336 u20 20),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1831,Z6382,Z1831,Z1831⟩,Z2659,Z3708⟩,⟨⟨Z1112,Z5512,Z1112,Z1112⟩,⟨Z2042,(R (R Z6756 u68 68) u74 74),Z2042,Z2042⟩,(R u64 Z2848 64),(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4759 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1354 u74 74) u92 92),(R (R Z5787 u63 63) u127 127),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u109 Z2319 109),Z7504,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u64 Z3063 64)⟩,⟨⟨(R u103 Z336 103),(R (R Z5114 u63 63) u127 127),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1590 93),Z6086,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z7810,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3491⟩,⟨⟨(R Z906 u20 20),(R Z5373 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u109 Z1905 109),Z6470,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u49 Z2682 49),Z3795⟩,⟨⟨Z1147,(R (R Z5585 u63 63) u127 127),Z1147,Z1147⟩,⟨Z2072,(R (R Z6833 u68 68) u92 92),Z2072,Z2072⟩,Z2876,Z4313⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R Z4803 u8 8),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R (R Z1410 u75 75) u92 92),Z5850,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 Z2357 109),Z7625,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3207 u128 128)⟩,⟨⟨Z465,(R (R Z5189 u63 63) u127 127),Z465,Z465⟩,⟨Z1712,Z6162,Z1712,Z1712⟩,(R u113 Z2555 113),Z3550⟩,⟨⟨(R Z960 u20 20),Z5427,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1951,Z6554,Z1951,Z1951⟩,Z2771,Z3848⟩,⟨⟨Z1196,Z5633,Z1196,Z1196⟩,⟨(R Z2159 u44 44),(R Z6860 u68 68),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z2946,Z4385⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R (R Z4837 u8 8) u63 63) u127 127),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u93 Z1486 93),Z5879,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2435,(R Z7699 u92 92),Z2435,Z2435⟩,Z3321⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5272,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1788 u39 39),(R Z6258 u75 75),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2602 113),Z3633⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z5469,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R u103 Z2009 103),Z6656,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R (R Z2808 u39 39) u63 63),(R Z3994 u8 8)⟩,⟨⟨Z1231,(R (R Z5706 u63 63) u127 127),Z1231,Z1231⟩,⟨(R u108 Z2217 108),Z6996,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z2989,Z4576⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4723,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1292 93),Z5745,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2297 45),(R Z7312 u75 75),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3047 u127 127)⟩,⟨⟨Z296,(R (R (R Z4893 u8 8) u63 63) u127 127),Z296,Z296⟩,⟨(R u93 Z1531 93),Z6030,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),Z7770,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3427⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z5347 u20 20),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u108 Z1846 108),Z6402,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2667,Z3733⟩,⟨⟨Z1119,Z5538,Z1119,Z1119⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z6770 u68 68) u75 75),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,Z2853,(R Z4258 u20 20)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4783 u8 8) u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1358 u74 74),(R (R Z5806 u63 63) u127 127),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 Z2326 109),Z7533,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3080⟩,⟨⟨Z382,Z5141,Z382,Z382⟩,⟨(R Z1627 u16 16),(R Z6106 u75 75),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2527 49),Z7835,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3498⟩,⟨⟨Z921,(R Z5386 u20 20),Z921,Z921⟩,⟨(R u109 Z1917 109),Z6486,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2731,Z3809⟩,⟨⟨Z1156,Z5601,Z1156,Z1156⟩,⟨(R u45 Z2084 45),(R Z6842 u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2887 u128 128),Z4330⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4809 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1417,(R (R Z5859 u63 63) u127 127),Z1417,Z1417⟩,⟨(R u109 Z2362 109),Z7646,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u64 Z3276 64)⟩,⟨⟨(R Z483 u12 12),(R Z5203 u20 20),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1736,(R (R Z6190 u74 74) u92 92),Z1736,Z1736⟩,Z2575,Z3581⟩,⟨⟨Z970,Z5439,Z970,Z970⟩,⟨Z1963,Z6578,Z1963,Z1963⟩,Z2775,Z3855⟩,⟨⟨Z1200,(R (R Z5646 u63 63) u127 127),Z1200,Z1200⟩,⟨(R u108 Z2164 108),(R Z6872 u68 68),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z2965,Z4459⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z4848 u8 8) u63 63) u127 127),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1491 93),(R Z5958 u68 68),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z7710 u92 92),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3333⟩,⟨⟨(R Z695 u16 16),(R (R Z5311 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1800,(R Z6278 u75 75),Z1800,Z1800⟩,(R u113 Z2612 113),Z3641⟩,⟨⟨(R u29 Z1044 29),Z5477,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2015 103),Z6674,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u103 Z2816 103),(R Z4012 u8 8)⟩,⟨⟨Z1236,Z5713,Z1236,Z1236⟩,⟨(R Z2241 u75 75),Z7029,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z2994,Z4612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4731 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1315,(R (R Z5751 u63 63) u127 127),Z1315,Z1315⟩,⟨(R u45 Z2302 45),(R Z7357 u75 75),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R Z3051 u127 127)⟩,⟨⟨Z300,(R (R (R Z4903 u8 8) u63 63) u127 127),Z300,Z300⟩,⟨(R u29 Z1554 29),Z6050,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),Z7782,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3454⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5356 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u108 Z1852 108),Z6426,(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2672,Z3758⟩,⟨⟨Z1133,Z5547,Z1133,Z1133⟩,⟨(R u103 Z2060 103),(R Z6801 u68 68),(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u64 Z2858 64),(R Z4275 u20 20)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4789 u8 8) u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1369,Z5814,Z1369,Z1369⟩,⟨(R u45 Z2331 45),Z7543,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u80 Z393 80),Z5153,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6126 u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2531 49),Z3505⟩,⟨⟨Z930,(R Z5409 u20 20),Z930,Z930⟩,⟨Z1936,(R Z6510 u92 92),Z1936,Z1936⟩,Z2756,Z3818⟩,⟨⟨Z1179,Z5606,Z1179,Z1179⟩,⟨(R u109 Z2121 109),(R Z6848 u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2891 u128 128),Z4336⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4817 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z5865 u63 63) u127 127),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2381,Z7664,Z2381,Z2381⟩,(R u64 Z3280 64)⟩,⟨⟨(R Z533 u12 12),(R (R Z5234 u63 63) u127 127),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1756,(R Z6210 u74 74),Z1756,Z1756⟩,(R u49 Z2579 49),Z3591⟩,⟨⟨Z986,Z5455,Z986,Z986⟩,⟨Z1972,Z6606,Z1972,Z1972⟩,Z2780,Z3868⟩,⟨⟨Z1210,(R (R Z5652 u63 63) u127 127),Z1210,Z1210⟩,⟨Z2179,(R Z6909 u74 74),Z2179,Z2179⟩,Z2973,Z4476⟩⟩,⟨⟨⟨Z247,(R Z4856 u8 8),Z247,Z247⟩,⟨(R u93 Z1499 93),(R Z5978 u68 68),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2492 49),Z7736,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3355⟩,⟨⟨(R Z747 u16 16),(R Z5317 u20 20),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1818,Z6362,Z1818,Z1818⟩,(R u113 Z2616 113),Z3649⟩,⟨⟨(R u93 Z1088 93),(R (R Z5493 u63 63) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2024 103),Z6683,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u103 Z2823 103),(R (R (R Z4046 u8 8) u63 63) u127 127)⟩,⟨⟨Z1241,Z5721,Z1241,Z1241⟩,⟨(R u108 Z2274 108),Z7158,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z2998,Z4663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4755 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1327,(R (R Z5773 u63 63) u127 127),Z1327,Z1327⟩,⟨(R u109 Z2315 109),(R Z7372 u75 75),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3056⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z5092,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1565 29),Z6066,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2517 113),Z7803,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3462⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5362 u20 20) u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u108 Z1861 108),(R Z6450 u92 92),(R u108 Z1861 108),(R u108 Z1861 108)⟩,Z2677,Z3773⟩,⟨⟨Z1143,(R (R Z5571 u63 63) u127 127),Z1143,Z1143⟩,⟨(R u103 Z2065 103),(R Z6823 u68 68),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z2869,(R Z4300 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4799 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1383,Z5845,Z1383,Z1383⟩,⟨(R u45 Z2336 45),Z7592,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3158⟩,⟨⟨(R Z402 u68 68),Z5176,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6146,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2551 113),Z3540⟩,⟨⟨Z934,(R (R (R Z5417 u20 20) u63 63) u127 127),Z934,Z934⟩,⟨Z1946,Z6538,Z1946,Z1946⟩,Z2763,Z3825⟩,⟨⟨Z1192,Z5614,Z1192,Z1192⟩,⟨Z2154,(R Z6853 u68 68),Z2154,Z2154⟩,(R u113 Z2921 113),Z4359⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4826 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1481 29),(R (R Z5870 u63 63) u127 127),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2395 45),(R Z7691 u92 92),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u64 Z3284 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5258,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1762,(R Z6238 u75 75),Z1762,Z1762⟩,(R u49 Z2589 49),Z3614⟩,⟨⟨Z1022,Z5462,Z1022,Z1022⟩,⟨Z1976,Z6614,Z1976,Z1976⟩,Z2784,(R (R Z3986 u8 8) u20 20)⟩,⟨⟨(R (R Z1226 u8 8) u20 20),(R (R Z5679 u63 63) u127 127),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2208,(R Z6983 u92 92),Z2208,Z2208⟩,Z2983,(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z4864 u8 8),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u29 Z1505 29),(R Z5994 u68 68),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2496 49),Z7743,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3373⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z5327 u20 20),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1824,Z6370,Z1824,Z1824⟩,(R Z2651 u20 20),Z3675⟩,⟨⟨Z1106,Z5504,Z1106,Z1106⟩,⟨(R u103 Z2028 103),(R (R Z6720 u68 68) u92 92),(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2844,Z4136⟩,⟨⟨Z1246,Z5735,Z1246,Z1246⟩,⟨(R u108 Z2279 108),(R Z7252 u74 74),(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R Z3022 u63 63),(R (R Z4706 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4718 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1281 93),Z5741,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z7269 u74 74),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3034⟩,⟨⟨Z289,(R (R (R Z4875 u8 8) u63 63) u127 127),Z289,Z289⟩,⟨(R u93 Z1528 93),(R Z6014 u68 68),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),Z7759,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3417⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z5342 u20 20),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1834,Z6386,Z1834,Z1834⟩,Z2660,Z3710⟩,⟨⟨Z1114,(R (R Z5520 u63 63) u127 127),Z1114,Z1114⟩,⟨Z2044,(R (R Z6758 u68 68) u74 74),Z2044,Z2044⟩,(R u64 Z2849 64),(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4761 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1355 u92 92),(R (R Z5788 u63 63) u127 127),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2321 109),(R Z7514 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u64 Z3065 64)⟩,⟨⟨(R u103 Z346 103),Z5122,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1593 93),Z6090,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2524 49),Z7815,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3493⟩,⟨⟨(R Z907 u20 20),(R Z5379 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u109 Z1906 109),Z6474,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u49 Z2687 49),Z3797⟩,⟨⟨Z1148,(R (R Z5586 u63 63) u127 127),Z1148,Z1148⟩,⟨Z2075,(R (R Z6834 u68 68) u92 92),Z2075,Z2075⟩,Z2878,Z4314⟩⟩,⟨⟨⟨Z88,(R Z4804 u8 8),Z88,Z88⟩,⟨(R (R Z1411 u75 75) u92 92),(R (R Z5851 u63 63) u127 127),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 Z2358 109),(R Z7635 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3208 u128 128)⟩,⟨⟨Z466,(R (R Z5191 u63 63) u127 127),Z466,Z466⟩,⟨Z1723,(R Z6178 u74 74),Z1723,Z1723⟩,(R u113 Z2556 113),Z3566⟩,⟨⟨Z967,(R (R Z5430 u63 63) u127 127),Z967,Z967⟩,⟨Z1956,Z6558,Z1956,Z1956⟩,Z2772,Z3852⟩,⟨⟨Z1197,(R (R Z5637 u63 63) u127 127),Z1197,Z1197⟩,⟨(R Z2160 u44 44),(R Z6861 u68 68),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z2958,Z4387⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4838 u8 8),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1487 93),Z5907,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z7706 u92 92),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3326⟩,⟨⟨Z671,Z5280,Z671,Z671⟩,⟨Z1789,(R Z6262 u75 75),Z1789,Z1789⟩,(R u113 Z2603 113),Z3635⟩,⟨⟨(R (R Z1040 u68 68) u92 92),(R (R Z5472 u63 63) u127 127),(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨(R u103 Z2010 103),Z6658,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R Z2810 u39 39),(R Z3997 u8 8)⟩,⟨⟨Z1232,(R (R Z5707 u63 63) u127 127),Z1232,Z1232⟩,⟨(R u108 Z2220 108),Z7003,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z2990,(R (R Z4588 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4727 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u93 Z1293 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2298 45),(R (R Z7345 u75 75) u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3048 u127 127)⟩,⟨⟨Z297,(R (R (R Z4897 u8 8) u63 63) u127 127),Z297,Z297⟩,⟨(R u93 Z1533 93),(R Z6034 u74 74),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2510 113),Z7771,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3430⟩,⟨⟨(R u80 Z823 80),(R Z5348 u20 20),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1847,Z6410,Z1847,Z1847⟩,Z2669,Z3737⟩,⟨⟨Z1120,Z5540,Z1120,Z1120⟩,⟨(R u103 Z2057 103),(R (R Z6771 u68 68) u75 75),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u64 Z2855 64),(R Z4270 u20 20)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4784 u8 8) u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1359 u74 74) u92 92),Z5808,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u109 Z2328 109),Z7540,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u108 Z3081 108)⟩,⟨⟨(R u80 Z387 80),Z5142,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u80 Z1640 80),Z6114,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2528 49),Z7844,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3500⟩,⟨⟨Z923,(R (R (R Z5389 u20 20) u63 63) u127 127),Z923,Z923⟩,⟨Z1924,(R Z6494 u92 92),Z1924,Z1924⟩,Z2734,Z3811⟩,⟨⟨Z1158,Z5603,Z1158,Z1158⟩,⟨(R u45 Z2090 45),(R Z6843 u68 68),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R Z2888 u128 128),Z4332⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4812 u8 8) u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1420,Z5860,Z1420,Z1420⟩,⟨(R u109 Z2363 109),Z7647,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u64 Z3277 64)⟩,⟨⟨Z524,Z5212,Z524,Z524⟩,⟨Z1737,(R Z6194 u74 74),Z1737,Z1737⟩,(R u49 Z2576 49),Z3582⟩,⟨⟨Z971,Z5441,Z971,Z971⟩,⟨Z1967,Z6582,Z1967,Z1967⟩,Z2776,Z3857⟩,⟨⟨Z1201,(R (R Z5649 u63 63) u127 127),Z1201,Z1201⟩,⟨Z2170,(R Z6874 u68 68),Z2170,Z2170⟩,Z2968,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4849 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1493 93),(R (R Z5962 u68 68) u74 74),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z7725 u92 92),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3351⟩,⟨⟨Z696,(R (R Z5312 u63 63) u127 127),Z696,Z696⟩,⟨(R u103 Z1808 103),Z6350,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2613 113),Z3642⟩,⟨⟨(R u93 Z1070 93),Z5478,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2016 103),Z6678,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2817,(R Z4021 u8 8)⟩,⟨⟨Z1237,(R (R Z5716 u63 63) u127 127),Z1237,Z1237⟩,⟨(R u108 Z2269 108),Z7087,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z2995,(R (R Z4618 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4732 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1321,(R (R Z5752 u63 63) u127 127),Z1321,Z1321⟩,⟨(R u45 Z2312 45),(R Z7362 u75 75),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3052⟩,⟨⟨Z314,(R (R Z5072 u63 63) u127 127),Z314,Z314⟩,⟨(R u29 Z1555 29),Z6054,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),Z7784,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3455⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5358 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u108 Z1855 108),Z6430,(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2673,Z3759⟩,⟨⟨Z1134,(R (R Z5550 u63 63) u127 127),Z1134,Z1134⟩,⟨(R u103 Z2062 103),(R Z6813 u68 68),(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2859,(R Z4278 u20 20)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4790 u8 8) u20 20),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1370,(R (R Z5815 u63 63) u127 127),Z1370,Z1370⟩,⟨(R u45 Z2332 45),Z7544,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u80 Z394 80),(R (R Z5156 u63 63) u127 127),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6130,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2532 49),Z3506⟩,⟨⟨Z931,(R (R (R Z5411 u20 20) u63 63) u127 127),Z931,Z931⟩,⟨Z1937,(R Z6514 u92 92),Z1937,Z1937⟩,Z2757,Z3821⟩,⟨⟨Z1180,(R (R Z5607 u63 63) u127 127),Z1180,Z1180⟩,⟨(R u109 Z2122 109),(R Z6850 u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2892 u128 128),Z4352⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4822 u8 8),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1438 u12 12) u20 20),Z5866,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨Z2382,Z7680,Z2382,Z2382⟩,(R u64 Z3281 64)⟩,⟨⟨(R Z536 u12 12),Z5242,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1759,(R Z6214 u74 74),Z1759,Z1759⟩,(R u49 Z2586 49),Z3594⟩,⟨⟨Z988,Z5457,Z988,Z988⟩,⟨Z1973,Z6608,Z1973,Z1973⟩,Z2781,Z3875⟩,⟨⟨Z1216,Z5658,Z1216,Z1216⟩,⟨(R Z2187 u74 74),Z6951,(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z2976,Z4516⟩⟩,⟨⟨⟨Z255,(R (R (R Z4858 u8 8) u63 63) u127 127),Z255,Z255⟩,⟨(R u29 Z1501 29),(R Z5982 u68 68),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2493 49),Z7738,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3357⟩,⟨⟨(R Z748 u16 16),(R Z5318 u20 20),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1819,Z6366,Z1819,Z1819⟩,(R u113 Z2617 113),Z3651⟩,⟨⟨Z1095,(R (R Z5498 u63 63) u127 127),Z1095,Z1095⟩,⟨(R u103 Z2025 103),Z6684,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u103 Z2829 103),(R (R (R Z4047 u8 8) u63 63) u127 127)⟩,⟨⟨Z1242,Z5722,Z1242,Z1242⟩,⟨(R u108 (R u76 Z2275 76) 108),Z7165,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z2999,(R (R Z4671 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4756 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1328,(R (R Z5782 u63 63) u127 127),Z1328,Z1328⟩,⟨(R u109 Z2316 109),(R Z7374 u75 75),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 Z3057 64)⟩,⟨⟨Z329,Z5093,Z329,Z329⟩,⟨(R u29 Z1567 29),Z6070,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2519 113),Z7805,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3463⟩,⟨⟨Z883,(R Z5363 u20 20),Z883,Z883⟩,⟨(R Z1867 u68 68),Z6454,(R Z1867 u68 68),(R Z1867 u68 68)⟩,Z2678,Z3792⟩,⟨⟨Z1144,(R (R Z5576 u63 63) u127 127),Z1144,Z1144⟩,⟨(R u103 Z2066 103),(R (R Z6829 u68 68) u92 92),(R u103 Z2066 103),(R u103 Z2066 103)⟩,Z2870,(R Z4308 u20 20)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4800 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1407 u75 75) u92 92),(R (R Z5846 u63 63) u127 127),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u45 Z2338 45),Z7607,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u64 Z3169 64)⟩,⟨⟨Z406,(R (R Z5177 u63 63) u127 127),Z406,Z406⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6150,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2552 113),Z3545⟩,⟨⟨Z936,Z5418,Z936,Z936⟩,⟨Z1947,Z6546,Z1947,Z1947⟩,Z2764,Z3830⟩,⟨⟨Z1193,(R (R Z5616 u63 63) u127 127),Z1193,Z1193⟩,⟨Z2156,(R Z6854 u68 68),Z2156,Z2156⟩,(R u113 Z2927 113),(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4827 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1483 29),(R (R Z5871 u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7692 u92 92),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3317⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5262,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1763,(R Z6242 u75 75),Z1763,Z1763⟩,(R u49 Z2590 49),Z3615⟩,⟨⟨Z1028,(R (R Z5463 u63 63) u127 127),Z1028,Z1028⟩,⟨(R u103 Z2004 103),Z6618,(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2785,(R Z3990 u8 8)⟩,⟨⟨(R (R Z1227 u8 8) u20 20),Z5699,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2209,(R Z6984 u92 92),Z2209,Z2209⟩,Z2984,(R (R Z4552 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R (R Z4867 u8 8) u63 63) u127 127),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1506 29),(R Z5998 u68 68),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2497 49),Z7745,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3375⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z5330 u20 20),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1825,Z6371,Z1825,Z1825⟩,(R Z2652 u20 20),Z3689⟩,⟨⟨Z1107,(R (R Z5505 u63 63) u127 127),Z1107,Z1107⟩,⟨(R u103 Z2029 103),(R Z6726 u68 68),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u64 Z2845 64),Z4164⟩,⟨⟨Z1247,Z5736,Z1247,Z1247⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z7257 u74 74),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3023,(R (R Z4707 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4719 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1286 93),(R (R Z5742 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z7278 u74 74),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,Z3035⟩,⟨⟨Z294,(R (R (R Z4888 u8 8) u63 63) u127 127),Z294,Z294⟩,⟨(R u93 Z1529 93),(R Z6018 u68 68),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2507 113),Z7760,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3418⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z5343 u20 20),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1837,Z6390,Z1837,Z1837⟩,Z2661,Z3715⟩,⟨⟨Z1116,Z5522,Z1116,Z1116⟩,⟨Z2047,(R (R Z6759 u68 68) u74 74),Z2047,Z2047⟩,Z2850,(R Z4254 u20 20)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4767 u8 8) u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1356 u74 74) u92 92),(R (R Z5801 u63 63) u127 127),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u109 Z2322 109),Z7523,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3067⟩,⟨⟨Z347,(R (R Z5126 u63 63) u127 127),Z347,Z347⟩,⟨Z1606,Z6094,Z1606,Z1606⟩,⟨(R u49 Z2525 49),Z7833,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3495⟩,⟨⟨Z908,(R (R (R Z5381 u20 20) u63 63) u127 127),Z908,Z908⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6478,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2705,Z3799⟩,⟨⟨Z1154,Z5593,Z1154,Z1154⟩,⟨Z2076,(R Z6839 u68 68),Z2076,Z2076⟩,Z2879,Z4315⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4806 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1412 u75 75),(R (R Z5852 u63 63) u127 127),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2360 109),Z7643,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3209⟩,⟨⟨Z478,(R (R Z5192 u63 63) u127 127),Z478,Z478⟩,⟨Z1734,(R Z6182 u74 74),Z1734,Z1734⟩,(R u113 Z2557 113),Z3572⟩,⟨⟨Z968,Z5432,Z968,Z968⟩,⟨Z1961,Z6562,Z1961,Z1961⟩,Z2773,Z3853⟩,⟨⟨Z1198,Z5644,Z1198,Z1198⟩,⟨Z2161,(R Z6869 u68 68),Z2161,Z2161⟩,Z2959,Z4388⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4839 u8 8),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1489 93),Z5935,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z7707 u92 92),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3327⟩,⟨⟨(R Z692 u16 16),(R (R Z5306 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u103 Z1796 103),(R Z6270 u75 75),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2604 113),Z3637⟩,⟨⟨(R (R Z1041 u68 68) u92 92),Z5474,(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨(R u103 Z2012 103),Z6662,(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R (R Z2811 u39 39) u63 63),(R Z4009 u8 8)⟩,⟨⟨Z1233,Z5708,Z1233,Z1233⟩,⟨(R u108 Z2223 108),Z7010,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z2991,Z4608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4728 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1307,(R (R Z5749 u63 63) u127 127),Z1307,Z1307⟩,⟨(R u45 Z2299 45),(R Z7354 u75 75),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3049⟩,⟨⟨Z298,(R (R (R Z4900 u8 8) u63 63) u127 127),Z298,Z298⟩,⟨(R u93 Z1535 93),(R Z6038 u75 75),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2511 113),Z7773,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3451⟩,⟨⟨(R u80 Z827 80),(R (R (R Z5351 u20 20) u63 63) u127 127),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u108 Z1849 108),Z6414,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2670,Z3741⟩,⟨⟨Z1122,(R (R Z5541 u63 63) u127 127),Z1122,Z1122⟩,⟨(R u103 Z2058 103),(R (R Z6773 u68 68) u75 75),(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z2856,(R Z4273 u20 20)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4785 u8 8) u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1360,(R (R Z5810 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2329,Z7541,Z2329,Z2329⟩,(R u108 Z3086 108)⟩,⟨⟨(R u80 Z388 80),(R (R Z5147 u63 63) u127 127),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u80 Z1646 80),Z6118,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2529 49),Z7846,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3501⟩,⟨⟨Z925,(R (R (R Z5407 u20 20) u63 63) u127 127),Z925,Z925⟩,⟨Z1925,(R Z6498 u92 92),Z1925,Z1925⟩,Z2748,Z3813⟩,⟨⟨Z1167,Z5604,Z1167,Z1167⟩,⟨(R u109 Z2110 109),(R Z6845 u68 68),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2889,Z4333⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4815 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1426,(R (R Z5861 u63 63) u127 127),Z1426,Z1426⟩,⟨(R u109 Z2364 109),Z7654,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u64 Z3278 64)⟩,⟨⟨Z525,Z5213,Z525,Z525⟩,⟨Z1751,(R Z6198 u74 74),Z1751,Z1751⟩,(R u49 Z2577 49),Z3585⟩,⟨⟨Z984,(R (R Z5442 u63 63) u127 127),Z984,Z984⟩,⟨Z1968,Z6586,Z1968,Z1968⟩,Z2777,Z3861⟩,⟨⟨Z1203,Z5650,Z1203,Z1203⟩,⟨(R u108 Z2173 108),(R Z6875 u68 68),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z2969,(R (R Z4468 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4852 u8 8),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1494 93),(R (R Z5966 u68 68) u75 75),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2490 49),Z7733,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3352⟩,⟨⟨(R Z722 u74 74),(R Z5313 u20 20),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u103 Z1809 103),Z6354,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2614 113),Z3645⟩,⟨⟨(R u93 Z1077 93),Z5479,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2021 103),Z6681,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u103 Z2819 103),(R Z4035 u8 8)⟩,⟨⟨Z1239,Z5718,Z1239,Z1239⟩,⟨(R u108 Z2271 108),Z7132,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z2996,(R (R Z4619 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4753 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1322,Z5757,Z1322,Z1322⟩,⟨(R u109 Z2313 109),(R Z7364 u75 75),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 Z3053 64)⟩,⟨⟨(R Z321 u8 8),(R Z5078 u20 20),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1556 29),(R Z6058 u92 92),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),Z7785,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3458⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5359 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1856,Z6434,Z1856,Z1856⟩,Z2675,Z3761⟩,⟨⟨Z1140,Z5555,Z1140,Z1140⟩,⟨(R u103 Z2063 103),(R Z6819 u68 68),(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R u64 Z2860 64),(R Z4280 u20 20)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4795 u8 8) u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1380,(R (R Z5816 u63 63) u127 127),Z1380,Z1380⟩,⟨(R u45 Z2333 45),Z7552,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z395,Z5158,Z395,Z395⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6134,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2549 113),Z3528⟩,⟨⟨Z932,(R (R (R Z5414 u20 20) u63 63) u127 127),Z932,Z932⟩,⟨Z1940,(R Z6518 u92 92),Z1940,Z1940⟩,Z2760,Z3823⟩,⟨⟨Z1181,Z5608,Z1181,Z1181⟩,⟨Z2133,(R Z6851 u68 68),Z2133,Z2133⟩,Z2893,Z4354⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4823 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z5867 u63 63) u127 127),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u45 Z2383 45),(R Z7688 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u64 Z3282 64)⟩,⟨⟨Z618,(R (R Z5246 u63 63) u127 127),Z618,Z618⟩,⟨Z1760,(R Z6218 u74 74),Z1760,Z1760⟩,(R u49 Z2587 49),Z3596⟩,⟨⟨Z1016,Z5458,Z1016,Z1016⟩,⟨Z1974,Z6610,Z1974,Z1974⟩,Z2782,Z3881⟩,⟨⟨(R (R Z1222 u8 8) u20 20),(R (R Z5662 u63 63) u127 127),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2189,(R Z6960 u92 92),Z2189,Z2189⟩,Z2978,Z4520⟩⟩,⟨⟨⟨Z267,(R Z4859 u8 8),Z267,Z267⟩,⟨(R u29 Z1502 29),(R (R Z5986 u68 68) u92 92),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2494 49),Z7739,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3359⟩,⟨⟨(R Z776 u75 75),(R Z5323 u20 20),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1821,Z6368,Z1821,Z1821⟩,Z2628,Z3661⟩,⟨⟨Z1096,Z5499,Z1096,Z1096⟩,⟨(R u103 Z2026 103),Z6690,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R Z2835 u127 127),(R (R (R Z4048 u8 8) u63 63) u127 127)⟩,⟨⟨Z1243,(R (R Z5724 u63 63) u127 127),Z1243,Z1243⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z7207 u74 74),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z3009,(R (R Z4672 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4757 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1329,(R (R Z5785 u63 63) u127 127),Z1329,Z1329⟩,⟨(R u109 Z2317 109),(R Z7390 u75 75),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u64 Z3059 64)⟩,⟨⟨(R u103 Z330 103),Z5097,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1580 93),Z6078,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2521 113),Z7806,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3488⟩,⟨⟨(R Z904 u20 20),(R Z5369 u20 20),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1894 u39 39),Z6458,(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2679,Z3793⟩,⟨⟨Z1145,(R (R Z5580 u63 63) u127 127),Z1145,Z1145⟩,⟨Z2069,(R (R Z6830 u68 68) u92 92),Z2069,Z2069⟩,Z2872,(R (R (R Z4310 u20 20) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4801 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1408 u92 92),Z5848,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2339 45),Z7609,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u1 Z408 1),(R (R Z5182 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6154,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2553 113),Z3546⟩,⟨⟨(R Z957 u20 20),Z5421,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1949,Z6550,Z1949,Z1949⟩,Z2768,Z3843⟩,⟨⟨Z1194,Z5620,Z1194,Z1194⟩,⟨(R Z2157 u44 44),(R Z6857 u68 68),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u113 Z2933 113),(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R Z4828 u8 8),(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R u93 Z1484 93),(R (R Z5872 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7695 u92 92),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3319⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5263,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1765,(R Z6246 u75 75),Z1765,Z1765⟩,(R u49 Z2591 49),Z3620⟩,⟨⟨(R (R Z1036 u68 68) u92 92),Z5464,(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨(R u103 Z2007 103),Z6622,(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2786,(R Z3991 u8 8)⟩,⟨⟨Z1228,(R (R Z5701 u63 63) u127 127),Z1228,Z1228⟩,⟨(R Z2210 u44 44),(R Z6988 u92 92),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z2985,Z4553⟩⟩,⟨⟨⟨Z277,(R Z4869 u8 8),Z277,Z277⟩,⟨(R u29 Z1508 29),(R Z6006 u68 68),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2498 49),Z7746,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3382⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z5331 u20 20),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1828,Z6372,Z1828,Z1828⟩,(R Z2653 u20 20),Z3690⟩,⟨⟨Z1108,(R (R Z5507 u63 63) u127 127),Z1108,Z1108⟩,⟨Z2030,(R Z6743 u68 68),Z2030,Z2030⟩,Z2846,(R (R Z4187 u63 63) u127 127)⟩,⟨⟨Z1250,(R (R Z5737 u63 63) u127 127),Z1250,Z1250⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z7259 u74 74),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,(R Z3024 u63 63),(R (R Z4708 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4720 u63 63) u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1287 93),Z5744,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2289 108),(R Z7285 u74 74),(R u108 Z2289 108),(R u108 Z2289 108)⟩,(R Z3046 u127 127)⟩,⟨⟨Z295,(R Z4890 u8 8),Z295,Z295⟩,⟨(R u93 Z1530 93),(R Z6022 u68 68),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2508 113),Z7761,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3422⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z5345 u20 20),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1845,Z6394,Z1845,Z1845⟩,Z2663,Z3719⟩,⟨⟨Z1117,Z5523,Z1117,Z1117⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z6769 u68 68) u75 75),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R u64 Z2851 64),(R Z4256 u20 20)⟩⟩,⟨⟨⟨Z35,(R Z4774 u8 8),Z35,Z35⟩,⟨(R (R Z1357 u74 74) u92 92),Z5802,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u109 Z2324 109),Z7531,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u64 Z3070 64)⟩,⟨⟨(R u80 Z381 80),(R (R Z5137 u63 63) u127 127),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u64 Z1624 64),(R Z6102 u74 74),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2526 49),Z7834,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3496⟩,⟨⟨Z920,(R Z5383 u20 20),Z920,Z920⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6482,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u113 Z2708 113),Z3800⟩,⟨⟨Z1155,Z5599,Z1155,Z1155⟩,⟨Z2082,(R Z6840 u68 68),Z2082,Z2082⟩,Z2885,Z4316⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4808 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1414,(R (R Z5856 u63 63) u127 127),Z1414,Z1414⟩,⟨(R u109 Z2361 109),Z7644,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u64 Z3275 64)⟩,⟨⟨(R Z480 u12 12),(R Z5194 u20 20),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1735,(R Z6186 u74 74),Z1735,Z1735⟩,(R u113 Z2558 113),Z3575⟩,⟨⟨Z969,Z5434,Z969,Z969⟩,⟨Z1962,Z6570,Z1962,Z1962⟩,Z2774,Z3854⟩,⟨⟨Z1199,Z5645,Z1199,Z1199⟩,⟨(R Z2162 u44 44),(R Z6871 u68 68),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z2962,Z4408⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R Z4840 u8 8),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1490 93),(R Z5954 u68 68),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2472 108),(R Z7709 u92 92),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3328⟩,⟨⟨(R Z694 u16 16),(R (R Z5309 u63 63) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u103 Z1797 103),(R Z6274 u75 75),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2605 113),Z3639⟩,⟨⟨Z1042,Z5476,Z1042,Z1042⟩,⟨(R u103 Z2013 103),Z6666,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R (R Z2812 u39 39) u63 63),(R Z4010 u8 8)⟩,⟨⟨Z1234,Z5711,Z1234,Z1234⟩,⟨Z2229,Z7011,Z2229,Z2229⟩,Z2993,Z4611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4730 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1309,Z5750,Z1309,Z1309⟩,⟨(R u45 Z2300 45),(R Z7356 u75 75),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3050 u127 127)⟩,⟨⟨Z299,(R (R (R Z4902 u8 8) u63 63) u127 127),Z299,Z299⟩,⟨(R u93 Z1536 93),Z6046,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2512 113),Z7774,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3452⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5353 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1850,Z6418,Z1850,Z1850⟩,Z2671,Z3756⟩,⟨⟨Z1132,Z5542,Z1132,Z1132⟩,⟨(R u103 Z2059 103),(R Z6798 u68 68),(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u64 Z2857 64),(R Z4274 u20 20)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4786 u8 8) u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1368,(R (R Z5813 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u45 Z2330 45),Z7542,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u108 Z3092 108)⟩,⟨⟨Z389,Z5148,Z389,Z389⟩,⟨(R (R Z1654 u92 92) u128 128),Z6122,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,(R u49 Z2530 49),Z3503⟩,⟨⟨Z926,(R Z5408 u20 20),Z926,Z926⟩,⟨Z1935,(R Z6502 u92 92),Z1935,Z1935⟩,Z2750,Z3816⟩,⟨⟨Z1172,Z5605,Z1172,Z1172⟩,⟨(R u109 Z2116 109),(R Z6846 u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2890 u128 128),Z4334⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4816 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z5862 u63 63) u127 127),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2365 109),Z7662,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u64 Z3279 64)⟩,⟨⟨Z531,Z5225,Z531,Z531⟩,⟨Z1753,(R Z6202 u74 74),Z1753,Z1753⟩,(R u49 Z2578 49),Z3586⟩,⟨⟨Z985,Z5445,Z985,Z985⟩,⟨Z1971,Z6594,Z1971,Z1971⟩,Z2778,Z3866⟩,⟨⟨Z1205,(R (R Z5651 u63 63) u127 127),Z1205,Z1205⟩,⟨(R u108 Z2176 108),(R Z6876 u68 68),(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z2972,Z4472⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4855 u8 8),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1496 93),(R Z5974 u68 68),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2491 49),Z7735,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3353⟩,⟨⟨Z724,(R Z5316 u20 20),Z724,Z724⟩,⟨Z1815,(R Z6358 u92 92),Z1815,Z1815⟩,(R u113 Z2615 113),Z3647⟩,⟨⟨(R u93 Z1082 93),(R (R Z5480 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2022 103),Z6682,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2820,(R (R (R Z4045 u8 8) u63 63) u127 127)⟩,⟨⟨Z1240,Z5719,Z1240,Z1240⟩,⟨(R u108 (R u76 Z2272 76) 108),Z7147,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z2997,(R (R Z4620 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4754 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1323,(R (R Z5760 u63 63) u127 127),Z1323,Z1323⟩,⟨(R u109 Z2314 109),(R Z7371 u75 75),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3054⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z5079 u20 20),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1564 29),Z6062,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),Z7789,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5360 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u108 Z1858 108),Z6438,(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2676,Z3767⟩,⟨⟨Z1142,(R (R Z5558 u63 63) u127 127),Z1142,Z1142⟩,⟨(R u103 Z2064 103),(R Z6820 u68 68),(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z2867,(R Z4298 u20 20)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z4798 u8 8) u20 20) u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1382,Z5844,Z1382,Z1382⟩,⟨(R u45 Z2334 45),Z7559,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 Z399 80),(R (R Z5164 u63 63) u127 127),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6138,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2550 113),Z3531⟩,⟨⟨Z933,(R (R (R Z5416 u20 20) u63 63) u127 127),Z933,Z933⟩,⟨Z1943,Z6534,Z1943,Z1943⟩,Z2762,Z3824⟩,⟨⟨Z1184,Z5611,Z1184,Z1184⟩,⟨Z2136,(R Z6852 u68 68),Z2136,Z2136⟩,(R u49 Z2895 49),Z4356⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4825 u8 8) u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1477 29),(R (R Z5868 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2386 45),(R Z7689 u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u64 Z3283 64)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5253,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1761,(R Z6222 u74 74),Z1761,Z1761⟩,(R u49 Z2588 49),Z3613⟩,⟨⟨Z1019,Z5460,Z1019,Z1019⟩,⟨Z1975,Z6612,Z1975,Z1975⟩,Z2783,Z3922⟩,⟨⟨(R (R Z1224 u8 8) u20 20),Z5675,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2205,(R Z6982 u92 92),Z2205,Z2205⟩,Z2979,(R (R Z4550 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z4861 u8 8),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u29 Z1503 29),(R Z5990 u68 68),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2495 49),Z7742,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3372⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R (R Z5326 u20 20) u63 63) u127 127),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1822,Z6369,Z1822,Z1822⟩,(R Z2650 u20 20),Z3674⟩,⟨⟨Z1101,(R (R Z5502 u63 63) u127 127),Z1101,Z1101⟩,⟨(R u103 Z2027 103),Z6694,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2840,(R Z4126 u20 20)⟩,⟨⟨Z1245,Z5732,Z1245,Z1245⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R Z7240 u74 74) u92 92),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,(R Z3021 u63 63),(R (R Z4692 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4758 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1330,Z5786,Z1330,Z1330⟩,⟨(R u109 Z2318 109),Z7493,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3061⟩,⟨⟨(R u103 Z333 103),Z5111,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1581 93),Z6082,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,Z7809,Z2522,Z2522⟩,Z3489⟩,⟨⟨(R Z905 u20 20),(R (R (R Z5372 u20 20) u63 63) u127 127),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6462,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2680,Z3794⟩,⟨⟨Z1146,(R (R Z5583 u63 63) u127 127),Z1146,Z1146⟩,⟨Z2070,(R (R Z6831 u68 68) u92 92),Z2070,Z2070⟩,Z2873,(R (R (R Z4312 u20 20) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4802 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1409 u75 75) u92 92),(R (R Z5849 u63 63) u127 127),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2356 109),Z7618,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R (R Z5186 u63 63) u127 127),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6156,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2554 113),Z3547⟩,⟨⟨(R Z959 u20 20),Z5422,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1950,Z6552,Z1950,Z1950⟩,Z2769,Z3847⟩,⟨⟨Z1195,(R (R Z5624 u63 63) u127 127),Z1195,Z1195⟩,⟨(R Z2158 u44 44),(R Z6858 u68 68),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z2942,Z4384⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z4829 u8 8),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1485 93),(R Z5875 u68 68),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7697 u92 92),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3320⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5267 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1787 u39 39),(R Z6254 u75 75),(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2600,Z3632⟩,⟨⟨(R Z1038 u68 68),Z5466,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u103 Z2008 103),Z6654,(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z2787,(R Z3992 u8 8)⟩,⟨⟨Z1229,(R (R Z5704 u63 63) u127 127),Z1229,Z1229⟩,⟨(R Z2212 u44 44),(R Z6990 u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z2987,Z4556⟩⟩,⟨⟨⟨Z286,(R Z4873 u8 8),Z286,Z286⟩,⟨(R u29 Z1510 29),(R Z6010 u68 68),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2499 49),Z7754,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3385⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z5334 u20 20),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨Z1830,Z6378,Z1830,Z1830⟩,(R Z2654 u20 20),Z3691⟩,⟨⟨Z1111,(R (R Z5508 u63 63) u127 127),Z1111,Z1111⟩,⟨Z2041,(R (R Z6755 u68 68) u74 74),Z2041,Z2041⟩,Z2847,(R (R Z4188 u63 63) u127 127)⟩,⟨⟨Z1254,Z5738,Z1254,Z1254⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z7266 u74 74),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3028,Z4711⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23387 ok23387)
