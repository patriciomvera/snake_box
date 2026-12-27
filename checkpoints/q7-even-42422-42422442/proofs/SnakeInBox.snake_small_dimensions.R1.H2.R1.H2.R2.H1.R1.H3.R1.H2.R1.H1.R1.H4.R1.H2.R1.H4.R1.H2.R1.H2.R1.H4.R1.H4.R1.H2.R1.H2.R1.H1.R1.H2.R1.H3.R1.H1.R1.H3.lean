import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s44087 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7986815065) (lf 9002839851673342902292) (lf 57349)) (node (lf 86441664369572064459407374) (lf 98966650126366) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559221) (lf 8855355984270085161004) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 972867689868099620) (lf 6510321741) (lf 6510321741))) (node (node (lf 10268778631) (lf 3187075) (lf 1098979471933243424) (lf 10268778631)) (node (lf 59927477723173) (lf 123158993305676) (lf 59927477723173) (lf 59927477723173)) (node (lf 13356277897) (lf 9372026958916594040896) (lf 13356277897) (lf 13356277897)) (node (lf 7047258149) (lf 1107986673805738040) (lf 7047258149) (lf 7047258149))) (node (node (lf 29139004497941) (lf 3211569) (lf 8560118009296671146032) (lf 29139004497941)) (node (lf 1369155863667154988) (lf 9298023787849274884120) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 5033746447) (lf 698140415009931276) (lf 5033746447) (lf 5033746447)) (node (lf 139104127639757) (lf 1099008061853302892) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 48929945346069) (lf 3408225) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802102669463) (lf 7527091324072197799966) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748167) (lf 1130511268542185492) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192074417) (lf 7674674273965792755724) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1409359877) (lf 1007731) (lf 936831191234117654) (lf 1409359877)) (node (lf 53330676293661) (lf 1736788) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523341879) (lf 7527136368864564609070) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 1130522264866586662) (lf 16980353229) (lf 16980353229))) (node (node (lf 42333143932939) (lf 3195149) (lf 1108016358136594464) (lf 42333143932939)) (node (lf 130303739076749) (lf 5829873772398985314328) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638143113) (lf 9298239994716249522262) (lf 15638143113) (lf 15638143113)) (node (lf 15369543845) (lf 1107993270875504708) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108525703317) (lf 3391803) (lf 9076897059339120836656) (lf 117108525703317)) (node (lf 12148170899) (lf 7084261378811794538524) (lf 12148170899) (lf 12148170899)) (node (lf 131956429430988) (lf 1130522263121756172) (lf 131956429430988) (lf 131956429430988)) (node (lf 9298240007367613317292) (lf 7969660047360073564168) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 84628054252200188107210772) (lf 3375473) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35737953558553) (lf 123156845821996) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777753) (lf 1130538756333289492) (lf 1777753) (lf 1777753)) (node (lf 16443662547) (lf 9076473702282449567758) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 13221666949) (lf 2089087) (lf 9076626829067826954262) (lf 13221666949)) (node (lf 125356406513796) (lf 98967723868206) (lf 125356406513796) (lf 125356406513796)) (node (lf 35737953509409) (lf 7084369478396991160372) (lf 35737953509409) (lf 35737953509409)) (node (lf 15101321375) (lf 1130512369932877872) (lf 15101321375) (lf 15101321375))) (node (node (lf 918828892453707914) (lf 3440925) (lf 8560172045895129923620) (lf 918828892453707914)) (node (lf 91277957943850287122169870) (lf 9371657641756916432920) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162629) (lf 698140414741495816) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257831) (lf 972891879123910736) (lf 15638257831) (lf 15638257831))) (node (node (lf 30238650327059) (lf 3227975) (lf 9002983993249698086980) (lf 30238650327059)) (node (lf 134702591025331) (lf 7084369465202851627036) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327403610181) (lf 738675560569667598) (lf 64327403610181) (lf 64327403610181)) (node (lf 1144046262788374758) (lf 6789194527430081380360) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1269787) (lf 3342721) (lf 1269787) (lf 1269787)) (node (lf 105565532881048) (lf 131953610063926) (lf 105565532881048) (lf 105565532881048)) (node (lf 123709622509721) (lf 1107967979960582166) (lf 123709622509721) (lf 123709622509721)) (node (lf 139104664330421) (lf 9076536752677232869390) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 11208302727) (lf 1040481) (lf 828753594659684384) (lf 11208302727)) (node (lf 3154468875) (lf 138550545711156) (lf 3154468875) (lf 3154468875)) (node (lf 1459212463857246212) (lf 8855401025763917086774) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 123709958062288) (lf 1130511270958104632) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1204243) (lf 3326245) (lf 8707836070477622345764) (lf 1204243)) (node (lf 131404458745999) (lf 7822203197156533583896) (lf 131404458745999) (lf 131404458745999)) (node (lf 130305886822541) (lf 1130517864806744072) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 1071975468972752984) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782161559) (lf 3539285) (lf 9076843038133824847960) (lf 118209782161559)) (node (lf 31339772796967) (lf 9372080982320913285148) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 1071941932995690510) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856716849) (lf 6051171644292049518604) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85837127663780156267462668) (lf 86871887822876) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1466539) (lf 139652204838996) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 138004682096672) (lf 1827037) (lf 1827037)) (node (lf 140204310323415) (lf 675621310113693716) (lf 140204310323415) (lf 140204310323415))))) (node (node (node (node (lf 155655) (lf 958553) (lf 8560262109091584475156) (lf 155655)) (node (lf 999886538786652302) (lf 116558836432926) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12685058221) (lf 9298239971626505338924) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 1098968479434702884) (lf 8389369941) (lf 8389369941))) (node (node (lf 1006739467) (lf 3449251) (lf 1107993268392067104) (lf 1006739467)) (node (lf 97318390292621) (lf 123159530176596) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638143175) (lf 9298113888429124780108) (lf 15638143175) (lf 15638143175)) (node (lf 7852564549) (lf 936856485035114564) (lf 7852564549) (lf 7852564549))) (node (node (lf 83417800140907063963435012) (lf 3391797) (lf 7969876242132420296752) (lf 83417800140907063963435012)) (node (lf 132504104607917) (lf 9298113859841822457880) (lf 132504104607917) (lf 132504104607917)) (node (lf 7449665551) (lf 1130494775330652172) (lf 7449665551) (lf 7449665551)) (node (lf 132507057823917) (lf 1108015258960576620) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 31337759301641) (lf 3162467) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802505322663) (lf 7527136360068471586846) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610110881943) (lf 1130517865612050452) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507057660081) (lf 9002839847275296391180) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 4630618117) (lf 2056435) (lf 1107967979624333334) (lf 4630618117)) (node (lf 10625756967207516225560) (lf 2064508) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575607) (lf 9298023799943902789678) (lf 12953575607) (lf 12953575607)) (node (lf 6510338135) (lf 1130533259983028262) (lf 6510338135) (lf 6510338135))) (node (node (lf 9887797112474035109892) (lf 3244303) (lf 7674593222366639472676) (lf 9887797112474035109892)) (node (lf 8707709976289488486540) (lf 8855139800492854706200) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044953874094915720) (lf 85221547401228) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7986815079) (lf 972886381565771846) (lf 7986815079) (lf 7986815079))) (node (node (lf 117108525670533) (lf 3350935) (lf 8707800052675719594040) (lf 117108525670533)) (node (lf 1089971177462849682) (lf 112160655638556) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14430150867) (lf 1130533258238197772) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574767) (lf 6789077433839769534472) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 119307280507029) (lf 3449251) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362543157) (lf 112161863598126) (lf 4362543157) (lf 4362543157)) (node (lf 6510288983) (lf 792718756635082774) (lf 6510288983) (lf 6510288983)) (node (lf 9224480056519836713138) (lf 1107963581577822222) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1006706695) (lf 140204310388927) (lf 9076734915458884042774) (lf 1006706695)) (node (lf 1324114369164197927) (lf 116559910174766) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 96716463925156082222497824) (lf 9298023803242437673012) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1843297) (lf 1130522265537675312) (lf 1843297) (lf 1843297))) (node (node (lf 2080497675) (lf 3359007) (lf 8560181053094384680996) (lf 2080497675)) (node (lf 105015240155303) (lf 112160387203096) (lf 105015240155303) (lf 105015240155303)) (node (lf 51132458639373) (lf 738675560167014408) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577781959) (lf 1062963871671484496) (lf 16577781959) (lf 16577781959))) (node (node (lf 84022336846697872777953286) (lf 3457357) (lf 8560262136579375169606) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 7527136358968959959068) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327672045589) (lf 828747553117241358) (lf 64327672045589) (lf 64327672045589)) (node (lf 1144046262788341934) (lf 8707691939896383438856) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1286299) (lf 94568200896536) (lf 1286299) (lf 1286299)) (node (lf 516147) (lf 123158187999296) (lf 516147) (lf 516147)) (node (lf 14564368537) (lf 96767425511456) (lf 14564368537) (lf 14564368537)) (node (lf 1103514964915290292) (lf 8560117990604973473806) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13355835527) (lf 1024113) (lf 1107976775717404704) (lf 13355835527)) (node (lf 11745452171) (lf 116560447045686) (lf 11745452171) (lf 11745452171)) (node (lf 15369609413) (lf 8855355995265201438784) (lf 15369609413) (lf 15369609413)) (node (lf 1594336947366314084) (lf 936849887965347896) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 3422740499) (lf 3260711) (lf 8781695104366632828964) (lf 3422740499)) (node (lf 8781505959783715651726) (lf 9297942723055982067736) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707800064226900869260) (lf 1130531058946473992) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023324234301610) (lf 1108004265991782488) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 100615985488007) (lf 3490135) (lf 9076897081329353392216) (lf 100615985488007)) (node (lf 30239992635415) (lf 131951999451166) (lf 30239992635415) (lf 30239992635415)) (node (lf 9002984002601856041108) (lf 1130537656418992142) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7584194641) (lf 9002677717688710758412) (lf 7584194641) (lf 7584194641))) (node (node (lf 990878240020267148) (lf 98966515908636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056363) (lf 138553498501216) (lf 2056363) (lf 2056363)) (node (lf 1810587) (lf 135248185573408) (lf 1810587) (lf 1810587)) (node (lf 1144050111280365750) (lf 9002686729286012026900) (lf 1144050111280365750) (lf 1144050111280365750))))) (node (node (node (node (lf 1138821) (lf 7852466233) (lf 9076843000750429503508) (lf 1138821)) (node (lf 18144022470681) (lf 138549069316126) (lf 18144022470681) (lf 18144022470681)) (node (lf 16980091053) (lf 7527082325669036064814) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 1130504672680280102) (lf 8389369885) (lf 8389369885))) (node (node (lf 9597722763) (lf 3383707) (lf 1071971067906097184) (lf 9597722763)) (node (lf 130303739125901) (lf 123159664394326) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638077637) (lf 9371954907919625748556) (lf 15638077637) (lf 15638077637)) (node (lf 16443580645) (lf 1044942876092203076) (lf 16443580645) (lf 16443580645))) (node (node (lf 83418980840616371656237060) (lf 3522869) (lf 9002983982254581809200) (lf 83418980840616371656237060)) (node (lf 1080969475564880044) (lf 9298122867041077215256) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7583965261) (lf 1130504670935449612) (lf 7583965261) (lf 7583965261)) (node (lf 139104127590605) (lf 1108016360619688046) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 48930482233365) (lf 3211625) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076653869361651925142) (lf 9371810767442782191646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164759) (lf 1130531059751780372) (lf 135804116164759) (lf 135804116164759)) (node (lf 8892402629997261095088) (lf 9003056020057410568204) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 9463472261) (lf 114852565098911132447113276) (lf 9076545764274534137878) (lf 9463472261)) (node (lf 1315106069726666756) (lf 100067101294636) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 12819292335) (lf 9298077843139431333934) (lf 12819292335) (lf 12819292335)) (node (lf 778327) (lf 1130537658029604902) (lf 778327) (lf 778327))) (node (node (lf 112710479093899) (lf 3277077) (lf 7674638258362913259556) (lf 112710479093899)) (node (lf 26941189349415) (lf 6715326495137909162008) (lf 26941189349415) (lf 26941189349415)) (node (lf 614411) (lf 138005084799003) (lf 614411) (lf 614411)) (node (lf 7449927751) (lf 1062958374113345606) (lf 7449927751) (lf 7449927751))) (node (node (lf 7822230220957885309074) (lf 3178821) (lf 9076770962947600744504) (lf 7822230220957885309074)) (node (lf 33538930286629) (lf 7527046286976412385308) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134419) (lf 1130537656284774412) (lf 14430134419) (lf 14430134419)) (node (lf 110621361578709332567834670) (lf 792708304429383688) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 101715094446217) (lf 3506557) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719541) (lf 138550143057966) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287332377) (lf 936833944711200790) (lf 53332287332377) (lf 53332287332377)) (node (lf 8389566549) (lf 7231862345302922264590) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1543626759) (lf 1148555360443547838) (lf 9076861016248450646038) (lf 1543626759)) (node (lf 100617059360903) (lf 138550143057966) (lf 100617059360903) (lf 100617059360903)) (node (lf 869299194305118384) (lf 9298167918430513791028) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510288929) (lf 1130533260654116912) (lf 6510288929) (lf 6510288929))) (node (node (lf 96217938911371) (lf 3490079) (lf 9076689887159191650340) (lf 96217938911371)) (node (lf 131404458762415) (lf 131951596797976) (lf 131404458762415) (lf 131404458762415)) (node (lf 130305886871749) (lf 1130500272620437512) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908841) (lf 1098992668690514000) (lf 1908841) (lf 1908841))) (node (node (lf 84023517546408279781031942) (lf 3457359) (lf 9076897071433748742214) (lf 84023517546408279781031942)) (node (lf 134702322458773) (lf 9298023790048298139676) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307530389) (lf 1130512367651176462) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584211053) (lf 9076689871766028861448) (lf 7584211053) (lf 7584211053))) (node (node (lf 1286173) (lf 105563317338136) (lf 1286173) (lf 1286173)) (node (lf 1548467) (lf 117661435084876) (lf 1548467) (lf 1548467)) (node (lf 761939) (lf 108862053597216) (lf 761939) (lf 761939)) (node (lf 8523800663) (lf 8707800029585975410702) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 7305658333200028598407) (lf 8389533761) (lf 972874282441244704) (lf 7305658333200028598407)) (node (lf 26941055131685) (lf 139650191573046) (lf 26941055131685) (lf 26941055131685)) (node (lf 1026937276964839556) (lf 8855392024062220468288) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1925351) (lf 1130522266074546232) (lf 1925351) (lf 1925351))) (node (node (lf 12013707411) (lf 3440941) (lf 8560181054193896308774) (lf 12013707411)) (node (lf 35737416622125) (lf 9371756720948718764056) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436432455) (lf 1130534357481406472) (lf 5436432455) (lf 5436432455)) (node (lf 68727060930605) (lf 1071984265065775208) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7895918115861830975622) (lf 3359067) (lf 9076897090125446414440) (lf 7895918115861830975622)) (node (lf 101717107957927) (lf 7527046288075924013086) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106587207) (lf 738675560972320788) (lf 48934106587207) (lf 48934106587207)) (node (lf 7584161841) (lf 936825693675978764) (lf 7584161841) (lf 7584161841))) (node (node (lf 1302559) (lf 116558702215196) (lf 1302559) (lf 1302559)) (node (lf 4362575925) (lf 6715398563727063498796) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 828752501791981604) (lf 1826971) (lf 1826971)) (node (lf 9372058511608756486326) (lf 1071938082556870676) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1204363) (lf 7047159865) (lf 747680004065984534) (lf 1204363)) (node (lf 53328528793625) (lf 1474612) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592303) (lf 7527091332868290822190) (lf 4362592303) (lf 4362592303)) (node (lf 15101304989) (lf 1130512369261789222) (lf 15101304989) (lf 15101304989))) (node (node (lf 13624270987) (lf 3260681) (lf 1098997064119549984) (lf 13624270987)) (node (lf 103915728511117) (lf 139653010145376) (lf 103915728511117) (lf 103915728511117)) (node (lf 15637979273) (lf 8265105231896812109908) (lf 15637979273) (lf 15637979273)) (node (lf 15906676933) (lf 1071964473856475204) (lf 15906676933) (lf 15906676933))) (node (node (lf 99516339626131) (lf 3506487) (lf 9076843016143592292400) (lf 99516339626131)) (node (lf 3691421747) (lf 9372026936926361485336) (lf 3691421747) (lf 3691421747)) (node (lf 15101206733) (lf 1130512367516958732) (lf 15101206733) (lf 15101206733)) (node (lf 9298240007368016167084) (lf 1130538762775740532) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 31338296188937) (lf 3244397) (lf 31338296188937) (lf 31338296188937)) (node (lf 1515577) (lf 9371909846634584522782) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 1130534358286712852) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1990771) (lf 9002677718788222386190) (lf 1990771) (lf 1990771)))) (node (node (node (lf 10000375941) (lf 1139548161054703804) (lf 7674674279463350894614) (lf 10000375941)) (node (lf 125905692565637) (lf 123156845821996) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114325167) (lf 9371909855430677545006) (lf 17114325167) (lf 17114325167)) (node (lf 778271) (lf 1130504673351368752) (lf 778271) (lf 778271))) (node (node (lf 112711552966797) (lf 3408153) (lf 7969822192339821985828) (lf 112711552966797)) (node (lf 25841409253391) (lf 7895918115857467949080) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388921925) (lf 698136016694919176) (lf 44535388921925) (lf 44535388921925)) (node (lf 6912794663) (lf 1098987171132375110) (lf 6912794663) (lf 6912794663))) (node (node (lf 1237015) (lf 3293509) (lf 9003074058645175894072) (lf 1237015)) (node (lf 64324987297813) (lf 7527055294175667142684) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158341) (lf 698140415144149006) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192058031) (lf 1071931485487104008) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 972861642219094152) (lf 3441023) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105565532897460) (lf 112162266251316) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709622509781) (lf 1062934734277804054) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664576213) (lf 8560027918612425900046) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4764917767) (lf 8523849841) (lf 936838887815544864) (lf 4764917767)) (node (lf 126456052375686) (lf 112162266251316) (lf 126456052375686) (lf 126456052375686)) (node (lf 106115490054320) (lf 7527136373262611120182) (lf 106115490054320) (lf 106115490054320)) (node (lf 1013431976714764496) (lf 1130537658700693552) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 95667109314694) (lf 3178789) (lf 8781587017975575740452) (lf 95667109314694)) (node (lf 131403384971407) (lf 8855211858086892765208) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323589) (lf 1130511267736879112) (lf 130306155323589) (lf 130306155323589)) (node (lf 131957033582820) (lf 1044953871208480856) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 100615985504407) (lf 3375445) (lf 9076861048134287851600) (lf 100615985504407)) (node (lf 9002839869819446395028) (lf 8855401011470265925660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307415701) (lf 1044920335231418382) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856913489) (lf 9002983960264349253640) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 33537050976269) (lf 123155503644696) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564851) (lf 139651667968076) (lf 1564851) (lf 1564851)) (node (lf 680011) (lf 127553751547936) (lf 680011) (lf 680011)) (node (lf 65428660084791) (lf 9076861011850404134926) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 145136138895364) (lf 794689) (lf 1107982273275625504) (lf 145136138895364)) (node (lf 26941055082509) (lf 131954281152576) (lf 26941055082509) (lf 26941055082509)) (node (lf 126458200121478) (lf 9298122889031309770816) (lf 126458200121478) (lf 126458200121478)) (node (lf 1876069) (lf 1130533261190987832) (lf 1876069) (lf 1876069))) (node (node (lf 7748434236364146507923) (lf 3457327) (lf 9002983976757023670310) (lf 7748434236364146507923)) (node (lf 1369129474381430828) (lf 7527136356769936703512) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5436399631) (lf 1130538755527983112) (lf 5436399631) (lf 5436399631)) (node (lf 110016824881924623630434348) (lf 1108013062084804712) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 7896026205551422750854) (lf 3490139) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091735) (lf 7084360459103108497438) (lf 105015777091735) (lf 105015777091735)) (node (lf 47834326425623) (lf 1130500273425743892) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507192107241) (lf 7674584201973245181964) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 52228882882575) (lf 139648446742556) (lf 52228882882575) (lf 52228882882575)) (node (lf 4094074909) (lf 7527136367765052981292) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 891802894427799588) (lf 1663131) (lf 1663131)) (node (lf 7986913337) (lf 7674584206371291693076) (lf 7986913337) (lf 7986913337)))))) (node (node (node (node (node (lf 90117) (lf 7986815033) (lf 7969876226739257507860) (lf 90117)) (node (lf 105014031999119) (lf 100066161770526) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559213) (lf 8855392013067104190508) (lf 12953559213) (lf 12953559213)) (node (lf 8389402717) (lf 1044925283906158628) (lf 8389402717) (lf 8389402717))) (node (node (lf 10268778629) (lf 3195139) (lf 1107986671322202144) (lf 10268778629)) (node (lf 59926403915789) (lf 131955086458956) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564335815) (lf 9372081002112122585152) (lf 14564335815) (lf 14564335815)) (node (lf 7852630117) (lf 1130538758749208632) (lf 7852630117) (lf 7852630117))) (node (node (lf 46731190542357) (lf 3244337) (lf 8707691961886615994416) (lf 46731190542357)) (node (lf 106114751783085) (lf 9371810764144247308312) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449698319) (lf 85221546655756) (lf 7449698319) (lf 7449698319)) (node (lf 139104127639725) (lf 1130537662727225452) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 18143619768329) (lf 3440993) (lf 18143619768329) (lf 18143619768329)) (node (lf 100617327796375) (lf 8855256897381701435422) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415315) (lf 891797948303196180) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507191877809) (lf 7969822179145682452492) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 2483101701) (lf 1007723) (lf 972859988789952534) (lf 2483101701)) (node (lf 53330676293657) (lf 1753174) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228243487) (lf 7822284274044454305838) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 1044926383417786406) (lf 14832738461) (lf 14832738461))) (node (node (lf 42334217674763) (lf 3244301) (lf 1108019656671526944) (lf 42334217674763)) (node (lf 6936768500368374268044) (lf 85772107743256) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044953874766020804) (lf 9298240000213807661152) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 9003074085041038983332) (lf 1130538759554515012) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117108257235077) (lf 3473723) (lf 7674728341350577111096) (lf 117108257235077)) (node (lf 16308936883) (lf 8855148809891132719132) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 1044920335097200652) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 8707529810309797806088) (lf 1957999) (lf 1957999))) (node (node (lf 84628054252200188107194376) (lf 3457393) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4362543159) (lf 131952938975276) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348821) (lf 738675561106538518) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443662515) (lf 738668406630514702) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13221798021) (lf 8523800687) (lf 9076680872263355498518) (lf 13221798021)) (node (lf 1026919682631049348) (lf 100067235512366) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 4362543153) (lf 7527136372163099492404) (lf 4362543153) (lf 4362543153)) (node (lf 17114587351) (lf 936845489918836784) (lf 17114587351) (lf 17114587351))) (node (node (lf 7527046286980775231620) (lf 3473693) (lf 9076680879959936892964) (lf 7527046286980775231620)) (node (lf 97318524510375) (lf 95667712540696) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388872717) (lf 1130485978969063432) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577847527) (lf 1130522267685158992) (lf 16577847527) (lf 16577847527))) (node (node (lf 47830836371475) (lf 3260743) (lf 9076861041537218084932) (lf 47830836371475)) (node (lf 134702322573461) (lf 7896026204447548293148) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972254741) (lf 747682759824424974) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372026984762366017710) (lf 7969786148149640167432) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 237595) (lf 85772107743256) (lf 237595) (lf 237595)) (node (lf 516157) (lf 138550679928886) (lf 516157) (lf 516157)) (node (lf 14564384921) (lf 1130538756467507222) (lf 14564384921) (lf 14564384921)) (node (lf 1135041812513980628) (lf 7969741115451901263886) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 13355786375) (lf 1040449) (lf 936839987327189024) (lf 13355786375)) (node (lf 11745468587) (lf 139650057355316) (lf 11745468587) (lf 11745468587)) (node (lf 1459221259950268420) (lf 7822338327135587500096) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 123709823844560) (lf 891813891691561016) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1543675923) (lf 3162407) (lf 8781623046772594769956) (lf 1543675923)) (node (lf 7010555477762724118670) (lf 7895990173451506008088) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306960629901) (lf 972862740790706184) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726059) (lf 1130534362850115672) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615985488019) (lf 3359063) (lf 9003074076237361938520) (lf 100615985488019)) (node (lf 34638441930791) (lf 94568603549726) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002018649834406084) (lf 1071934784895041550) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584194665) (lf 7969660049559096819724) (lf 7584194665) (lf 7584194665))) (node (node (lf 103914386137229) (lf 1277980) (lf 103914386137229) (lf 103914386137229)) (node (lf 1466523) (lf 123159664394326) (lf 1466523) (lf 1466523)) (node (lf 1810643) (lf 138005084799008) (lf 1810643) (lf 1810643)) (node (lf 140204310323383) (lf 6789077440436839301140) (lf 140204310323383) (lf 140204310323383))))) (node (node (node (node (lf 155659) (lf 958521) (lf 8707836061681529323540) (lf 155659)) (node (lf 999903581552459926) (lf 117658348077086) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685058205) (lf 9372026947921477763116) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 1107975678689460260) (lf 6241820701) (lf 6241820701))) (node (node (lf 2885804043) (lf 3482023) (lf 1107994367903711264) (lf 2885804043)) (node (lf 130304007577771) (lf 131955623329876) (lf 130304007577771) (lf 130304007577771)) (node (lf 14564253833) (lf 8265105227498765598796) (lf 14564253833) (lf 14564253833)) (node (lf 7852564517) (lf 1130517868833275972) (lf 7852564517) (lf 7852564517))) (node (node (lf 83418980732527781374738436) (lf 3424565) (lf 8560262124484747264048) (lf 83418980732527781374738436)) (node (lf 105564995961004) (lf 9371900836136794882072) (lf 105564995961004) (lf 105564995961004)) (node (lf 12322920488879407054862) (lf 792718755963994124) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 139104396091597) (lf 1130538762238869612) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 48929945346057) (lf 3195235) (lf 48929945346057) (lf 48929945346057)) (node (lf 135801968320663) (lf 7896071241543333707806) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 972862741596012564) (lf 135804250415303) (lf 135804250415303)) (node (lf 132506789224625) (lf 8560262104693537964044) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 2483200005) (lf 2056427) (lf 7305649325995941199894) (lf 2483200005)) (node (lf 10625756967207516209176) (lf 2080894) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575599) (lf 9371810776238875213870) (lf 12953575599) (lf 12953575599)) (node (lf 794719) (lf 1071947981182058534) (lf 794719) (lf 794719))) (node (node (lf 9887797121270128132100) (lf 3490067) (lf 7969741127546529169444) (lf 9887797121270128132100)) (node (lf 8707709974640019669132) (lf 86871619387416) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044953874766020744) (lf 96767426125872) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 7047274567) (lf 1130522267014070342) (lf 7047274567) (lf 7047274567))) (node (node (lf 117110136348821) (lf 3375425) (lf 8560262128882793775160) (lf 117110136348821)) (node (lf 1482805) (lf 131951865233436) (lf 1482805) (lf 1482805)) (node (lf 16309199059) (lf 1071941932861472780) (lf 16309199059) (lf 16309199059)) (node (lf 7584210991) (lf 7969669054559328321544) (lf 7584210991) (lf 7584210991))) (node (node (lf 101715094462601) (lf 3187075) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825639449) (lf 116559910174766) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348761) (lf 882790749182656534) (lf 53332287348761) (lf 53332287348761)) (node (lf 2007157) (lf 6125057700878335901710) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1543577607) (lf 140203773386943) (lf 8781623039076013375510) (lf 1543577607)) (node (lf 1324114368627269638) (lf 117659421818926) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 106115691389105) (lf 9371810779537410097204) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338081) (lf 1044931880975925296) (lf 6510338081) (lf 6510338081))) (node (node (lf 3154239499) (lf 3408159) (lf 8707755005684329529380) (lf 3154239499)) (node (lf 97318524477583) (lf 116558433779736) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551661581) (lf 747682759421771784) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 1130533262801600592) (lf 16577781927) (lf 16577781927))) (node (node (lf 84023517438318590189256710) (lf 3359055) (lf 8781695123058330501190) (lf 84023517438318590189256710)) (node (lf 134702591025317) (lf 7822284264148849655836) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 882790748645785614) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144045712696983726) (lf 8781478916191355863048) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1302683) (lf 95667712540696) (lf 1302683) (lf 1302683)) (node (lf 1007679) (lf 138551351017536) (lf 1007679) (lf 1007679)) (node (lf 15101272217) (lf 138000520839200) (lf 15101272217) (lf 15101272217)) (node (lf 1135041811574325428) (lf 9002839848374808018958) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 11208417415) (lf 1024097) (lf 828759092217905184) (lf 11208417415)) (node (lf 15772016811) (lf 123157516910646) (lf 15772016811) (lf 15772016811)) (node (lf 13758931077) (lf 9298077853035035983936) (lf 13758931077) (lf 13758931077)) (node (lf 1892581) (lf 936849885817864248) (lf 1892581) (lf 1892581))) (node (node (lf 5570224147) (lf 3309863) (lf 9076861023945032040484) (lf 5570224147)) (node (lf 8781505959783715618958) (lf 9371729699350954491928) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132620) (lf 1062934733338279944) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 1130538760896692312) (lf 1941613) (lf 1941613))) (node (node (lf 118208171532423) (lf 3539287) (lf 8781713156148537688168) (lf 118208171532423)) (node (lf 34638307581975) (lf 138549069316126) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002017000365523092) (lf 1107970730014720014) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584194609) (lf 675616912067182604) (lf 7584194609) (lf 7584194609))) (node (node (lf 990895282651873428) (lf 100066027552796) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056347) (lf 139653010145376) (lf 2056347) (lf 2056347)) (node (lf 1827027) (lf 138005219033120) (lf 1827027) (lf 1827027)) (node (lf 1144050111280234678) (lf 828743699054985236) (lf 1144050111280234678) (lf 1144050111280234678))))) (node (node (node (node (lf 1204357) (lf 860249) (lf 9076861015148939018260) (lf 1204357)) (node (lf 35736342749213) (lf 139648580960286) (lf 35736342749213) (lf 35736342749213)) (node (lf 16980091037) (lf 8855247898978539700270) (lf 16980091037) (lf 16980091037)) (node (lf 15101305045) (lf 882796796832153638) (lf 15101305045) (lf 15101305045))) (node (node (lf 11476770955) (lf 3178761) (lf 1107999865461932064) (lf 11476770955)) (node (lf 103915728511141) (lf 131955757547606) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027366537) (lf 9298239989218691383372) (lf 14027366537) (lf 14027366537)) (node (lf 15638241477) (lf 1130531062973005892) (lf 15638241477) (lf 15638241477))) (node (node (lf 86321931657363) (lf 3359031) (lf 9076770958549554233392) (lf 86321931657363)) (node (lf 131954281685166) (lf 9371909843336049639448) (lf 131954281685166) (lf 131954281685166)) (node (lf 7584096337) (lf 882790748511567884) (lf 7584096337) (lf 7584096337)) (node (lf 139104127590573) (lf 1130538762373087342) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 31337759285257) (lf 3228009) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076626847213796245654) (lf 8855355976573503766558) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 1062934734143586324) (lf 135804116066455) (lf 135804116066455)) (node (lf 1085498367919390896) (lf 9003074034455920082956) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 10000343173) (lf 139104664527069) (lf 6789194535126662774806) (lf 10000343173)) (node (lf 1315106070263537668) (lf 105564659515436) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12819292319) (lf 8855392014166615818286) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 1107976778201088038) (lf 8523604055) (lf 8523604055))) (node (node (lf 95118293049477) (lf 3162391) (lf 7969786163542802956324) (lf 95118293049477)) (node (lf 26941189316623) (lf 7084261376612771282968) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772262603) (lf 135250333098102) (lf 15772262603) (lf 15772262603)) (node (lf 7449927719) (lf 1130533262130511942) (lf 7449927719) (lf 7449927719))) (node (node (lf 7822230218758660702340) (lf 3195205) (lf 8707908139066776682552) (lf 7822230218758660702340)) (node (lf 31339638464533) (lf 9371720694350722990108) (lf 31339638464533) (lf 31339638464533)) (node (lf 1089988771796639890) (lf 1107970729880502284) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140203907735787) (lf 828737101985218568) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 119307280490633) (lf 3359103) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288719513) (lf 139649654702126) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973385241) (lf 1130517865746268182) (lf 5973385241) (lf 5973385241)) (node (lf 8389566517) (lf 7305649321597894688782) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 2617368583) (lf 1148555359906676926) (lf 9076870023447705403414) (lf 2617368583)) (node (lf 100067236438150) (lf 139649654702126) (lf 100067236438150) (lf 100067236438150)) (node (lf 106115624304824) (lf 9298239976024551850036) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510223393) (lf 1071953478740197424) (lf 6510223393) (lf 6510223393))) (node (node (lf 96217938911367) (lf 3522847) (lf 7969930278730879074340) (lf 96217938911367)) (node (lf 131403519221903) (lf 138548666662936) (lf 131403519221903) (lf 131403519221903)) (node (lf 112713566560397) (lf 828747552714588168) (lf 112713566560397) (lf 112713566560397)) (node (lf 1621357445551800420) (lf 1130537660848177232) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 87421443301523) (lf 3178833) (lf 8560262142076933308496) (lf 87421443301523)) (node (lf 6936804533563976614036) (lf 9371810766343270563868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 936833944174329870) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856946257) (lf 8781587002582412951560) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 18143888187405) (lf 112160387203096) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548459) (lf 123158993305676) (lf 1548459) (lf 1548459)) (node (lf 761931) (lf 138001997414432) (lf 761931) (lf 761931)) (node (lf 8523800631) (lf 8560262105793049591822) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1122313) (lf 8389402689) (lf 1044931877552914464) (lf 1122313)) (node (lf 24741897609229) (lf 112163071557696) (lf 24741897609229) (lf 24741897609229)) (node (lf 1630279) (lf 9298113881832055013440) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 1044936279022436408) (lf 1990887) (lf 1990887))) (node (node (lf 14161191059) (lf 3457325) (lf 9076689888258703278118) (lf 14161191059)) (node (lf 62125695688749) (lf 7084369463003828371480) (lf 62125695688749) (lf 62125695688749)) (node (lf 5436432399) (lf 1098963530357309448) (lf 5436432399) (lf 5436432399)) (node (lf 62129722466349) (lf 1130534363923857512) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7896026205551489900690) (lf 3391835) (lf 9076870070726705397868) (lf 7896026205551489900690)) (node (lf 101717107957911) (lf 6641611579735509680158) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254343) (lf 747682760227078164) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129454063665) (lf 1062926485121400844) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 18144022421519) (lf 123155772080156) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362575917) (lf 6715425585324827770924) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 882795697320525860) (lf 2056403) (lf 2056403)) (node (lf 974965) (lf 1098959680723746836) (lf 974965) (lf 974965))))) (node (node (node (node (lf 80273610948740) (lf 2056315) (lf 792716001010778134) (lf 80273610948740)) (node (lf 53330676293663) (lf 1490998) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592287) (lf 7822239238048180518958) (lf 4362592287) (lf 4362592287)) (node (lf 14832804045) (lf 936839992360697894) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624500363) (lf 3293449) (lf 1108004263508508704) (lf 13624500363)) (node (lf 130304007577741) (lf 138554572243056) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638143185) (lf 9298122900026426048596) (lf 15638143185) (lf 15638143185)) (node (lf 15906676901) (lf 1130534361507938372) (lf 15906676901) (lf 15906676901))) (node (node (lf 117108525670547) (lf 3277113) (lf 8781713125362212110384) (lf 117108525670547)) (node (lf 3557187603) (lf 9372080980121890029592) (lf 3557187603) (lf 3557187603)) (node (lf 16174948557) (lf 936833944040112140) (lf 16174948557) (lf 16174948557)) (node (lf 8855504637150434525356) (lf 5534689829625983565832) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 48930482233353) (lf 3309933) (lf 48930482233353) (lf 48930482233353)) (node (lf 35737953558581) (lf 95669054717996) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076770979996205891734) (lf 1098959680723705876) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986913395) (lf 675618011578810382) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11074117765) (lf 1139548161054572732) (lf 8707691947592964833302) (lf 11074117765)) (node (lf 98967590576260) (lf 131952938975276) (lf 98967590576260) (lf 98967590576260)) (node (lf 17114325151) (lf 8855446057362144362542) (lf 17114325151) (lf 17114325151)) (node (lf 8523603999) (lf 882802294390292528) (lf 8523603999) (lf 8523603999))) (node (node (lf 774704907278172292) (lf 3424537) (lf 7305793448880598712356) (lf 774704907278172292)) (node (lf 34637770711055) (lf 8264852997332330070040) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388921869) (lf 1130481580922486792) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040927463) (lf 1130537660177088582) (lf 16040927463) (lf 16040927463))) (node (node (lf 30238650343447) (lf 3342661) (lf 9076861034940148318264) (lf 30238650343447)) (node (lf 93091568025198314593337364) (lf 8855220867485170778140) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 46734814781461) (lf 85221680873486) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203907735727) (lf 1107960283042938888) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 972878684850667668) (lf 3473791) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 864792845495992472) (lf 116560312827956) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14564384981) (lf 1071941933532561430) (lf 14564384981) (lf 14564384981)) (node (lf 139104664576181) (lf 8707601871202370748430) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4765048839) (lf 8523849825) (lf 972867685371379744) (lf 4765048839)) (node (lf 1035927981531652230) (lf 116560312827956) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1613893) (lf 7822284278442500816950) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764496) (lf 1107982275759226928) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 95668115988618) (lf 3195173) (lf 9002947946860493013028) (lf 95668115988618)) (node (lf 105015105872015) (lf 6641611576436974796824) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724033677) (lf 891797947497889800) (lf 114912724033677) (lf 114912724033677)) (node (lf 1925227) (lf 1130531064315183192) (lf 1925227) (lf 1925227))) (node (node (lf 118208171548823) (lf 3391829) (lf 9076870055333542608976) (lf 118208171548823)) (node (lf 9002857884217955877012) (lf 9371909845535072895004) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771093) (lf 1130531059349127182) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856913457) (lf 9076842994153359736840) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 85837127537679366701088780) (lf 131951596797976) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564843) (lf 123159530176596) (lf 1564843) (lf 1564843)) (node (lf 1007699) (lf 138004279394336) (lf 1007699) (lf 1007699)) (node (lf 69826975031351) (lf 9003083042754686468110) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1188963496369373188) (lf 7584096321) (lf 972878680487821344) (lf 1188963496369373188)) (node (lf 59926672416805) (lf 138551351017536) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027382981) (lf 8855446067257749012544) (lf 14027382981) (lf 14027382981)) (node (lf 7315726437) (lf 1071957876786708536) (lf 7315726437) (lf 7315726437))) (node (node (lf 1220629) (lf 3506479) (lf 9076861025044543668262) (lf 1220629)) (node (lf 11216124835161333678124) (lf 7822284261949826400280) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6376005647) (lf 698136016963354636) (lf 6376005647) (lf 6376005647)) (node (lf 110016824881924623227781164) (lf 1130538761970434152) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1253401) (lf 3539291) (lf 1253401) (lf 1253401)) (node (lf 135802505339063) (lf 8855247890182446678046) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232641372183) (lf 828747553519894548) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507192107217) (lf 7969732107153134878732) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 86441664234464075638292494) (lf 1294366) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4094009373) (lf 7822284272944942678060) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956932425629850) (lf 1130512369127571492) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 974953) (lf 7969732111551181389844) (lf 974953) (lf 974953)))))) (node (node (node (node (node (lf 155653) (lf 7986683961) (lf 7969885233938512265236) (lf 155653)) (node (lf 122606218043535) (lf 105563719991326) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953559197) (lf 9371900847131911159852) (lf 12953559197) (lf 12953559197)) (node (lf 6510321693) (lf 1062939682415673380) (lf 6510321693) (lf 6510321693))) (node (node (lf 83572078723204) (lf 3219847) (lf 936856480001851424) (lf 83572078723204)) (node (lf 90673421238059478307651596) (lf 138552156323916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638077639) (lf 8265096220299510841420) (lf 15638077639) (lf 15638077639)) (node (lf 7315693637) (lf 891820488761327684) (lf 7315693637) (lf 7315693637))) (node (node (lf 46732801155093) (lf 3309873) (lf 9002839867066505691184) (lf 46732801155093)) (node (lf 132503030849709) (lf 8855355973274968883224) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449862215) (lf 738675560435449868) (lf 7449862215) (lf 7449862215)) (node (lf 130307900154029) (lf 1108015258624950299) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 31338296188951) (lf 3490145) (lf 31338296188951) (lf 31338296188951)) (node (lf 135801968418983) (lf 9297978755151535980574) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748119) (lf 1130512368053829652) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507057856721) (lf 8560117989505461846028) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 4630585349) (lf 2072827) (lf 1062931982679539734) (lf 4630585349)) (node (lf 10625612834976808796184) (lf 1835104) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523341871) (lf 7896071250339426730030) (lf 8523341871) (lf 8523341871)) (node (lf 16980353181) (lf 1130531060959739942) (lf 16980353181) (lf 16980353181))) (node (node (lf 42334217805837) (lf 3260685) (lf 7231871364596804927524) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 7084252369413516525592) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 972891882010476680) (lf 9372026976508780085344) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1892455) (lf 936857584546742342) (lf 1892455) (lf 1892455))) (node (node (lf 117110136316053) (lf 3506491) (lf 8707746009480191049784) (lf 117110136316053)) (node (lf 12282388627) (lf 9297870667660967264284) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 1130531059214909452) (lf 5839167571) (lf 5839167571)) (node (lf 62129856929839) (lf 9002677715489687502856) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 84122774184073) (lf 3482023) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825655833) (lf 138550008840236) (lf 3825655833) (lf 3825655833)) (node (lf 5973401685) (lf 747682760361295894) (lf 5973401685) (lf 5973401685)) (node (lf 16577880275) (lf 792711602964267022) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 7231862348606289805445) (lf 115457101795695841518534718) (lf 7969885235038023893014) (lf 7231862348606289805445)) (node (lf 1368103) (lf 105564793733166) (lf 1368103) (lf 1368103)) (node (lf 4362543137) (lf 7822284277342989189172) (lf 4362543137) (lf 4362543137)) (node (lf 14967038111) (lf 1130517867491098672) (lf 14967038111) (lf 14967038111))) (node (node (lf 918828892453707908) (lf 3490077) (lf 7674737337554715590692) (lf 918828892453707908)) (node (lf 97318524510351) (lf 98966247473176) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132727140365) (lf 85221278220296) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911047) (lf 1044949473161969744) (lf 16040911047) (lf 16040911047))) (node (node (lf 47832446984211) (lf 3293511) (lf 9076870048736472842308) (lf 47832446984211)) (node (lf 103916265447589) (lf 9297978754052024352796) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327403610133) (lf 1130494775464869902) (lf 64327403610133) (lf 64327403610133)) (node (lf 1080995317913796782) (lf 9076590792574226530312) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 253979) (lf 86871619387416) (lf 253979) (lf 253979)) (node (lf 499755) (lf 112163071557696) (lf 499755) (lf 499755)) (node (lf 15101272277) (lf 90170355646496) (lf 15101272277) (lf 15101272277)) (node (lf 1135041812513980596) (lf 7969786151448175050766) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 10134610055) (lf 8523751521) (lf 972868784883023904) (lf 10134610055)) (node (lf 11611234443) (lf 105565330604086) (lf 11611234443) (lf 11611234443)) (node (lf 1459221260487139332) (lf 7896125303430559924288) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 843877) (lf 1130512370469748792) (lf 843877) (lf 843877))) (node (node (lf 3422724115) (lf 3211559) (lf 9002983975657512042532) (lf 3422724115)) (node (lf 8781505959783715651750) (lf 8264925054926368129048) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132676) (lf 1130522262853320712) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943819) (lf 1098997066737025112) (lf 16040943819) (lf 16040943819))) (node (node (lf 118208171532435) (lf 3408215) (lf 9076861052532334362712) (lf 118208171532435)) (node (lf 31339772698647) (lf 95668115193886) (lf 31339772698647) (lf 31339772698647)) (node (lf 8117540287063797563540) (lf 1130534357884059662) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722695761) (lf 8559955859918876213260) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 121506572181645) (lf 94568469331996) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056371) (lf 131955757547606) (lf 2056371) (lf 2056371)) (node (lf 1810635) (lf 135247849324571) (lf 1810635) (lf 1810635)) (node (lf 140204310192311) (lf 7969669061156398088212) (lf 140204310192311) (lf 140204310192311))))) (node (node (node (node (lf 1161938600137375748) (lf 7852597337) (lf 9002983966861419020308) (lf 1161938600137375748)) (node (lf 999903581552459918) (lf 123155906297886) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 16980091061) (lf 9372080991117006307372) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 792724804284579878) (lf 8389369933) (lf 8389369933))) (node (node (lf 5033287691) (lf 3514795) (lf 972891874627551264) (lf 5033287691)) (node (lf 95119232770189) (lf 138552693194836) (lf 95119232770189) (lf 95119232770189)) (node (lf 15637995657) (lf 8855446073854818779212) (lf 15637995657) (lf 15637995657)) (node (lf 6778560549) (lf 972885282054144068) (lf 6778560549) (lf 6778560549))) (node (node (lf 83418980840616371656237074) (lf 3473717) (lf 8707836077074692112432) (lf 83418980840616371656237074)) (node (lf 1080969475564880044) (lf 8265105198911463276568) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1712209) (lf 1130500272888872972) (lf 1712209) (lf 1712209)) (node (lf 139104396091565) (lf 1099009161364930670) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 18143619751945) (lf 3309923) (lf 18143619751945) (lf 18143619751945)) (node (lf 7010591510958326464662) (lf 8855301933377975222302) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 1130522263658627092) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367919587536) (lf 8707836057283482812428) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 4630683653) (lf 2072701) (lf 7674584207470803320854) (lf 4630683653)) (node (lf 1351717) (lf 95669054717996) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 7822338317239982850094) (lf 12953575583) (lf 12953575583)) (node (lf 8523620447) (lf 1130534359494672422) (lf 8523620447) (lf 8523620447))) (node (node (lf 9887797121271134789636) (lf 3522835) (lf 8560036937906308562980) (lf 9887797121271134789636)) (node (lf 8707709976289488437388) (lf 6346391613663047041048) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1044953874766004360) (lf 129752774959212) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 7047274535) (lf 1044943975603830854) (lf 7047274535) (lf 7047274535))) (node (node (lf 6641530511650192507012) (lf 3408193) (lf 8707836081472738623544) (lf 6641530511650192507012)) (node (lf 31339638579237) (lf 138548935098396) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295916691) (lf 1130534357749841932) (lf 14295916691) (lf 14295916691)) (node (lf 7449960495) (lf 8707538817509052563464) (lf 7449960495) (lf 7449960495))) (node (node (lf 119307280507017) (lf 3219847) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362543129) (lf 117659421818926) (lf 4362543129) (lf 4362543129)) (node (lf 5973401625) (lf 891797948437413910) (lf 5973401625) (lf 5973401625)) (node (lf 8389566579) (lf 6493992582353198022670) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 2617319431) (lf 1148555360443678942) (lf 9076770944255903072278) (lf 2617319431)) (node (lf 1324114369164140550) (lf 123156980039726) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 106115557171377) (lf 7822338320538517733428) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510288977) (lf 1130531061630828592) (lf 6510288977) (lf 6510288977))) (node (node (lf 3154370575) (lf 3440927) (lf 8781541981979301953572) (lf 3154370575)) (node (lf 131403519221927) (lf 117657945423896) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947084) (lf 1130494775062216712) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15503777959) (lf 1071971070926241872) (lf 15503777959) (lf 15503777959))) (node (node (lf 84023517546404981246148614) (lf 3408207) (lf 9076861042636729712710) (lf 84023517546404981246148614)) (node (lf 134702591025301) (lf 7896071240443822080028) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762089264516544363790356) (lf 1130511268139532302) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1974385) (lf 9002839845076273135624) (lf 1974385) (lf 1974385))) (node (node (lf 1269907) (lf 98966247473176) (lf 1269907) (lf 1269907)) (node (lf 94905178124558540946620442) (lf 139650862661696) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1008925627905638552) (lf 107762541953056) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 2023543) (lf 8560181040999756775438) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13355901063) (lf 1024065) (lf 891809487940616224) (lf 13355901063)) (node (lf 1053937981860438154) (lf 131953610063926) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14295801989) (lf 9371864829330008408128) (lf 14295801989) (lf 14295801989)) (node (lf 1925349) (lf 1130517868027969592) (lf 1925349) (lf 1925349))) (node (node (lf 82814444134824463330082835) (lf 3326247) (lf 9076870031144286797860) (lf 82814444134824463330082835)) (node (lf 8781505959233624260750) (lf 6715425574329711493144) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 1130533257969762312) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930667) (lf 1062977065811017832) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 118209782210711) (lf 3178841) (lf 9076861061328427384936) (lf 118209782210711)) (node (lf 65424633159703) (lf 6641602572536254922782) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834291348) (lf 698140415546802196) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129722499121) (lf 792710503452639244) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 990895282651873420) (lf 105563585773596) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9224227824150015983770) (lf 139654083887216) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827019) (lf 747687708499165220) (lf 1827019) (lf 1827019)) (node (lf 1112522164304265398) (lf 972858889278324756) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1138823) (lf 860217) (lf 9076870022348193775636) (lf 1138823)) (node (lf 53328528793629) (lf 1409068) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808193998979228) (lf 9297969756748374245422) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101305037) (lf 1130511269750145062) (lf 15101305037) (lf 15101305037))) (node (node (lf 13624254603) (lf 3211529) (lf 1044953867785797664) (lf 13624254603)) (node (lf 97318390243469) (lf 131956428636256) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638143173) (lf 9372026965513663807564) (lf 15638143173) (lf 15638143173)) (node (lf 15638241445) (lf 1062957274601717828) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516071190675) (lf 3408183) (lf 8707908134668730171440) (lf 99516071190675)) (node (lf 131954281685164) (lf 8855446045267516456984) (lf 131954281685164) (lf 131954281685164)) (node (lf 62128917192781) (lf 1130511268005314572) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127393965) (lf 1108019656671526939) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 48929945329673) (lf 3309929) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651826838) (lf 8855392005370522796062) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 1130533258775068692) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1085498367650955440) (lf 9076861010750892507148) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 11074084997) (lf 139104664527037) (lf 9076590800270807924758) (lf 11074084997)) (node (lf 99517413499013) (lf 112161729380396) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325175) (lf 9371900848231422787630) (lf 17114325175) (lf 17114325175)) (node (lf 6376054815) (lf 1130538757541249062) (lf 6376054815) (lf 6376054815))) (node (node (lf 112710479093893) (lf 3277079) (lf 7305739405685070168100) (lf 112710479093893)) (node (lf 61026184060967) (lf 7526983234382605828120) (lf 61026184060967) (lf 61026184060967)) (node (lf 128656552321162) (lf 698134917183275016) (lf 128656552321162) (lf 128656552321162)) (node (lf 7986798663) (lf 1071965573368102982) (lf 7986798663) (lf 7986798663))) (node (node (lf 7822230220957683957892) (lf 3227973) (lf 9003056044246666379320) (lf 7822230220957683957892)) (node (lf 64325255864357) (lf 6715398554930970476572) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 1130538755796418572) (lf 1744981) (lf 1744981)) (node (lf 132507192090799) (lf 972852292208558088) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 119309428007061) (lf 3383707) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288703129) (lf 100067638165556) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510288921) (lf 1044920335768289302) (lf 6510288921) (lf 6510288921)) (node (lf 7852433461) (lf 7674584203072756809742) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4764852231) (lf 9408965512754617893054) (lf 9076897045045469675542) (lf 4764852231)) (node (lf 126456052433063) (lf 100067638165556) (lf 126456052433063) (lf 126456052433063)) (node (lf 106115624304816) (lf 9372026952319524274228) (lf 106115624304816) (lf 106115624304816)) (node (lf 106389051217826615441096736) (lf 1130534360165761072) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 783713206178758790) (lf 3244321) (lf 8560226089090658467876) (lf 783713206178758790)) (node (lf 96218744414351) (lf 139648178307096) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871693) (lf 1130504670667014152) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175145191) (lf 1107999867945271376) (lf 16175145191) (lf 16175145191))) (node (node (lf 100615582834835) (lf 3211601) (lf 9002983999846767853648) (lf 100615582834835)) (node (lf 9002857885867424759972) (lf 7822338307344378200092) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510599237781) (lf 1130517865209397262) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856946225) (lf 9076734907762302648328) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 33537319477261) (lf 116558433779736) (lf 33537319477261) (lf 33537319477261)) (node (lf 1548443) (lf 131955086458956) (lf 1548443) (lf 1548443)) (node (lf 778323) (lf 114359611818016) (lf 778323) (lf 778323)) (node (lf 7986667575) (lf 8781623034677966864398) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1188963496369373188) (lf 925793) (lf 1062946276330831904) (lf 1188963496369373188)) (node (lf 59926403964965) (lf 116561118134336) (lf 59926403964965) (lf 59926403964965)) (node (lf 1468229559387742214) (lf 9371900858127027437632) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1990891) (lf 1130531062167699512) (lf 1990891) (lf 1990891))) (node (node (lf 12013723795) (lf 3408175) (lf 8560262118987189125158) (lf 12013723795)) (node (lf 62126769446959) (lf 9297978751853001097240) (lf 62126769446959) (lf 62126769446959)) (node (lf 6376005703) (lf 1130537656016338952) (lf 6376005703) (lf 6376005703)) (node (lf 68726792233005) (lf 1099005862830047336) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7896026202252887867526) (lf 3440987) (lf 9076897092324469669996) (lf 7896026202252887867526)) (node (lf 135802102669491) (lf 7084333437505344225310) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106488855) (lf 1130494775867523092) (lf 48934106488855) (lf 48934106488855)) (node (lf 7583965233) (lf 1107962482066194444) (lf 7583965233) (lf 7583965233))) (node (node (lf 52229017165839) (lf 131951865233436) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362575901) (lf 8855247897879028072492) (lf 4362575901) (lf 4362575901)) (node (lf 1728667) (lf 891802890870751259) (lf 1728667) (lf 1728667)) (node (lf 7986913385) (lf 1107966880112705556) (lf 7986913385) (lf 7986913385))))) (node (node (node (node (lf 1089541) (lf 1024123) (lf 828744798566613014) (lf 1089541)) (node (lf 35736342732825) (lf 1572928) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228309039) (lf 7896026214343152943150) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 1130517866820010022) (lf 16980353237) (lf 16980353237))) (node (node (lf 1155085) (lf 3326217) (lf 1108013059601661984) (lf 1155085)) (node (lf 103915460010125) (lf 139654083887216) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564335753) (lf 9298167936022699835476) (lf 14564335753) (lf 14564335753)) (node (lf 16443547845) (lf 1098986071620747332) (lf 16443547845) (lf 16443547845))) (node (node (lf 86321931657349) (lf 3309881) (lf 9076861030542101807152) (lf 86321931657349)) (node (lf 3691405331) (lf 86871887822876) (lf 3691405331) (lf 3691405331)) (node (lf 132506252353741) (lf 1130517865075179532) (lf 132506252353741) (lf 132506252353741)) (node (lf 9298240007368015970476) (lf 666607513789169672) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 48932092911641) (lf 3211631) (lf 48932092911641) (lf 48932092911641)) (node (lf 31339772813337) (lf 105564659515436) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061472918) (lf 1098959681194197012) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852679219) (lf 6051207674188580175886) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 13221601413) (lf 1139548160517701820) (lf 8781478923887937257494) (lf 13221601413)) (node (lf 125356406571173) (lf 138550008840236) (lf 125356406571173) (lf 125356406571173)) (node (lf 9371810785588483047582) (lf 9371954891426951331886) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101321431) (lf 1130511270421233712) (lf 15101321431) (lf 15101321431))) (node (node (lf 918820095354028164) (lf 3375389) (lf 7674728330355460833316) (lf 918820095354028164)) (node (lf 61027123585063) (lf 8855148807692109463576) (lf 61027123585063) (lf 61027123585063)) (node (lf 42336231399437) (lf 698139315229851656) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577798375) (lf 1107994370387132486) (lf 16577798375) (lf 16577798375))) (node (node (lf 47830836387863) (lf 3162439) (lf 9076870042139403075640) (lf 47830836387863)) (node (lf 101716973740197) (lf 9297942725255005323292) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135158293) (lf 78073580224526) (lf 64327135158293) (lf 64327135158293)) (node (lf 140203773485231) (lf 7674584199774221926408) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 972878684850667656) (lf 3506559) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101717040857240) (lf 112162400469046) (lf 101717040857240) (lf 101717040857240)) (node (lf 119311441764505) (lf 1130537656955863062) (lf 119311441764505) (lf 119311441764505)) (node (lf 139104664461525) (lf 8781388847497343172622) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 9597689991) (lf 8523849793) (lf 1107975676205760544) (lf 9597689991)) (node (lf 1400875) (lf 123157382692916) (lf 1400875) (lf 1400875)) (node (lf 55531042086981) (lf 8855301946572114755638) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709958095064) (lf 1130538758212337712) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 95668115988614) (lf 3227941) (lf 9076734923155465437220) (lf 95668115988614)) (node (lf 131404458746023) (lf 6715398552731947221016) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323533) (lf 1130512367248523272) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976939) (lf 1062968269717995608) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615582834823) (lf 3424597) (lf 8781695132953935151192) (lf 100615582834823)) (node (lf 9002857885867424645268) (lf 9298239962830412316700) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330671253) (lf 1062934733740933134) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584211025) (lf 9076861008551869251592) (lf 7584211025) (lf 7584211025))) (node (node (lf 85837127663781805736280084) (lf 138548666662936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564827) (lf 131955623329876) (lf 1564827) (lf 1564827)) (node (lf 679963) (lf 129752774836256) (lf 679963) (lf 679963)) (node (lf 140204310421719) (lf 9076870019049658892302) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 145137145552902) (lf 14167666970339222224960) (lf 1062950674377408544) (lf 145137145552902)) (node (lf 59926672416781) (lf 139650862661696) (lf 59926672416781) (lf 59926672416781)) (node (lf 14564253893) (lf 9298167925027583557696) (lf 14564253893) (lf 14564253893)) (node (lf 7852597349) (lf 1130534360702631992) (lf 7852597349) (lf 7852597349))) (node (node (lf 15944596496403) (lf 3522863) (lf 9076870032243798425638) (lf 15944596496403)) (node (lf 1369155862660497452) (lf 7896071238244798824472) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 7449747471) (lf 698139315498287116) (lf 7449747471) (lf 7449747471)) (node (lf 139104396091627) (lf 1071986464089030764) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 18143619768341) (lf 3318163) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107859607) (lf 9297969747952281223198) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 1130504671472320532) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107185) (lf 7969786150348663422988) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 86441664369572614550798358) (lf 94568603549726) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8389107757) (lf 9371810775139363586092) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 936838892849070116) (lf 1810525) (lf 1810525)) (node (lf 974937) (lf 7969822183543728963604) (lf 974937) (lf 974937)))))) (node (node (node (node (node (lf 90119) (lf 958569) (lf 9076689878363098628116) (lf 90119)) (node (lf 855771350710796430) (lf 112160789856286) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980123837) (lf 8855401020266358947884) (lf 16980123837) (lf 16980123837)) (node (lf 6241820749) (lf 1071946881670430756) (lf 6241820749) (lf 6241820749))) (node (node (lf 1138699) (lf 3350935) (lf 1062957271447273504) (lf 1138699)) (node (lf 97318390292645) (lf 139651667968076) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027382921) (lf 8855392030659290234956) (lf 14027382921) (lf 14027382921)) (node (lf 7315693605) (lf 1130512371275055172) (lf 7315693605) (lf 7315693605))) (node (node (lf 46732801187861) (lf 3375413) (lf 9076626843361478115376) (lf 46732801187861)) (node (lf 132504104607919) (lf 7896161310237346398232) (lf 132504104607919) (lf 132504104607919)) (node (lf 6375923727) (lf 747682759690207244) (lf 6375923727) (lf 6375923727)) (node (lf 139104396091621) (lf 1108015261108060268) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 48930482233367) (lf 3514795) (lf 48930482233367) (lf 48930482233367)) (node (lf 135801968418967) (lf 9371765731446508404766) (lf 135801968418967) (lf 135801968418967)) (node (lf 122610110881991) (lf 936833944576983060) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507057856689) (lf 8707691942095406694412) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 2483134469) (lf 2089211) (lf 1071939182068498454) (lf 2483134469)) (node (lf 10625756950164884652056) (lf 1966192) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523341855) (lf 8855301942174068244526) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 1062940781927301158) (lf 1826911) (lf 1826911))) (node (node (lf 9887652997285959254020) (lf 3162383) (lf 7305658340891777351716) (lf 9887652997285959254020)) (node (lf 8707655931444491223180) (lf 7526974227183351070744) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044949476048404616) (lf 9372081028500401651824) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7449944167) (lf 1130517868967493702) (lf 7449944167) (lf 7449944167))) (node (node (lf 99516339626117) (lf 3522875) (lf 8560226100085774745656) (lf 99516339626117)) (node (lf 16308953267) (lf 94568469331996) (lf 16308953267) (lf 16308953267)) (node (lf 5704933395) (lf 1062934733606715404) (lf 5704933395) (lf 5704933395)) (node (lf 8523751535) (lf 675614713043927048) (lf 8523751535) (lf 8523751535))) (node (node (lf 101715094462613) (lf 3252619) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953542169) (lf 100067235512366) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106603545) (lf 1130494776001740822) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577880243) (lf 828740400520101902) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1105927) (lf 140204310388959) (lf 8781587010278994346006) (lf 1105927)) (node (lf 1324087980348203014) (lf 112161863598126) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 4362477601) (lf 8855301945472603127860) (lf 4362477601) (lf 4362477601)) (node (lf 17114587295) (lf 972874286937866288) (lf 17114587295) (lf 17114587295))) (node (node (lf 1171471) (lf 3522845) (lf 7969885242734605287460) (lf 1171471)) (node (lf 131403519221931) (lf 105563317338136) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928820162573) (lf 137997836353544) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911015) (lf 1130531063778312272) (lf 16040911015) (lf 16040911015))) (node (node (lf 47832447049751) (lf 3342663) (lf 8560226107782356140102) (lf 47832447049751)) (node (lf 103916265447573) (lf 9371765730346996776988) (lf 103916265447573) (lf 103916265447573)) (node (lf 51132995510293) (lf 792718756098211854) (lf 51132995510293) (lf 51132995510293)) (node (lf 1144046262788374702) (lf 7969822176946659196936) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 221203) (lf 1245208) (lf 221203) (lf 221203)) (node (lf 1007677) (lf 116561118134336) (lf 1007677) (lf 1007677)) (node (lf 123709622493337) (lf 137999849668640) (lf 123709622493337) (lf 123709622493337)) (node (lf 1135041812513849524) (lf 8781442890692871716878) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 11208351879) (lf 8523620417) (lf 1071947978161569824) (lf 11208351879)) (node (lf 15772000427) (lf 112162400469046) (lf 15772000427) (lf 15772000427)) (node (lf 14295867589) (lf 8265060184905422045248) (lf 14295867589) (lf 14295867589)) (node (lf 876645) (lf 936849882931986459) (lf 876645) (lf 876645))) (node (node (lf 5570207763) (lf 3227943) (lf 9076770951952484466724) (lf 5570207763)) (node (lf 8781442908838841073806) (lf 8855220865286147522584) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8117504253868195217548) (lf 1044920334828765192) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943787) (lf 1130537661385048152) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782145171) (lf 3424599) (lf 9076870059731589120088) (lf 118209782145171)) (node (lf 65424767508519) (lf 112160789856286) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834406036) (lf 1098963530759962638) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722695729) (lf 8707529812508821061644) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 846763051944411276) (lf 95667980976156) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1400987) (lf 139652339056726) (lf 1400987) (lf 1400987)) (node (lf 2056413) (lf 135250333057056) (lf 2056413) (lf 2056413)) (node (lf 1144050111280365782) (lf 8707538824106122330132) (lf 1144050111280365782) (lf 1144050111280365782))))) (node (node (node (node (lf 1106053) (lf 7852597305) (lf 9003056024455457079316) (lf 1106053)) (node (lf 8191210140077751713934) (lf 131951999451166) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12684992669) (lf 7084360467899201519662) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 1130500274633703462) (lf 6241755165) (lf 6241755165))) (node (node (lf 80396297311661228071944203) (lf 3547567) (lf 1062963868517138464) (lf 80396297311661228071944203)) (node (lf 130303739125925) (lf 139652204838996) (lf 130303739125925) (lf 130303739125925)) (node (lf 14564335813) (lf 9298167931624653324364) (lf 14564335813) (lf 14564335813)) (node (lf 15906709733) (lf 1130522266879852612) (lf 15906709733) (lf 15906709733))) (node (node (lf 83418980840614172431630340) (lf 3506485) (lf 8781623053369664536624) (lf 83418980840614172431630340)) (node (lf 131953275027628) (lf 8855401009271242670104) (lf 131953275027628) (lf 131953275027628)) (node (lf 6510223437) (lf 828747552983023628) (lf 6510223437) (lf 6510223437)) (node (lf 132507057627309) (lf 1130537662861443182) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 31338296188949) (lf 3178857) (lf 31338296188949) (lf 31338296188949)) (node (lf 9076653869361651925158) (lf 9298023791147809767454) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415255) (lf 1044920335634071572) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367919587504) (lf 9002983962463372509196) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 4630814725) (lf 8389566573) (lf 7674593214670058078230) (lf 4630814725)) (node (lf 1315079681447600132) (lf 98967589650476) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 17114341567) (lf 8855355985369596788782) (lf 17114341567) (lf 17114341567)) (node (lf 6510338079) (lf 1098969578946330662) (lf 6510338079) (lf 6510338079))) (node (node (lf 95118293049483) (lf 3195157) (lf 7305703376888051138596) (lf 95118293049483)) (node (lf 1433647) (lf 6420178589958019465240) (lf 1433647) (lf 1433647)) (node (lf 630859) (lf 130852286586990) (lf 630859) (lf 630859)) (node (lf 7986864231) (lf 1130531063107223622) (lf 7986864231) (lf 7986864231))) (node (node (lf 7822122132367603810436) (lf 3547567) (lf 9002983986652628320312) (lf 7822122132367603810436)) (node (lf 29140480991253) (lf 139648446742556) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309215443) (lf 1098963530625744908) (lf 16309215443) (lf 16309215443)) (node (lf 8523735087) (lf 8781325793804024987656) (lf 8523735087) (lf 8523735087))) (node (node (lf 119309428007063) (lf 3416479) (lf 119309428007063) (lf 119309428007063)) (node (lf 11511056563710617616408) (lf 131953073193006) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6510288981) (lf 1130512368188047382) (lf 6510288981) (lf 6510288981)) (node (lf 7852679253) (lf 6789140487533087719438) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 4764803079) (lf 1148555360443678910) (lf 9076843001849941131286) (lf 4764803079)) (node (lf 10847144912193109417990) (lf 131953073193006) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 869299194305118384) (lf 8265096207105371308084) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 53332287299617) (lf 1062946279485440048) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 9961448981879698046982) (lf 3473695) (lf 9002902910864219226148) (lf 9961448981879698046982)) (node (lf 105015240155279) (lf 123155503644696) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912724082829) (lf 792718755695558664) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870068535266164902) (lf 1130534362313244752) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84023517546408279848181766) (lf 3440975) (lf 9076870049835984470086) (lf 84023517546408279848181766)) (node (lf 103915996881045) (lf 8855301932278463594524) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632852) (lf 891797947900542990) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946281) (lf 7674728314962298044424) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269899) (lf 100065759117336) (lf 1269899) (lf 1269899)) (node (lf 1564861) (lf 116561923440716) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 138001863180320) (lf 778333) (lf 778333)) (node (lf 8523800691) (lf 8560226076996030562318) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 13356032135) (lf 8389533793) (lf 936845484885409824) (lf 13356032135)) (node (lf 1417261) (lf 138550679928886) (lf 1417261) (lf 1417261)) (node (lf 15369543813) (lf 7896161332227578953792) (lf 15369543813) (lf 15369543813)) (node (lf 1990885) (lf 972878684984377400) (lf 1990885) (lf 1990885))) (node (node (lf 10134659219) (lf 3375405) (lf 7969786164642314584102) (lf 10134659219)) (node (lf 1450033) (lf 7084360455804573614104) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898083468) (lf 1071941932593037320) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930637) (lf 1130533264412213352) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 6715326495144419672198) (lf 3277145) (lf 9076870068527682142312) (lf 6715326495144419672198)) (node (lf 93696104730989123407855638) (lf 7084324430306089467934) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 85222083526676) (lf 1761367) (lf 1761367)) (node (lf 7584161873) (lf 882782497342226444) (lf 7584161873) (lf 7584161873))) (node (node (lf 8117414155484147122316) (lf 112160655638556) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548349) (lf 139654889193596) (lf 1548349) (lf 1548349)) (node (lf 2056415) (lf 792723704772952100) (lf 2056415) (lf 2056415)) (node (lf 1144050110474928310) (lf 1062930883167911956) (lf 1144050110474928310) (lf 1144050110474928310))))) (node (node (node (node (lf 1204359) (lf 729145) (lf 9076897043945958047764) (lf 1204359)) (node (lf 35736342749209) (lf 1425454) (lf 35736342749209) (lf 35736342749209)) (node (lf 1564735) (lf 7084369475098456277038) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 891803996086911014) (lf 16980386013) (lf 16980386013))) (node (node (lf 11476787339) (lf 3227913) (lf 1071975465952673824) (lf 11476787339)) (node (lf 130304007577765) (lf 138553498501216) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564237449) (lf 9372081008709192351820) (lf 14564237449) (lf 14564237449)) (node (lf 16443613413) (lf 1130533261996294212) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108257235091) (lf 3424567) (lf 8781695110963702595632) (lf 117108257235091)) (node (lf 1466419) (lf 9298239960631389061144) (lf 1466419) (lf 1466419)) (node (lf 1513271053890756684) (lf 891797947766325260) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 9298240007368016167116) (lf 1108019659154571380) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 48932092846101) (lf 3342697) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653868811560468630) (lf 8855401012569777553438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 1071941933398343700) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1085497268139327664) (lf 6051198666989325418510) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 13221568645) (lf 1139548161054703836) (lf 7231952421693516349462) (lf 13221568645)) (node (lf 125906229502117) (lf 116559775957036) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 8265105211006091182126) (lf 12819226783) (lf 12819226783)) (node (lf 1040479) (lf 828759098861748272) (lf 1040479) (lf 1040479))) (node (node (lf 112711552835717) (lf 3375385) (lf 7674674287159932289060) (lf 112711552835717)) (node (lf 61026184060943) (lf 7822131139562495524888) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679437) (lf 1130480481410842632) (lf 1679437) (lf 1679437)) (node (lf 7986798631) (lf 1130534361642156102) (lf 7986798631) (lf 7986798631))) (node (node (lf 7822230220957885309060) (lf 3260741) (lf 9076843020541638803512) (lf 7822230220957885309060)) (node (lf 64325255864341) (lf 7084333436405832597532) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972369477) (lf 698139315632504846) (lf 48933972369477) (lf 48933972369477)) (node (lf 140203907735783) (lf 1062924286098145288) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 119309428007049) (lf 3408255) (lf 119309428007049) (lf 119309428007049)) (node (lf 864792845495992472) (lf 105565196386356) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12691792317210438565912) (lf 1130531059885998102) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 68727329169461) (lf 7969732108252646506510) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 2617434119) (lf 1040509) (lf 891802890870751264) (lf 2617434119)) (node (lf 126455515504774) (lf 105565196386356) (lf 126455515504774) (lf 126455515504774)) (node (lf 106115624272048) (lf 9372080995515052818484) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025179345) (lf 1098975076504469552) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 86871016292486) (lf 3326241) (lf 8707800041680603316260) (lf 86871016292486)) (node (lf 131403384971431) (lf 7084324427007554584600) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510062301381) (lf 882790748243132424) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175145189) (lf 1130538760359821392) (lf 16175145189) (lf 16175145189))) (node (node (lf 87421443301511) (lf 3244369) (lf 8781695128555888640080) (lf 87421443301511)) (node (lf 9002857885867424759956) (lf 7896161312436369653788) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771141) (lf 972862741193359374) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584211049) (lf 8781623031379431981064) (lf 7584211049) (lf 7584211049))) (node (node (lf 51129505521677) (lf 117657945423896) (lf 51129505521677) (lf 51129505521677)) (node (lf 2056381) (lf 138552156323916) (lf 2056381) (lf 2056381)) (node (lf 778315) (lf 118757658394656) (lf 778315) (lf 778315)) (node (lf 69826975260727) (lf 8781695092272004923406) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1188963496369373188) (lf 925761) (lf 1071953475719790624) (lf 1188963496369373188)) (node (lf 33538393350181) (lf 123158187999296) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430036103) (lf 8855401031261475225664) (lf 14430036103) (lf 14430036103)) (node (lf 133056612319460) (lf 1062950677531951160) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 14161207443) (lf 3440943) (lf 8781623047872106397734) (lf 14161207443)) (node (lf 62126769446957) (lf 9371765728147973521432) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449747527) (lf 1107970729612066824) (lf 7449747527) (lf 7449747527)) (node (lf 110016382146554406048989228) (lf 1130537662458789992) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7896026205551489900678) (lf 3473755) (lf 9076897093423981297774) (lf 7896026205551489900678)) (node (lf 105015777091751) (lf 9297942726354516951070) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254295) (lf 792718756500865044) (lf 65426915254295) (lf 65426915254295)) (node (lf 111225344864161882050265136) (lf 7305649320498383061004) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 34636696838159) (lf 138548935098396) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094074925) (lf 7084369473998944649260) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 891802896575283236) (lf 2056395) (lf 2056395)) (node (lf 7986913369) (lf 7305649324896429572116) (lf 7986913369) (lf 7986913369))))) (node (node (node (node (lf 872488965) (lf 1040507) (lf 891795194289324054) (lf 872488965)) (node (lf 53328528777241) (lf 1671244) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228309023) (lf 9371765740242601426990) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 972868789379727398) (lf 14832803997) (lf 14832803997))) (node (node (lf 24740957888523) (lf 3457291) (lf 1108015258624950304) (lf 24740957888523)) (node (lf 130304812884133) (lf 139654889193596) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638077577) (lf 9372081013107238862932) (lf 15638077577) (lf 15638077577)) (node (lf 16443547813) (lf 1130537660042870852) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516339658901) (lf 3359035) (lf 9076870037741356564528) (lf 99516339658901)) (node (lf 12282405043) (lf 6420178592157042720796) (lf 12282405043) (lf 12282405043)) (node (lf 16175079633) (lf 972862741059141644) (lf 16175079633) (lf 16175079633)) (node (lf 9298226494919463764140) (lf 6789068426640514777096) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 48932092846089) (lf 3285391) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825655861) (lf 112161729380396) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 1130537656821645332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577896691) (lf 7969669057857863204878) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11074183301) (lf 9335178535360133824700) (lf 9002839852772854530070) (lf 11074183301)) (node (lf 125355869642884) (lf 139649520484396) (lf 125355869642884) (lf 125355869642884)) (node (lf 1581121) (lf 9298239972726016966702) (lf 1581121) (lf 1581121)) (node (lf 17114603743) (lf 891809493645049904) (lf 17114603743) (lf 17114603743))) (node (node (lf 918828891447050372) (lf 3391773) (lf 7969876235535350530084) (lf 918828891447050372)) (node (lf 61026049777679) (lf 9297870665461944008728) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132727140421) (lf 1130484879457419272) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638257863) (lf 1130538759688732742) (lf 15638257863) (lf 15638257863))) (node (node (lf 47832447000599) (lf 3211591) (lf 9076897063737167347768) (lf 47832447000599)) (node (lf 101716973740181) (lf 7084360458003596869660) (lf 101716973740181) (lf 101716973740181)) (node (lf 51133264076869) (lf 137998239006734) (lf 51133264076869) (lf 51133264076869)) (node (lf 140203773452463) (lf 7674593206973476683784) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 972878684850651272) (lf 3539327) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105565532897432) (lf 117659958689846) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101272279) (lf 1107970730551590934) (lf 15101272279) (lf 15101272279)) (node (lf 139104664461493) (lf 9002749776382260445198) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 10134560903) (lf 1040497) (lf 792724797103849504) (lf 10134560903)) (node (lf 3154485291) (lf 131953475846196) (lf 3154485291) (lf 3154485291)) (node (lf 1459221260487196741) (lf 9371810780636921724982) (lf 1459221260487196741) (lf 1459221260487196741)) (node (lf 123709958095056) (lf 882806692436803640) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 783713206178758790) (lf 3309861) (lf 8560262117887677497380) (lf 783713206178758790)) (node (lf 131403384938639) (lf 7084333434206809341976) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629957) (lf 936833943771676680) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 1130533263338471512) (lf 16040960235) (lf 16040960235))) (node (node (lf 118207768879239) (lf 3490133) (lf 9003056061838852423768) (lf 118207768879239)) (node (lf 1499191) (lf 9372026939125384740892) (lf 1499191) (lf 1499191)) (node (lf 134705007206549) (lf 1130533258372415502) (lf 134705007206549) (lf 134705007206549)) (node (lf 7584210993) (lf 9076870015751124008968) (lf 7584210993) (lf 7584210993))) (node (node (lf 85837127663781805736280076) (lf 139648178307096) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2056383) (lf 138552693194836) (lf 2056383) (lf 2056383)) (node (lf 104576584825608356753915930) (lf 130852286480416) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310421687) (lf 9076897040647423164430) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 145137145552900) (lf 3162371) (lf 1071957873766367264) (lf 145137145552900)) (node (lf 33538124849165) (lf 116561923440716) (lf 33538124849165) (lf 33538124849165)) (node (lf 15637995717) (lf 9298239982621621616704) (lf 15637995717) (lf 15637995717)) (node (lf 7047258181) (lf 1130537659237564472) (lf 7047258181) (lf 7047258181))) (node (node (lf 46731190509587) (lf 3178801) (lf 7969822198936891752496) (lf 46731190509587)) (node (lf 1369155863667154990) (lf 8855301930079440338968) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 7449698375) (lf 1130484879725854732) (lf 7449698375) (lf 7449698375)) (node (lf 132507057873069) (lf 1130534364192292972) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13745439023113) (lf 3375457) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669479) (lf 7084369466302363254814) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 882790749048438804) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192074449) (lf 7231952416195958210572) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 86441664369572614550798350) (lf 95668115193886) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8389107741) (lf 7822338316140471222316) (lf 8389107741) (lf 8389107741)) (node (lf 6510321749) (lf 1130517866685792292) (lf 6510321749) (lf 6510321749)) (node (lf 974905) (lf 8707691946493453205524) (lf 974905) (lf 974905)))))))
set_option maxRecDepth 524288 in
private def p44087 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bb60078170a5d7092c974d28500f54b9e356805704994b960a688e991d20d764cf88b486b30d741e88358a5c7184c970c63d0cb5470603791c097d32fa4439886717dd2fa65f4885d17d54b7e2f385e1086a214296ec031010a005405f52db82ee3fac0ca907a82ef064c0cf8fec82e705dc00b8172a5b300ec11d52d781de04b23e5c5c50cb51f1e3e5866f0f8d1c8600c80b123191c76390866d0e394b5630b851f0cbd4b4e1eb83cf10a54b4628c861509dd23ce4d288f2a59f1ecc3da8c72a59b097c16052cb8d42090a2a9c5530bf54b2604880baa58f0f541e7864104194b16219843704b53e2e218838c9f1303bc0b84f839f163e0c7c48f84a58710b422952c19252265a7c8c699235d3e2e7c88f8f101e3e2a7c8c81910223e427c4c80d1f114afe013828304614af60778132a5771b7c38f52b98122036295bc09101a94ad604880bea567219458147ef8f3e1f223f5c7eb0ce61fba958c42d08a9466e0e5919b0bf5082e323820aa55f1b2c12d522588564892956c0d904ca024415552ab8c26185423846639602215c58146618cc6178433049bf937e249e1e6892f124d4aa61b789b9122f26a448b52a78faa1f4457b411b8d4247cc08d8470a54b0a94156826501794a8e1c08596a54307240f6529f8c82196a94ec09101794a6e0e781c901794a6629587a8a20f024406b5101a20e440294bc26500354a561b3824ca52710ac2275291855e1d1289fd13f101e2034898513fa27e20648b4527f804649fa947c05b08e94a3618f83eca2571fe43fb912aa5170f541f382a2a5131b1c33b50f1809a013c8785287849a4a163a38892a5071b1c0308256a5034a0453087b114b54a063d987b5151949fe026927d846249ee03c88db91b649e64d688949207269c48152778da6092c93ac747131d49ce4d588fea4db49749368078a4e301e4937c93d24db26ac449526b93c608544fd52699da6499e3fa8ed6a4cb098c17152638f62367a4aec9a912b9498653c89f50426283a92fc67710521e942fd525d91c624f412687d508e9496e35d86d8a4b3144c5675257935624f292ac5e90bf2139a929c1d313c549464e383ad14393f8e0c6818303323f8a927c9c504262742926c1f313f5492e4eb89cf028e2712921c829248549261a083eca48f19fc231524585160fb2921c7a10bf549061998681005608ca91fc7c1107548f6077812ea47748b421d843701b90316323843b10a503060608011018905662198158a473186c23384e6a46f209c32187e510a148d6427837f05d548ce0e2841f027607f2918c1c5084603340ff522f8f7a1ee433b522d8396082a915c827085e18fc42886c3080e185c41e92298dbe486a913c63f24454896131830305d1488e413842f10a548862bf921f9112233290ec6211079486e412883b107a1e7c34b8676826f0c1c3c741318262004c09b52198016001426180a8a42f00d490ac69f08b30d2c120445788b20f3c22b5213912a221600688851105468e37284b4a22701b488951198606468a45dc9a91175444e2c991d4a203442c88088052231441e88390ff1006444a883c8191002441a908c43910a9483e3408230a41b0df412c520b886a213a904c55b0b99481e3c180dca40b1b0412b52038d221b62900c6c923ff1e7c1c087eca3fb0c9c1f651fb863e0e3a8fcc041026547de0208561026547d6077817490ab209c42a491b933e246a8f9c043003547c629485faa3df26b445751ed9aca35842fd51eb92fa24e28f4c9ad11b5479e3cf87eca3cb0cac1dd48e181e20fb2443c03f06a204ca164c88711c10b0e16482c307d925be4cf896ea3c71b1436682e4a3c346cc6a348c984b21b0436684a8825304a446448cf9116233a8efc69b0e3547763658258a3b703bc0b751d98a32196a462c6191189475e20781ea825326d44bf41238252046c00d4117822e048c00d41eb8c3e07aa8eac6c908f1474e3668478a37707248dd51d18d9a096a8e7c40508a9473630a851909cd1dde40a8776a39724d4451c9a7114547262038454a37307248dc494b936a252a458c99f116126664d3899892231e7c3e1488f911e24428e3c617081a4716412883ca38726b449951c18d9a09628dfc999134e24d24a8c8bf1301222e445895092d3261c4b448899112259a8dec969130e24628d8c1c9236146ee31191b9880a07b28dbc93912fa237a05cc6230171242e48589a9118146c631291b0909f209c42751b5926626b44c851b38396073c06b51b1882607b28d7c6df0e3146b6444891706dd46ae13182e4a35319cc33a8740a34f19ac3368740911b22344d851a58d861fa24d1c88b1345468e201844ea3430f84176519f816a07b28cec263055124b649688bf935e22fa8cdc0f7041524264d78908a3330c6419d51978f3e1f1a8cac5a50a4a153a8c9c5250afd464618f918f84c610241f649638816047c8bc48919122258c2bf518d83da07a42058132a3170c641b74989824a06fa0acc1cb02b2082a3a4c8d90e8f26ac47140dd8e8e19c43a440db81b6005406e48fd911e23f2440c881131219a28c4c2c1137623e64d288f8a30f03bc00d5185839608328c1c92b230326d4464517f937a23464c388d0936726d44d9517d8802113a8bdc409054902e60e480b9118b103c0f6488d911a23120f5c1c9024207aa8bcc1c903d5) (q (ReplayFast.packedGroup 6 0x62c02593a6a75b062c35a9392a7570ee41df817b00ee007401092ff1ff213840928470a75326b44c58668a48b1c5c38d883524894e9e01293a5a61a4e8e93c8076a7434d4485b539fa632434a9cec561069a1f229c9c04f0aea11d449e89431356267c44988b527254e6e3f990dca733024c00d53979ff24e560c69058a68719bc3cc86d90cd21e049a1539380ee00140a6538b8032030a3ecd0d527161f629c8c6df21b14e2e24490d327164dda9bfd37f0d7e4e3e34786d8a71b013494ac6b7252901fe36f871a80fb01f4000807ea7171224869938b215201349b88895135a24cc40b937b216d4e2e35f935d271342dc9c3c37f04b14e160128464a6ff1de43c3937f21b14e0e36f8744a703069c8fa491d8ef21aec3a247d9a1aa24743ec537d833e01f444e8929128e096499f90dd0d1e0e2c816857508ea1ac486c877924b54d963a6935aa6b31e1c22190b0923b4314347891d216e4d648549365003a009401092ff26ae42f47fc90d309c211c42b0934ca6cb1ae4027936504960abc03c8895113a224c4d689291356262c4a3925d21ba1af49a486750f3219a439690d90ef21d129b2c04f11da238c49489ab128e224c23a807d00f216b49b0d35721a54d6602786c1241a40b412c837f21ba4be43fe893d21a626ac4499358923b013c40b90d326ae01e444e889b112624a44be89ab128e23ac48e90a90d72497486e86bd26ca4d2248ec04f102e434c9ab8079113625f448e889d1252251c44a89ad12661b049b0835f04b14d8634786c10db21b049ab804f0ef21e1c86c90b10d621ffc405847521ba436c2b793610f3e06249bcc7ed071640b23ecd0d521ae1f6424490d326f242a4026935d216e4dc444a89ad12664df423f90bd004a1194231930d0a864da429a84cb21b63fe486e8f79069a0db401c902d034e4af29bfc2b521614dc603c802526e14df60268895113626b44be893311d6093435b90dd26f711fc85e9369804a1194986854326d2436c1a68ff8a6f3122486986bf26ba42dc12c837f26ef1ff486e5375917e232a9b9c26b07d94dc623f90bca4f349e4499536f804a4c329b4c02508ca4c3429a90db0d221fba9aec48926a3205c869533d83e641623ecd0d721aa4314027935126ae01e444e889b125225f44a388eb0fb20d7c9a290a9267a42dc1bf837d21ba4be4816533d809e43549ab8079113a24a44a3935d205a4be40c4889b12fa23ac3ec835f268a42a448e8895135a24cc86e90d50d820d7c12b9369267a0b2c9b6d0d90a123ed29b4d0b126c3202c22190db075e1a443cf832b0f9214d42ab9360a6bb013c9ab8079113625f447587d906be4d14854935d0ffe43729b3c2ff26bf1d3436c53458d7209323ecc04f26ae01e444d897d11d622744948947112a26b444187d9205a4be486e935f21521ae49a2824d08ea092c85881450ade0abc15982b5001a1fac7da90d9010e2124423922d01bd1f6644989ab26ce42dc0d793690fb242a49b5c6c124194da644d897d11d64d742c790a902ea1ae49a28019049642c415782b301b23ed29b3d36721ba1ad492e935f21514d9e35e858f0fda4d963cf880b21b54d8e29a855926c3119485e535f8d8209629aec6c1071609629adc44305fd1f6686e86b91bfe225444e889b135a24a44be898b128e23ac23a824d049615bc3ec82af02e619a436d86dd21b21aec3a5843b0c8e21429acc07926af00949aac49521794a1e0c48365250e01f29a9c19920b14d46862804f21a6205c85b935121521b049068259205a0dfc0c590dd00fa49bc99f5351a1a643149a8931aa68b1af435c8895113a226c9a289ad125225f43c0898b128e23ac86c93490dba1e6433453518d7a013c98c807d113a226c494897d128e23ac9a4934f8f3e4d3640490daa6970acc12553498d72093423a835f0ade1fb29a3c2af01bd4d1635c8895113a226c4d6892912fa262c4a388eb08ea092c2b782af26894c6e86290d3009e437499f893d1356224c98d53458fda19d43cc87450cd24d0e36e90d8a643416415790d3009e031c28480cd21b24c7c4248661264219445065341807248f299fc6b50ae611d299ec2cd24094cee81688e3127a4b9c125930308ea0d7c15790dd0ade036c3f593398876191c91653378ab204ba99ac29905120fb2999d1c3127d4cc640390daa65f003c00b932d8ab60d3409948e9830a0d940a488e904994cae3fd90dca6531fac3f686c3244d4c9e4be88eaa64b05ec0db81b121a63fe42ba80e325f94c8e14d84e1017d4c8635c8fb51bfa4164106819b0c8e01f444e889b125225f44a388eb08ea092c2848573055e436486e931f8d861fc42c4c6750e9516162c485850bf54bc628490d8800701ac854806d218a1ae40328fb50006000415992f1049607c44768929128e11d42b7857302e64c761c090dca63701f498cc19b20b14c5e14c931583c64b22989c2b504954c463568668a61f19d43e1530d8d121504232459d8fd21cf433b459b8b3617ac2ce530b8f3e1a7433b53098a861192983c0491f694bee97c92fb02994c160c19058a6070db497353019032203485b834d21b54bfe011801f1ef14bf623a814b25f70d744a152f98d6a15f423a52f780f60e564be889a87270e4c1ec8394a5eb00c495a52f3855e0372978c2b30496033c47389a711514bbe009800f02dd) (ReplayFast.packedGroup 6 0xd1c1f6850921b21aec3c082c70dce1d12471c7810625000e0328fb5008e4d2c47189ab112601e49ab800321a525061de834d269922ce79e902d260a22a62ce89c691071e7c3f3459d82f6431419f90a90d723cf41c480470b3a06bc0ae81a721a63fe40108077113a24a44a3847512824d322cec17b218a0cfc85486b91e7a0e24023902d00e21674869857508ea24f44d5896d20b206e49bb90d30ca216dc404853521b61a441a687ee8b3b05ec9ab8077036a3fe49ab902d02f61ae444a889d1136224c4d6892912fa26ac499894711d622cc97c847521ba15bc35e859d06be479c86d849527be42f22cec0e30d72093c0a482af03e2036a19fcf3d0712011c03580670b3a01ac81688a921a6019c7da83890d8243140238575031637fc6fe88831ff24c841de83bf04aa0cfc1a3842b07da0b5c978532186be0dfc9d690dc915301ac816930507124d5c0338fb500d640b436090c5008e37fc6fe8077113a24a44a392f90a12437486c837f077a0efc12a840108560b5c1f6833f06463fe43f6856f11051676862902d1e7a3ed499090d302f61b049d7905926920d7c12a82af11521ad435890dd21b24d3c2ce5349a05a3ed482c81f31bfa4eb486e837f04aa280c21b820691070084071888300ed4c860bd86c126ae06d47fc80e300ee220c2b7857d21ba14241bf90d90fda1fac12a866f0e761b621c4d3cd218a3cf41c493a1216e011c990806b00ca42a47da935726a61ae49a45321a6ae42dc023902d27b24c8485453d983124f62990d0b7205a06249ab8047001e005c0338fb520b207cc03b8895112e4c844d689a7126623549ac812f03a2111411253918d1e4d8e36f87790e354d669aa9362a6433fe407180671f6a1b0485b8047112a22744d68929126622bc4a392f921ba125485e88830ade4f6c29a8465021e0cdc33c868521b6435c3cf8509272219da441c893135622cc44a89ad1106052c064800c87134314023838900d601940af815d215242dc79e8fb526b2434c9a190dd0d7205ec03e889b12fa23ac990824aa6b31ae40bd935726934bac03d82af05660afc44e889b21624364494897d26b21aec3c0894711d643749a493d78cea1d121c4d0c5037a42dc81680471e7a4f5c85480671f6a41640f9817b26ae01dc44e8929128e4be486e86c11bfa4f841c48255059a4bc21c4c0670712081c4fd53e1a05a3ed482c81f31bfa42c422089fb143a10b410353db9ff24f6c86d93df8d124f762a58464a7b71a443cf87c90f861fb418f840d06a54f6603d928525f54ebe3498691217a4ebc86d53d78d724a1a97dc36526891f663ec8f3d21aa123497d456d806602122b4c5690bc615b29a1c05b26854bee3ec8f3d21aa4bec0bd84a121a602140198ff9032241629eac6410cbd4c767fc817d20b14bee86a87d91e7a4f3486284a10932434c85e92fb0356021400980331ff2150c4ea931d13ae14a42b2861d0c26277443589d8a63b15bc2b9931d02e94bee86987d91e7a431481680590aea4bec35c8475127e26b44998883115e4f54042801d006600c47fc8f7901c6150c006810b014211829eac57500b211d449e89ab12da24fc4d688af03624c947fc905901c600b42a1810b042a16da97dd0c521a640b42ba805921aa1f6479e90a927aa1b0412c81b106be0dfc7fc90dd01c64bea9ead0c521a640b42ba90d521521b0412c837f0b362b324a0c56f0ae6437435e91e6915301542ba81f308ea4bf44a0800b134e22a406753d38c3e07a29e8c66d0e894f3e35e86d8a79b12849d053cb84960bfc939d27311c54f26016854301c611940a693c792624f164d588b2a78719949e0c36504994d562ac855b26aa42f29dfc58f070205ca9dec34d0ab61f229ddc341058a0fb29dcc347067e0fb29a1d33f11fe4a521bdc6dd0ded0dd61ba837b26691cc63a6878121b21acc15f86dd2686093c398835f10821fa29dbc7a707d94ed62b787eaa763038c0a653ab8072461a9c4c2cb24094dfe1b983eca6fb0abc06c532786da4be49a288ffa64e25123ecd0d511fe1f629bcc2c505164dc604b826ca6c3069c1de5359809a0d9c12688e31356224c03e8079033e4d829aac68921b54d46937807ca633013c99f48ffa63223fc244937721a54c6e3d183eca633199498c88ff263642a40269371113625f4475937f04954c6e47f86bf27124d7447f4385870a0e241f648ff8cca431402793b1218a23fc98d804f263219e49ab807926a242a49da90b10f0e1b629a8d0dd009e4d5c03c889d1252251c97c902d241a1ffc85b48ffa18a013c98c86790cca4d54869935921524d4485b937d26f242f436c874d0ef21e1c86c90b1056a4ed412593ab11c610fc4d588ff05fd4ed6332889b12fa23ac12582af056a43649c9c77927054de602780250d1201e49bc90daa6fb0d7c1c0902d03164e4a9a8d35526a14d669c490d3218a013c9be5355809e4c649ab8079113a226c494897d128e23ac482935921524d243cf90db0d124d529acd3890cf21b6412b874d0f0e4d6415782ff21614ece22183aea633435c34290bd08fe1994862804f26324ec636086bd2152437498d935724d94c6602790d70d0a42f434190db092a434c98c889d1252251c99f90dd26f31e7c9bc5319a63201f29bcc665113a226c494897d128e23ac23a93490ade15d49bc90a8a75f))) (q (ReplayFast.packedGroup 6 0x226c08589ad12fa42a449988eb0d5a09341af93811ff2008497f806d27023fe400186c923ce11f486d90bd0cfa4f72392cf3d0e4a4c149ac47259092000c44a889d113626b4494897d1316265c475810b21521ab4981824b25ce43741af86c923ce1fb486d87990cfa1b4c97890d90e4a4c42085c89d1252265c9928849021642c4001806f0d9a470412b847d06fe0b3485e90dd21b219fc354935d8eae1b4a9acc07d1e7922d635693c09093000c42488b526af163c99548b5a05a3cf486288490ade4c1445a53518dc64de245ac0030d563cf4027935108e9212697f932510920e049789325116a0e043f58647087637fc4294fb5a7024e5a424c10b216243149929357215240b479e9305205a3ed49928f3d009e000c03d80250042212485e4fb59e7a013c00186ab113625f447592e704960d7c97887eb055e37fc86c82bf1f6a031406d52f180061b0c9785357a18a0dfc365825904aa019c166936ca6ab1b0c9c153258006205485b410b82164c1e40980028713012c92e8389133d49760109059832a01ea105c57508e9042e08590d326aa3cf408590591ff2497485b8021272a042c79e935325fe01ec364820b21520dfc8e0525da1a6000c92e8193264a40b403e935921ba1b249ab8dfd260d4d664018002a6af1b2410590a907164702992c003264a064c010804b00f61b2410590a900de11e24d4c5df12cf259c4d48974a0b3042c869905926ab000c9a6c58b265541668699059216e06d40858f3d269a4c14816806d01de05d41c092fe8417000c356889b12fa23ac6fe820aa6a7013402590a9205a4d3e1be91c0a69b434c82c90b7036a271a86bc6ad2695416686b8f3d20b206644e353498072006a99ec0950bf5435e08590d31e7a000c17781a9205a4f8486b8dfd24bb162c99250d780961a943669287215137f60348478841b19fc353875b0da5042e08590d284174d2c7da410b9e7a431402780030d56435c08590a9115e42dc105856f08ea251449e935112fa26ac4758893268a0d7c1de9305205a163c86e87f521b60d347fc802100f1082e45790b7021642a486290d71e7a082c816925d272e082c81688af216e431486b80030da237f407784a70ab20104099834d21b608343fa90dc841b0e0445a83bf02ea10b4032820ca677009403c525d80fa013c00186ab05de226c449897d135623ac92e9345269643741af8fb5116a0ef41df82032663100422a420b915e42dc08590a9218a435c79e80030da2129c9828003009e4c9c86e820b10933fe4998879f0d3a4e72105c003159a013c99390dd02721aac6fe802100f6226c4be88eb268a092c1af8147056a1fac55590d91092082a085d0c521ae3cf402780030d5622bc85b810b0ade11d44a2897d120a4cec816806b06fa09641df82530d8e10fc15790d90eb60bfa99dc003218a1aac79e804f021615bc23a930526a1134e3659386821722bc85b90c51e7a000c36884d3205a042c25344d39e7a4c1445790b7218a435c79e804f00061b449a892f9094e4374365837f077a0efc3f591e70fda100486d866f0f4e1e941ad867d09a5435e79e804f00061aac0bd935121ae227444d8893125225f44d5899711d64cf4854934b1f6a22bc85b81af26754cf600186ab08ea15bc45790b7035e40b42be90dd0d960dfc7bc91e70da619f486d53259006437286bc17b00f93de63b88002915f2054001410b82160df40d7806b2649042e02780030d560df40d7806b26a211d42b7817502e6006400980e101de03d40f88ff9004201ec44a889d112e26b449489a7115e265c46a90590216173432484470451042e0018dff1bfa14d42ab84670216043c86d81d103a60cac33e8f7907761b4c061842d0ece100c86b829107d94c960ba80ef272d4bfe86e92738ff6000a269c0030d564d4423a856f1bfe37f40da927300821734238863f255617ec26984d125fe435c03d87672583227496086d2a6434b0444e52f1a3ce4cc2972c7670da549ce29a855926aa42f486ac025274611924cfc0e3030205324cec89b05fa25f448245518aa217ea453c9ab114d25b613e868509960dea454c04f02fe038c4544941a4e60bf249cc0df123f0abc17e48b5835e4efa459c01901bd22a61b6857d25ca4d123ecc89300e9052631f865e8017002c0a44731936a247c1e64389916a267c44c41ed855e4d92001d0d50fb2000c0f680691f6a018c79e806d205a01bc85486bf008e12248698389216211fc85e937711521e1c86b868526d224e449989ad12fa23944ce898d0e6122a69d786d887131224869818b029e01f41b68895113643744d6897d126623ac9a5866526f507b69ae90b6829f0acc03e9285048d000e3ec804721aa43141c4800300be018402e902d21523ed435c81ed0942434c2ba84751286267c45a905903e6061c97e814f01c60d7c4a08ff88db710bc22a459d81c606041a3c543005a043a19fc497217907b699e9324800743543ec8f3d11524e7c86a87d907123cf419f90a9218a1ae42ce88b3000642c44548065008e003c00b80151bfa41640c68ff9265e436c0f683bf08964e6c106c58f02e61fac323820c83db3cf49ab86b91bfe37f41af837907020dcc86e879b068e0ec42268133025a0fb42aa935526b207b449c933512fa26344758669049e1b6c157826c868f3ed46ff8dfd0782) (q (ReplayFast.packedGroup 6 0x16849fac45b094643a603184fd21d211e440086c90d8a43b2861c4f9000542b640990aca18316849f984a32182018c40091d521854fce24092fb9026432290cc78124b507562a1846081d710d41f640e9811248fc97d8931126a03ac07488a71146033c90c82bb057207540eb8dfea5f7014c97d53f192ae145a9f7c9d9264e27129f6c05f1f114fae1b98174a7d3015c45a50e389fa11e436290e2a7cf3ebc40b8fb6a7cb000c9f284f9218d4f9600184f9102e42d29f1c6130ac94f8624b90baa7b716d42d489d6a7b31ab440990b3217e4b8e86b877325c54f4e7dc88151f5d4f3621d93c98c8e46129e1c747131e13e485d93bf8ede4a629dec35f23e94ebe0448053273613e485d8029275d43a627e84790d8a43a29d7d23f12621d1c006824d01c24eb61af8174a5f7022401492faa47f00a491f53a1a36a117a9cfc13f08e94b4e86e92d2a73b19fc4d7539b8d5a1ae48645395886e081a558c1f315614e2635c8059116a23943a391c3131e125c7d8802d253214449235377840e10cc21b8252a6d710148bc5369885a081a9acc4f9205607cc82b53578a864b129a9c6bd11054bee97d923ea68b19942315333a66611d2997c06124394cb64ab8934a657234c2ef53278c82082298ec81921694c1e863864f20ad433627e84f921994c06323820e9bf737dc6fd85faa5fb130c23152fb801a24c2972d1b525314b8e93a9298a5a7201c7df52c5a53219fc01689912386119286bc05321ad4afe356824aa53319fc36952738ee61d84874526d91fe434a922c78127a148fe2619246a46f03bc7c48175086648d63209184a46318640f4522b89f213dc7de521d859a48363638256a40342bc3b990c8a3bb1a5c92251d183024f228cfc6b724d9465e02c92fc91d31ab4474518d809a4baa895c435246926d60e4918c935f1ab49ac49ad8cf64b924d5c1cb2589046e021811a934f00c404249a580ba02124c6c1b52659261e02490d692db1d544b64985809a4d2a4bec057278525ee02d932692f3016c97d49778fea44aa0bbc19902ed25d6412923e92e748ac91341dd838607720ffc1c503fd24be311919e9063207441841df8386077a0f0c1c303c1076e0e181da8403071410041fd838a07f20fdc1c503f5211640f884481db24bc07648d3925e234a463c92f118d24864c3892090ff261c43f495f930e2612494c98712bd235e49488d6913b24a444e494592fa2512047c9a5011d25264d28948915b26bc456489f935e227a491c9b51245244e4da891292af269c4ab48d5934e2352450c9ad114100364d5800c8cd3263433445df92f6177a4b8c9750bbd24964bb85de924725c42ef492192f2177a456c9730bbd0f3649283cc9157248c1e6489f92420f32076c8ad01d921fe45580ec811f227c047400d90fe003288cc1c927a543760da932ea1b716e497150d380b64d12862c829253142f634392bea16f18fc96950b1904a4872854c639246140b621591189ef301ac90648c58392231207cc1cd01f11ea641487a8909b209c4264851904e2142429c82710a5079e0e481e683d307240f441ef839207ba374c82b0dd120ee412883a9073209441c4837904a20da104c1cb0411083e0e5820e840f072c103483f904a20fa4cbc06b23b9262e035936a9267019c9c4483d886a48da062c82701890cfe03791d080ab015402d8faa8007000c862833f00b64cac8544593877a10041df42ad82a6006a001c10b0006122c8694003855a000c40c8801101a42dc86e90db0b264802156c003107a42dc085902d055a0164862848b126522be03082cb04ad0ab641e8996854f0a9c1e982ac907b20f408588af21a640b402c848b218920f608588af107a434a457c10b115e4e1c9bb48afa05a42a4457898a9bff177c1e6936912f122be02b88ae932f22bc9d048ed805a3cf2457c10b107b122c19fc003272a22bc85b93571ef240b498e930721a60cfc8588f7902f622bc85b927321ba000c403883d0ab6436a41ec0031bfe201c86d879f069a4ef41e0919702621a5c226862510790cfe81690c500064cac854932721ba23b433c867d0cfe0cfc86d90bd21a615843cf93010f9123b686280031ef21aac4cb892911da4d1409f9352a657042c00188af216e4e1c9955191886246429b4c98712494a0e03092830d8e0b5c16e9368a72f0cac09953959026434a9c3c06109a54dee0f98aaaa6f324a4476536d8bc616529b4c259264b0dc41f6433f8216000c33f833e9ef3000c40993251ef2434a988c05d26213de608581b7138d265e00186ab132e3de29abc00326da042c0db800326ae4da29b6c38126554da6085936580be24f29acc2b50eb649da9a9c475128a25f44ca934d8ee21b4a49ec17500260212499c81921a5151e0168991131e26b44d58933127a118c23284750a8e14ec31884af12cf177c4b3857ea6230214982c01101b147761c591dca58b4b141034f799ef21b4a97fc37f077d4bc61bf90d98d9609527fcc25904ae0dc416147218c461c827dac98112b726bc4ad4f3d8cfe4c22496c92d0891042e085898ba60e434a44dc6cb06fe479a424c06d23a51c9616592b88abb01bc8e945538aba154a085c00302164d34424410b90923cf4992935300064cac08588490e4a40b403693251e7a0e047da935882172124392902d00da4c9479e8003112a) (ReplayFast.packedGroup 6 0x2efa7d7c02d0a86118423284b70d1a4bd414a90ea8aab3ebc8b285551f66429624e91589f5f15547d78fc19f6645627d7cfaf090e45327d7c9a50d563f0492b80e920a206ac7d74ff7933e24c27dcc815227522be40791748aab3fdc8ac8fb9012200c402e90a521d61a044579143092e12048b2914d0d561b4c4c79257133e03a487d90510596155412948afa14a43ac02e8ff722b23ee47dd902b21f61a9445750a580ba00c47fb915901220a5405f823f0cd611a445791431f7643ea82bc11f0816188c8bc502b805e1a043698991238647a42318231096e09bc97a4ff7812201740188487092612748a6914322ca3f044cf872521f53f0602e893111da404c04288191f7f06c489d4fbd8eae45ca7dcc05d1f713eee3568fb11f6602440428fbb25323ee63b98fb922393eee4c8898f23861d1c4cf914d0916459447690130362069489d93e920a13ee63ac91731f6f0b4c95c4fb38a1a116c7ca84e989d2130c50f4fb180623e543b785509eef45947bb8faf903244ea7d5c02f08ca08cc29a93969eef3f648b291591f56427c0d5864f1eee41427d6c6ad25c53eae8a1916522b2269c84f8f9509d2193c261866117a53e8e40691749f3b11f4241914322b21d6494c4f97912a224c8f48747046608c4125824d07ee0cbc12f841d113e37d648a836e89df013492e44e989d217942774acd8e8e267c86980192759075601681d4933f1ae402d874726fa092a4cbc70f0f21250e16f86c704b524f616f920c8aab006c0b180d48aa34b9491f435d8aaa1542124c535065604c2074c059041501561248055000603a47d98df5127a3e7402c89971f6e15d456693871f824be44a1835d24560184363825906be267c2b68f96959b09249f3899780aa09242508fb9132e3ebc9c387fb1f81265e12484a1102a3ee249ec249000601540748fb31bea2b347db84a11f72265c7e0806110063ebc1be893c959b3e8c4cb8fc10ae6018491586c704b20df47d7819d159937d61248df51f6e12840db93d29beb09246fa8f9d1f4603a47d980030b42193c2ba866115213e261d9844e9beb092402a81ad0356265c7db8faf100a3f02645c3ed05230a443718ace986f0c9c8624b0f84d619da124c00309f209224a9c56108e123a633887168493015412488e912a62c3c9c387fb21a12c3e40a90b495cb1b9c567c09304d9254e02a848b102a42e49c387fb21cd092602a824901d243242d08817216a262c86748e991d2432425090c691d3122c24690de84931b442d080e927e6128a074c05500c2474a02ac8e91f56000c07482491f6601544a98fb704923ecc7d684a11f721dcc24b8fb10d724a644c792570e8e092c157824d06be11d433f89af1f7a3efc40a87d51f5e3f041df85930db64c7a4aac5b50b522c3a4a9c00311d23eac0748fad04923ecc56786b900aa3e8c327922b10263ee424c8fb121823eec26086850a2e25544a991c324ae117c2d28474959f1dcc3b687611f723eec8608fbc84933eb4245848d00c612047db8fb91f621ab43b992991322263c8e1874711da3e5c23c86c90d8a3f047de9303056a3e7412481a5277923a686188e895771a14044802904fa02ac8e5846291d323a485390ab091a42b2474c8e901d2000c6fa84a1091a4c1c82b90c7215e0acc567902b030e07cc3308aba959f03a44748df50942123456790af0566431c82b8003260e126402f8ae50b5a06447fb8033191648dc7c480ef186e10dc8524ae5a176431c0019307219a430486584c10eda1a1428b89552386117c2d28543161a48dc7fb4abb95764e5457250a5a7320b8a567d0c720ae000c98390b5033a19845674df9a34e496a6fac0e9000637d485f845b1bf24324857920127364a6493a90d69bf3122c9ec90de9beb4bec874800291d3000c4748df9000613e447490a7215612049fb90a491d3000c6fa81b7035623a424684f9219f000c81593071eee415a860c6bb0d1e1de436c4f77a49a4c9c51248e9800613e44744df581d237d4250848d27c93d86347925a9beb000c27c8053000637d485f93f508b6122c857939b21924f0c9a54df5800643a46fa40e981d23eac0018fa31eee3edc250848b092e3ee47d98fb11f7e3d844d3805f1f3a4fbc7d790c125a63e5a860c17d138d3d867d18f61247e130c49a89570ede194c28b4fbf835a06cc0db8f9d1f2e4e247d74f7781d2000c7bb8fb310263ee4915878124b61a444048fbe9eef12340318fb9100247547e04df9891a13e485340e9800613e46fc80e89917000c85d8f7709863e2491b938106f20e048c290d10bc217b432384e719221f446454df9891a12848638003219a1e0492d86911012433a6fad31d219103a600184f901d113ce260924681d34ebc8608003217e42ac47490e3091643246fa8df920ae40ac0f984f309f603a47bb8031134e005c9f08ff727de4d6485a53ef830a271a9f0d02b20ae05f432993ee81d307cc02980e8a6b3263440390cea1c7431c03190e291d34ebc001805327c2122c0d981b72192415c8158ff726b242d407188e8a7c3020486093e100054ebe860800300be4fe44d384f9275e42ae853848b21554ebe85f845b27f2017c9f0848b21924ebc7bb53e1a1c6431a85fd0bf09164f8285fd0c7090242fa9fcc1ad03564fd686f88152171430600185a121864fd486053f78006)))) (q (q (ReplayFast.packedGroup 6 0x69c08f93c320a208eca01485995a22b4c42c8ad4a80b022c9d6878b062a271c9e1c52d1eba0a5487580230116126c8b281a727864142464c08b093645949d6852d1eba271c0d3905111920a54a01d0eb00464f0aa00d0fb27cf1acc12553c38a5a3d74025808b275a45cc242914d0d6201ec93780e891931e2c24d93f5061e4b2405d80c108960ecc00a809309b6232417653ad8a5a3d7424d9349a2ca066c84f531d8a5a3d7498bc199213d022e8ac808b22764c5c87d931d102e459298ec9331fb245cc284848922994c5e8b9931722e61acc84f913b0a5a3d740cc89c7012214b47ae804d22764a1c03e9051112601943a3899f04964534157848901aa06fc0a9934881174564045844b089a213c84f86531456289442b8a29214b185c8e2408ba2b245cc7858f0701160a6498e90fb0d8224cc852531d8a5a3d748ac808b052a43ac011826f22e6013435980790a5a3d740268023112a224c8f48747045e093419593e68117022c9d693ff263a4f0c87d53ff8a5a3d7400e8023047e43aa9e1d1730d6614b47ae804d06160abc19752eb91d60e5403c408ba2e614b47ae808b278643ac01192eb21f624cc98bc4fd1fb14bae9fd914d22e614b47ae804d0d664ff47ec93170616404c15793e525d54ff6359804d07df0afc197c079011b4a14125408b87de0f3c1e8839922e614b47ae8f051e12003c00e803d007600e48a190eb20261a349fd914d0d7e4f9404590fb009a1acc03d88951f2e47a409c8233072e0cac1dc408b8d1a14b47ae8f051e1224cc902825913163f64157835f20a20124071807b112a224c8e191e9110a4f14005846308ca08cc046808b029a18d40fb84bf0a760cbc6ff53fb89ee45ca9fcc24b21f54fde98493e0a7eb1e2c18a53f3893645929eec4f727ba45329f7c18d213d4f9e1af83b8a7cb14b47ae819527c312248b253dd890a456424484c303aa45929ecc52d1eba262c244913b033e45929e9d3dd22e94f2e03591ca9ff314b47ae818902fe44ec1a4901285874f0c7fc866b048208fc19e828705860fb41bb8252a7870a4c1a2823aa17713f485d53c1a61a45929dec6cd04ad4ebe14383eca75b1b5c18a531d92661b048b98f0b1e0e42968528ff8a1a314247ec50ab8306427a852cfd900de43427d8c29525a5155614e8295047e4b64335866d067a3fe4161801504aa09b41bb83ec853b0d1414e452d8a5a42ac29685550d563ec22aac52d0aaa3ec6250916c8aab14b42aa911d1f624c74030805d21f63f6486b8747131e4e6c8525399931e4d3298ecfb1273214b42aa911d093a45649cd931d131e43ec3a3805b09f2092c7ec82af25714e6e3b986d2a73314b48528f950a5a155488e848b092e12848a6914322da1dcc3558550a72f00d411f539588c646d4369538980ba02444cf5377804e09e41185359805a0ccc119531f80ae4f027d8c52d0cfe3ec298ec06109ee13e48b9893d1fb14c1e4ae8970a5f71a7c12052e588124672971c03500c2472a969c695047d3e8e7d19164a56f47a493ac9910da5002e02888a7278a002c067520d805e1a349848333232f24ec1648232a17712148ac452da2ca155488e90bb21d614b400e8037006600c48a190131f2a150c13c9236a1cf074c4f2452da2ca14b487381ab102e44ea873c05f010942ee2969165006a42ec8b68819219244ea85dd165093e427c7ddd1590c9e19845124f7780a60acc35693ca8a5b3eec8a6852d091a45b214ec29d047514b67dd914d0a5a018c7bb4fbb8a5a459482885751fb201442aa911d1f7645b43558475128e4de485d934b21f542ee8288fd900c24ddc8734fbb9fb2127c85d452da41a3e54018905122ca0174042817b0a5a43ec02b8fbb229a15d435c8475128e4de44bc913b0362404c071919703e24adc157824a9f770174240848d090e450c8b68fbb22b114b602e920d1f2a00c4042809122ca155488e893d22e649d48a68481091a121c36691c10036450c8b6879104ae10c4192875b072206c480980f90a8614b4545527580ba24f48b9920d1f2a00c4048905122ca15547858f0708e601642ba86b108ea166c49f89452386265493a916d0932472c360914321d6095c346802f08c60b5425b80bf253a103c1525275a2e6155488e86d10eb62f9494c87910926450a91bc68d046246dc232520d813a48348a68481090e450c915c4e922b148368b2905108e615d42cd8a22a40309e44e451cb8d821a54874c25904ae09048c8823ea1cf493484f50e38d42090286fc48522994346284914ca19f1a8411f50c389fa45622aac5551fb2430c8b6849f091a42fa866c4f92299432e14a823ea193017c0d580849eef12042438f76a18f3e54809909f03ce494a861cfb30aaa3f64245849d217f453485dc4f922b142e611990eaa16b00d411d50af902a45b2856c80f227542ae245914ca14f47a41cf82329f8301840424fbf900e45d27d7c05f034a02122aacfaf0aaa3ec624b91428aab3ebc2aa848b094212748a6916d22b21aac7d84fafa2ca3ebc8098fb322da24cc87d8499228600b42a18555002200d4875868d00ba12342328ff722993ece40991649f5f017401980850362155489d9143093220648b6455580ba26942aa916d126643ec246849f094245348b28fc10122267c4988faf20260694828859b0aea3efc1cc839306ca) (q (ReplayFast.packedGroup 6 0x52e2c385810bf5046e2968f5d0236453427f804b009a414487d934f023645342968f5d09fe013487d86cd00923f640259051008e022c8b6814b21d61a0486891730d4e3c2c783913b0e4a44743ad91c104ae1b4c218838305aa26441f691e9241e4904137901300724c52392c52d1eba13fc0248fd9009a43ec023872489ff13fc045916d029643ac34090d122e61a9c2968f5d109201ea282c4b708c513fe045916d029643ac34091730d4e141427f8849872a26549ae4505823645342968f5d0096013482890fb213e066c8b2858d109113fe8688ad4829743442968f5d02963f64024807902963f6408d914d22e6022c8b686a7072a14144ca911d0eb64a648a1847b2185052e9fd90130076434408d914d011645b42968f5d012201a400d80e1220e07c49f7940b00f6224c3a393c509fe15bc0b2814b20a1502e2968f5d0096013482890fb02ca474a9f7c52d27de3d729fdc52d1eba00ec08d914d27f63f640348091003603bc828804b21a201e444993c50e8e0384045916d220e036427f81f1055e15bc95f815121f64ffe1af91c089ff01a406c8479055e1b3427f53fb807643449ff93fb22394ffe2968f5d009245cc045916d0d4e1d6c15b8079112e0e54481899505fa4a64369826f228619f4965835122e94fee2968f5d0092434403c85058a5a3d74024803b011645b48b988930e8e141487d93f3857e4afa868c11b229a14b47ae8023004a43ac8a186a108f6434414a93fea1a345cc045916d22b21d643c88a26915f067c03e4547851a0fb208dc52d1eba013c8b9808b22da1a9c7828f090236007401e80392286404c33f88af0da64b144ca8543072a151c7dec17f00f53e8e9f7807a915f022c7de916c89ff4afc87d411b823613fa282c08b22da3c2c7838295047e155434f88af227513fe8689172823745cc045916d0d4e14b47ae8091213e4fec8ac8fa309fe008c012802121d6450c80984db253a123c08d916500ca03a482844ffa2e614b47ae804f011645b4353909f1f46141427f847527f6456404e8f051e124fcc809818d00f622548e191e927ee450c26d929d256a09bc207920f22f243ac30f86a108e14fce8b9808b22da1a9c2968f5d009e427c7d184750a0a13fc9fd9159012202747828f0927e64594247914327ee470c4c894098eae4a629fbc67f27b14fce8b9808b22da1a9c0749051230f01948c353dd901a45929b3c48f22853e8e9fd91590a5a3d740279173011645b43538947128a22744ca8fa300f606640c1818d033644ec828901322ca03bc4c691750cfa4d727d1c08b22da14b47ae8023004a0084875914320261a8426d8471091e15847d14fb18d1a4c222b4c68d08c608c425b826f2569022e045856922850b6e02191ca811745cc16d914d0d6214b47ae804f1f62022c88e8f051e12009403c84ff0a0a13dc44a8893112e45648e191e90e8e495c481931308ea43ec9b390eb0d1a4ddc9ecc46508c6181c29293ab899a25244925367a6ce414407493f2a6cf1b040338257055e1a544c5913b213e11049b342db9f6245cc2968f5d1e163c1c034848522b20b6c000804b009a414487d93d900fa225423f91c322864eac87591cb007600fc7ca93dd20254eae242915900d213a49fb8f95202602449d5540784f20bf216dd173011644742968f5d05b6404c01093e500ea224c3a3931321f622548e18fb1090a45640348f0b1e0e11fc8a193dd1f2a4fdc875803b23954fde2968f5d00421a349fb42db8a5a3d7416d8025280711fc8a142db811644748b98fb1090a4564034852d1eba01e444a8893112e470c3a3890312ae4c4c87d94031f2a024401c82db003603bc8285403a80600fc02090eb280b13a48a154039e163c1c23f914309d250068e590ea85b704e48b9808b223a4c4c87d8fb100d21afc16d8256829b05342b78478a6271acc98942db8072022c88e91731f6212148ac87611e163c1c15782fd05fe09bc21f9403213e110489d940505b65002a02c1e300720244034801b01e2044c08c83ed05aa0e5c1dd5403812212148ac80c3096e145c84f864f27c13ec67d88fd8a7f3224c03c53c384f202aa9d6c52d1eba0074011802121d6404c956c69521770d241204fb1a2e614247d8914c8fb30cd43ec4fb1a17645ca56ac52d00f23d72464c4b710b31a3423143ef8d66007c1f747d98d1608ca274c68d25f9022e2749159090a45348b986b10f1614b47ae808b1f2a007c42c8079112614243a38fd9126643ec513872b049513a62b4914301163e5428684e88ad345cc248915908fe13dc8a644b389661ba2045c52d1eba022c00e80231f6243aa045c08b275a21642968f5d119243ec3ec91730d6615a489d808b0f1621643a3931f0496414415782bf061e3f6414a829900ca4ab2464c08b22e624cc7ec850921bd21662968f5d009a012487d89331fb115a604593ad0a5a3d7424d91650ad2007401e803b0072450c87590130d1a4c2449d889d00f6013c86f456981161e2c24d9165275a45cc2968f5d10b2404c01088c915a212442429143229a150c02786b1159601ec2b488930d221d1c36c86c10e564fe2464c8590a5a3d7480980210116126c9d69173037212144c5914d21f6013c284807b1fb2224c0488065133d2166045878b093645949d6852d1eba23240f181e5280a112c8e2884f10b2) (ReplayFast.packedGroup 6 0x3248ba868b131641449d6852d1eba08c485593c10a8e0c3488e808b15a20bcc56182dd001645b4874913b131641449e08fd9213e081c9bd50e9a782002c8b6852d1eba3f64186911d00925074875802315aa225444b91c311aa47dc8288189219a43a48a1832b06661a34809941b283e04c28fbc52d1eba4c5c035800b22da14b47ae830d223a507487580231fb2012456a889523d21f648ba869123864f04874832b0666404c07791f71f2a0a9c90051f7a3ee00e48a18fab8d1a3eaaa10c64523095076005916d0a8e0d3c04553c1801645b42a393c122861a4c92253c182f6002c8b685470a5a3d747ec804901160094a0e91750d12508489d834f21d601d444a91c323d208cc19c9013036a4f02a10c52d1eba00940458ad5112a47a43ec8aaaa83b002c8b685472839507e0e8909f03e61104112541d8192022aa0dc52d1eba009429a8464a8330fb49e9c7a3065147de01c8561003611c40588134a1d314b47ae8023009201d444a91e904661a348a190cd892242b68ac847f21992aae875834f8d2a496a064c69124b5002e2968f5d1fb2022c36380c902f601f4449909f069e095c12c82af06be002c8288f791f71002e0f9800a87071a8402190e8869f01bc8a686ab0a5a3d74186911d019205ec03e889324ae01ac82880e922ca0e544ca9419282e450a16bc6790d421a7c9e99142819314b47ae808b0d8e0b5c80980c91ef244ec0c989c6819314b47ae8fd900920b5c809802100f22254045905102fe038c44280c901962aac56182dd040d0b5e2968f5d061a44747ec808b0d8e01247858f07215a01ac077825704b20b7416b837d07060fb489d834f21d6008c340941f00f222548e191e91f561f64119914322ea0cac8fb434f807e0d3c11d840f25ad42b62968f5d1fb201248289421215a506c00e8023004a43ac8719142a83714b47ae8fd900920c3488e854720a250848568079112a225c8f488d5283a43aca0f920f213e506c0c181f3002e2b4409682f703a20892a0ec52d1eba3f640248079112a470c8289421215a45d433e803f04821a848a184650a6a507409950ada2ea19f41959423112a47a4a128233215950968ba852d1eba008c856d0eb069242b2a11c52d1eba01e403e80231ff243aaa10d0510a5a3d747ec8049109243ac011868128420cac1a682332276237c0c492f6a8433f64186911d109243aca0f941d0da214b4099941b0ac2156c03784a8a83f14b47ae80391f2a504446f83952629507600b941ba0a214b47ae808b0d8e3f6484f89ab03064dea58ac50f162950667ec84f9091e4562a0bc771253150463409376a8031a840218470a76302548d145478e9a3f64186911d0116151c8b6877f22b2022c9d8913b0d8e500412b82af275a14b47ae804900f2225c48182ff088e427a9d8c52d1eba012422193b1280301bc86653b18a5a3d7404586c71e163c1c12b82af05fe24141ca8ad5003a008ca004547902a14b47ae874d01161b1c0248f0b1e0e44ec2a382552382096416e82d7229a005c007806b28264144875941107da0cf4194866f0481151e89d852d1eba1d3404586c700923c2c783835f06fa0ddc1b890510a8e0abc16b825107da505c00e93b121d600ec01f8f9520260224071921300f14ec600e852d1eba1a04a09914d08f215bc03c88951126225c8f493c512064ddc11982ff1f2a0cac21f80390782404c0bd93b0a82f44ec2968f5d009250448a68479282e43ac011868100f2225444b91e9120608cc17f832b087e0f042e18fb2a82f14b47ae829d068a3e5411d931504de2672a0ac90305f950462968f5d0092504c875829d28223e52a09c6ab2825151e1be905106e20ddc04586c70a5a3d740248257002a003c037914d0d56151c87594138046503634084fe8a8f3c2c783940d28223e5414e8546a8231aac2968f5d262a224c1ca84f924ae26548ac80e92532503e9b39164a81b08ec11f83450cda09b41f6540b8dce09b2922d25b01150c3604582cd0d8e0c348b685558f02496c922808a861b3f64186852d1eba012498a8f950aaa43ac9fdc02300f1155604582cd0d8e14b47ae8f0b1e0e0a5401d8257047e155403586a1227641448a19349831245ce012807a861b022c16686c71fb23c2c783830d21d6095c12a800f00de453427c91590f06481c3a284350cda1b9c11f824105264a32186c30d1f71161e33a866d0f910c3644a91e90a5a3d74011920f04de1a041ca899501160b343638f0b1e0e095c12a806f06ee0dc48a686ab0da61d343a2830d0dce046e22683ec8117161c08d8f9522e6022c8b686a70a5a3d744ca8395269214b47ae811b1f2a26541ca90d0a6bb1a04353875b256e4dda2c3d173011645b42c390eb0d021a9c9ae5315803e3e7602480788e4b03bc1a481328b0f45cc045916d0eae1c948b29315072a26548b9808b22da1a9c2c3915909ee3e748a647258e4a4c5608d8f9522e6022c8b686a70a5a3d7498a9349809e01f48a693fb22b21d642a8914308fa4d229fdc52d1eba120c9a453158a5a3d7408d8f9521a3007c03c50c380861162392d0c30e4a450a861c895238614b47ae811b1f2a007c045916d0cfe4c24986901322ea212601f835125f51c96045916d0d42010c40c880d227611648ba4587a2e6022c8b686a725324d9a2c0c01f0d4e1d6427fd2c100f1))) (q (ReplayFast.packedGroup 6 0x6a482887b5075d151e21f80e5124e0e4c2968f5d1fb201240ec9143004a01e444a91c312fa1194231860701ca506c1248199112e23548f48f051e1208c411983f7065a151c112822b0c5e07cc82880ef035204d48b280390a6e3e5425e82731bfd151e13783930a5a3d740ec9143004a3f640248079112a470c4be8463096e0394a0d88ef014a04d49c58f94872725f42968f5d1fb201240ec9143004a01e444a91e90a8e03920b0c52d1eba44ec84f8199087e3f6402481d92286009403c889711aa22548f491c301ca0e4c0b080ef0c9208ac0e8824903524594986917512fa506c47781350a8f0cac2a348ef8a5a3d740ec9143004a3f640248079112a470c23191e901ca00fc01c90eb1f2a029411841618a5a3d7489d909f0332271c07283930a5a3d7489d8fd9009207648a1802500f222548e181a922ca4c348ba897d08ca23bc0b0497d83b2450c072868d124f212487548ef8a5a3d740ec9143004a3f640248079112a470c986917523d203942d7839f14ba151e119835121d505862d785a514d605845484393a13e44ec00590fb1fb241441c9820706ca07cc50142498a5a3d747ec804903b2450c0128079112a47a48e180e50a8e00fc875868d08ca092411945478a5a3d747ec804903b2450c01280791132246c44a91e92386039400590fb0a8e0cac1d7905101de48f47d5853521d611941a8868922e90ebe0c48365075d151e2968f5d1fb201240ec9143004a01e44498747112a470c072800b21f604c496b853520a225f423242b98d02008c3568049112a224c8f48747241e08cc4c392bf049a0c641fb82b905761cc4477828489f70cac262c1b5026107667ec81d922ca123c23e90be869f19cc9eb41d983b20c36409916c83b343347ec40e780424c22072d0130a5a3d74072913b0326002c87d80211fb20124073807511261d1c186934b0496447415781d9061d0c367ec852d1eba012400590fb20260084072913b032601d444a91c30cca1ae4356914d22da12248b2830d098a45b47ec834f21591316072913b1fb20d3c8ac84f9229a12ee40c847d22c90d3e8098fb30a5a3d74072913b032600847ec804900ea12ec875808b102a0d3c8b644bb912a47a42968f5d00420ccc920823322da1a34248914281cf09bc073843f202614b47ae80e52276064c00590fb00423f640248075112e240c25d911d05660be225dd0130a5a3d7401080e5227609bc7ec8049032601d444a91e9134643ac0738403052a431a073d0130a5a3d74072913b0326002c87d80211fb201242a386651556456403a8895112647a43a3934b0496093488e82af05720aec1b081d9062209bc07389a321d507660458781215d039e2968f5d20260084072913b1fb201240c98075112a22847828f0904de0a547ca80890156029c44284bb098a0764073892709f6177a555c5470cca404c2968f5d01ca44ec0c9800b21f600847d9937b223a2aac8c649a3866608ba2a3d0130a5a3d74072913b032600847ec804900ea002c87d8ad522da1ab42a3915926f644748098fb30a5a3d74072913b00423f64024808b0e463c14784889511260e5445091e90e8e265492092bf049a43ac15782b905760d84188826f052a3e5404480a703b222ac4d187770da52b562a3915926f644748098fb30a5a3d740108fd915aa224c3a38313055e437a56ac52d1eba012456a50df801643ec2968f5d1fb2012486f824aa6f7404c2968f5d01ca44ec0c9800b21f600847ec804926f601d48b688930e8e4d2c86fc6b921bd3ece04587830efe44749bd916c8a8f404c2968f5d01ca44ec0c9800b21f600847ec8049011601d444b8395120626542a3874d1f6644743c0916d21871ab43694fb38e9a002c87d8fd905664d6a2a3c0e5227614b47ae901300423f64024819300ea22547d9916d238613e42a34fb38a5a3d748098021001643ec072913b1fb201240c9807511261d1c9bd92bf223a2aae157831281cb404c555916d1f661684555916d001643ec356852d1eba0e640108fd9009201e444983950e8e265495f824d057603948a6848322b24efc8a193e10cf21a0433e90eb218645d29f0c76f0da54f062c6847881cb008402480791126495c44a84750a0e032c44280e301ce03941b791bda37a15fa9bdc00b21f614b47ae80211fb24c5e02490e9a5d6435a555c52d1eba008400590fb1fb2012455593e5229a1ae48749317223943a62968f5d00423f6402490e900f12aae2968f5d00423f640248aab00e9491632685169557224c3a388952386002c87d852d1eba00847ec804921d22aac88e50e981161e044498747112a470c00590fb0a5a3d7487490eb073200847ec80491e0a3c24922914d0d7213e412591590196221407184911f2e1a348a15245a7c214b47ae8021248a19e4349830ca1d3022c34a90e924324472874c52d1eba008400590fb1fb2012487493e5229a1ae498bd2eb130943a67ec800b21f614b47ae8021009201d444a889323861d1c555d34b0cca1ae42a3d14d0912459423f830da612450a005c52d1eba3f64024808b0a8e002c8b690e922764eb44c580c920a245d4186901302fe2aac900c68b067201d48fbc8db04650c36005916d21d244ec561830d21d52b0e01f92ac861b002c8b690e922764eb42968f5d1fb2012493d808b0a8e002c8b690e92276) (q (ReplayFast.packedGroup 6 0x39487d86b9021e01347858f070026090419e834b068a45d40ec905102fe01ec44a88932386495c9ef80e9228612548b241d9803203dc3d486770dce0fb4170820301bd04262968f5d044a404c010816122da1a54045800b01ca43ec35c810f009a3c2c783913b03b2064c03d918d112a0abc8f782610032004c07080f501be090411f82030656102408442618116002c07290fb0d7214b47ae804d044a404c010913b032601ec449925708ea15bc3a390d306be07640b0916d0d2a1aec0878175213e06fc36c849b0b961e048ac911d08ae194c2208bc8844b05848b6808b021e14b47ae800b01ca43ec026803f10924ab48ba913b03b203bc1308893263a089403d426181de022c00580e521f61ae42968f5d009a1d1c92b90d308ea0d7c2b78175035220448b241618a5a3d74045800b01ca43ec02681611f720984809803f10920d248ba82410cfa1a848a1802500f6225440691c322ca11940da87b5158909867dc81610116002c07290fb0d7214b47ae804d004201ec44a88930e8e092c157826106963efa130c52d1eba00848e182d7021e002c98282408213427c1f68109051a074c7ca4225804a007c8a18f95012247ca0b0c16127de404a0b0c8491f7d043e2968f5d0016019482890ab00160194034914d0a5a3d740b0916d03b2022c07290fb0d724144026822522b20ebc1a49013004201ec44987470496038c869841d0a5a3d7402683492026008403d84f5112a47bc1a591750656043c29e8260875f0894296800b00d2058400782410d42129a130c52d1eba1ae4026800b018e022c3918f051e120cac1a4834b202645d4010867d00f62254449839523de22143a38995021e092c9cd854904c213c416088fd0bbd08962968f5d001601a48a6816122da022c07290fb0d720194828804d018e1c8c7828f090a1a089447590d300fa2254449925701d211d48b2857b0af205149b382b1a3860134012867f110a119423184b10c0e142c113c88b124908962968f5d072a251403d80e9004a503a0ecc08b0016039487d86b920a214b47ae804d03b10586045800b01ca43ec034914d0d720194828852d1eba01340b081d9a50e44ea0b0c00f0d2a08fc137800b00ca41441208ff90656022c07290fb00d2453435c852d1eba01347828f09275a2b0c1a5901322ea038c92d874d0efe1e048ac911d00f62254449889709ea13c48f787471206043c08490d304960c042a4853d07ea0da41b582b11bfd0396033893c801714b47ae81d922860094072800b21f63f64024808b1e0a3c2403c8895238647a40b0822502f606d40d39165213e414498681f322ea25f42328463109243ac118822722da1a4492d877f1f75089e44b88d5057216bc0528226844b05842968f5d1fb201240ec9143004a01e44498747001643ec112824d06be0ebc8b6867f077a05842968f5d1fb201240ec9143004a01e444a91e901ca0cac1a490b8875f002c87d852d1eba3f6402481d92286009403c88930e8e0894126835f02c222548f480e5158643ac1de868d065608ca112c1610a5a3d747ec804903b2450c0128079112a47a4072800b21f61994356916d158643ac119832b044a0ef21c9cfab003202fa112c52d1eba07648a180251fb2012403c800b21f61ab48b686a511261d1c045835f048e0abc1598555223905862968f5d1fb201240ec9143004a01e44498747001643ec0458161044a0d7c12682470d5a0abc15988e2844b151c4778225075e46141d780e501de14b47ae8fd9009207648a1802500f2224c3a3800b21f6022c323864502ea01b48a686b909f24d2c1259159223a0abc903422581ca23bc89d817b0352427c8b289270a5a3d747ec804903b2450c0128079112e235444a91c3261a45d44be846501ca03bca0d8393044a16bc1d1822a924f03942968f5d1fb201240ec9143004a01e40d4916502f6058489d88930e8e002c87d808b048e053c40c82af11c74474471916c91df44ec2968f5d1fb201240ec9143004a01e44498747001643ec8288979116a45348b688ef2276002c87d905106ca14b47ae81890a8e3f6484f82071561151e89d852d1eba002c87d8547213e06644938a9120a20d944e74a91924e151c2968f5d1fb201240ec9143004a01e44498747001643ec04583af086e10ec548914d0d7213e49a59159240e4472548c5470a5a3d7489d909f0332249c1d789cf03e203940778fd9009207648a1802500f2225c46a806d02ea16348b28651074608a2493c52d1eba44ec84f81991fb201240ec9143004a01e44498747001643ec045835f086210d4126814f0d5a44748b6878101b9151e89d852d1eba3f6402481d92286009403c88930e8e002c87d854720a225e445a914d22da23be24481bc8a8f05ec89d852d1eba3f6402481d92286009403c889711aa22548e180e501de06a484f9165261a45d44be83932836194411284450455092633a87c8844b03940e888ef0269058689d852d1eba3f6402481d92286009403c889711aa039421f909f0332058420b8429085a09240e88225045607cc82883af035219448b243af81ca03bc2968f5d1fb201240ec9143004a01e44499257001643ec0b7817300da15bc8a686b908e909262968f5d087e3f6402481d92286009403c8899123622548e180e5001643ec124854722ea1a24986846522ca) (ReplayFast.packedGroup 6 0x1a6c11f42498d2e092438d4fc7819a3f1a8bec2ef08a903ce07991758f4a14ca8b6c37d00d6476a47dc147108a45fc10048d18582223646888fa83c320c444681e0a2cb147430a8148927b184c49e5159880a114a494c42b121f0c1c22a45dd8676241c4878731125217742a7514d8b5e153a8a1c25f05e60a1289dc6fd243520c637a860d1061447620991c4a1f7104c0f550eb895e133286fc5250b4a15fa866c63d0cbd431e34b807e9f1709447c546ff8e121bfc33b4f8988523e2285fc3b508ad3ece18486da8e07185c208863f086a471442888530e06427a4d8c4111f6525862f684ea924324844d8488f911e258285cc619118a45e401c80af0226006a857c917119942b63638254a157019c174509f8d86486a828c63f0cb5404e31f865c918f231c4b04ff98c7203341004ff78d3609027ecc42f080611547dfd1b10c4a0a6c8e24ad188060c0c5684fbb8c7a170432e450b895e142a7dcc0670035238e33788e29f67185c7d1c70d23893e5667a81831b793d76467850a9e1719040ac49bf903e1f6c18c89be9e131b0c3f34f05820207725b4c3db05492cae217863f10a24ca436193d695ab04ac8bc49bd924226f24dfc9bf10892b462158454956318649b54aab8bd61972548c13f06dd24f631e893c92fb0fdc30380a512d3041c0f049438c26197249ec5b90cb9249e3608254924b252446148fd92d226f247acb2b15a208445b448ef896a17ea471c6750e2d22d621483b122f922ce01f823a91571a5411e488b8c3246e22bdc6192541155621483b308a5152602686b900f649bc23a45478d1a4dda29fc9cb019a271229ec695272d14b602480748963064c9ac836b91b601f21b4c039026a07240f285fa811f225444991e90e8e495c11890d308ea09dc138836b06d2051445588850962023a27ac6b9049513c693d9376897f03c419444bba8160fb21d7c06712850b5e2ad888684ff0194459817883af1a040118895112647a43a3920f04664afc1fb825f01150426011927b2821022e356804d257e12fc126400b8016031c04587230a5a3d747828f0901ca43ec026810921d6008c0eb806900f2225444991e90e8e0b5c1d792b91f2a12ec8b686ad0d02483c95f824d046609fc13984bf8632107416088f9115512ee045800b03ae0b5c03492b91f2a14b47ae80e521f6013408490eb004601e444a91c3090a11fca029158875f14b47ae808b0016039487d804d021243ac0118079112a47a40eb83af1f2a4ddca08868d280645b21d7c2d70016075c186c06925710b86356868127350b5e2968f5d0116002c07290fb009a0424875802300f2224c3a3889523d2470c0eb82af05a64afc125911d22da19949bb848908fe08c47ca9165228609bc04880e708c6404c25b828d807202fa130c43b0c8e21420ebc261229a075c045800b01ca43ec35c852d1eba04248758023009a031c3918f051e1201e444a8893238647a43a39257046208cc869824b08ea0fdc18c841d04be18c41e6889f11ea0b04179941322da126c24a9159228613c42318465097e14944904261a2ca4534130830d0116002c0eb852d1eba042487580e521f63c14784849122861ae4011804d00f2225444991c323d21d1c92b846308ca08c411990d3049611d425785250a7e0fdc18c841d04be18c46ff4261a2ca45340eb808b0016039487d86b90a5a3d7408490eb004601347828f0922b201e493f84f509e2225444991e90e8e495c11990d3049611d484f83f706320abc20e825f0ae2193c1e680db144a24842fe929e83af0424875868122da1a348a1849122b212548b2808b0cf2002c07290fb0d7214b47ae8023009a01e427a84f111261d1c92b90d3049611d410582af083a15c42968f5d0116002c07290fb009a0424875802300f2225c46a916522b21aec32681d70cc22f2484f8447223a1e0436c41d78016414403280c70a5a3d747828f09087e09847ca909f033608a4115820103ae4caa130c00b0a5a3d7404880df213e07c40cd822882c305141b7410f8c7e2142084c10f0a5a3d74045800b01ca43ec0268109229a1b1423c8161202621248ba826122da19f4146847d090616342e185bb22864564828802505ae24c449d8747113a4b9c45a807b06be44ec7fc83bc85af14b47ae80250b1a4144356808b009a3c2c783923f08c63e5425b93b1250e052c89d81e5069204c2146c161202621248ba852d1eba022c00580e521f60134084914d04c24f748b64261807e14b47ae847f09124ab48a1916522760896012819f274905860878109229a022c362800b08f215bc2968f5d01ca43ec026802102c2450c112916d090a12249f2915922ca01ec2a1889912de19342db42258a5a3d74010808b0016039487d804d0d5a19fc0ec9165090616342e185bf22b241440bf807b24b24b020ecc02124ba49e479e41618212453402186a108fe11f4120916d22ca20348ba834b097644ea084c10f0116002c07290fb0a5a3d740b0916d0d2a0894809802102120764130834b068a45d4146823f05ae4f7c8a191f3252e024490c82a885af14b47ae8021009a24ec44e8fa2851b14b47ae802100160044021828d228509860b0916d0d2a0904021803b04c10a367fb93de84c33e548a1808b0d761b643bf922a83b304242968f5d044a404c010816122da1a5404586bb0016))))) (q (q (q (ReplayFast.packedGroup 6 0x13b40e58b7103922cc41ea83dd198a084c22a8bf8973b0f541f382a9288601d45cd825b04fa072466b8041197a439c6624b9b84b609f40e4803700662e6c6bf90e71b992e6e2f485f9006e13b413e945684b700742fc85e9196a00dc01a803309da344ca208d0519fa096c691849f2892128467e8d130bd217d468f85650a862ffa12dd20f11be47ac2798f3d1a36127468f40759736510c00e8075173a345c9bb8d230cf65194a208d052582096c46f839508f6120ca1d8d131a3e16cc91b54658ece1b1400e81cd039e47cc01f8d1319fa51942418d1f1e7a065449d889d28755196689867b1a3613cc49d91c3113a264403e86d3032a1aa423c8d1f0b1634ca9bbc075173a345ca21801d039a073c2428d1b0eda4b048f98d1328921a14231893512ae145c244864d1a3d4b0603a8d1b0eda510c00e83d507ce0aa40e494411a0a1a1c12d88dd11be240c1ca830105fa0abca258cfb0a5a279410e8d02973b01d4a21801d01fa348c0278079112a470c8f48b9d1a0a1a1c12d4b9d803a07340e791f3007e344c67e868508c6039ca24849b1a3d096ea2082311a0901d65cd9443003a0f541f382a9173a4ddc12d807501fa13fe8d98d5881fb013c3b3867b0d5613fa03ac04f04fa007404492c115763a4402180411c06363c85e88d911ba237c00688a3072a029c07e8074a5831d9c33d86ab25824c5212dc01d28ca09f4756876728d62254472890105fa0abca3680411b06512c6a790d70a5a385c0bf81930d8e096c6d6837d1cc551b62fc85e909da515c742546b8cf617e40e685f10bd217d40e791c323d242f46fd91f31d0a519e2658462a8cb17e42f486c508f613b4a3291b328cd519613e8abb28ca3a44157876705fa4c541ca8904a8cf09f4a2b8d4aa8cb012455d8e9128ca0acc95f92852629519612b8e12a6ef2e7413e9443003a0f541f382a90bf217a42759377098e512476280430ece000ca0888d911ba237c481839505fa0abca258d530092519c29653778bf217a4275827d07aa0f9c1548a34973b510c00e8b9d0d0e51949bb804f09e14dde00e9376a8cf00740e48a3513ca131ca2480a10082003407e8d86a6ef1a1c9bb88dd114609f427880070156131ca24847f1d4951965ce868726ee237c1ca8b9b288600740e781cb090a13c498a804f009a2e966a794671c2d2e8e2318b9fa4f201e25cec27d17360f541f382a90bf217a45ce876b17461dfca324b9d84fa2e6c1ea83e7055217e40e685e9039e47cc34a84ed173a51aca1c883f173e2e94a2486ef0efe2e8aa35c27d28ae397a5cec27d07aa0f741cc845108862e72a34c1cf0396519e16f80dea8cb13ac00184c714692aee2658abaa8c7074c6ec5461933647ac231545f81ae0ba2a2ed1e912012e6e1f383dd173651468d982e8a89f0df4977543d839a072c0bd819302fe37c46d1837d02dd2e6ea1e944f07aa0f9c154944328a251045cd5459a64201e25cdc1cf039651645cd544fa89e0f541f382a9288650f4a2894410eaa42f446e89991206516c4b681cf03965174a2094430082073c0e580df07aa0f9c15481c91a6e27940e98d3aa89f0f541f382a9288650f4a28944107aa0f9c15481cf0396513c5cd545d81aa352aa2dc2b705f9516615b80d51a815146a208d2b0bf207242f48b2728a2365c02084ed1d32515e2658b9ea8a35144695545581be47b2a1ed44307aa0f9c15485f9039a07242f481cf23e600fc276943d1d3234ac6cb84cb04fa2cc4a28c1d31bbd50f60e781cd23e6510c01f803507aa0f9c154875528a6344c65a8cfd0d0a514468382570d4a1b04a1e8d22a8a709f450a5451839e072c15a86b3009a092c47291c301ce347c06f8cfb0a1213f468b84831a35513e15b80df19f55106a2794411a4d513e13c827d1c095136a2682b7056638aaa26c5f90be217a42fa8d43056a47b2a25c1cf0396037aa1fc4f9287d5126a2484c70982344aa24cd1b09963a22a23c24b268e3572a22d2b7241d510e0e681cf0035510613d8d04a87f46cc67d543d839e07348f98d13003a00d401f8cb519fa4b14369854b132a34bc1ca869f2876064ca1c8d0ea877073c0e5852d01ae33ea0fdc13d03f525d630e840d12e90e0e366806f070550e61a5823ca1d702940ef49258a1e180405281df124a43aaa1bc6990d2e158aa1ac6e50bf550ce3028f04a86346c401c937aa85f088411189c282d705940b5801aa85b14a42dd8564a8070d44a0150eb8c0243aaa15c7070dfa19daa14c7bb0f7e19daa13c4330c8a05b491654258ce619ac3e45423895a129435f847882b719140ad8208a83f19140ad922ca83b10cc0b48206a83727b410a8a0480ff1dec03f45838b0617eaa07c5250b4e153a9bdc62526f54fbe1f982f127dd5016312841310754476312911ca8071a7c12153a58c4a4e922ecc5d909721532175c64310a10b9e17583db05cd44660909118a7df097c14253e58e764ec29f0c6190cbd4f7630c8148a757181c9d553d78fa2437a9d8c43910a54eb630c8962a74b047c9bd538b8c2e05229bdc41322f14d9e20991b109ba42c2995c42f24f5241e4898906a3131cbc8c48844a63b0ecc22b5305885e113a96bc6eb24fd4ab6215830ea53f101c2aa527f880e471247dc63b084e1f6c47d527b88020ed4229525980ce094a915c42f08a5476e3219222a2ff) (q (ReplayFast.packedGroup 6 0x504408488dd11be01240258903072a0bf403e82af02f6045ca258d38a6ef1d3468f946b28de34143408023287622541ca91c323d22654119937708fa344a9bbc74d06563414011868107aa17a4232820d253214d43da8d2b0d4a1aa469786df26ee486c3e3543ba87601e40bd804b28e151bea3581cd039e1a6c8f9801b1a26007401f8cfd28de50ec598817b28e3045c680546f912a0e548e1899527be083494c8d2f1a561aa435686df1a66341c3cf9288a8d707340e78d1728da1aac02791f31a260094a2c92989593511ca3580090ef61d3402285f90be217a42fa8ac928da51bc6fd935d1d6951be3a681cf0396504c703850901ae3502a36cd051a2e504e0279412959300243bd8045039a073c8f98ac91a2634ac68b8025041a013ca2c4ac9839e07348f9874d28da3a6475a86ab159151b60e781cd23e61d340e586a715923a1428480d71a952b2600f867f253226444ca91c3072a119403e80790a6a05ec0278ac91b0606346e8546b80121dec3a68045288e204c0e681cf0906347c77086a726ba38048f9801b1d1a00fc94c8d8b132a0e5403e818d1bad511e4098ce328da120ca238cef19be13f4a35546da88e33bc66d850928d746cc65c545780b626baa23c0090dbe32d4a238cd7005219fc4098ce3008a0f542f4877128ae337c241877b19b61aac94c8991131e470c8f4874708c6504425b8cc90d361c5c84f86ab0be20f74428874101ba1b1c1578ccb00b6092aa32c8510e81515e3b8923f2386264494c86a50d521aac67b8cdb0b1611e2a23c81319c632d4022800907ce07341ea81cf23e60a8c664868128224d748f48cef13221b7ca23874d0da61aa435586ad100e205467b8cdb199633cc66994498b16226aa23c699039a073c38d944188d6006aa1cc4d900fd4dde6998e0b02124d7402680491e2238cca348d6aa6c74d8c36386c31c654d8e78886cb1c552e760278474959307340e4803f025d13161a8813480eb1b7c9444045808a01d44098e4a822f07340e5858d02e1011603a8e4b288613ec00e8e471a1617e40e485e9008a00dc01a8033093a38ec6f78d771c86139c91f84c312760b2411992411c6e06dc56481011651011603a8e4b288613ec08b801d1c8e333c2628079102a011471b44fb8cfe1a0471d80431bdd011644a91e9238600743fd8e5b0fb22e7471d8045007e35dc9ef8e570f3e0d2c3e44045803a07246f7804509f608ca5cec01d008601046f78d7704660cac19c87ef1cad1f668f491c3003a14d42328e3b008637bc9b18232898b07340e5804f009a012c71f8e0d1b5216340bc838b06fa396c4018e36822f510c00e8e471a1600240e781cb0cf21a6434d86971c7637bc72b9377199e01142628535022e119449d889d05921f6471b8079009a012c5ce44c5999e37bc0e4943911be08cc3ec832b098a38daa1cc39523d613a47218079009e120c71f53779cae37bc71d83d50bd20f8c2fa80331aee15ac1ad854b0672296a9b1c5590aae35dc19c8e5680eb07340e7807500354b063c286d8a277013c7dec19f00f501d600480750f0a1a3c36c83e707ba1aec36086bf1ca60b9471f944b191f14246a3407580ea38ec96080091a16390c92a84c31f7a430434786d91ca6390c72383d50be20f742f4865910a61934648884310ae396c89d8c8e9f7b4b047de80750d7e1292960c0090936390c24491ef9c7e13dc8608e529f7b01d47de84a11c8d3ef671d80331aee342c2f485f50b42150c2b2849f1c8649542618a7e9ef315942a18bce973b36a48b68e0c973738fc27b8e4280eb00241f383d500860a8c03a446d839a0f741f181cb02e205e40d7838e80eb1a3c235849108fe390c71f84f726c6394a004d4430012393c68580751c7611b40218def050600dc667801d217a237446f88a3072a123c72184c70156001c03c446d806e333c0208d771c8e06540218def06d70dac85e40758012342c72794430d0a132c23682831bde00fc6bb8035199e007423189351276228c44e8b9b00ee001c03a80a8973700fc6bb8035199e06346e44b718d3e50e2236c5e90bf2116c27680091a16393c1ea83e70552515a03ac1d31b910026a2183d507ce0aa403a8d27001233ac01a944108d911be2618a3488db00cc6c981c921ce37721a3d1b31ab900268d9807507aa0f9c154944308da3a5400e8d271736381401f80091dda19fc6c98d5d00924c540ec8895072a3b748e18995247e3b249a686ab09063ac2004ce951736381434a8d9308de22544498899238647bc3a3891b27be3c0400483471d622dc471386c1047a50e412c832b1cee0d7c0c993b296e3073c0e586b9130a511a1a3c4891b263a5476e81d509862dc2004c6950012013c026804b1d62389c6dc86bf1ef2122411e8e771dba0cac0c9834688df11bc03c8edd009e12247584b9b8a8e237c1ca8b9d1dda2e6c7588bff809e01e25cec54711be0e5498a807926ba35740268efd28960b7c7134b9b8a8e237c8f584e916e31214764446d9a4e010ca20846c9663012c7de446f832a01f2236c03719d6010c70280411b260074237846d1662225444991e924ae08c411794110d160cac7768f0108fe12547588edd26321f243cf8f06966301f403c8195009e3b7423e8eb084b70224055407580ea0f541f382a928862e6c12d827d0bf217a45ce845b0996) (ReplayFast.packedGroup 6 0x9e41c4446ba386221407f8460867f348c6738ec5067e3ab21c4d4711c050cfe19f804f003e01e444a88a104b613fa19fc04f003e07340e781cb09863a448f98e0304f201e444b890309f2144449c8d58829b111c5648045039a073c5d4801b003a319c6918ce71d8a11ac7788761029a47cc0208e031b1e09e423e8ed9032a01f444a889723d2240c4d182fd1ce60abc19f835f06fa0dfc6da8ef90aee0e220a6c0451592111c6338ec519ce348c0e781cd1752006c00e86cd1d22526c701803f1b1e32346da93ff029932360e781cd003600746918ec52936380c01f8d8f09861b349a78e73032601f444a91c303aa4f0476c414d8096038c0bf807711264f140a6446b808a111c5648c671d8a348c0e781cd003600742fc81c90bd211ac2738e910986526c701803f1b1e518c4f7446b80121b7c5648c67039e07345d4801b0d9a0f9c1ea85e90d3247cc151846b0e3e486c77c847d0ffa3b62633c00921822ea422385f10bea11fc633934f0912134c2cc942298cf11fc5d48447008a0f542f883dd0bd212248e68c8d0e9a114432c93bd055e319c68d8d0f1a3e110c3268bc898cf0f742f888530bf217a42738c6719223a3476084c308862f12648c19f00fa225c481935a98cf17a42f886591cd2397c73784c30c9a32444318c66991b011422391cd091217e42f4847f09ce0f542f883dd08a219649bb94831cd239ec72f8e6f09861d843268c8ca907520c03e819f0332375aa41c1c9112e240ca4c8ecd0ebe520aa4cc775112e240c0e4948388862d3c63480a506014dde2f485f10cb2346c6958d0f1a3e1d84221864d18f54736244948319c53de66c5819f1af52ea6223937719be32d48e685f9039a17a42fa81cf175247cc00d84e719ae00fc2618cbd09123de46714ba9801247345d487790dbe111c34785f907ce0f542f482a308fe139c38d4ba9a6ee332c22391cd008a0f9c1ee82e519de0ad423f8cdf196a17e42f484e719ae130c5d45377808a473400494991a0e01349bb948900f2224c3a39313218234aaa03ce891be61d84a0352e9809a4ba49895499808a111c8e6800926ee430400f81cd039e526400d803f2946013403c88951126470c3a393131d9a3a646cb84c303aa122477054a3a932073c0e6801b007e386c7098d730986528444a91c303aa527aa50c07d032a527e2448e1ea933007ca4c8e1b1c2637b4a4dc547236e13a2a4cc01f009a01e444a889323d21d1c9898e070a8e3a629bbc47f239b111c564804507ce07341ea81cf1a46339c7628e23239a3a448f982a31c0609e450a51cd809a007c2618079112a224c8e1874708c619944c2824b26ee3562223cac9008a47346918ce72932526c223549d809a4bac989549b839a073c00d8041007e3a44701854711be0e54241807d1db2066c6ec4447a9322b248e68ce7088e363c2f485f5090611ec2b28d2308f63a442418ed90a8606540e4807d112a225c8e1890303aa526c05289f0a9373bc4022949b2896356415b8baaa9373bc402282af2935526656491cd088e0f9c1ee8ead28a25262a4dc75f05f9526656491cd088e3bc40e781cb0a12037c6ac54979c56385ca4ac5091a85524e172944aa913007c0128d12a39b111ca4484910bf247348d99492a91f523ca4a8a3305e629e2a4ac2f105ea28eaa47ca2d291e293aa49c04507ce0f7417480090f0a524c902944ca9272934a48c875149d523e17b8a44a913126c2f880090f0a17a432e8520a8cb1b0436c4f618e92092a223c0090ef63d8422350f18046007c68244478012111ca1c8ac9008a348c6738e91003e43c470185470d1a237c1ca84f1262a01346ac94691c4543c667394650d4a1b1436390f11c4601e444991b32909519636f877b0d36519438c5403807e500aa42c747130a3562a32c3d50bd208f4454d4291075111e0048ac9008a0f9c1ea82a3290a5224691826f0dbe1dec34d8447039e07348f9801f115212a436184790cee1f743a048a99db21dec36f85f107ba3be42368ead0d8a5192236c04f24e24c62223c01f09063ab402784470d4a510c36186c7007e3be47118d8f115201e46da889308da495c2b78b9c888f120c7568447009e007c03c948d112e0abc48182f8888f111c6ec548d8ef64e0aa45c6bb0e81522635d80090ef60f541f382a30d361b62a43d1b305c55216564800907aa0f9c1518ce70d761a6c3bd86d8a907205c66954818aae201c679547f814a28b2a3ec20d0a12352aa3dcee1041a3a32a3ac0490906355aa23ce8d09063a12a1dcd1328731a64a1c4ac9808a2b243b88a26a6ef0abca25535d822e36aa564c045288e204c004874d15924ddca1d947526ba504c001947989f246cc6a0535d8bf217c42f485f51bf604249ae804d00923ad470b80e51a9d51de74294131be551d636881cd039e51c68f984a6a8df13e4a35d1b31a9550eea238009008a204c56493770da207340e7943b28d638048f984aca8d704249ae804d00923b8470f94691aad50ee3688ac900120114a23881326ee1e543a6943b003e07340e786df0d8a51ac44a839523862654a38869b23e651bc33b9473247e4a649ef86a91da21e7c76a54738ff6201c750879f1d3951c6001923f08fa37caa37c1cd039e47cc00d803f1b0e48fc6bf546b803e01f498a807902f6013402581171b4a51a469c543b84f2))) (q (ReplayFast.packedGroup 6 0xf742f485f505d2285c0668d471aa647b4a2684f700de353a505c3d507ba28944398455143924e6a368d2288df4c844d6422d819a2d8a0f9cccf07aa0f9c0f982a919d6514c65a41f3845a01140f98cb900d2019c6658065199e0f9c1ee868f08de1d345058cef05ca0ad49e7893894174304116446f808a32d4667800f08de08b402281f3197201946608067199601a466d8ccf008e17c42fa894119de1de45058ce30b2e15d45494a0b845a126c5054941856a25049894a0b99be08b402281f3197201a466d8cb50bf217a427b8cef0ef2125466b84e709862a0a116c04503e632e465a822d055e268e0e580da845b32e4667822d19cd24e66608ccb19b617c41ee83e30bea33dc1cb859f0afa0db460e42f98ee20bf2116c0671996011c0348cdb0d72092c4738903127233ac00781c9039611bc17c89fb13c6084c66241f3808a08b466d806d1982333c0378ccb05660f7406383e705c607ca49cc27d0ece0bf246ec4bd124508b6022822d00d633040e5924d198911be137846e83e7072c66281f313fd08b61168ce308e6031c667804507ce0f7466582e300e20acc65a81c9039633144f389ff03a6084465e81a9139508b60228cc511ba01ac1168cca91bb168423985f10bea072c660859703e615d4505446f84f245fc664422d88e6031c022824500e20f741f382e3199e1ae465a8047269623ac27c8509128a337c6778475267e15bc67b86c3045a339c4068cf323fe2054669422d8d8612443bf8cd727062aec675414d831615d42a44045829a08b42498044867f00bc346846f0a8d08bea0d8a76808b05340e49443006a00cc11780451a0a494c6b84045829a510c1ea83e7006a0a8c50a8033008a0cfc13c8cfc867f08bc1ea83e7029a510c01a82a3006608b402281c9067e020c68985e90bea12742b28d1f0322150c565433f84f2439a117c14d288600cc00e822f045a011419f8d031b9a35bca0888df23d63cf424e8dd6867f00d46e2422f845e348c0a681cd039e376419f81d31b1e00cc00d433f845e348c0a6804507ce07341ea81c9039e006c01a82a31c0609e4593422f845a127c0a6422d829a07340e7822f045a346c0a689390bf217a427383e707aa0cfa237d1b708c5111ea088681256d08b62fc85e9029a24e4273822d07ce07341ea81cf003600d419fc2a306670724480422d845a002419990c11a450cce022833f045a1b1c12b82af029a07340e7822f0ee607340e7801b1a0a24e4689802f0cfe00cc67e833309a634cc3549299258a26444c9854323d2240c68f823305fe06dc195843f07810cce0198cfd1a0a0f541f18d0f06a60ccc50c422d9922053419f8045039a073c223822d1a363b34762875b08de4ef400d82af006a000ca08941511b911be1168ecd039e072c752850901ae354a116c14d045a01140a6833f1922111c2fc85e91272139c1f383d50546510c01989a3277a0abc564846f1d2237cc74c940728ba5042564ce691a25268e2fc85e909ce3b04237846b93463a12223c22d159224e422381cd039e11ac50f801b006639a413c8e0324e6381c8e6c6a70aa139a66918d2b19fa1dcc35392c50a86122c68f446b88d609e427b8e0699230cfc1f383dd039e072c360945f04ad2b2668d82790005111e2238d12867f46cc19f4a1f8bf217c42f485f51a2e09e46fd491d8dbe247219fc14d1272287c1f383d5067e0a8c2fc81c90bd2139c4804a1f87ba0f9c17180451a0e33ec4cec2b3142d24e60e681cf006e006a482c4f91a9524064f18a1f014a285227fc3e707ba524a223c2791be50cfe116814c845f00d400d422d806a510a0a6c3e707ba073c0e58447029a08b4752822f1d9a0cfc17280df0a12354a19fc045088e2b240a6833f0d8208bc1f383dd28a2095a117c009008a2b24223814d21820cfa116c22d029a08bc48084c309fd2406a378e84845f08b46488e690a22011422384b71592053419f80090bf20f9c0e683d50be217a42fa81cf23e60a8c9c88ec1133a37ec75a82791272240448288a123d20e54117807900fa001c053801b020201046c1499d8bf217c42f485f5039e072c02784f709f2381c8f6827901be01e4157899c9d8311ac68b4e69839a073c87891f32911324611684b7008a2b24223814d067e00241f381cd07aa073c65a8cdb0986335c8f982a327223232116c009008a2b24223814d067e08b48608cdb191b13dc6774939839e072c3b0945b05fa4d1c6a7422d829a08b427fd43f1a2d11ae27b8d2a845b01145648447029a0cfc00485f907ce0f542f4801f09fe08b4a4d82a308d6139c7429391134511ae23584ff07aa0f9c11682a3191a28d227fc14d0bf217c42f485f509fe073c0e691f30bf2111c2f4893898cf17e41f385f107ba17a42fa81cf03960b94a2a49a389ee3a6227fd4791bf511ae27f8895008a09e400f844700122b240a6833f134611ac6339478991b07340e7944098cf13dc13785f9039a17c42f485f5039e47cc273939109f22ea68d991ec88d7470c13c826f0bf207340e485e9039e37dc8f984e71d0a118c3448eb92806360c594809f08d5268e223814d0bf207342f481cf009e37dc8f9893989ce287a27fc04504f2111c564814d067e4344027804d0096385c6fb8dad2886262c01f8e631b06064c03e43899c0e39ec5618d96867f07340e78d23067e) (q (ReplayFast.packedGroup 6 0x3b240b08ceb093a3b745d6808d1d920584675849d1dba485c593416186ca3a5433f808d1d9207340e481cf004a0584758848300363b74023806d03b236e46c9818b00f622548e1846526de14d42628f0082c31aac1b28e95004a19fc0468cad0382226c7cb8089262a225444983950a0e140428491c30e8e495c4ca846508c62e7436986070a4a248c45689a1122a058471387711dfa023476485f107ba393c3bb82cd1cee4bc4428920682c3013c4c290d3049622143bb87d5063a0aec0b04f978d56357402783651d2a00949fc804f03961d1c8d980db00ce0abc1258e269137013c1b28e95004a07240e781cb1a4e226c6ae80bd236612dc033846301b6389c7b0c93106670abc199489b86ca3a540468cad03821166027802500f2225444985070a02470c92b93d917390d960468ec906ca0234764849319d6123c76e8f611b26065444d8e050d42010c0e781cd23e6007c23d8eb1009e124477686ab039601ec449874724ae2e74074880d0ade36e4780806b1c4e434c1af8459037e05ca7b0c89b1c0a010c0468ec9091e3b742488eed039a07244068f0116cf1584262489b811a3b242498ceb003e226c6c98041011a3b242498ceb003e1244776848f1dba2d9c5d6c80d1e012d9e44d8d93011a3b242488eed091e3b740e681c90ac204d41a68b27903239da44dc08d1d92124c67584911dda1a0423d8eb1009e1aac2478edd195a070492e8893101a206440092571e0239dc7838b9d01d215bc7cb889b1c4d0d960a78d2686671d1c12541418282224a0a7c03d09b64a6a050c3e707aa07240e780bd018200ec152408d866635741b2814f0902053c0468d27007a2c9c58e8e2719d60ccc6ae8049014238140118cad038201e415c847f1dd92c9e1998b26963b07340e7806f0035053e28685e90bf2139474a83331aba0284702808d1a4e053c94d826f006233ac02485818d1a00bc93e4333814238140468d270a1a17e42f481cf03960ccc727814f04de2c74034858101aa3a5427282af05a60b2c017868d25363bf471380310d6633ac0268f6104612c761998e4f03962c74594c2d301b52c7675884f71df916060468d27007a07340e7806900350cce050808d1a4e14341f383d505de0a940a7c5f9039217a40e780c1017600f427240a1811a349c28685f9039a17a40e7803b066602845948db88143053c7588b1d011a349c01d81c9039e028472782950175028602e8ceb0b02389c0a78eb112f63c1c050807d03063772050c5811c4e053c75884f71dfa1b0c05086b9008e224c1ca874724ae2654126847528460d7c2b78eed23ce1dcc369867d1e012ca60a78eb100ca2c7627c8d5c829f011c2c08e27011a349c01d850d0bf207242f481cf00c601a46758d5d029e3a542728025018609bc14a8e4f05663eb403c8eed112e1a5435f890326be0bf20a7c06d1b7201a46ae806319d6011c2c08e27011a349c28683e707ba072c58e82951c9e0b8c1598b6508fa11dc76e8bad0316051c0a745818b02019c0378b2786ca3572050c08d1a4e14342fc803b0bd2028258ec03b0bf207242f481cf0186433c2724581811a349c0e7803b0a1a17a42fc81cd066747cc050c4e52535023604e808d1aba02845938e26814316041998ceb011a357428685f90bd2027427581cd0392073c05091f31d2a130c594801b007e4b9c6ee40a1803e013403c889324ae1d1c44a85f90bd2027427581c9039601a40328eb11b721ae48698475028e05145b38b1d014222122c0c33319d6007c0468cad038238149ad8eed0d0250fc713804d0b0201e408481d6a87f02346ae809d164f019c00482cb164d4d6e0468d5d013a4d6c713893300ce01129adce0526b63a541998ceb009a007c0468d5d00f2224c3a392572847072c23f84951d623b7435c90d3041611d4125835f1b7215bc157827ea6b70ccc675801f011a3574a4d84e91c9e24ec499889d1c4e4bf60268078866702349ad8d5c811b14342fc85e9013a13ac044808d19d613e475884811d2a123401484c31dda48fc49a88a3015609bc19952e783a6364a046c09d011a4b9c022806f06c94b9e04692e709fa3bf2973c2cd21ce0d9627c8eb0811b4c5494280890092389c27e8efd011a36e400f9315112a224c8e1814109f20acc7588e4f06ca4b9c97e8eec86cb007c28685f90bd2027427583651cee4bf4776923f1d2a508c702876f27fd508e2f485f500861a84a00847d280f116412083490acd4bf6362878108fe1b6474a867925f90236713808d09fa3bf428685f10bd2072c27c80cd1d6201b436284790b1a3b746ee865b0c9e2832046c04909f23ac4889800b0d6e023498a4141914e1d1c12380cf028200329ffc6ad28194f16034944aa65b4cb423153c18cf61b4a593c1cf0396019c06f422f8392072c59381c9039608ba9bbca0d042227ca9adc05d23654d1e95b8a77266f218c54c52b790c221e453e52739c863b349898e1aa4a70f9c1ee804500ce0b944d14ed19da232d2873c06f27793cf634085809da313f4760c4f91d6939a64038ed09b9b28ac514885d143932d62fc85f10bd217d46a991ed09ee353a648c77b15912c9e59389e1043627ca593c22104262832439ca1d145221cc5124acb839a072499b4ac987aa0f745648a2508aa21e450e4ac98be217a432f4a93839627ec2fc83e70be2) (ReplayFast.packedGroup 6 0xf8e022806b00121a6c00784f90a12033c6d48db11b761b7c36382f98ef61d14157823f04de0be2067c6ab008e0914004869b07aa17a497c80e926c60f8c6488bad1dc23a3477486df0ef613640674c91848a4d8c0048e891d9a3b5436f930b1cd12eb6004848f1d321b7ca39928887c709149b186ab00121a6c00783e30bea19fc94c84630e9a12dc40a8bad04820d2c64887a900ea3c42648c3d50bd2268436f80ce975b1dc471b4b638d5607046548cfb1a022eb444a88932386495c23a80e90a02141c27c8d1f1a36123ca4493f71a25287e3558045008e00241f383dd05c6287ca44801f1a1633ec68389870a1213e44758d2b1a36251436f877b091e11d40fa8d1f0ae634ca50fc073008a01c43558047001217e42f885e90bea072c03c88930e8e495c23a856f143e351c6a1931321a647b41af86df02e62d8c6b586c30cee1e7c4038d6696c701e4449874708da4a546ab81af1a91287e3558045008e01e4449925708ea15bc3a383dd07ce0b8c03980710012072c28484f9143e394c7068e430dbe434c3bd835f03ea05cc72d846d252a391c0d78e36943f13e400485f107ba435ca4b8e1b0dbe1dec49cc0dd03ea2142453c4b7248d050e02280471c96348c6ac801f00f2224c3a381431b6a01ac71184598d7226120a1c0091c96356469180450a123bc40068b9b00e604e403886c702860abc64893828287002400785091de21b1c023869b028608b6137823e8287002436f8089003e0f542f48079112a224c44b88a124ae240c05592f905fa12dc77c874d019f486c38b400d9736011402383e707ba072c94590f100f2225444991e924ae24e411682af05c60ba4035800d1c96380c6918d591b6a13c413c8089110a19945b1814308e90036022804721e201e444988a724ae4a2c355847508b235046828da30112033c0a1800c88b3011402380791126495c3558475114e225422c8d471a1636a404488850286033a22cc68128261aac00481c102121dcc6548cfb08b250ec68d49399d5a38fc50f920f1bed08b65cd8db90bf217c42f485f5142e08b47028dfa845b011402390f100f222548f48ddd045a1cac179920f1de108b69458045008e072c49c810904f208b46ac4e059a8214247034ddd9c7e351c2848e529b732b24878928b008a011c00486df0ef650e46dc8e4b1c7601e433f88952386118c3a284b70cd601fa6dccac900121dec50b928b1b2728541798a269abb1acc989824b057e351a693ce231c5608347094ceb8dbe1b143bd87448283354c6d88d1b1c362eb400f808905660502656c67d0f3e359a5d6c07d262a0d1a5cdcbad1a1601140348d4700de383402383ef1736394a5d6c04507ba01a41f3806f05c62e6ca268a1697370f74022806907ce01bc17180090dbe1b146488744964f386c1598d52863b00ec18e49a187ce0f7497890ab09a5226e72d86c10d1e1b643c28779113612243fe8e4691372e6c72945c3808602321b2c77d06c914ee2b084c5901a38221b4c5c308f10d9636382cd27050d1e68181831a010c7634d82a1047d0c6e26e929a857700d40464273a49e270a0fcc3d50bd21c7438d8697107507d636187448147011402e80631c86351c27c8e3e811b0a5c8bf4009811a3b240518ceb090e3ac424f8eed0d56127476e81cd03960024498925701d220046dc8f071032017c73b8381035605ba004c08d1d92028c675849f1dda127476e83651d2a0024702868d005e07340e48465261214d46c98033025e06c459340a381463ac402783651d2a0024702802f00f2002470283651d2a1a3401783d50bd222548e191e908ca08cc29a832b0f6a3c048e287c682c349e492e40a386ca3a540048e05005e023476484831dba0584051807b03363772051c1610576364c0048e05011a3b242428eed09063b741b28e950d1a00bc65683eb0bf207340e081c90be217d40e58895238647a423284630466483c29a86070a6e0cac1fb813506d2003c6938273097a02940518885063646cc6ae89e103ee03b42ef81f51bb907de0fb81f91bfd0aee0468ec9090a3bb42418edd06ca3a540ec8161808e01241a3400986ca3a540468ec902c2003c00e803b006a00fc0048ceb1b260aec7588483090a3b74776819511da24ec44e84ef00ee389c02493bd0596357215dc161007e364c01a8ceb003a0d9474a808d1d920f542f4804f05763b7424d8eed0cfe13149ef84651e0214d434f889b1126495c29d92f9063914ee65681c102c200fc6c983651d2a023476482bb1dba126c776867f003a1314232853b08c6181c01d8d27097a00d467586ab1136224c92b8b9d0c6222b44b2856f001e07340e58db90afe05c40d788031ced226e0b0803519d6013c3bbc01d00f113160468ec905763b7424d8eed0d56058401a8ceb009e00fc6c9801d001e07340e589311276495c44e8b9d0ade01dc0bd817f02e236e215dc161006a33ac027803f1b2600740ca8077011a3b240b0800f0076002401a847306ca1684254878b0d2a33ac449925726324f3c7834161857621240b08eed011a3b2424d8edd05760d942fa85e90aca1a541ea8241069639dc402831d9e0e1e7c8e287c28577023476481611dda127c67584851d62013c1b28e95004a126c76e8f0126de24ec44e82bb20b2364a15dc08d1d92126c76e8f011586204473b4161811a)))) (q (q (ReplayFast.packedGroup 6 0x12dc270853b098a01e444a889323861d1c1a392471c26261c00d8069066514ee006814505f2027c58e853b098a01e229dc00909c212dc44a8395238626541a3924705c2384a262c1cd039e0f8e023801a85f34a6c0064145813e003400481c9039e00740128023004203fc34c84e108e2030c23e82a11c0214ec6b840ff863a37ca04fc00d00e6002404f86df05f2051400e8025004600841f1850d01fe07240e780c3054237cc6b8869908e2156425543e380e600240e481cf08d6030c150810b1be635c434c8471091e15842628e00828b01cc00481c9039e0f8c2bc80bd063602ec410826f054224ec0a2810a904312dc923846a8af30f8c2bc889500f201f4027804d0092012c6a78e171b5a0ebc6e8837d0332398a2bcd1e90af2143403980090bf207242f885e90bea073c34c84e108e2030c255855704de0a849078dfb1c12013c355867d00f24c849cd45798a1a01cc25343e38012003c01e803b07c615e425b88212386491c742846b1be6208e3b9941287c700ec01e800f013a17e42f885e90bea09bc41091c323d2483c6fd83e31be52086410889500f120860e781cb009e01340248ba48af3072406043e38cfe070402786ab00f2224c1ca9257132a11d449c88211046220217cc0090392073c71f804f0d560ac403c8895072a470c8f4899505f20d1c06184fb0da61d340fc4347896e13849238e3a85f3002413782a1241e37ba158c1c9039e0ac20a2c2c9241d027e00681cd0392072c04f82f907c60d1c75a86a70eb60514106867f132226548e1839508ca01e403e8535008e012c0bd8dad02de0df473181932682360a0a2c009039a073c742803d00360514023940c868f027400481c10392073c02786ab00f222544498395238647a492b899508ea15e4657895912723a641a384e1241e09bc06149398c621aac33f939b1272118a4acccaf0c621aac04e81c1007a00ec74c8e070cfe21649cd8939895e4f622bcc0090eb613dc1068579007a00eca3b4579a53611ae26e84e11d110f8e00481cd039e00740128023068e05142848fb9066505162fc81c90be217a42fa81cf1bf6051474243478392073c74c81451c0d0cce0e481cf1a9605146a042f9813e0be46ee42b1803a0ac217cc0672365027e1f383dd05ca027c71f8e530a12268c6a342b1804a008c71d8def028b13840a1c2a10185033e00791b2813f027c026800d013a07040678caf0286003c00e803b00f2381c15c8c668287002418d80cf1d6a01cc00481c9039e3b343b994131c0e0a8406180ff89c2129a067c04d001207240e7875b262626bc4a088eb0cfe09bc1ca8079003a030c26e84e108d63a2204fc00d0012383470b8e2b0eb6504c18e8dec801b0034929800d013e002436f804500ca019c5cd804701fe033c68b8e171b5a007c03c88930e8e4afc98182af03ea3af2067c045008e2e6c006806700ca002436f809f019e03fc1ea81c907ba072c0a18d0b0ee2340c22a92608287002436f80c70be20f7400f8079112a224c1ca874724ae26540a18da5257e0abc49c41438d5611d4318850d00121b7c39181c125f203a42bc8143257e434c157814503ea32cc77482b1091e3a820a1ce0d1c3e123ca0b8e1281ff3ab46918e231b6a007c35c897b00f23be4449833303e9033e04f80090dbe0114006806500ce2e6c06780ff1d5a388c6da897b03ea3be207fcb9b001a01140328047001e03fc4758395128a01e403e9489003e00840bd8d171a0233f456586ab01d2347a07fcb9b001a027c06780090dbe01140328067270607d407f8e171b5a4c0c75e40ff808a00340328067008e0be41f1801f00f2224c92b80ff0ee6386c6d8897b1da903fe6d492f91cb5033e022806500ce011c15780cf1d5a385c07f92be819f011402380cf1a46388c00f86b9065d033e0228047019e03fc95f8e0d0ee6289a07fc045008e23ac1ca807900fa007c1a340cf9a36386c00f92eb257d027e00486df0e460114006806500ce2e6c023877b143e2d8c0a182af0e7601140238b9b001a019c032874d019e19bc04f8d231a0e0be435592bf0f3e1d1c697898f0cfa1b4a04fc045001a031c5cd804700e6007c03c88951126495c04f84a7173601cc2558045001e002411f870f0e1a500451485c51415027e0228047001207240e5928b142a27ec48089e31456027c31c92550e16119c2558427110a116c5148a210b4203fc30885270a9a25648c089b304024be44224b63973601cc00486770d32129a50fc74d0d860f8c7568d171c2e36b475e801f25d64c0a1f1c2f9003e0f8c7118db512f63be21f1c6a5282601e4449839524ae265436992990cfa0f8c6d2919f1b7d0f8e35292f901d2382c7198ee91d423c5c94385571d020d2ca1242f99a02341c4bd8d328287268c00640cf9d5a345c70b8dad003e01e4449874726063af4403879f1d7100365cd800d019e050c756422da43617c41ee88508287353c71f8d1700124c54449874721ae385c44b89030d36011400781430dbe1b1c17c8ac88287345c6a78eb50eb60adc004869b262a225c481822d05f9033e004800d0d362e6c022804702861aac50f806b16c6007c03c88951126225c1ca91c324ae240c4ca83e31a8e34e40748d57019e32d46b0848f28f9033e023806b1a724be46b58d470d56002434d87230dbe033c9448cad2735) (q (ReplayFast.packedGroup 6 0x1de4235c6bb016f02dc36f83d50bd208b43a040ff848a007400784ff196a033e026824500f2224c3a393131d8249ca04fc00f008a00340678489009a1afc01d8039007a007400780090d1e027c07f8d7100f2160444a889304de470c3a38859262612dc9c88d9681ff013401d801d001201e444a889323861d1c98980ff01ce118c7008ee1096e1604137939081ff00ec00486650d1a092c70382af0d1e0f542f486df0ef21d0c11680b78e2e02dc38c409f809a00246bf8df31d1a027c92e92e92402224c74c8e9d0e8e1b7c33b879f1d421adc4c2946a819f0034242800d001e011401d80cf091200f400e80ff057211ac0ca807d112a470c40b8e5f1f6237c2235ce8d1c0239bc34684b086d31a349ac42f985f2273408189e885f3041c08289c2857317d400780090be20ae207fc00d001e011406780090072122435f85f10bea362c07f8d7b0573262c86089a10b32474a07fc00f008a00ec01c8d71007a35fc3468d87003a0034004819f00fa225444b91c323d2240c42c8231096e09bc9c8800f008a00e46cb876107ce0f7407f81c185d2095a07fc1cf0396037c1578d6f08820bfa067c00d001e011401d8039007a00747098d731bda1a34a50889523864c24a4f409f832a3a340bd817f26b90036006809f1c9603fc74880250572388c17c8ead03821ae40268079019e521444941c1813e0ae4711804d001a00240e0831d1c050be604f82b91c4601340068e4b01fe3a4401280090392073c17c800f00d207046ac80791c06225444982a123861d1c061934b068f12dc9a242f9813e00340e681cf05f2380c01d801a85f3003415c809f1c46392c02680ff1d22009403c88930e8e4c4c77886c5112a47a48e181c90d1a070423282330072363c9848105020e3b641b48aa28573027c00680ff1d22072c15c8b1d007200ec6c78e030d1a12c417c8e73009636d4a27817b035e01f476c88952386039a17cc09f001a03fc74882b9163a00ec701868d004a072403c8581112a09bc8e18463096e030215cc0ff00e600240e481cf1d5a0ae470182a10076030c26e84a68573013c07f8e91038200e46c7868d009e009400481cb00f212c444a88931ce6470c8f4925708ca4f7c98482330a6a3bd476c832b0d2e1f243cf8ef925f236d40d7944e838303fc74881458d1a00940e481cf00f2160444a826f022f470c28280c281ff002401e84e12535027e0068073001207240e7809f028a045c00e8025004611ac07f80c308f60a840854117828a027c0068009022e070415c84fb038200242358473163a51a401e80390076352c7448d7f1be60124a238079032a225490091e905f23a7215cc00d013e045c15c8b1d007a00e401d8e3b1d321d6c1a342b9801a027c0a28117038207340e782b923e611ec0018ecd1c86386c34081f88573384c8d9804d00f238eca2682b883830024235800f2535045e0a2809f001a002408b81c1001e011c034831b1c8615e470d41c1822e051404f8009038213ee1c58e1b009a13ec29d91b30af343a46a9453b80120e2e1f383dd071513ee00483e707ba390c1c5d48719d5070608b867f08b6051404f800d03823834721804d05c200e46bb81d90906391a170c31b001107068d9944d0382012403c82b991260e543a38995257e349a0e0cd43038207e602689ae822f003404f8b1d007600e4037867f028a002408b82b91aee35c46c3820d09ba365c36f94690ef634dc024858104de07e215cc09f163a003401d81450012072415c8895238647a441093df11da0b841c58003241e131613780c0871700242418e011dca0be6907869704de01fa170c06f07ce0f748d982e921cd0ae658e8039007619fc08b806f00f201f40248195031a0ae4a3481c1041a372215cc04928ea354a0e0c5f90be217a42fa8ba8828b027c006814505f2003c01e80390076070415c877305c251a41a3867f022e083494c8e071b2e1aa42588f111cf60dfc95782af071624d449d8903113a0b2417f807d046610fc0bd91e4871708349ef88ed1e1a5124a3d4117801e072c4c88995238647a41ca846500f201f4025817b071635b4a2781171ef10e2e262943c868f072c6f98d7f0d023a6435386d3132226548f48395248201f45988e5f02f6513c6d542e18ee600f401d803900120d1c6f98d7f1a961a040248079112a0e548f4899504661b4c19c86a90d4e3a7475082e11d310d1e3b9803b007200240e4838b248e12dc060826f09f622541ca91e9132a483c10692991ae21aa49ef834689f701e403e80491a6e063469d438b839624ec8e1889d132201e403e92990092012c0bd86a91a7235ac1c592ee898b041411943479c0e382c70482e18dbe1e7c34b928885730be427d800d007637bc01e8e3b028a00e46bb850d00e600246e4818d095a01f444a91c323d21f649ef82331cae0cac34b87c90f3e1fec72d41c1801a0be401c800f028a027c0e0807900fa0134025817b1ae6369408b81951c3d070600682f9007600e401e8145013e02741ca8995068e0ae402681c085730e544ca8895238600247068e131a4e35cc3b986df0d8a4f7c94c8e2f0d521a5c719879f0ced0706340889523d208cc90783f7072a2654449874703820b849ff92bf19561d6412f82b901150d1e6f98def1bda19fc3b990c285f3051404f800d001207340e78b1d05f2) (ReplayFast.packedGroup 6 0x70202ac3e707ba015402280a32516018402e8d9305c6285a02ac00907ce07242f883dd0bea073c05d80bd04de12dc382944300c2017402f809f05c607d42cf80550d0203fc1c48e8481ff00bc07f414f816e033c00680090392072c0f98ccf19b6339c0a784a719be1a6401e84e10ee611c42e488f51989053e355800d03e6333c247814f19ad0b869ef8339232d053e33f800909ba072418d80c1007609bc66480e323d226449a640b7819e003400480b7056207cc6678cdb19ce332c02d82e1029e1dec66b939d19dd0b8600682b1019e339c0f98009094e1a6401e84e1290211c2158c49d159107065938e42816f00240e08061008a00c405b41c18e9a033c0068009039207cc66d8ce70d5607040a784dd016e335c060803b253209bc664899123d2038a0e0ccdb039a073c2538cdf007a006c033814189f232e2067c00d0012128424d81410ef2033a0a0c00d0942126c0a080ce828b1ae402d87472522092a0a0c6bb271e002204fc09f0bf217c42f485f51d9a3ad427c91ec813f0f9c1ee82e5013d038e017868d0461033e66d8c8d19bd02de0e481cf01761c3c05e409f8396036c7688cb50a123a92006c00d02821214004800d013e050407184910f0a033c05b868f1d0a0b84022804700f2225444991c30e8e05140338e1726263ad436f86bb0e821d140e082af0e2e0d1c1254145819e0024006809f02820b840718045008e01e444987470f0a1a3c8608eb51aba519470b4141819e02dc04f8009039605041588ea509620c746fb802306663ad43b083e31d0a05140238049220e353a1f1c009039a07240e784e10036030c023806704de01e46a78897056e5052199c2b1019e00240068141063a37dc04f868f0dbe1de419981cd039e0f8c0a244b18282002418e82b1019e385c02680b70282027c004800d0d1e37dc011807911261d1c9898eb50dbe1de40a283339d0a138426942b1813e073c0e6801b02820034004847f013e2c7405b83e707ba011c03482e306660c7415843338d7e4e4a158c33305623a24939802525d50cce0e481cf1c0e3a64011858100f209bc44a80c323862322158c1c9039e1d84158826f018612dc199931311d60e5403c84fd004a352a199cded1c26008c5cf8858856325046f685811c250506199809f016e033c02281410562011c004800d0d1e345c00f807911261d1c25880671c2e4c4c75a86df0ef2134e35d84d2896343047684333808a00340348045001243045494141808e3a9458e806d00d20502158d255096e011402380cf016e003423f84951a2e3aa400f8079112e255c3ba9244819f027c00681cd0392033c00f8021056252248788cfd092a2b0c68f8d0f096204d41a883328963003415880cf003e008467e9489092a347c8788ac31a1e1584199c8111a5d0ac6004800d013e033c07180210046009434782b1000637cc6b8849509c2380423885350ac2382425884f90665134e3a081c10e2d12c602781cd039637140cd864f00fa224c44c925712de4cfc2db8e0b102215bc2ba8df11b4601941c081788563002404f81438392073c085c2a10175038e01180250392073c24894891be613740a140cf813e0024071831b0216038c23980b7019e0ac465a8ed10a123b32158c1cb045b019c88340cf87ce0f740e582e501b611cc65a8ed1019e386a085c0e30012003434786df0ef21aec11687170e32137413782a10216002427084dd0d761de436f804f0e8a0abc15882df0b020e264828e8885630024270804f00f216044498e130e8e13d2085c04f00e6042c03c88930e8e13e43a28d41055e0b7c27a8dec845b0024071809f0392073c05e87150175070636f83d50bd208b2071c009001a430402780791132246c4498747112a011405b809f0012003434785f907ce17c41ee85e90bea494c17481c10d8201ac15886650d6234ac8f68dbb09e2022470288850482038c12a832b07120d7c0c493b28563013c03c889324ae17e42f885e90bea11d415891ed1b7613e42ba8ecd09363b82158c4f70a12354c69c849b0aea355a0e0c473292e513427a40ff88c646dc11840b7801a03fc7218009016e47ba07fc009016e00343478785092238ec24d8e47004a38fc23693cf1cb502de00684b1016e01a46a383dd013e2c741f382e31c1a013400686bf0012070468583ef01fd070605b806d1b52062c1ee809f163a0f9c03482e31c1a013400686bf00120ac403d88930e8e357407fd3931ca502dea21809f801e011401c809f1aee00ec6f7803d1c76003400481c11c7e02dc07f8e37241a12c62448e46816f027c0e08e3f001e007400680091c1a02dc72993fd23c102de35f800f016e01120e0c00f008a00e404f8d77007637bc01e8e3b003a0024006868f009e0da471b80ff0962394c27f8c8e81ff134c44d409f801e00341f383dd013e1b0407f853b03810da61b4819325ee237a29dc00f008a14160e5910688d7088410d8aa0848b085455240ff801a027c360800f008a002405bc68f0dbe1de405b409f81fe027c00780450012003434784b1001e385c71584ff292903fe04f800f001a0024122804d01fe11ac27f944d0eee224c3a3931304961ae475a44fb8be20f74429446b8f0a003c022868f0dbe11aa07fc00f008a00f404f80ff00e6129207fc09f001e0114004800d0d1e126c07f84b18dbe))) (q (q (ReplayFast.packedGroup 6 0xad48504d0f8dba266437b4d0b8db2496c35e884e9a0f017495c4d058d7a1fb4681c66f0db1340648988bc99fb1e040624cfba15a43644274cf792b622e2679c01302e933be030825899cf005405e4477887211da49cc7091271338e05982a29953169c8c94ca382760dba50fc61f143d1bee31d92328df3098c206870d060a20fc1a582a48ccf1bec33386f888ef1cfc39e8ca882bf21b443b8ca282231c2c858410d82be11dc2cd4005822200140864cdf860a098c21c873b0486323c36591aa99b7132c8914cd79056099c1f642ad82ae0ab2669c43b018e4f22190c1cd0642463a656c0d31959333e47988c2932f146c4cb4ccba30a02445b1423788121c2411b82aa84af01ac12b41598c8e0562664c09716c533163e18356998346fc37b4cbd8232049c00d4cb98a964b1265ac6df054932ce33593d0995f0f841e98354995b034400d4115822a006a3d4d22d233605d2191c3230f5132ae190801a9953463c191867691a342a421188d093471f8c4d14c918232006a647c2e518ce0ba2646c26905d90a368bc828d254131ee01d92d298cf019c12c4bada54245e401c92b497531cec0624ba586460fb25cdc66f0cd61fb25b1d22d230a2cc603280d8964f460c2244b1d88120cf49d74ad5807a11c2565c01902e92b263d28676954721a463d4a93867a0fb242ac6470876215250fc12b03dd282e39f867693670cf415549a38fbe19da258c61f0961268639e84b2930f10cc1f649858076432a304c40b0c1125660a3863503f9255e2b0823f006a12b2351c4690d45254e205917892731024182823704c60a9239ac7350e7219da27fc4df09fd02ee35c80ba8bb31ab49e045d38ba61762492c3fb124924be0268fbc923717fc8a649058d564e6a1f7c05307dd1c860088720863718a418d40478d16011a47fc21f286507ee31a81fa91cf008459848c988223efa44dc3f91e0921fe02693f289d3009c2744859805e48da418c02d2611208607a93ea8fb300f499141c780a64d2a076c1c701d91dde0e3887e8eeb0fec269422f8c9208ba38ac02f10b113d602d84f48e0b101c91546b7805a4f7a354c1a722d90ff61fe88308c13187c56a45f98c2e404a14ec03b053917d602c92f88b3f10b491a4579a27e1fd44018801225d0d0e0e4892e83d710140f541f38d3607ca0a0c3430281033e34e80ce8ac3010c867453b880e4292282c043259513fe32380c504c2056436187ec89bf10b4a0f44d38c1e43aa268c6410b8e1972262d2a1286202fa258d1792542024409143e38c12040c1ff81dc87bb18fc21a88508717185428e86588713103c85c43479a42347c2fd4339a44207f2199c635027a07f218dc5a323250b8625786070bbd0ae617282e901223ee2158c7152161090e21c873b109d07fe31c8851109a105c3918f5d03fd082e21d930083e700ec15082428383134426f85fa829f1a5c03a4143804a19fc355814300f6225444991c324ae11942d28b9c82871aac012867f0b6616b49998464828303c49e9410b809a4afa07fd1c323d23eaa067c04112a50326017868d08c9030e02f80ef034a05d205dc0e911fe4c7a05bc6df01471b143a04055842208644f94047867208ca022c4d90e2d003600483e707ba003402280471972028c66f80b70176336c35f805505c613f49c98cee80ab0154006804519c602dc0f980090176336c23f8cd7163a0c7401c8cc9197a483415c8cd28177011400680a319be011c0a040b7808a028c02a84ab00aa003402280a319be339c6678773008e32e40f980090392073c05b8b1d19960acc7d690d719ae239c2708903018609bc17e40b783e600f425640a3808e0154006804519c607cc00483e703920f7426e80b705c6028c66d8b1d08f6007401c803b19ae32f466480c10a8609bc91b40a3801a011405d80a300aa07cc23980cf288502ee004804707ce0f7405b82e90ef6003402281f309ba0154671831d09224e446648cd704de00bc91b8541019233ca05bc0a3016e481405b800d008a011c65c805519c6333c0f98ce7017633bc3ad86a70a12336c58e847b0072335c9ab8cbc819f00f425440bb816e0024363948c816f028c0068045008e32e402a8ce3199e002466582b300a602dc66d84f511d62514284933f19de33dc3bd9354816f332c667847b0716335c677939d090a339a051c045001a07cc004800f0635011e006804503e60024051800f0636003402280a300d2336c02a8ce300ca33040338ccb0d7217c42fa8597008e337c27b820b12f633bc4a38cf726f21b0c869835f23ce202467940a3801a011428281f2808b0114a2180550be217d403180610102017402f859707ba0f9c17181cb142e271c4fd8a23027a36a46d282b31a71027e346802f05c101561588055001a00240e481f3199e120c244847d19be339c66b87730cfe027c58e801d007200ec65e8cc905c233cc34b80a3132208343698cef0d521b7c944879f19ed028e8e191e9248e038c25b84c4813f11f466b848919ce333c2418cdf0ee6332c3568fad253232e44c780690e8e027c36293c508f20abc2c6824b00ae330204fc06909fd015606781cd039e02dc0a78497093a011402a8ead1d8a006c02e84f91ab1011600780310089015600483e707ba01540a1804500c2017417180090392073c0858045014601745138a170ee6) (ReplayFast.packedGroup 6 0x85c8554907883e241a7e1c4052585268613589a089a3184c26840478056011a76cc69128c923fe1fc88fe87cf0f9c00686eb07aa0aa2566c0230005023e02d808e83ef07140fb49bf80ca2b322b4c02f0ad1108621089be9957016c8cf435b881632f4655835a9dab3b547e18fd5056a3f1276aced91daa43ba5fbc77517ed42be34e8470a15b18b43178a12a157106c1994a4b949627fa852ca2910ae28aa84fc6cd0ced2b562708ad499c710241a48ce2a0eb103441f506787b20f3c1aa505f8032004c05f505989963dc282bc625107d3efe25384690ced3ef620092929f73025c1f64a1f8816287a02ac64900a9261e0e589869f6332f48bc4fab8c0217fc6314f978d361c7a7c5c6010bfe29fa7bcc625236202442624f178d2e4c3c38f4f118d221a541aa4f0d8faa4132783c10303412d5630286010bfe2d5202ac055138a087c4f0405580aa08544e14b438fa62d0a782ca130432277a780c40d285220fa77ec9c7043227ea77cc62109c93bd64fe89e10eea281a66dc69b272d292e52189591495180e1ec90c488d7180c3008a84848b336c894411580720452111c223048a088c559821f1641088e111846a848b08641224ad58d322b5271bc4350fbe38da549c5b515252c1e09481fc952716a42d78b06868b0d1454940eb904e0c7c0754eeda85e27b410f89d09dd31a9c3694c6f8b5216bc6374d2780ca019c6934ee5a836088410d89e09dc3291c1788a349d6b3ad450e4edd99560fb215bc2b70566419a76cc2b7056643da76ac2bf221d3b46339866b0f853b367be828321653b262da8ec89d833b0410c822314093b262d78afa9d83271410d89d0998b31f46624eb59d6a285a75ec3a3139d3ae61d28a64959700545654eb585e22852758c017001e04d2483c635028e0802269c0a50de6134a19dc90706753aa62118332841f072c6ab820e9d4b5014863911c9d431874917883a9c871ed47214e9d8b5a04f46b083329d233a4472f4e99a5b222cc0f3437187da0dc41714ca38c4a486a64ec41f1945314639f87ec8f8b1a7c3e24c4f989e32746284c4f8f66313a1b4c02506d1236e03d88db04613a56202922a9aaf0e1c1f640d581aa355a25dc019064a12ea691c4131a453a16059811d03cd0e1e1c38e849d23098420292c30876191c9168381279a03140e488271d0a0fb46b6933526c2079a6b7c0111add3a36008800f01ad3a2601a808481ab006400b80d495932b242fd47ef8fde2142742c0f51d031e9c1944e01883e38024b4c3f90c1625a273dc99f11b107a6311811d03d139de4648e5e994b10846524c4f8f62313a739d2ad08a539be1f8833a83d302d40f44e698d92497a731c105281d1bee73186fa9947233448b8ca29cc7233448b87d31945227e12f83f7113d397e20292b099470c641ce8ca29cb719cc2c44e5792120cea729c011003204ca727d37b286204ca725c41107d9391e34d87169c870fe46f881dc9c7f006400b80d89c770e741b74c9d8f6a3272715c42f1c55242e485889a9bdb1c346f688389c6f0c9c1c74e33884232943ed813f255138be00c8013017935de00c80bc856310441584ca58c6635da61ec097055130ee61d8ca5187937c60838df098771cbc3938c3a9c57100c22a4e278e1620da711c6b92319387e06282d32799333e08387b506751afe35f8676994b1cac652416d886605b2269d143199e134a70dc79f284a1fa2648cc91118135b616c8d6c9c2f09441714e13854a383601d8e0b8d2a0902704c6910db219cc3e241dd87f2182c08381dc92b3107c4ac4e078cd61f12702c0f50651380e02190e29c03051c31a836f215e07f26fdc307252537de00a826c9be71a443e24df192160cea6f7c013002e02126f6c2a9054a377601d92fa9ba300fc91e4353807600e41a94dc5881a34e42294dbf8b0a41c26ddc42b060e47226dcc40d0221282e39e8a0a99e736b467980be9b6b1b1c3a04db1801e04ba116c2e9045a0b926d6c015001e02fa6d5c40d0f82187441f4da5a79a10dc6d284549b5310044944da585a603126d1c4311b2f10046c9c3b108a5363e34887c30ce61b626c5c42b24f5361e67a882f19d9360e33a86710fd935fe9d8884f0c8635ee36587ec8e331a6c38c4d778fb621126b9c82b26e535c60b4816300352e964148ba495471b1c12c415f82be2a8a30dc61b23e135be00780d89adb025ca054c998b663262691c625223a348c36f80c49ad7188485887011a45359e3d6888095231f545484d61919a324645d81a08687182420581c90c46415c1a187211922254a63ec3530d3e0d5a551caa318f9357638e9074930f0c7c4c34d2f8c6a169c69746378c6e46226accccf0509355e032816e9aa710b493d472989821c52160c4250e520b026a7c42d230905b6322816d041d352e36487e89a931f5429285a5028e15fa6a3d21300f5350e2f985e70ac935063ea83398a4a18d419c4d338c1634ca69cd37b069a5012673c9a70062339a0d1c8bb034534de30583f51a67040c0ee415d82ba3e2a691c261213e0312671c2a103dd0cf6204833d1a4508d6204823519c51d0e36387428e2710243df87131071340e35e8d030fd134be29283389a57190c9d84d27863e0e32691c28f07d9348691680652309347e20481270166079a68dc085134e00cc0f34d17a0be3e9415f90769a27)) (q (ReplayFast.packedGroup 6 0x3a4a3a1c82b104e0b343a14755a63236343aa50bb807e42ea9a5c7f5114a3b9a98cc4e71d1f1ad43e2935e9b1b1f143e692408eab139c35ac7fb2695139e24d87550d2a179c2f9939d114a158c2738e8f1dce1ad46c68ac30ff239c235ac6b5009e209c2a586b71262495c23a87d117c1139e9ce87f70eaa4e7424d87cd0d2a22944029319127e470c74f8e7f09ce2b0c2a18d9e89cf00945698461273612dc27353b3a53638529cec695105620a49ce93af8d7a19da9cec49b0d2a229477588091e314e6e7818edf0fee002a452c829104a21244524e0d9e1e21246cc4d879b2a2124781434789960d1a3aac49f0eaa1e1424d86950db2339435e87fd19f11d5624f8ced0d2a1d546c38cf50db2126c35e8ce50fee33e26c3c69510522094424849b114b350c3e1475599b21a1434a88290bce2094413878b0efe3344678896d196e38343aa8cf9114a21249a9942d0f85229667a849b101233923aaccd90bce209441385f310861d54561834b0ad632fc67a8d870a96327a3aac7ff19a9139e41588250f0a1c5a272c04d0eaa2502056c5f70bce139c18e84e4800b376c0e9818d015a001445888a4a6ef01549bb89d893e73bb44ec8a77043a27ca9cbc3e907ae08ec120869b05514dce15a8baea6c7074c6ed52af8d7e1a8484f8e25255e15829b0c5f70bce170c87884eaa6bf1ffc73a535d8fe63bea9adc8071e314c0641488271d1e4d649808ea2a6b3200c3fa8e610f8a3a7a9abcf1326ab1fd478746f78dba1d3c37b534d8fea33d25d3ccf1199a0fa41ef82e5174e334235fc6950d7d2e9e15a8ba6a6971fcc77b53498f061d023f8c829104e1b243f8534580964d229a0c82b104e1d343a787411ca9484e3658e6524263aba65cce751cc239fc6be876519714cfe01284f2a13f20ac414909ea667478473c532d9cc23a4c4078e9ea64720ac41287190e2e0a8425b8cb70052491a0f6c82b104e1b1c3a581ed0e814c863b987591ca94c7e1a881f2a62b20a441386cb0fcd1c9601f87249b4f369c71087c51c624c3c3fa8e34a61f20a441393009b4f20ac2fb83eb0bde179c4008e351cd21a7c6d353098bde1a842f3882b0bee0fac7348e350f8a1fd47184da7901a38c22fac5f5091e38722fac7c51c6219f402791f1008613dc4828e2d131e26543619257072a38d42fa807900fa369c010817b1aea0d242ac92bc9a9720a44138d4a808b20ac412874d0ee61d9c670804519d94c0e4038cf4a6031b242c587e6a5f747c4350882b0bee0fac2f785e7240e19f475d8ee71cd2200478c52f99d3e203474752f78cfe4e12978c80d1d55499e3fa800aa40f499c3698773240d499e41585f707d617bc2f38ea71da639a493352eb9d761fd475f47c5905220943e252e99052209440387c51cb14b9e369932125f94b2e4499257276a43aa8fac06523e94b0e3568829104a209c449839524ae265487580dd0e9a1b4c3ea867d0f8a3c6295fc829104a3afc3fa8ebb0f8b0d2c3e252b190560fa41ef882705c6356c3a584f90d8a3aba957d1f10d8a3bcc137804d1c9a250423d87611d8d494e3be9252a55b01ec0cc8ddaa53720a441387e70fd215bc1af926da4da43aa35fc82b10521afa94ac4b7252700ec14a92b4a5231e24929528f81de06a40ba528b905617dc1f585ef0bce3a8c7348e86a50f20a441287c2a4fb007c0108cfea4ef203c76952558d4220a4412925496cf010c5b352739006002a930d1f10d4220ac2fb83eb0bde179c73486c510063c4c3a7800aa4bf1ab4026898f132a1d1c92b839521a611d409f9172a4ab155c3e152539056209492940a39056209c0515253852e1c6260fcedb23864dba3f8c58b0fe1307660e87d1183d493e76b88031cd949167728a0d14ee084c4f95241902a1fec74151b3a36639c291bc8191d55488634f87c2a427200c75f52078eb239043628e54a40319ac3f351f1905620a435086768d071a0c2a084c108bd47b6415882723da384473086ad041a4a6473e874d014547b641585f710520fac2f785e723da39a433b86c523e2200c75151f1841a200c78951ef9dfe083474b51ed8d361a7c8f286ad101e38c28f2c9ad23c3203c78151d38d561ab470c51bf900638d28dbc81910023a0a8d9c8031dd5371e40a8e609a7f371c6e590d71a7d467e33f867d1d3d145e2608685265a145a3a4c6b9038e1d24071519b880e20ea8cbc05b23052aae13d82308567184c555405380a60acc8c14f7b84f63dea8c9cacb16c51bc63788a9b0dea2a0a378c6f30de22a128c7c40503cd08f634a8297047946261a492d8a3071ab493b516d82063244699514d88060c2422a4477904e11da8a1c641085a48b289fc13b24660e746b04ad3804a1a14232483f8f5614d456281310f6e079441f8ad291b709ec46d4ddd8696377289dc409231e335c3a251238ec22502887c35f21a543de1af874721a543c614a856098f70a5463d50ef8ade43ae35c928e92db132c014946112d943a615784f4a1c72c1456c80a5155136c600b8db0a1b3076c867c9510ca92aae5558562a197101c41c49b388120f844d9433391364dd419950c7880e044277cc5571df1430e21c884ea17321d44fa50b390c227e2259c7010965338e03392048403109c100433d83920cf42f38ce29a9318d46a44143809e050a855c02322751c860e487209f8b) (ReplayFast.packedGroup 6 0x3c3c9298f028eab0d5c273859d1772152c510459d9052209491044e786ae03ec0f680ad0bce17cc2b584e70b76209c2ce8755126e17142878be2926f209c3e885c50a1e2faa3aacbd90fa22f422cec59d0eaa3bec86084f71e251d56414882726a61f9c361874389ee3bca2cec8271dde4d4c00544e78a6a1aac3b792c486af07b405685e7104e17cc1ab884909ce14d42b187430eaa00a42618bd908c216ec2e2893123862f445e9874713221f442ce8c9b126e1aac2898550993720ac41488250d2a19dc35e86d50e2e002a2cec8490fd224dc561859c926f209c77d93150fd6443c71247558e860d5c42485f30bce139c2b181ed015a20944138755123f130465847e98d561d9494c475590921fa449b882b104e1d5485d83490cd61a6c4598d291dde09bc14a8e510ee624144c9890309ee3bfc48f874a8eab21245dc87e919360c743aa4c9b9cf2203c7774bb99e060c7469849378cfe1a2477b47e98a6a2124561859d09421fa449b831d0d123c0a49bc7e9063a33b40278025173e4e122cec82509822f5c417859c8e870d5c42481ed1da624dc3a18ec6926f0d5c42481ed1da617cc2f384e70ac602b449b8ecb1772391464d8d1d179606cc5de4c9b904a132c5f4c82f17ad2ef614a92dc977314d449b8ecb0d5621247698689007e1d9c3698991131e470c3a3938519c206cc5dc44e786ae07b423984e7177a129c4248ed30e872b0c3a14bcb83da11cc4c28695094d2ef62738357007e07b40568bbd1c8a2f2c68e8295023f08ec96e811f01812f2e27381ed015a0d5c49b8ecb10923b4c41284cb17932f5c3d88bce977b00fc98c81ed10923b4c7368bbd10223b0a5dec937109200fc0d98bbd09423b1a5dece6d0d5647944c7874717712eee2208bcb178a1bd41804bb985de17bc1ef808500ba018402f8d55230a34fc9268db2935b00a4a33493790923b4c34d90bb0e87202c73644e786ae07b405684e70982130c49b874291631a5441588291161259e27b8efe926f1a5441588290fd20c74458c4f71dfe206e35d86768fd31a5441588251a521c5c3bc87b389ee34b23a1c4c3098221243a1875510920c7473c91e11ddd1d566888d31101e34923a1c1ed08e64d7c253472d8a4a4c1ca07466989ee3c3a2cece7f105620a41ef83e50d2a19dc36086bd071e38c478c83671779139e0f680ad088720945eb882710ae2f621abc1ed015a36242ce844306ae2f3c4128bd70f8a498a221c1ed1b12167405685e70be614d42b58d430d3e139c2218d908b3b13042618d95063a33fa273c82717b216ec5e893530fa23682221c82b104a1aac2218cff0aa21d343b287171b29110e33f831d130a36546bc84c1274226b21abc1ed015a36242218829104a1f0c0f68d8908e620ac41483d707ca0d5c12080350cee129c27b86bb1b31110e1eb85e7104a0f942f9869b0d3e31f46ca8d9f0ad613045e78bd70f6e2ee21c6c80d088507b627381ed0b4211cc25481ed0b4222940f685a109ce179c2f98563071a3a4c77b859d102239d22cec5410d12168423985ef104a17cc9af8d91106224dc45886690b2e36dc2ba859d0f66326a334c03521910e360f685a10be6179c2b180350d56467c1c68e9f0cd203a46de90c9071a110c0f64669927e470c41884ed9b3e4d7c221c8191cfd0e3640681ec81870d7c2b780c283db07b44038442866f2fa45e4424f9322263c4ca91c324ae0e544b341ed8eaa139c77d8edb1d26110c127882907be209c1f283370cd61a6c3f387e91dde15bc2c78db7071a13b402c8e75004a06243348e4d00f6224c44b9257120611d435881ed1de519a63348ef30f061d0a334c02500b21a2435886dd08ea24fc4a291c308ca1ebc33443378eaa139c77d824f1db63a4c221882b10520cdc39686cb0ced1cb673a8e2509da016c012929b0d863bcc2848d5b0e5a224c956472d8e8e495c4bc90d321d636dc1af856f035247d219bce751d261eac1eb85e707ca17cc1ab856b1b220cdc2a58bba89db127467444438e5a139c1278edb1dee209434f88290f86206c7778e930bee179c41384431c9a261469284ed099632c65ec8c9f90ae2f5a221c2ef0885206e94884438b8a110a396c24f0e5a19fc6e3472d849e1d5440d8c9f1322263c4ca91c324ae0e545e68d671cfe32c474f872d12cf1aac0129385268a2e7423185250c6212bc30389669acf093c4248d671cc2360424e8cd9009e008497bc19300f5359e424869f105220943e1853508ca4bdc016849d197d0d1e2fb85ef0bce17cc9488346993f1aac41288270da62fbe434885f17dd093e3aa84e70f8a093c77b8f190d56467c9e08e31193e263c94d86d30d861d5c7874c9fa78238c402d86ab104e1d1c92b84750ade443c3f5472d893a33d2127c75509ce093c4038efa849f4e743e284e7100e093c9da8d90849f3a4c34493c11c4a016c35c85e7104a209c2f980fb0a961adc2b589310e8e495c9de90eb0d8615bc77987eb06be093c397872d1ace327a9e0c829104e1b2c1bf87e8a77b20a441387e70fd215bc1bf90eb1c494ed627390bb069206d433583bd06fe201c94d8e24a73b139c3e28ee7100e3b6a9cdc8071dcd4d7e01a9319869206c46f78132868f3b7c4c28346979b3b9c452c69f1149110e7268e7507ae0f7c412882708a2110c5e4cbcd1792216c5e54d8da6b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f3c92347d7a13e35d23e7ca2914561bd439782fc8473001c33d86eb023e3a1c4b68d19041a26448e1823919ba2b4c3e7853507ae377475d880d0d6e3aac6c281b506921c9441f8daf0306374a3e7c2ef07ae0f7c7328dd3089e110450e4239823e3a1c11c849d1d561f3c47688491b091f3e7558e651d0e0bbc1eb83df0bce17cc75d85631ba6113c2a08441178d08e608f8e870bce17cc90b8ebb0d6e36149af849d0ac5001e08f82391d0e001c75940a7a70e485c9754007863a346401487cf1d5e4a4472080a71d6e1d6c0038cdd19b609bc34d803504820f5c1ef8825104e08344c889932386240c923945b096e35440f6805d010a147c19b83b508a1029e0038cdd19b609bc18e8d1900521f3c75792911c821dec0f684b7248e24d48e188a31322096c6a880e523a6505a003c31d1a3200a43e78eaf252239044158827000e083475b877b03da029c25b8e19248e49e497e40a78ef636d2003c67f063a34640148991132a470c45083950fae119403e807904de14d40bd80070096029c6d781d1020637446c247cfa522390434d882b10521e1424f8cdd0f9e386436086768f9f20ac413804d25fa224c3a393130eab522c75b4239905620a435f82391d263bbc18e869b2522349484f86771c9a00a471286a50d8a3bcc15a832f0e33121c674432f809a0cba11cc82b1052179c41288270be608e436286770e821a6c34f8e971e06120c28f8edf0ac60bee2a08bdf17c2216c5ed423984724a4424182fa8a373c0c3fa930f00150bee76f880d114a3c0a11cc7cf04720bec7288755236a1f5a17dc82b104a0bec77f87190a361bb217dc20d1322470c3eb848305f51f5e8bf86ed003a229a3e7c11f1d2e1a6c3acd359251508e641585f707d617bc2f382390eaa47bc106869b213e39a48f68f130f8a4d523aace550d4e502211cc82b0bee0fac2f785e70472394434d8e690ff6397211cc991238608e477f831d1a5a00a42418ee311da4c3470642399322470c33f82390906121c17d869b03da4c8c25b802508c50bee76f88ed101a361a11cc82b0bee20a41f585ef0bce08e43648e690dfe1a7c781880d09063b7a11cc75b1326240c13783e907be2094413823905ca1d5471a82b517662ec442e82fa84730fa441483d70bde0f7c2f990e70d9a4704037909f0dfe08e423c82a90572120c0b385988eab0fa41ef82e50d7e139c41382b510862eca334c11f1d4e1afc7638669023e3a9c35f8ec7105617dc1f585ef0bce1a7c73487c5249d1bb641588251f2d19a676987f5101a3b5c9878ec28ad733044d6454b90560fa41ef88270e82037436382e289cf389440388151c621f14708444380ba00d42f3929d12c63a221abc295177a08ec4b180c083db20ac4128e4683a720ac412869b052e1c7a08fc1ed015a20ac41383571d16074c6c0884908863a4c355919f09ce345418e8e970eca1b4c4c98903023e38f42a590bb069219ac459826f05fa0abc27b874b1d35152e6e78e3d07ae0f7c4128e61089e2eea08fc35709ce34540e98d81007e07b40568295023e2f2a273c35703a636044248e9f007e07b474580ad104a139c71e808d1d2e131c5f444e7813a110c1ab81d31b02212401f82ef272e0d24996444386ae07b4056882b104a1a542218e970cd21c5a0e9c35707ae179c07d84e71d2e0c7468a81ef104a152c42b81d31659152e4138b2f03a7074c6e744e786ae110c74986ab03da3a2c23984a709ce19ac34f854b1d464ecc74f8e9301f64e1c4078cb88a970d5c2218d8c89cf110c1ab8e9309ce4d6475144e786ae07b4745882b105219dc36184f71d35110e1ab882b10521a5422193af1d45110e0f683570d2a19a474580ad104e110c2638d15130a38f43b68bed28ca1f4c3e8926d1c290d5e0f680ad105620a4412882706ae00b427386850eaa1a542a584c117ae2f64231867712621a9435d86bd0daa2f543a986ed1e261f3c440454b8eaa1a54273868506ae00b407d81ed015a152c94385351a8611943e2893b1cda22742b584a119c115ae02792f68a9703ec41588290bce20942f9856b1da6152c5e48bdf0dde19dc36a8bdc8eab139c1ab802d01f607b405685e7104a17cc3aa869f0ad61d6435587d71da6152c5ef8bcf0dde4b123ebc4f3236a1fa23accec71dee13042a58bce8eab139c3428357005a07b4056882b1052209441388b10eaa3b1c2608bd717b2118c5ea86ed0cee24c43a986a50e8e3bcc44092890d86389477d87d721a51d5645884e703da02b43aa84c10eca2f523aac6ab09ce1a141ab802d03da02b44158829104a209c3aa89850eb234743a784cb135a3b3c5eb8bd912621bb433b88810d861f3c76b47558d56139c1ab81ed1052209472287670ea922c63a684e70dd60d5c01681ed015a20944138797130a1d6448f8ec68eb31a1435586d31322470c27989ad1a39139e1ab81ed015a20ac414882509ce3b2c34d87170e9a19a476386ab0eab4b1429a854b0f863b4a334c82b1052167636a867689cf139c45284e703da11cc2ce86d1094516761ab80fb09ce350c0f680ad08e619a425187591161139e1ab81ed015a139c2ce87550cd21d644588eee8eb320ac4148825063a1a6c69286770daa1c5a334c4c3179e152c781866921823bda3aac1ed015a139c2ce83570d561d542618551179e1dcc3ac854b1cb2) (q (ReplayFast.packedGroup 6 0x20a441586c50cee1a7c97c42cb889e11045e2423f800e130411f848b1dc6001c28680ad0bde179c6f0865b0c9e2a0211fc82910561b1433b869f0916204c9cd4151814620ac4148ce919e21b1433b869f19ea03863fa880d19f24c3c67240a3800e1d4c0518ce919b21a9c0708cd102a2154465b4151800e1434056929309fa32ea070c0070146336426087530e461bac28680ad05de1e445ea40a3800e1d4c39186eb0a1a02b401a80a301c20bbc3c8815109822f520a8c2ef0cf6018c3a9872307d20f5c1ef85e702a208e41748d4d21ce014c70a423981224a74042801b022645e20a8c2ef0dd60fa41eb82a91a2a131c13e8c0081c3028c070869f09164be4003850d0e461bac3c680e10d3e17cc2f3848b0ac6001c260850d015a028c3a988251926321c0a887b11dcd0546003850d015a17cc2f3848b0ac6321c2a0854309d903860518035000e1d4c39186eb0a1a02b41ef8827213e08fc07082951c7a1e448d584c1192a1cbc61740e1823e1d6401a823f04de17bc2f3882b0bee0fac734867b000e130437b899b23d648fc69a880109164d2a051c035000e1d4c36e86eb1d261a1426080a31c9a038411f898504de15ac69240e18d3e122c77b80071d26130434286dd0a1a02b42f385f31db6158c341893101c2220435986af1022389477d93871ce903862a088250f5a3222051ce930e46001c28680ad0bce17cc177879109163b6c051869f1dee158c2a08c868147001c28680ad05de1c8c1ef909f12ae38948d582b5185d001e08f86690146001c07087191d5d038635f849f19b9001e0518669000e047c415882901c23a1c75786850d2a054456187c51b0a3aec35b89310cee059e35286bb0d7a3adc75f86dd0f3622020a8c11f1cca126c75581510d7a201475f41518d2a20ac414867681c3038405186bf1d2619a400381510f8a3bdc0b3930f26b9059e77b8e930bce20942f98edb0ac615044178bde82a3009434286bf1cea0544712804d09063b6c4978225112a3bdc8e1869f109226b441889851ec9054635f8e7521ce427c165869f1ab63bdc024822509063b6a070c6bf014608e47798e93004a19a4003868507d20f7c726896d1a4a00ec17d834721ce1b348e0806f213e0ba415c847906be1a7c88380e10ade059c2418ef703e236dc76d804b02a24f1c9b743479cea39347798e250d660ad48c68483033e3b6a17dc66901461afc72682391de63a4c3e285991dee3894026931311ca120c60f423981461afc334882b10521b1433b869f09063bdc4048eda814719a4003811f10560f5c1ef8825104e19ec11c82fb1d0e3a6c05184870d8a1e3c3a68cd90e96147c15783370f5e11442cc8e1485f708e43348347023e1f3c17d8cdd1cca127491b42fb905620a4413848719e21b1433b87410d3e0bea3e7c82b104e1f143e7848719e21b143a082fb8a3e120c67a85e7104a209c2f9856305f633923e7c7c5023e337475d849d25e10d1e08f83470f9e1f144038eba8f9f047c40a8e64868f08e433480070cf60d1c3e287cf1e1e20342418ee28f9f20ac41386c50e961d04157874d0b32369c3d7c04d23050d1e3348483047219a41a3878f1dc6206473e478f9056209c3629348868f08e4334882b10520d1c35286770d3e0e34738880f17990d1e36880070cf60d1c8e189910da61d9c9a086c922010d1e003867b10560f5c1ef8825104e0d1c3b386d3132a0e543c78ee30d8a1d0428f8451066d1e3e9b788af114d0d1e41588291caa3924362936f0cee1a7c72c42398cd2001c33d874f0d4e08e43c7883f0f5e0d1c71e8cd11c72009443f86d3238626541ca84831c922034476892f0fae39621a3c66904721ebc41f878f0d4e001c3a787cf10fe470c4038483000e19ec08f88a70da6263c4ca8747072a0d1c74f869f213e4a2c9c68e14868f19ec01289ad248e22c4773869f068d22c60129247096e067c476892f22e601243eb8d31252635a23ebc69f10921f5a453ce611ce239fc47688491af921fe353874f0cf649d23e7ccd510321f3a3d7c83f0f1e001c3a7867b114e26444c791c30e8e4ba43e285990f5e336467a89ad0d6e32dc4588cbe8f5f1f148e180070cf61ebc43f8e151c6226b435b8d091aea22c614a91888f5f001c39191c311621a9c36e867b11660134126835f0f5d22ce70a8d45135a01a495c8d08916319ec1f483df055e0bb40858e15135a00946849295248d1ebe8e180070cf61ad43e28d4b1d463c6456987af2751229e3e280070d6a201c78c85d9278238c235ac7c50da21ad241fc78f000e1d3c33d811f1d0e390466e883f114e470c4c885d91c324f0495f48a7935a346414a8ddd25b23aec1a486b71b0920fe01286a70e9e19ec7329299132226548e18395135a491c68c84b7252635440248dd3033245ca3c7c11f090e1274755878f103239923c7c11f242e203475d42398cd208e4243866904721a9c003874f0cf61e3c66c86d3131e1d1c3f48e15213e1a7c24192f88fd30ad408545998bde17cc36691c100de4d3c1bf8479090616623e7c48319c91e3e3e786d1041a26448e1866904721a9c003874f0e46179c2f98ad3258a32fc424878f0906158a3c7c2ef0dd61e3c5ee47cf841a26448e1866904721f3c2418ce511da150465f884919e91f3e1068993120626448e18669000e1d3c4128827004a) (ReplayFast.packedGroup 6 0xfa41eb82a9000e1204701804307ca17cc27e8d5101f301740489107010a47cc156811501f10bee00380a305f647c217fc4f909ee3592056c0a3000e47c405682fb89321afc35d824199ba08ee27b8cf0815b001c2869361280217bc2f387cb0476001c70190f10a1a4d84a008a1f0146158418480ad092e17142e489f3198d02b628680070dd647c405686c30f1902b6003850d26c2500411f92411d1e3bea051c6eb0a1a001c8f88073014602b436a84ab0d8a1e3208fcd251a6a200c68840ad814601cc28680070ac209bc8f88241015a4abc08f84ab0d761af436082fb05fe139427b8e4085ff13dc70c42fb8bde17cc2ca8eb71e263b8c165c57317c9047e3b687531c9a1aec72a40ad814601cc286800723e24d84a00823f015a1d4c16584ab0d8a047a165c6bb0d7a3c4c77188051cf902b6051850d0bde179c32d80ac8483028c28685ef0bce196c3b280ac847f001c35080430bce17cca0340a7a176159a051c50d000e028c05393612802171411dc7690159029e05387650146289a053c007014612540538e4c847317bc2f3865e8147001c8f880a30d8e1254375850d0d4a17dc2f783df0bce1d3439c82390c921714a0084b709d64d8466580db256219ec36993f1132508e600384950dd614342b0815121e21e5a0a8c3e907ae209441382a906120cda051c007092a1bac28680a326c250042e2811f0f1a02b208fc7650ea63bca056c825104e0222051c0070a1a125437587910146029e3b68a268147001c23e8e4109ee3952044ca9b153a216c54a40078146047c84f867900de1b3405386bf011201cc003850d015a3a4c01284c108c624ec44e8479095a16346db804b00ee060c6ed40ad814e0224003850d015a20944138151098200943b28bd917ae216c28b411f814e028c35f8089000e047c7498e25004a1a1426081d3809a2e8a08fc11f02a3028c35f808900e6001c28684ad0b424c0208fc089014e001c3b2933f238626442ec80a30d7e139a053c0a30d7e0224003882b1052029c08f8e971dde0094261867f1a5200ec0a88eff0d8a19dc34f8f0303a638a402681f91ca20a5411d8079112a470c35b880f1b2a0d2473c41f98d5a1dcc97341d3823e20a441580a302a23bfc36286770d3e3c0c0448e97004a1afc777800721ce01bc90e80e5055e39446af8773009201e444a88972386240c9b786b705fe1fd476f8d95087e002c99981b525fd054608f80a30d7e3bbc0a88e29213e1a7c781880d1dbe01bc36684790b16499a0a8c11f000e029c74b84c31a52028c35f8eef0cfe0224012850d015a01349fe89af1abe4a4c728411f814e028c35f8089000e14340568829063a1a6c0e981ed0dda1bfc84f86c5023e130c6928d2d1a1a342433f81f8823f028c34d86bf023e1d6474940a78146001c28680ad07d20f7c0538e97068e1a6c0e98723213e38f417281511c29029e05186bf0112001c28680ad105200940538eef0d36074c0f686ed0dfe427c72686a50d8a38947798167856a0cba053c089004a01cc05186bf000e143425680ad104e19fc923893123861d1c4c88bd9014e07b4220874d1dd1029e0518089014e38a4356804d049a0d7c3e987f10015029e051909f0d3e146a051c08900e6001c28684a70112047c7438025000e1a540538eb30d0a130423189351332028c137816704723ada0b3c75306f5028e08f8e87000e029c75984c101120094342846312621d1c34a882b105222ac33b86bd0d82059c75f8e191d764e341a58e648113001c28680ad023e0fa41eb80890d2a1afc66e80350a7a382c05180a7055208e475b8443059508e641588291035029e34a80070a1a02b441588290b3a07b2051c089023e1afc66e853d04de3a1c34a80070a1a02b4415882703a626147598d190d0a13044d689351332028c3a687530ea9028e415882906f6206c75b4089800e047c415882701463a1c66e8eaf0cfe00d417d8eb309821d94053823f1a3200a491f89351332228c11c8357048208ec335826f01560dec0448eb71aa20b4c3a54239823e0bec759806123a608e21abcd19005220a41eb882507ca374c28b864f1d5602140db85c90366331211fc0a7006a001c28680ad0bce0d5a11cc0070eca047c2a88e86814f001c08f8e871d5e0bec75980350a1a02b41eb85e71c8208fc68c80a71c323eb46a8805d04710b2e27e8d50814f047c0038e871d5e0bec7598e410982143405683d707be029c73282cb1ba5029e08f80a6847f1d9433f896d157608fc75b80e51aa10bee08f8e87000e1434056831d03a607b43768d191c821d341378029098648fc49a91c31146264412d8d51047e03941068eb6847f474c2a840a3800e143405680a3047e0bec6768cd9063a07b42208cb70e9a4732220c0070a1a02b44158829063a1a6c0f686770e9a1a9436285511a590d1e41588291d2e3a6c34d86c50ced0bee24580070a1a02b441488a505f620344008f031e3207b437686c90dfd0bee41585f707d617bc2f38edf1dce1a6c3fa8e691dd508fe05180070a1a02b441583e910520f7c7778e93063a1a6c0e98d25213e19dc72684c31c4a1b1477982e502a30ad452340a3800e1434056882b1052179c2f980a302a208fc7498ef309821b1433b869f1dee122c76d85630a823b6c28685ef0bce376c32d864f190908fe11f8e9b0916))) (q (ReplayFast.packedGroup 6 0x226003848f015a01147638089008a39b493b9255000d022600380a323e202243658e0306964d6c35a80a3800e47c404486c10145029e2b789be811302240038e03069602b4053848f008a49a2056c495000d029e00380a3808a028a044c007008a47c435e80890147123c7634089800e380c1a580a323e21b0c044848f000d022600385c321e201142b08825104e3b3c9b08ecb0e9e50042e281510111028e00391f10d861af43648045091e39147538ed31c3a3b1c767867d28ad01160038045092e001c0708467000e47c405386c30d9202b436880a30a1a03e42e1879503d903e64b38eb2814f02b405391b7015a46cc053c0e1008a001c35085e70be6485c05340e1815a1b44022850d000e15848f886a1105620a42f785f30902500424b936101c24a243659321132e16545ee8be501f213dc2d28eaa81f33adc78985731dc50386286800728024d843508045092e120405686d123e215841f483df01c24c8417286cf132e20944138bed175e1cbc7718911101a3c3a070c50d000e50049b08045092e120405680a323e215842f788270be61b0c2ca80e11dbe3924775870f0ee62f943e88bec81c317bc00386a1008a120424b85f323e21b0c2ca850d28024d8405680a30ac2038408a80f9109242ec1c640e1800e1a84286940126c202b40518561105220943e180e0822b17bc00386a1008a120424b85f30b2a1434a009361015a028c2b08829104a15143e1811481f336146bc8d9501f2368208acebb1e06396478c80f98e1e1dcc16540e1901a3c0c72c870f0ee62f72056c0450146001c8f88e030d4215842f783df0bce17cc1a38499092e3bbc7578edb063a170c69280ad242e42ec19e8ef70ace3644a0085450e1e038407c86c31df616542b9936316ad03e67128e4d07d20f7c1728ef30ec20ad461940e19d5e20ac41492890e8502b602280070932125c76d83471d5e47c473a80ad1c4a1b2c4028efa815b4d0c27b8efb0d863bca022c0a3000e1a8402280ad2176038407c81150d7e4abc2e18eee822b001c8f886a51d663abc6c285c30d761b040108e411d6e059c70c40f981c2001c35080ad2176380c1a58045014614348f886a50ac209bc415882901f23acc75d8d850b8619f40108e410ee607e49038e19132626549448903072a3adc17e945b11ce0abc6a88daf06fa496207cc0ad0a1a001c07c936108fa08fca0040f9800e1a8484f80ad2612001c8f88e0301c21a842f785e7105617dc1f58e69015a0d2c02280a30a1a1a94026811f00f20e544ca847d25f503860038e03015a0d2c0228cdd19ea1afc0708ce8815b011400391f10d4220ac2fb83eb0bde0f7c2f383e5015a03e466e8cd5213e39a43628ccd071e33e41b38ba681f3011400391f101f21b04366921281f302b402280070ac209bc8f880f9255e3abc7208e190d7601348918eb681f302b402280a3000e47c43528115063a03e468c8e411cca386400f832f10060ad475f86c31d6d03e6368800723e21a942b0826f0d4220ac2fb83eb0bde179c73486c5264203e411d8e391cfa059c708423ba37e01344018e5d12823c4a08ac0070ac209bc8f88eb31ca239e471486c524c201344a08efe815b011405180070d4220ac2fb83eb0bde179c2e18eb31cf21afc7348114808b028c00391f1008a170c05689671cf21aec3618115a4e63bba056c0a3000e170c2869361280247c40219215047e3c0c24a8eef09ee3bfc3619266808b001c8f880450d9620ac41486a125121b04056874309ee3c4c4018e7c815b001c3508e03069620ac4148045251247c43608743000e47c402286cb105620a4350928909ee4d5a022c00723e21a84056811519a201143b08ce90d7633c208ac0ad0e9a028c00391f1022a1dcc3b0823b1de63bfc17d8e2c8477001c8f886a5104e1aec7778e25063a349400f92f3065d045602780ad0e9a028c00391f1104e3944707831d1a1a007c08a8e4d264201e4449874721d2037208ac6bb0eba3952056c00723e202b411d80a3022a1aec3618eef1c4a3bec18e80f91955045608a80a3000e47c427b8eff1de60bee18e86bd0f663c4c00f8caa847733a435d823a815b02b411d86d108e6001c8f886cf0146209c0278115048201e400f87b3063a259a120c89321ee4b2a08ac4f71c5902b636880a3000e47c436180ad022a38a47078e35063a03e42368e210bea200c7084115800e47c436180a3023e045472e880325d238e208ac11525f9047e36880070d42008407c831d0016365440190bb1cf1045600391f10d8615841378893112e1d1c92b890321a613d48758301055e0e8c3ea92c31d0503e600386a1003e49f485d811e815b001c8f886c31c0633e44018cd506964d32051c50d000e47c435086eb014602b417d80f919d21d94120811519b9090666883e907be427c3628ccd0f2233c41729372822b001c2b086eb07d20f5c05682a90d4247c405182fb01f233a43b2867b022a024423982ff199a09048cb86c3055e33e44bd8b3119850bfe05180f9000e1a844158829251208ea08accd119d220ac4148cbb00a63334366928905fe337207cc007022a158437583e907ae02b415482fb0a1a03e43cb854a822b001c2b086eb07d20f5c05682a9022a0bfc07cc0071c06010c1f285f301f104561a381151d6d0d1e2408006822b02b437580070ac2) (q (ReplayFast.packedGroup 6 0x156456a4bc98026003c0ba4bc790da2daa041c0050105250620f894083b7182c0ed41e18c1e0782400c0051001162e083858a978b01348684383800a0e0a16dc00505b52ef600293ca977700148e54bb9809a4c4a5dbc0331f5d1c9610e8d368def10a437b463b834e1c92100c63b04011b8600292e289ab135437047a99a421ea20ebc04d03ad0dc621883708977073425d4bb1887235fa5d7cacb19e510863198420963b102c7d846fb883e1bea548c3a5152118de0028b1c89e3109431b4027804e13c2161c00505850d16002834484d7190c908826b11d92e9e32188ed10a12d5e3218b31880e10bc597c91f24452cb64128e4a964f1bac88e439b87360c647374b158c7e214a236c5e908d92c1e320922c958f16fc330444985e211224a0c14712812b163108e26957716cc8b641ef8c4a07ba555c72f019a23ea0c8c13d1fd105de0bb81910336067478f417782ee3d1c0c78f2082ef05dc0c68ffc92c325845558183031a3f92555c9611e4205f479549618322066c0c38f1a83fb18d409e81fc8717185c1c5851d0e16258250fc5190cc126b631f93e48dd30c6471d45e58dfa179442985e10bda47141e986e88bcb0f3c1ed91c50bca1ba24cdc9a32415265e3f088b28ed310c413182e90392103c1f68325064e1da44c9c0af0166006a4c2c5110a151fe63fc912d0fee44e23fcc7f9100a458a378c6f1146a28ec3778a3c92f7144c4ed495f8c92144c58a8b049233257c48c496d8a1e281a4b3ccad05d102f600a800f0179255e21686411a42450c2cf81cb104a101c29d91c908a64d4435a4951828e0e7c3ea841f231525062d28d40896710dc91a426b84d612ca49bc4371161247e2a1885091cf101430c857b11ce45e2476c7e10fba19da473d14310fe167a46dc5a30a4a19547da854e8ed3098c171919d0ed20a8a468c63f085e2142459c643109922c63209235230e48b2455c6170cb907f610b841b1ac207f2453c40d1075229631f861710a2150c42945678c32404a14fc60b020e159a147c13d1a5d020e147829f07d9020604180810035074e01281d290ff024401c9186908f46141e792a0907f185c320841322f215eca189235245a02448c345438d8648a48e2414f829e1b7c3dc871e808b1a342a180448a5b435c942852c905f18bc58386548fcf1fb407587e68dc31b8404a84b490571ab402680231056093441783a500f520be34090a7112920ae02686810046239447591e9072a08cc1d5807a90370a6c95a4803809a075c3e14801807e472a0b0c16101cd1fd623193ab08c91fc6011804b00f51f5e07781a5006603fa3e7c0390ad11f2e0cf8e228f8b13a493c90d08f8701349fd47b38ece1a14017827b2889076e08181da86a710c4131831f23220c840e783e706a6006c6938e1683c30ffc05281e08f5b211c3f3479b8f364074799817f1fd51e6e7f18f1f02fa3ca23c8c78f158e0ea4562478f87560eb45db45b18b62169c5f147698d3601d23b0c01325d91d76430887918d91d6671b8a0a8eab18fc426475392ea17323a7c43510a50ade06382b68e87191c91147198bc22d8a37bc3b123f51bb683490a1057e3ea215bc2b71a2d1b3e216914c8d7f0fec69946b590420fb2357ce7308ad1a96217884e8d071a144b6467d935232a22e9c5250206174c4914679964e3f12272c5b109c919a626184c11ee5196ea02855b26f5134e8429059211d0fa61fd84d2854b00141f483d706060a92220c3030881193e30285c88a3710e428d45c9843e1722094c129215117de1e993048beb1c2c88e45f38c8e10ec9f28b628b9319544a888fe825304a432a45c38702115a2cec3b105fd166608081a08b2f42a425780cd0a1e3d722c5c60b0aef1ed48ca44c58c4a104c88e8111098915ce208870d107115ae2088fa2898b1c34262456783ba231c2a7454b819a23422a2c61d0a7b1c3493f451b8e760ba2277c70d223907be20981ee89db10eca0f44eb86320e7c3ea8e0089cf1e0c06244e5843e040c86c44b18a3e1982236c5f10cb9114630b9050889f18f42cb4443885a5082220c42b24c90fae32083e58c3219721c6c68715550dee30b92e086ef09ec07143678bc245e21abc4031f650d1e13c8f8c867b190c2fd42ff88024c1217ec30525c90bee460895d0a990b2e2639086849f19fc12742b58d861df49c142418d0e236a11fc377264908ee33586710e3507b63a39257273e09320b3c6810da5054602690d124f202b208fc40512510456320865c81f3101425840e189860cfa056c6851359028e051901f0aee422a051c5750ae640a2044c681120901160178464800f185c8cd4005811201140028ec3000e47c470180ad1cda0d2c769880d0fee028a056c8051032028e76b86bd1d8d001600380050146380c1a5884923e2124c248847b015a205c05140ad904e35f473a8cd51cca46dc3658e11048213ba051c005000e380c044834b1ce247c43ff88151dd61af476d40058112001c2b0826f1c061a842f385f3014642ec2b394010926124425b84db000a4e6c0038e030ac209bc04480a30d4242ec2f385f30ace124c2489401096e136c40980058656364477b8edb19d234942a280210009028e0448007092202b400384910112038404480a281c3203c1c68ee68147028c77b40ad815a201c73f40ad9dee39d4051c8111db5) (ReplayFast.packedGroup 6 0x10c82e83011e760134868808d213a1a041ca8995067e1b4c3b7909283af010c82e808d213a0c0479d804d021600846f28de907063dd423e848f2116424c27b84f903ae43421c1c04320ba023484e8383100e428a1c1c08d213a042c34e855708e2136c23e90932116022e04584588603125c085404380864854851808d100e4272101c6ad0d4e41a4850806f2439042e84d808d0057204c84e40218042125c015408f81b2080c7dc4047a136011c5ed402b811a4274010909b005641740478047a42e011a047c4bd2139011e40690a2804300ac82e80471f5202347fa8f3b0042023c180908b08f601a479d9069009a4274350909303f219ec03c800b11261d1c3f4810b21420abc36286df0e9611e406d843b174d0c0679d808f20d20134046909d1fea0084015905d008e3ea419f90930ee613dc0fc90a10cf601e40058893112e15843a3890304de042c18082af01b60984431886d01ba1c3454f433f811a42742478bde811f011c7d4808f088d053e40a9082811f023484e802b20ba379c047909309ee0e0a047c043091e426c406881921464854841402b808e3ea4046909d1fea00ac047800b029e26448f49411241e3dd4137803d09c24ad20a7c05b20d24274072852c811f016c834909d00561d9c1c691e91322059c3538446808f132419f905d00b641a4046909d1fea00ac0248f9d0212023c44a83951eea002c8f489950d32138456a920f008e09bc851814f0a5b4284353875b02cd023e19f905d1fea00ac047838c867f3fd419f802109910cfe19f84c99e76120484584f90926424a19fc08d213a3fd424c819302fe420c814833f262e41a219fc37d269e01ac12c908b0d8e0cfa24ccde70a5a41a424c83838706422a25ecbdb2135126629690690d4203f428484f90016428484986df0d8e123c26c877b0e821c5c2fc852088b313e47d4433f8a12428216dc4991e75023604684911f52424c27c832e852712441404287a1160a0627c909281bf426c23f859b0146275a046cff5011a019402e806900ce40a479d908b20d205fc010849521362f642a4408d850237ac6f3833f20ba11fc84582db20d2010c7fa84991e7600840ca845920f2023463d92d31c16002c7ba826f05260a1c25e88951126228492b90eb0146124484984f7098e428405582d3010e037c1018edc897b013403b4459867e417424c8f3b1bce0b6c8348ff5032a0084026814d0a9240a42b7807b11261d1c5dc90a1009a01ec449874721a60d7c27a82af04fe0814101891d05de010c3a384f5055e4b4c7058409133e332c61e433f861a0cfc834847f211613dc223c0e521410cfe13a830d8922424a140c495213509d6045909d09323cec026847f211609d42b790eb128e4de444e84f521a20abc95c8f7484eb022c84e84991e76008c24a909b009a09d444990d100f62f5c7ba42758116427424c8f3b004611fc8458495213605348148747133e26fc27a809102f60abc27b8f7521420dac48e800a83db13dc90c90a08117016c83c81ed1eea02443ec800b0eca022c79d86ad0d021b4c4c79389067d022e0f68f7500b641e404887d900161d9434080c71bca37a401185d90f5e26444c782af23d21d1c9078233050209d404584f7061a422a0f6c0c700b637946f481ed1e76013479e880283db00dc2408497134a426c2868819210606ac2cd80a30cc219345f141d3901e428a02dc1ed2112074c79d805b067f120484541ed867e07b4849433f867e3ea40e98f3b00b6422c24680e1213a3dd4356877320550cfe0e98f3b00b6422c0f690931f5a123484e41ed83a63cec02d84872115074e0f6909d067e4224346804d00b6422c2429093183e074c2c090a1096e13041379391001507b619f90890d1a008c026805b21161ab43d981ed135e07e400582af214233ac849433f8046016c845833f213a1a0423d81f921250cfe02d832f88fe422a0f6c04d02161d1c644408f91be0e547ce405b811e016c79d8569038f127c849405b811e1ae402d802303da424c0e38f75004e0cbc3438c1f055e002c48e90a083db008c04786b900b613dc85087c30d76225444991e90e8e0e34125800b055e4e4a0e3c023011e1244844868d038e224c46c89311f3a0e3411887151f52002c13784b71801071e35c805b0e8e4c4c12581c721420abc7d4877f01ba024406d899f00ca4ce2047c05b213a1a040f68f3b004e023a0f6d09d0d02515c35c8de51bd215a484981ed2822111c46c88df0e8e495c8f590d721d6124c3189089067e032426484bd130a149411341eda13a023e7ba86810d72016c6f28de9190e3cec0118c890e8e11640858fa9055e024406c8065205207b4047807a9913008c9fc4c878d021ae49cc8c858e8e4e2486b8fa88ad31ae427c8fa90ad242743408905190a263c9c48f748ad313e47d48c891eea00c49c488d9126215a46434c8981c2321e24c9088990b1dcc22340c38d72016c3eb88e5127e093406190ea983f1f0c9428bb898031e1495a871d286203025f5c80f21052fa642490a297cb206484d4bdf9026426a5edc81921052f66032806901452f5e0ca818b1fea21fc8144ba3892a12848448f3b09821a14012804f1745177e30684af0bbd133e04a84cf2345156e9bd94050ab617e25eac41320ad2f4e348868f106d2f3e2e2851f0cb12f361d987ea9797)))) (q (q (ReplayFast.packedGroup 6 0x5c844802500e640a4025802320ba2b0c4249083214606243448077112a470c23184c10986002c18e8f748047007c010909300e640a4025856f00463ea407290a109ee15748454023802e4224346802500f2160444a826f23861ca40114073803e15bc360806b00e611e484540739bce01ac400905d01de005c8448021212600940398473009e1f147ba803900f2129444a81a901fd008600f86c1002e42246f3849f1e76009424d84852136422c051804f131601ac8418801033e4174112807b2146225434891e901521b6200fc01f15864174010808b093e3cea045c08b12760b24054849b1db2426c40490a28153005c844878b0f0a41e41bb800a8117262c814804b002e4224346802f011200f4005878b20f2126c242851f270a090484d859b0b6100f600b803d2111022600b90890f0a00f624d8ed921364dbc8514021a126008467190e71f52009e27c908a8043007c0108f3b00c200cc0d880848043005c844801f15864174346802f131640a43608de71bd6012c0108fa91266319c16a9079047e009c03c85811eea225413780910072078c08b4021802e4224849898b2052012c346802f004241e47ce8581112a09bc13d91c30047002c23184b709fa4e448504021859a13f4850401fa106007c8458489102e426a00fc01f1e76420c36084730042338c902825704aa3ea4814941d03120a0424d81bd0b362b8c0668ab88043007c79d804f002e42246f3802100ce24cc072880120f2428482e86b10d1a11d4013893f1eea470c8f487ce80433ea4010801f1e76420c286849b2136067c0278017211200946f28de90a12140428390a1059a41e44578225112a224c85191c323d2495c4248b9d20ba199412080c90a8e14dc3fa402185023ea200fcbb700c248143608cef0862379c370905d0066005c8448391064a006c24f848d2126422c27c8fa91266024483c80e11ee9005e00f909d002e0b6a00fc0171e7600845db801f004641a200fc01f002e3cec24b909b014640a401e894726f2422c01093e924da2034841835f214606c41a683bc8047007c845802320ba005c79d8493212600f44a28995011241e499784f7214100f600b8f3b092e426c00f908b0d5600840748bb72051008e0108be9002e3cec24b808c803f005c2408f3a802f005c84e832f0042005c84e802320ba2b0c8418de7008200f48148bbd20d2013407784952136067c07d8de51bd637a40458fa900ca21fc8c38f75010e026400f807d1a8e1f2c2a48895112615bc2b888a10e8e434c1af836306c205e43bb82050aa6500425b80a901560fec12f83cc8117005c149909c807b008400b909d092a426c011905d1586420c0cf8073027206f406f4023802e42741978017213a125484d804f0046022c834803d2052062c03d8895112647a492b80e90d62428407e82931f5103f649982df20f224741c6800a807b022c8348021002e427424a909b007a12dc011804101de262c0359083003642ac0438895114212448498459126621fc83c93c31ee9022e00b909d061a008c00b909d092a022c84d403d8046005c84e8495213611fc8458491212600f4834808b829a40a427c8fa900ca09d201ec021002e427424a909b008211fc84580cf214600f484186930922424c2388535131640a42cd80a303161fc45e8889912de143c2db403d8d16008c855833523ed005e0108017019e428c01e848f011900f600b82030da201cc01090930956022c2ac940120b9005e01e90690406422c00b90930116417407e806708b1022e01e90690406422c27c8fa900ce094c4119078802f008424784db09b2426c7ba800b002e41741b5817b0316042c814401789ae136c247846908ce00f483480730042010407e90bb002e01ac0de89b5025d00f601086ad021200f444a889323d2495c045846702ce123c23d84db09b2426c8458f75001603a485e90290c7641720b3c08b08d204240108167217641720b3d093007a0e544ca86ad0ede059a045c021019e428c406909b0ab211f424794012116424c045905c807b00f40e0c7c320b9042e077804108ce136c26b89b5247900f6084803d004104260109083021220ac83c905d02162f147ba82952806074a085c02111261d1c9f4880f2052428c07780cf280602e45b34109a10600840858f750382007c101908b009e042482e80fd00ce01ac7d4902903121262085c02103ae080c08541d7a1060706834882b20ba21240e9410ba116420c0eb90a101ca3ea427c82c32126123c84d40fd84a641e4101908b0042379c6f586a12176420c0eb90a102163dd400f80fd001601d440790a3019e500c3d187a10382020c387884b05ba0372085d08b021640a40c48be50d5600845e5800b08de01f2085c021008203bc00d82c3213615640d4810b28010b0e03986d10042168425584db019e074a0ebc1d717c9094e129921d2141094e101908b0d5600840208de703ae426c40c9083058641741299029031603a493787f084a7008402080ef0d520df41298cad0a123ea20ebc48f03ad080e23e8bde82171c8491e408d901a426a01ec6a1217500860109083011a205484e4021804241e4046909d007a010e3558203211500f6085803d20d2008483c8043243a428423e848f2116075e27b90928087042c033806f1f52422c27c848f212500f60eb803d1eea) (q (ReplayFast.packedGroup 6 0x43ac86480a2807b205c84140278046128479d4023802e422400f906900a2008c7fa8027009a058434280728047009c02880232106007c8348ac320ba016c83c878100b200f4039d0c1001501663489218807b016c83c801721121a342d0804d004a379c6f590a30a824dbc9d38859126224ec0bd818b04de0a0c3a382c920523dd411980ef00720cac0968133061e078c0f282af05a20b1c2b1824707da14ac1af84be804f01440119083003e41a402680172112009c005868500f641e402c807315861a4482e90a30a824dbc9d388591262062c141874720523dd443f803c80f701440119083003e41a402680172112016c0b0905d15863fd2039d0a1004e002c36e801721121a1400f90690d6601440119083009a00946f28de900b22b0c82e8073214615049b793a710b224c449d818b0e8e2204164824b049a1e7411982bd113e24543744073803e41a4011908300b22b0c82e90a1004e002c36e801721121a14359804d00e619cc3cc86d911021e2c4988729212501ce1a68df30f9214d42af90d502f649fc1e04059803e41a402880172112009c00586851fea039c0268025032a4e8a013d0a100a2008c841801f20d2013400b9089004e41745618ff502c24974344889321461d1c1a58bb9047a41e2013c01f20d2428435980510046420c0268017211200946f38deb00b61a3483c81610f0e3fd4013909300e63dd41f78fa9090a4d44845814d2052069c03d826f0462236492b805880f701941878315055e0b3c226824b07da23ac410894521dd01ce3c3829b00724fd426e830f256a10ac64680be804f014400f9069009a005c844868d02c23fd402d90790f0e1acc3e28f750536009c7b0830e80a3426c24d909300e6426c00f906900a2417402d90790936424c00b90890d7643043c09219001619b4394848912620514845405180a240a401190832136007c834804d002e42240128ac309123fd4845817f011e41e403d88951126470c3a386b71772428c8508ddd21823dd40a8800a80a3426c00f90690912422c028808920ba1a5404790791772428492d90c10efe002c5d19092811f1a5424d81ed2125022600f90690912422c0119083035e013400b9089004a1a34869849b06be424c1de87c509f20cac7ba8fa9046602440328e7a80a3007c83488eb072a0704475839511ca470c00f90690046420c00b908915863fd435b90a31bba2f147ba4023803e41a40268017211200946f28de90046417402888e511d6470c1ca8945125e01ec84d817b032606247fa902901de122416b908b214643ac344863108c64e1425786070a7219f2028c01f20d2013400b9089004a2e7c0284059814e43aa028c02320ba007c834804d002e422401280512116122484d848526de424c85180870cca1a14125800b055e247402c90a106a22ee47fa907903aa31ec2618f74810f005c8448463106213042618ff500164c7c7ba4051803e41a40268017211200949388050810b019404780d480a3007c83490d306c20d7c27a82af12f240a4011905d21d615bc028800b123a42843768bb90e5e1cac13f907910aa1e1c5f640518c62013400b9089004a37946f4868515a6118c2928607095e01444b88895111224bc2bf4059855e007c834823d123a344c83c4051895e18c48148017211237946f4852508ba181c4b888890afe20c47fa8051007e221404380cb230e3ea2011c01f20d2013400b9089004a37946f4868d06d23fd401188951126470c8f4874724ae1c5406480e30466181c137832d0662009c8498485211613d486990eb04be0d8c2928631095e37fa028c52701da0b8201ed06921421bb49f34027802e422438a84b7003e41a402d9079009a00943e287291eea002c01c9391103642849fe8fa88047007c834804d002e4cec844401f804e01440118f3b002e422400f8ff5005a0164499878b1f52012403b8895238600f202cc05100463cec00b9089003e3fd4016907900b23ea402493a3004e008c79d80850112002a042c0231e76009c00f8ff5002e422434280e70936426a02cc02700a2008c79d80172112007c7fa802d1bce019c07284852142422c0278077112a470c35b90a300b2002c120868320ba3dd401d8bba80b31a4401386c12581009e0288023003e424c02c802701ca428427b908b138e12240df4027a126008c02c801f00a23ea44e381bf0912009a02cc0231e76262c814804b002e4224028801f1fea00b403b889523861adc8518ed900b23dd46ee905d0e520114005909b218201ce24490a109ee422a02cc0172112130c27480ad08c24174005853506962dc438687c680a3008c79d801f1fea064c0bf9083131640a2011c0172112007c7fa802d1bce1b8482e802300a23ea424f805920f24cbc850848d0a12422a02ccfa91eea424c00b9089098609e412d88a3126a13a2028c0e52142071c27b80a88047005c8448de70dc241743468061240a1b04677843106be007c7fa8031004624cc07282d505721234042908b0942055484d902900b201ca011cfa900460144054c48d211501468148051002e42246f386e120ba1a343608cef06be007c7fa847300e6022e250909a80e7028c8e84023802e42246f386e120ba018400f8ff51316420c4d381ad241a426a010d32f2141007e00f80211e761284246909b176e028a010c0212126) (ReplayFast.packedGroup 6 0x72431f8827280a44748d894250d2e1bf43bd84d515921d5203fc619039218f4a02911d0d2e1bf447687550e6e50aca14924309aa12d472981ee80fb10e4452407b8f6a0a7a03cc60b02060bec39240738c2e197a037c4070c2e10b48a1864108a619740d785bf12ad019e2e2865c80c7104c45240618a3e433202dc61523b1016621a88a480a71004946405191363404374402b87460e941cf8aee805300a4015404f807235dc097404b8c8235c4916404988263de2023c42f080e18845974045807e382a021c40f254100f61ec91a080774c6c41d40358bc248b2018c64127c100b612f82c0805719a47b7402989a619a416540238c262f3a010c40901d5007e32089ad16c5007628e865e802f10e458a4001803e42740a7801f002e000401084a721123cec012804328b2007c00b8021003a41e401e909321124efc84e4021802e42240008f3b004a0084845804f00f2007c84e802121161aac00b800121123cec0128895072a470c8f48995248e011494c4021890600a200ec01d20d2000479d8017211200940108995072a3e747d48067003e008c25384ad0d9a00aa011c01d20d2000479d8017211200940108995072a3e747d48067003e42744c891c3248e12dc8f48de71bd6008c05683771eea417404891070076036421b8cad253a02fc16a840f07da03d4078802786ce48b2011c00b00023cec00b9089004226541ca89912386008c845848321364dbc8518697004226448e180172112007c84e867f10623fd40008f3b004a26541ca8f9d1f5247a403e88af17ae420c7ba90bb0a8e4172011c02517fd008600f909d0ee200b4005802121360074834801f213a005c844820d21421b1c33f86d30d56422c037801f213a005c84484832126000479d8025004601e444a91c3247e3dd46f38deb08f213540a58815100e420c85180511066009c82e402d8042426c00e9069003e427400b9089041a428436380011e76009433f87670da61aac845848300de424c99f893b113a00ae03c8023809611e42c690288043007c84e801721120834850801d20d2000479d80210016206484180230092012c7d4902906fa0eba011c01f213a203485188192106000479d8017211207647fa802320ba1a7c85d4023804a09ec12085b310b1008600f80170002168425684a9003a41a4363806f08f21dec67580b705ba0baa00ec0172112000479d8025003e427433f81f921260074845848317bd00760008f3b003e42743568017211237946f48473028612a400e898f24be093c3a392572052420c86b8b9d035e029c7d4401d803e42743568017282e4222000c01f213a007483c802120d2016c82e80012126127402340018002002c00e9079004241a402d905d006a007c84e86ad002e42243b9855100463eb47ba908b1f5202440f982a100c64bd496484e31639000600f909d004241a4356801d20f2005c844867f0ece1b4c0298991131e3ea48e1805d015a3dd49c480912116121c84984f300024df48c14021803e427401086ab2116122c014d09b003e00aa010c01d20f2007c84e87710042005c844801f213a19fc3699395096e00a484984c10aa2002c7ba802d0916422c27c8fa920564bd4150905c805b005c844801f213a008433f86d30052424c2a88f75272a12e44c891c308ca181c8f484b700c2007483c8de92136128c406853710621b348518ff5010e417407182330fae40ac13b827120523ea44d5802d036227ec841832d03ed00b6071826f00620e4a014c0172112007c84e867f1322470c2328535131e495c24e84872136422c406883101d2428c7fa9029034a1f5c077888720b9008600f909d002e4224014802d005e3dd47fa905d1092428c02c8bea803b005c844801f213a19fc03d800b00e6424c3b284c100421b4c9ca85511322263c00e802d005e3dd48e187471fea417414a845f280642d48518bb706921504814908321364fa40d98fc120d1008600f909d0d5a1a9c010906880f7007c84e807b0576417403f90a1265e41a400f909d0d5a1df400b90890112428c406809f21363fd4245908b09f2030c7d482d316520374323923a81131df436f8017211200bc00f909d0d2e1dbc00b9089003e427433f93950aa212dc7ba829b0e3501fe00b90890576417400f909d0d4e01fc03990930aa23dd481584fd1f5101ce00f8073213901fe00f8757213901ee8498073893a2f7a02cd2172146007c84e8de71bd60a7494190a100b2422c245808c80b3007c84e84f7212612740464051869607ca022c4b7003e427440387710ec61d5c85190790016428434b807f002e4224137829701c64172021c04d009641a49a79028807b007c021909c804f470c8f487150192038c25b853504de3c5a011c01f213a1ab400b90890cfe24143b9898f0aa232147ba401f80463cec0228ff50066007c0d889a51f52127c2468286803f01147fa803d20ba008c79d801f20d2005c8449083004e426c246908b0176030c8144045807a41740118f3b002e42240229083241a022a022c01f20d200f482e805b20f2008c79d80172112009c84d80451262495c24f848d2126422c27c90eb1f5215bc05184f700ba06ac85090c91bde4d940b882d300220de41028b62807b008c79d808b00463cec246908b006a007c8348017211200f456192171fea428c35b893124ae))) (q (ReplayFast.packedGroup 6 0x16d44ef43418e5e285a01fc365007e0c24201914d08ae0f6c23a83410e1a111c1544475807e0d948a683db0612100c6f6834186820a6a233c46714a511ce2bc915e86830d941ab803e85d721ac514414390d6284201fc2eb06ca0d0426f803f02850bae1b283410806190c2178e2b10a2214c93d87dd056a0bac33682a1015a1f2441c434185420d94201803f0c920ac429082df08c23754321842f107a38ac42888530e0a0bac15a83bd19ae0d0441c446f880610bc715863708a51186430846088cf42a4509416b9d0205aa232d4252435050e0a182b10525118643a8a9c88bf21d4541414388ba11640a18865025e2a0a22eca0f10ca284a22cca4f10ca294a0a1ca9d1426050c54343af8e660eba223c70d0ae637748bd44418c3a17ea219cd6f25390fbe315850a87b321d44358b16879b21ac4308b1a875f10bc5d343a3a34a1b0c2c4439784ce32d21cac429038d0e4e4358875187d0bae06e81f505d50e465e0820d17b90946181844104a21da2050c6eb01410e361a282a2867b209c19e43858c0a13921c1c3a507562ed20b7d2ef017a05ba1bcce13055105be6bb816e86ef06fc06784a8832f4b6c78e8f33032e3cd21b5c66b11d10da60e688e086cf0aa434d82a286cb00fc324832f268e20f41b1870d09de03f4180887913da299453a820d14ad0d8e43c827a86c321ac635435190d62e3a19fc0e111da19dc39b88b2866b21ac614433190d63122197c879065b21d453c432990f221d44358c7e864b218443a8c80864316d4581430d8c864f92180c57305fb0384061942885f7191421d8851018a1c4c39988ec85f3188478042ed941609aa174c2d50b1e4ce2020cb491886083462c4037806e01040dc42e185f227c44ea810114b50b7e289850f15050b768548a4485b73af44e842d7875a3ae216ac3bb005641ea168c6e5013212d2015c2d500560b4216ac02b075a0ea457642d195e60eac62042cfa59e31243d88c4484b30ca433982588597143c53f42c98a1e274a161c5af14110b062d785b513a90af618f83968577006429888ee8573004409981ee854b16bc2da8b0a82cb098c18282a28087191421b9185245a0594656403f8c9200fc0219245054a0d5c155c29f042a42e2152c29d042a42ca14ec86114250a5e43a8b22821b1bfc1524043807e010c086829d10ea0a5a14ec14b06ae3c1442d89dd043228420eacac110b62afa086c043081e07ac0ea8555053a0a84312937b23624e947ec883b1192044c0578e1b08ae006c0da810c854321ac43a8a9a853f21d4507429d82960d5c14dc86110d62a7a14bca0f0432276a143c9ff0432272a140c9d30432281a138c50f150d05ae94b83ec808721e4435887514f613bc53c403f83961914a138271081e02e4140843704c6461491680d1029e05ac0598d1f03ce010c01f85e705460aac1f6830511c612fa140c271081e0a0405d842d08a645341438e9105270a4c54f886f15390a4e42d886515350a1e322842d245a059469081cb1a3e4a5c66591b9231e179c9dc428184e221e413fc86114fa348c13dc86b14f509e64358b0084ef02bc58e427590c22d4a138c2711dda13b495b427189be096c1ab90b9043e271a12dd0b3043e095e43089de84a7277c43289da847f08fc0e3873505c9093e4308b12849b268c121424b90ea2e5a123c99b06ca1d62120ca9319322c3211ed4050492447211ad3670cc108ce21b883e8407080c17642318f4a03dc29942258e562612106c319073e390a102cbbf0fa62f9a101c3850f4e35ea013c1530226009a0efc3f903bd07e605e910683ef0f3c66541f3881e3a12058c0b1237507b639d8439060a098c11682fc83cb2d0c5ad41d998721f4c60e41d78ce619d43a2885483ab0474059918e83a705d45d780ef2461071e41491fc8117186404540298052134a0e0c309260906ce2058150836304e40d7c41d0dd1034e1828263081e10dc0e58939174a08d439a82e912ce034c06883210bce2c720d6c7c7213106965d287e682cf2a4c2e6907082c304ec4174155887620940e584070e8613fc6b693b704c103ce06684f0814f2ac444586190392209c31f922711a205242b384cf014e03cc2fd41518c3215ec8bc8039009710cc02580912469053e9bd887f2361053621791c88297189429e41438c72050a0a2c4111149050e39580cd2152233c4c2412f8c5a143c25790a9019a1cbc7ae4117993a48ca085c6150a3a4f52054c405279a191c21d882703960d5c9118fc31d2236946b693b90151042638984770d8620940fa913b063e360a07fd1812151039e36480e681fb190c294861d104a20dc8e287bd079e0f545d3943510a503c62038ea081db1c1c86540e98c3a48bc41b40e788f2444c034820a81cb187441d883707a21c4438089a31336431450540e38a5e0c8a070c7330bc9037e08083ab233102d606f86d8816302c405a801a81bf1a443478bd481ab1914294861f039208248c2884702d60f7c99e40cb99ee0682064d11d280a1bf491780c38e6e265a05dc645088610b48d8937b10fe48b205bc437195a081a056c61d166102ae216803526d502a621d86471996463a053c6570c324dac44581c9104e489c267835c814710a46cb409f8f620782047c4291b2502369b3938a8117103c46280af22f202cc49b40898a3e0522043c6190292) (q (ReplayFast.packedGroup 6 0xfc32185151392277437a83d924461b6c06d82c90efa1e0c29f8fd08a2b08640a142c1807e19249bb8527058219249bb851510d62772293c42f0c8648b422181cb104e101c0a6922310a235b43f083ed070e04bc18745158886031c2178643245a04e4a1381cb007e209c10f89eb13ca10741d28531080e0534911885105de1c8c6b687cd259a0fb447b83172359137643a8abc899b086410f886b164911ae43085268583272c10f89e684b700a4020829b058202ec12d42c18052218478241b190c205b2014c041036211ac321842f107a214491187e10052306443a886b185e30c4399812f015a05846088c2d041a2ce2014c46b0c8601040d88601099a2d5c056862500520ebc01f85b5091e137428a82c110ea30ca28ac8751675137628a8a4e875f21d45734029899a11ac0208b570c4a190c21788510fc21f749118733075e50ac076803f01824c2c0a68783005113360d8847488d706c4138c86114a506c60d880410c02218423541b1808209c40d88643085e21443f09223107a299c43a886b15062a14399812f015a058452c84b994fe08344f741b1808206c413843e990ea300a160c103070a076c2eb85d5118623044a4895d099906c632192230e4610bc42887e10f9a20f401f852b16ae02b431282c10a6e06c485c82df014a0fa43ba8a8b13b6230c46084b9020625244ae85d70baa133626684dd0a9d06c632180ad05822d5c312803f025e18ac28784e50caa25fc4c0894b122622fc0cb8ef50eea031c4e189eb13d206c41054537907a00fc5188a3713ca21d41068a3b025e28ba295c2a10a5613940a180a90a62249437a850f0a5e2772298c86b13ed14be3ba88bf130218ac296c5b50ca914ae4358a3c84e321841388a86888f21d4605427190c209c40208861053614ac29689f9008202ec85684470caa25fc233d18108cd14b605287751186230445f894912ba26044ef84470caa175c2ea84cd0dd649fc865861d0f562a3c081891a8a5700fc51f452790ea2d7a289c87518a9137637584dc8a1721ac43a8c928a0f1dd40528d588a0318ac32a44ff90d621d460444f590d62afa279c50f219d13a64358b8489cb18bc2cb44e390d62d12270c86b181912d64358c5682db21ac5b0409b880e2094322842d039614a44ba861d238a20ec2fd86fd096a026404d816d2831137e3128b5688d717f42358b57150d13763d590ca89b3304c47f8b3a89af0eac2cc44d393ea1dd451d447d88fa279a247d47f13cd12064fc80a5147d0fbe28a89da871b25fc4a58cd3032d0d4e40e85de803f10ec00f43018c520c020cbc50f07dd05de0bb819681bf0fe406f402d85e600b2029c42900a50d4636187ac82bf0ca40af4333807e288a191c3031f790c86816826308560c0c1f3840307190c062ff88da85fb10241a942d584220cca0b0c413194504be070840d04ea50a42f188390e0e50ac4768322808321e409780410a1e0d82020c04102c221846364275881a22a20b0c50f025d01060978643008209d40b08223039218948d89405223a1c1c19f84d5248505860b08d23043e143c5a442758602087c10c82751a462e2428a8b8c84eb144c5a74041825e010413a883d0c5605842878b8918b213642da813b074a233445d81a105fa0b5463142fd820604145a482fd18850b564ba85bb05a90bf617e940486032be428a8afe808304bc21d82751a4603845d3883d0e0e03f425280410a1e318a020c50f008109d609781ff8a26143c63441618a1e2be2097c879025e09d42408c2115be2dd43008499107a305c20f8160825f21e4324812f066e09d41a8836109020c02097c48103fe04bc4308c6d0c0218bc1908128825f20f40ff8423090209d4097848f08fe31642da813b09ae20ba247c1ff090209d4180c301025d05862da8160860316d4300883d084618bc4178655027625fc8c084d283ff09d4247827517121204097883d16fe107430085b510ea0e945c680e103fe501488e84ef0d2e2dbc19f88ed04be18ac3dd88b30caa2de41dd877b12fe0c641fb8e671cd61cc20ffc5b50c022c8431586550b9226045bc88bf06021dd45b7412f84f22acc57c81ff025e2c0a0ffcab30c8618bc300887515fe038485480cd095e46040ff897f0fc21f7432a942b01d23b2226ccaf92466316226bc6051f5603245a444d3a1522dfa264c2f115b112e630084b8892f125c55244bd97ee2d0213ac87904ea09ea17dc86b18e509fe1338ba684eb09fc4e8848104ea2d2425e862b0c0a16d432a85c91302310c45f875d05f62fe44ba86bf18c512f613a847e89730294272449990c230aa174c875184d09d64e8848105d200fc13a862b0c0216d432a8981117e1dd44308bfc85d3120421d849901c220f41308ba70fc21c1c0748ec905d2129620687bf1071128e0818c44893327442408261018a1f849c180fd1d920314391883d0c0218ac32a897f1306252c45d83ef018e082c09c8875169e317463883a51e0d125e43a883d04c2031457f8af30fc21f74399942b01d22bec1068aef081a50a441c448190f21202247c861172112364308b02891721ac5a8448390ea2e32240cec104fe3bb223fc87518d111f63ba8a2c86cb1cbc52341338a1e29ca050c133012607ba01fc36515a200fa006c00d01420f9a23bca53019a284a1cbc3970e9511d64358a50888f) (ReplayFast.packedGroup 6 0x68c10f835709c214c20d1c0c50e6e098401481a305d6101c23ec7ed018a1ccc5d482610876072c413879f0f4e15cc23e83ec891f0ffc37a825f0a0d11f613693710a910eee4358a608347035c2d58629015200a413080e7018a1cdc39986470e9a19243ef89a3077602b4a1580ed0a72173425286910d3e068a0e0c0a90612070495283811ade082a0d1c13105c2154480490051ff6260c40a941303450eee06b85ab0c0218a4287865512fe252c0628723175209840cb80c704160e040b286010a5611d20b2c4030381035e0148a228143154c30080290c9202845118ec10c5216ac06b813302ca19541dd93e50bc215ac4c088bf049a104c1e343bb82e615a481187530055059601480a1144616ac3148ec10c0204cc32a897f23020b7450240d786c602862a98649085e02849bb811f080a114c28a8dc500220ef2050c553085e00a43248165080a0eec27780e10c4a5014050873b04860c1c90d86bd0d921b2c17282e704d23a3495a80d703de01740679209095102860b2862501c213bc3248029144616ac06d80a108fa1d4c280827502e6280c39b813f0d4a412c7cf86c90a12411223ec0a102ca00a451186010022280c2d58629140227fc4b68319083a195448c8a908143059427780291446180409e847d0a02028223ec13d0c020044050c50f091d004688e870701c213bc20281c9085e209c4cd8737097603c4a15839504da004405043bb8aa6059408f8143077600a423e8a22891f16ac3148655105e25fc2119181149511f62d586010a1e20bc2118474877700a4511813d028505960148a2306ae05946dd83bb0a1e04f42d586290c0219544178981084622fc23e43bb8b5618a430083bb12da19521ddc981117e3bd20b2c357018200a4511842f02ca100436d892908a6143c06d83b102e633ec1dd8f6b20423e6c80c848f0f060afc81343bb827e04f427441658052288c1ab85ab0c5218040a1813d0a1e19542b0882f060e107c266816509c50ae64cd873709763a84a1581c715ca0ae4136402b80560eec80e4569827e04f45bf41298a1e04a22afc86b18f1146e20393e50bc20932266c4cd0b5618a42b086550e7625fc4c09181117e157c0fd80c70a3644ac2fb45618b5618a432a897f1302460445f855f215221ac59e864f1829157e4358b7d11362c922acc13f0fb632a22abc95d0386174a024c4130c4a0724412842d1f863714024828d23620ef49b4809326fd154e4308a2a8aa3180480590030982195225ac86109690936070824d0e0e47122a7cd832185076e59181db1729153620489868a932b2c10545478c8e10ec66493cc8a7b14dc5b141af827e06ba29bc26500422b2a297c6290c0231c429284af124514b64f88775146d149e09f813d14051406a0287bf223a072420080eb116a1b8c191877d13351386323843b1a424ce49e681cb104e101c3a187051ada1ad224bc57301c2098406286c3285112062b9853d01c250a42f0873724450aee62988ff16b9076e0e185251a66076c08182ba88ff1ed473143ef8d86069217ec82523220bf42f486f8878f28cc3ba89ec857715341e388dc84b71f545c341659302096c0b240298052026c0ea82ba870b226c62142bb8eba190c9f282a590f211fa0eac1d50136117a11fc875172507560148861061a026c4358dbb192d06c610f89ee8137143c0ea809b047e0f640d882bb1a463bb415242bb857621ec95942bb9632219c57f42a5850221e424b423f8136192429081d50362057c3228029086e0a041308d23245a27cc2c785b5211903f630e943701f906c604d802903aa0a842038da508c105b696b8924813700a4186809b02da14b4014830d013605b4433848c82db026c0148dbb061a0f3204dc09b00520c3495b409b80520c340ea83071cbe026c10f8dbb0361026e0ea8029060e397c186823f10c205b404d82a513f218043ba88bf130214020b6c30d060e397c300852f02d908fe0ea8029060e397c01f830d10c22ccc240862b070a3014270809b904a19140e5861d013649fc37e82ba83ab08fc1f781d510f22aca0eac3ef047e00a4215852703aa2b042038865121e2af2293c30d09b90fbe11f83ef043614dc293887515fd149e32483d904a6137c9bb43ef847e00a432485270c8610e429b803f07de34ac42883d90e7a1cfc290816101823dc443a90e28a8321d443c8afe8a731a6434e90ca8a6f00a41868527847e277c11f852704a514b643c8b028a4f08fc0148867091a36ec1e643e795b21dd4554423f805208fc10c8ec100aa047c14f423f805219241f3864308720c3469588510e7a1cfc293815f02c208fa293c02907ce0c34324852105be00fc29382a109be03047b880a52171149e01483e7061a34ac39f8643007e13fc26f80ad0a6d111e430844689c3218427043e7a56e118401483070856472414d436788624a32192c9e1014a27f2191c625223a08ec13a423f90ea08fc160c879171908fe1118281107a08fc317860110f2088c0ff852c847f18bc43a823e850321e4192425b92fe26048c088bf2466226c3ba8bf282cb22fc0b2423f92fe46049198a6c82cb226c3ba8b6c80830ec4191400584c605941f38367000a08fa014c0410052096c1608281007e149c164c86b15090b06014804104b60b0426f82c901520a82164c04104b600a416084df080a))))) (q (q (q (ReplayFast.packedGroup 6 0xbe625d8df702e109ae48480de81cb09ac07287010e221ee4505899a80eb10342a191c500ea47ea176c58b111e0fca135c9a101ca03a43de873f1335038e13587010e220bb447687bb01c509ae310907513420be43df873f04d511be066872b120e223496644498e021c444d144218e220be21cdc5a722d90e566a4921f120d0cfe070824327ca178490d42f18e5e1082142c39b04be0bc448688f3164e0a1207ec0e101f904be061812e81fb03f419f8ba711da1ee430142bb81c203a49178707072a50aa097c1cb279a10ec13080c526e20fba061c0c3025d094607082bb25be1f8c12843f387f2333a1f4c3f912d21ed46f843e192d2231c2c5423d8c4a258c87d823c81fb16f429480fc872b268c61b407b8a4a169403d4371895e1cbc1b841078632041c2ee43718c0e207c3e88525137a21120fcc58b118e25f2086c10d09922bfa086c2f505e62b5a006c40d11490016184800d04c610ac2018005072a07e411683710e7204321e5c3a300010f0e22b85930db50d4e4698352873b268c1ee438d87a609a4146435b90c60d6a1c2c7bb28550d6e4368b1a86ab147c01842fb8a3e4f7203fc0c900fd0b262758a2285732a9457d810715dd0a5e4ed886913b9029e468863f244e209c0e486191116029c1f28149099e160a126c875185d04b601580a10a1500ae076821f014200a43248011025a348c0d8817306c216ac17d802b03f71d4c811402b8142087c076812d0362348c014801106c20bec0b9802a8363447438384ef0c4a038420981c9104e10d415d824d057104b61ad801181da087c0508029085e02a451182c906ae00446e28a0714ce13ac52c40118a020042076c0a10362028407682a501da087c0508029073a04b40fd82238876191c5d49193267107ee1ad8029144616ac050864902e60bec811875306a904b601480ed0142087c1ce8a230b5619241ad80e103f603141308ba9279a0a5c39b87df1c7e35bca15812d01d2173411141fb843e03b401480a1073a19241ad80e1144616ac3028385027a0f0c0fd840d12ea1d4c15d831f071a408a1e1c5ab0c5222f445f918113023f140998654873b21e45a443558c0a0d842d5839d027e0d5443c8c42873b21e462c422384463fb21c6d2df0ec20e044d1923d18f907ee43c81fa870b21e45c4436190f231921adc0a110f20d82076c0a101da117a125c13d032d03b601480a1043e0d6c16487430e6e191c05684070c9217342da81c101da27ba0e0c47d04c103b63a187370c8e02b45d4826101c21d34203882d04961f7c4d18131044650ac29c80ed2016400c34f81c11ff6030438a8f63126a0a0c4cc866686b7087c16480a10052192451187050b560e644f7835b0ea60ec40b982fb20450d6e2d58605140e04f40cb8a58859302841644355873a065e0cb889a8637174444842fb827e04f45c042bb81c209d40a5c66b029500463128413049a004214bc0e1018a098439b82518fbe268ca1584a48497209c20689870e860ec413086e70fc6268ca1484a50d3632ba111c101020631320a5c7371335020e6d587c10dc60d5404191de8093052c024421f8142081e4308a8683f70e145a440a190f202820d1c3f308321122084c72309c9028643a8109014229e2084c1db0396028421681fb104a101c0848fc31cee4474a02937b236250c434b92b50e36081c37183ed06e60502084c0a10212087c85c4109805207ec0d181db0142138443a90b9066616ac32380ad06660314130842d03962a2c292807b0212297a101c8bd0aae23020ffc8610a2507ee0ed80a1005207ec0ff8293080a10b40e580c504c24f3474886c31ada06920ffcfc3085a072c1498647018a098499c8e911a421b0c1c08537179247fc237835a83f702840fd821f10ea0bea0fdc875014200a40fd81ff0c5216ac30084ff08820bea0ffcca116b2301c37a892483f7028416f8029144616ac31486010caa260401481db080607ec06282610d86209c21681cb01420aec0d283e1227507ee050829283b721d405081a303b60e3453c81fb04320a7a0fdc29f0052288c2d586010c4a2cc431382df0caa25fc8c0813d105e108c20f81fb10ea031c217911d280a1a5c20981c9104e29b452782510e361b8c36f8d7304061a920edc0a103460e340ed8223090602840148875169e31dc0ff813d0b5618bc0e286010caa193c417897f188e0f2c4ba852e83b7076c10f8219052d076e01481db10ea00a4125848b0a1e04f42d5862f0c0220bc1e189f50c0219544c088bf063634cc3ba897507d1122e014824b10ea18bc3008b59180e2554220c4f30ee9092e22081db849621d42878b230b5618a430086550c9e25fc4c08b7b117e256c4ba81da888321d430087050666143c09e85ab0c5e195441789810846107c45f8a6d07622b4426c438d81420a8218dc6010caa260445f864f0eea2fd217dc86b16b90aee45f886b0575068e0508460832f040464840a18052154c41380a10396191c06282610e461f340d182fb1a460e3410f864b0ca24f3499c8b4d018e0b4409c8197129e222418d857f1696148c22042fb8aa602840d182610f9a031439186470396209c014838d043e192c32893cd2672031c16881390abe065c4a78889063615fc29185fb0916187c17d438d8aa6028406287230c0216d4315850f071a19520d1c0290152) (q (ReplayFast.packedGroup 6 0x36e414d423f8ade1fac9538000834b069411f856f06560064133840108c210dc0e580c504c20b1c12b426d8a1a48e2133c6490a82057c2858512849b157412682e6834b08fc2b7832b003210dc0e5864904ce09b406282610e7e09c416c81a5081a057a138d3cd04db0a04133c32b003210dc99842578e7e069211fc32b003208fc200892901ae288c150823f08020cac00c88250c42110c41d8401086e072c22993bb08a9093617191a9234e1b14587423f944608fc324832b003213fc6dc8028847f288c324815f0a1600a20fdc0531dfa00620edc35309e5023e0a38f0c80eb03341ca4019808e014c00c8075011e095a0a1c8611616250457b410d90c22b02075cb0912822bd2047c42f080215bc06d8453076205cc29f924b1f3501d600c8401011e0bac02980470ade05cc00c8075027a16ac32481fa80eb028c0a180eb12ea01d2075c02b014208fa03ac56f0c9217340b985ab218e408c09f88751705006643c80750032011c0298ab3010721ac4308b01160625d41288afb12822bca03ac01910f2093401540198652150400c82b1040d0066194828100a601d402381ff01060c444ba864904ce006408680ed0c4216ac21a840d104a15bc2e681db1bae03ac8e284490e020be4427426792ea15bc0b9864915261734811813d028e21e457941db8ade192454985cd02ce408c09e810c8107014c04d4019886a0c7c206856f0c92059c6e4861d1b5603ac371937104da3e9400a801902e2076c2a18449056e0dfc04141dba036000415e857d21ce41b203ac40d008e014c0e486250136501488e87bf0f76076c21a80eb05221b8c0f7899b069a01d20edc56f0c9225d42e68a9302e6408c09e81da840f028415241db828e29b443d8af2813721d416040479446076c023820704ce12dc04d932b0536085425b809b26564e94859426780a612dc04d932b0539081e023820700a60bac25b809b274a030c430803f13f228fc3ba84671179081e0ed804703fe099c01f82a1040e12dc04d93a508d6111c07fc77501fe22f2133c04703b6014c22e8207896e4cac04d404783b6011c1338207218e0a6a133c04701860baa023c45f008e148c14942538b6a094a110d0a926ea0f8a023c643008e0a820edc87904e21804133822103fe014c5c5862f03b621ac63c93a512ea2d3463782150251076e0ed8afc84e3099c110836084cf0cbc95b80c306c50886110832e849b36e413d42219b720d8a10cc6f11ab907fe520886b0432014c0ff8a5104424e944ff821513cd08864ff8a51044209c44ba82510186288c521894114910886995845883ff086402981ff0442086c10a8c29274a2cda110cb7516ee088412641ff85d2014c0ff8267066225d443c8861184a308c615894104a2305a0ffc2e90662030c0ff426790f22dd2126d3a5163d0866133824d15b6014c5b9821910d621d460a8c130023431c0084267849a21e4607424d80a60cb4143824d04ce2abc435886115d22bac4ba825101862b8456e894115c5099e12682870022431c23a424d875e10fc13381db0499099e1c98459056210bc133432d865a0ba643c82e8865b0cb46dc833190f20cd2196c87915be028461041ff90f212620aac6731c0d014e029887902aa295c0ff8357043f21d452f41ff80a607d20aac1ff00a621e452b81f502aa0eea0ffc1ff0c8e014c43c821f139a295c07680470775087e0ff805310f23a44691833083ff014c0ff805310f212d419690c7043e2184578432d90c2312a0fac86114c501268638048825f341c9b4405380a614ac21d927b025e14ac029832d09da10240fa432d90f214ac097849704f504be2958053087649ec43c832d10f214ac097827a84cf10040eac30f08a9014e133852b0c8e10ec0e58053007e141a029c647279a10ec5b19339104e072c2a38053159607542008ba51ade031413084550d86444c298830f0e66139c67e8fbe86870f9c58242678a56191c21d88790396099c77693cd267234842a3840b068638fc075802902e9099e29c86470876072c32493cd267234842a38b631c7e14dc04c8311291e057c413840d01d605d4014861b0c423b246df41f58876072c062826103ea1b0c13381a48a7307041b14537807e14da298c9a5279914ae2958d53256d14be3ea8a708a171034285448d8a16087c246452b8a56087c12b452b8a460a6a294c21f04a5148e206811108c1105620a84e283b31fac0008c1d0faa0762097c40d01c204ba28ac5a91445144e0768d23043d142e6b581110501141e29e93388027106c00944e38396209c21d80c504c24f3427193388a030c6420e889f1be913fe5d4833689e7108c7fc4013842e19e2007c013001e05e2274cf4920fa06347ff44e39ada355a270cfed1fc2062c78e44a5894a23f4652427f87b609fa26cc6c30ced13362f485f1123e13ea120c17b0481132629289a91a9112ee33591a7191d0aa615382a90d3e0f6c3f744a58c6615620e0c251081a0314061873703810bc60a08c8a85770fdc12f82f081d3038413080c50d8603a2135c0e102960aea0d0c101034209ac0cb448b84764e3a241c4830332061479744839e96060c81e447d87620c7c78886d928ca1af437b431b884e051c3ed92a9194905560aa93cc84d70c6c45b4117a466045c89f88cb0fee09aa1f9c13b074a2aea120c5ad0481) (ReplayFast.packedGroup 6 0x1f22065c4070aaa3bf2056c02900220a7c05690b909be288c07480ff09be288c09993db002221d44ed80a1027a0eac54180e5151617fc23f8105019504ce1d98e9481d3101c217801103a902b6008829f00520cac30280ad0e0a0e641de883d27b6288c125897b01d102b600880ad144620f45ab861d05cd02b620380ad002203a416f90b10e221c0407f83b3048e3e22074c0ad0c5e004407480ff90ea13ac53640e98c0a04cc0e8801103ba21d42698a8b01ca2a0a056c011292218140e8862f002242a44659181117e25fc0ee81df013a21d42698a8b1506187405685ed04da2d5c28a865480530a84008c01101d20cac175840709c6191c05690c7080e031413086c3175202a401f830902ca15cc38691ff055210cc105401181d2004419582eb0e0a49ac0ac81b10779004607f80e905d600448638143139e271401482c8828703a431580ff05d6431c19581590286280c50389e1041a28242a2861d02da27f20a1c32b01d205640a18167144636ec0af4167861a03f452189e7041a29220afc4eb148505660708407085e1894a02911d03d6473ca12877d24361a920a1c0e9218e05640a18a2282b303a486391db01fa1c8c27284b914cd050e85488cd122e16a44a8812914cd04ce45f89810b52195207fc0e9107a18ac175851b0022431c07f93db0266271207fc0e9107a288c31582eb0a3609ac86383b31d2a05940a180ff13fa0b0c0a5ca07056e27820a1ca4900f6279a07fc0ff04fa27ba07fc14301fe01ec51b414380f629fa099c9d30252272a074c32b06c621e409981cb1752098421d8d2301d23bb499c854702b2507c09c838714462cb452289ed14ca057c51940e986c604cc691887913da050c53a861d02ce03a42b58a730dd62494519414380f60834511883d14c904ce1b180e10656050c21a814b04a604cc772821b2362104c88e84ef055e2b3c0e3942a8267050c41e887906c609ac6378a230296281453a85ff00f627b420985f5067e04cc174414390f20d8c1958a0514ca0bc4760822f1dca086c8d884c521f61894a02911d09de0254a12942b03de1e840a181ec85e321e45028a65083e0c642758a2306660c345198a45140a071416e80db019a232c69e889e84370384760821b1dca43ec121862508261194a0242ad940629a41568a6685db29140668a0485d318a432a897f23020b7210dc9ff04362912173c87507210b6616885fa859b1c4438088ec858310f417842bd8b520ade302844084f7107c13d42ad8b4604a20d0c3ab03410a9615c828509450a4e3e887d518bd08261568208850b04040828b4a85032d543148655105e25fc4c08147230222fc8548c1903fe2cd460d897d17e1039e073826084fb16a409441a592fe26048c088bf12b2069201bc00f006d09ee179846e84f30fc48d8937b013a03ec14241298c0204a213ac96109c1099e200847c80ff17d403f401182f6004212dc63327ad094e1ea84cc829719c40a541fb865607ea023c32b008d028625b80a081db05ec07640878ab6021a01dc8290075093e3fc800a847f08fc766827d1ef508fe87083472219081e500821513d107be519821b13f907b619e8a22828707140a38142834b12f462c41678e1603a20afc1c30287107418c8629073e16a43ea850106de176c8de41378e5e1c9c527412d814a0c641cf83e8821b1f443ea8b4681d70c641cf82ec81c71f4412d40d78f3e314204dc42f0e0a0ed46e28054810710341da8dfa80af14b453f4041878e29ca015c2f71439006601580570656006404180410a820c1417e812c81070cac00c805700562b442a0833319be08fa015c09b00ae0cac00c81a5010600ac10340838c920ac419b808302bd026e02b832b15a20062041c70f03d9015e195801900ae043412193e50bc217ac39d809b005600a40d28083025a13d418380eb1b062e6c38f81370f261af48f384910936158c07140838656006402b810d27ca1784121809b005606942068975067e471441d86cb0dd61eac0a180d71b7621e404141438e7600ac0148ab5155a2adc55c8879124a143c5598aa106020c1c07d82e703de3a3495a410d80ae026c0158029034a0cac00c83cd021a21e44ba824f0286059c0414143849e050c0864167860e22d2096c87904f103ae183859c81c721ac0758b108137015c6dc836300ae0cac6d4801880af015c04d812d07b1026e02b832b00321034294809b063e368c21c84cd1ae6150419180ec8137015c294802912ea2a4c0d2832b0032026c1918ea50a9d026e076826709ba18bc4af8655130222fc43a834280af0a840d2832b00321924206897521621884149870104ea094c02b85410502026c071873f0b9a425c4cd90c302e61af48119095027604f43ab8c6080af1884206883b0f7642c4195801904a61c0413a829312ea059c0d282af0c9210ac2298d9706961184071873f1a1609ec2e68173212e4254832905b20461d5c34080572305059e0d2832b0032192415282870a82057c140809b081a25d4858862105261c0413a80e30e7e17340b3909713361d7c0b99023027a04ec63042a584a616d41ec425392ea2a4c0718252852719ac3368420850f10ac998427b859a2ec2138c5272495099e3028601154d095e8f18dfc834b0cac00c81a51752095c01583cd081a21e46dd848c84af0cac00c81a51752))) (q (ReplayFast.packedGroup 6 0x10ec9e688270c3219040e48ccb16c6446404c85fb22ea075c299402d802200ec0168a51149a348c4738a5310c62912016c02d0076172c1f5402d802200ec54b8d23153200b44318a76805b00446918a99084a18cc87d8a8926f603ec39787d10f6a21144db89b91376256c44488f9232a096c303813915024da405c90c7018e28e40168a9480ab218c509403b807621b402a81eb028e282401d805503d604a405381470ade10142aa87eb065620b43e380db0f6e04cc0718fde828f04a402a80a7080a15540f5803b0ade1fac195882d0f8e050c0a38a8f14922aac534414781b61edc0998fde82871f44297413390ae11da02ac12900aa00ec30c8857011229f2094c09b002228340f58405002229345448555019a0e5453541098022032e42b8a98818721a442b8c80810f215c529405580aa00ec04380a710ae21a454e4087807621a453c40558076011e0088869152900ee008803b0186011c1958a4d14a2021c065403b80aa00ec061804705f6043202ac03b0186011c19580870bea26c487d91b126f6447404e80fb0dd6218c5438a3f151e4fbc30380548077004454b80110186011c99b84ef01c20044a02911d0d2e1eac51c84130c4a0cac0e490fb236209e43e48acf14d610d401d40c3808e030c084410d90c62a7a084c8771535032e4318a528187011c061886326f6104c2bd8825087e0cac0e480cb280a447405682c08197104c02c88771539030e0238011011b21dc54a4047808e023406180cb14a2011c04680c301962dac2028555155629ba07fc011152d032e0f58405218e155406589ff0c66207c0e28a471492290c2578607099103f60088a4c8197032c4fd40ed828e1f6c7d040cb838a10142aa937b280a050441281c92362447414883ed082e431c0f5863301960dc451040e980222892061c0c301d203b45288047011a030c07480ed080a1554508872f008a23ec53740ed8b9608d2061c047011a03a45148ab1000e4a7c42080dd01b6030c42f8a4e8187044c08e81eb065608f4a1288c908ae288412a898d018503a60468047080a00445268a0d0aaa2aac535408d808e023407485f514f503a605c948f0622036c502884101ba291409b8fc6811b011c53d90fb011a2812050c25f09e1023621381c50c6629d4522837114e5011e023808d0142014c311936b022607a405c8405218e020c003929f046a07544c6841708ae0bbc51f8a1314a62a742378a70814302e42028053085e431c0ea408d94f6011c53e808d0135011e050805300220284202855503d607240e88825280a44748d8937b02820a441f6842f01d21d3443e89c111ae0cac70d801102f608ac02340e9a23a46c41488405104a07249bd8555280a05041f6842f03d60cac06d80dd049244748d88291080a20940e4937b0aaa50140a083ed085e07ac464942508ae09540da8bb317c2030e2d28ed4814329ec19580a10136021c53e40a1a1f60282056d1b121f6501488e86970c4a072431f938b284a161c3e481612486133c3aa40a181b618c404d80a1172230ac63a8c6d190211dc06e81c50e56149430384af044a358c11340a18b9617e204dc01114ed020e0088a9880ab23c44ae857680a7004454f80a7152d011e297800080330ef422b4011808e154c43c810d0022006450240118022011e00c832e802300442a9403f838a076a008c01105d6011c2b585e127ca07fc21185fd03e200642778ee5007e288c386857301c2014c28a82512852020c39b8147109a20bc35e850d0f19011e023830d1446090c3e682eb00a636e44ba82510a2a020c20f814700aa194c19c82ca80ab020c0a3841f00a625d47c581f100320154760882e808f0bac00c80531b7225d40618251008e07ec28a808300aa194c43c894114e9015602989751f164e9402a4083803221e453240558c5e07c400c8ee50caa21e40d240538032004443c8a568033006402a846080330284041805301364cac00c40538106100400880528143015415040539b4a014a041c0550022087a02ac083014200446d4805300aa0a72041c0a11b5207ec04193a5008e07c486380552166085405640a180aa00440fa40838536015602a808301d2431c0ac8011139a028452c408380aa4cac08f81fa80ab04340088055218e03b407e808300322732041c055021a020c07ec0110136081a041c055021a004407e8a23010603fc0848251090228c44fe8941146d04260088357145d03fe2a28975145d03f6863810d0022030c18691db1402296408481fe8107015486380fd04de0434315801101fe094404181ff0b52052c211862b05020b2c4a082ac81ff00444f485a9056e296207ec62b002225d407e89e914b20af45114055821a03fc02a801901d104360088ba900a503fe99580e987760046008855281cb04340f240cb9556299a056d0ad10c216a45438a130252294a022c0cd14a1009e0e5840f1a4207cc013816a805317842f58e03008a1592008c011065e0044413832b085e00a40e58261018a1b0c99c93cd070e0a842038705029a138c1f69351007e47fc8654029802200a405680cb1fb20aaa065c0ad15a2004414f80ad005221d4199862905620044527827d150502b6217802904a6101c0088827065602b4382814d01960aac3129405223a45e48d8869702820fb43718acf058e1a941de879f03d6) (q (ReplayFast.packedGroup 6 0x4ce400880930092288c47384050296047407e808304be1f6c8be84f0802310b420284531446005405c89c7012601242168405006a0044097914d01610046202842d009200d4049801110fe057a008c405085a012401a80110512397a008c405085a01240498d4f0bde4f341cc8a23002a271c47381c907da0c5c3678011010638cc0a54093885a101472f8453060e0124511801511ce0e6470f81130296020c0a38727094a38cc09483190c12007a01ad2a1006a1784690409180023d140c190348093239c511801501264ce4048804901eb020c42b80fe812310b420280f9017202440ea40ab890641fa048c09326d210b491685e1237202440558039195a03d41628e5e81f3024c9b4842d245a17848dc8091015600e45118015080a271c5d689a5016232b413180f48163239c290933901ba00440a381330a2242447a98183208d024e5118015085a10140e481690162353c2f085ef23724dac01c8d7101260fb441084528163288c00a816302d202c44e388e7029e03e40ad918f13264bd40a6415d89d2057479b818f1e4505760c981991fdd05362e6824102ee0ec40ae814d0f8e3d640c6900c82b705a407c814f144600540b189c711ce101443f92a10bce05940b3816102b632f20b3c3b106fa18ec2e6824123f205343e390f90ada43947ac91411f1e455402687c482c309042e692bd02ba05343e3803302c105960b481630162239c290816510fe05a407c814f144600544e3842d11ce10142e6824108aa028c3c48e99029a1f1c8728f8f22c60a0c08e4165885a45340b481630162239c29041619eb20664897403583ce4a849c0803482bf02bc216871926d505762e68241029a06b207ac42d080a07240ae8d4f245a03d48c383ed0bce4daa0aec42d080a17842f7836926d5056e04b89868023004461d41598022145a0a6c011189d052e0088a6a828f004454a413380222a02094c011151104860088228823b00445d0411380222762086c5c52801038e42b8a7a8187030c09440278c32258c01340cb87ea24b439240c98872043a04dc61912a5023600a8a2302b60534a0f403b8076023204cc619002a3eec511408d88e615e489a880522e100ee3d589770af245844089136804f0054511803b10e60054511934721f6501488e86970c4a50942098587243646c40138ba7116610e49c140278c8603240134069802a288c01d80e880370054511801b0077170431e83e4803721cc00886250ad6023404d4015803600546c5803b00364eb4439403ba74a006e00a80e900760264053811f003601a442b886918a901a6629885f18ad00ee00d80e300d200ec06541098b96287a01dc0e9002a006c4d6886d007501a607180e9015a01a207dc10914c1038e00d8a5680d3006c03440cb90da032a01ec7270635006e0748619002a006c08f84050856222c55880a70aaa2b442298113036a0f942f78a1f007902d64039160807b07241c68dad175a0fb425f8259235200f2016c5cb0961006e07486190ade006c01681210b8e475c88c84d10cc219742f5856509b636b482f8179092606e2016c11d1b9a03a405a801b023a0054416823326f650144d880fb0f5600b44318a0514ca038c1fb8a32805b29f41f8802d01c629c205ac56f003604743f580e9021a030c0949405284a02d41dc8132818721b4061410d94da217c0864133873e1f5489b88130b9644c2086ca6d10ee317a00dc01b10ae21b408e8a7c80370054074801b023a04344318a7a821b043464141298252217c4318c7e8253320c43b8ca6823b03a42e58566803710c430c81c9082643ec9bd9431280a447408986970f920c9c0e3826304d20e3400d823521ba0572071c319073e0cec4a840999562044c08e842b03d6047c29d800722b22b44124898d046900b654f82331425009e31281c9280a4474a1284d501c5005601393ad002a290401393ad002a00b405380990213215c5314099805a009c05388e7275a00545308a0114c64a7c5558a54805b00b404c40cb90c6315a04cc027275a005452b806990c6298a01dc87718a500b601393ad015a0054530886d14ad009e00a80270212005400f802d10da4cac04d40278022009a016c011002a009e00f93a5152d007e0088a5c802b005403480cb0076239c2b7801f0132048461a88631845005600a802d0f6e14d403480cb0c3200ec4738f0b0c8220b4195856f0f8e007c0ec809902960fac01881a9036a4c9c91683cf175a1474a478129088a441200ac535019600ec4738f0b0c8200b4416832b071207cc013801480d304cc2b7803b005a032c00f8f0b11ce01a4416832b0fd60a4c0a3809902421f1c1678c7518b62fec78a82ba828f00ec0658f0b11ce15bc016801f05261fac03486190c8220b419585350f6e1f1c04c814b2242051ca474157a64e48b40a6c3cf1759052e30c88e70c820c440a3c3eb03524c9c91683cf006214745d640998c32190491881f722f101a62b7803b005a032c00f88e71e161904416832b0712475c0f98015802a055c104806910da15bc3f587c7059e0a4c82a91510aea172c8b4401f803e0262013c43b0c8e209c01382608197032c099c86d0059032e008802d01960044099803b015229da099c0470059007e99c801f279904a6615885f184d038e921942a803f159c00f81a9012248c204cd33902a6) (ReplayFast.packedGroup 6 0x27f2088c0e9085a167c8a18b631a424c446b7923d012e2b2c051928105c21f1c79281990296113435a4057944603a432f86190cc216844e38057022210b42cf914316c635bc91e8acb0146057e94082e10f8e3fca088c0c11412284450389e11dea065440e863103e63dc202bc0e90c6a3aa409e88cb119a22fc44480571952096c3e688d10221007600e80e882232a1c51f89f914a6123c54f409d8b7e0dea03ec1f501d218fc53e807d013a044442b815f14f50276074863f1b9a03a40fa807d0c7e02744e885c702bf0e2c0af409d80fa07e44f680e90c7a288c31f8a7d0fa219045028627027a16b410881a112ea295a03ec1f501d217b404e81fd0a3a01f453a81ff0e162b1477c866083ff03a431f8dcc80fb07f40fa80e90c7a288c31f8a7d00fa274400a89ed10ae0f8453d8db914ad07f6074863f02bd07d6074863f03fa07d40af41fd81d218fc0af8a7301d207f453a807d03fd07f607481f913da183c0fe81ff805a27420fec0e90c82281431f8a7d084e18f451182d514ae25d46e641f981d218fc53e8857236229ea0fac0e903ea29d42e2812c83eb03a431f863d144601f44e88dcd002a26c4060412d896203a2088ca7501d201f42e589d080fb03a431e8a230c7e29f43e885250c822814213881f038a189c09e828f0422217c65489ed144e25944b5888911a626e410088451b9a140c2fa88ad0c0e29ca03ac79f09b1016607481f5144601d453982b1146604b46b5807d00b204445028a4514ca09ec513412d80ea29cc07481f5144604b429a863f079e104c206883510a227b452b8587284a0f84985809d25a101d60fa8a2300ea104c206841113da295c0fc8a3280eb03a40fa8a23114a01f402c843b148a299403a8a0483eb03a430b863f03db075432e412d81d2185c31f88370162501441d8a5713da0f3c2088851146607b4511883d059a29940968a7283db03a430b883b082228cc31f83cf10a250144f680b114ae20dc1f080eb014a29942248a72839f100c2aa41b7a672031413093cd03ea0b620d5c31906350126074804903f902063308067092617ac9f1404981d207fc0168081076a0ecc0d581b70092209c913897311a2198431f8207265214640338a230f4e0d3c0f681cf0b4a2882103c6612026121c2f1844e839f1c743e386f12502458a0e6c02d01d102060e781cd010108161f7885283ff03a4016815f01d206dc2fc8a2710ee07fa101c86d150907fe53d886903fb00b451341fba5aa057a0eec66101d1065e212819682ff18d40bf4187a3c60772065c21d019504fe10e813e82671e0409940478dd6011a097c187025d03d631c80f483ef08441f9403f8c7200fa0b2c16505710566012815880ff01fc056d3ad015907d62c88230816302c4074400d801a03a20f9c6070405065e318837082ff07142644117808a2842028c2110202107c09d80510b9e045a028c3ab02fe065c3fb805083df146407441ed84c6100c21583ec826f04dc51340cf895212ac28c80ce829b18f40a641eb8e4e28aa00fc17b003e03b62028929035d007e51187db014e271c008835f02e603b409e86190fd6217c42b85ad074a289c022904d208215ac2fa8d390cb6007a076c0ed014e28aa076c85f144600441af8173014e1fac0768a27023e036a0f4ca1d10c628aa0f3c1c90396064e0c98a05042227b209bc1370e56294a07ec1b901f9047608e8f38830f079c0cd81871e5d079e82581831ead0796263824483bf185c07441dd8aba37f417141db8b5a135a0b2c17b02c907668009081031a3d3200ec6150039075e32080e883ab16fc074410b821603a20e3c59f01d106d616b82da836304147bf84c11f0102ee08080ba835f217c51341ad907a288a065c3ad019506a6189808b0629069643b8a26816b069440487f3016906960d291710ffa457a0d2c7fb102645a209fc13f07420e6a0cac325140d03f607e89c6810727ec5108a19010628720c9c217043a27820c5c81d095e24841fe4181a67201949e6417f9216037a0bbc3ab14bd05b612b824c82d7060c791416982620d744a141678cde48020a1c825028505961528285167d058e4fb885713f105864368a7282bf289c43b885f14f9056e803818d1ea105369b6865c82971f1c09882e12502400207fc41901fd051e8999127098e3e120a1c827018504ce6599218825f425c79c818b204d00861df8021078104a68128f3702fe3fba08ed02702fe3fc2089c14304090416892912909863e1a07fc41b16c903f64b0827501fa05fc0ca902281fb3cd40c08f2681f321a451340f5819a3d7427940bb87563a7205cc63d0b8222aa058c617114d02a6205857b01364f3443f933880334cc400c409f8206027a049cb2b244d020e2d3808280cf184c0334083874e04140fe40478de214ec099811d0de6051a01ac047006a0b4c18380e90be217a432f865d0936020c6ef8dd90eae289a041c4fb0392072c47a804990be28aa023c42b07aa115201ac0e90be217a42e5865c803f1014312883b156215ec01c905f1c9e263400a865d0c7a288a008c8e7002202ec00f80a901e9007e47380110176011c07f401191ce288c00a81130126012451188e70022052c07e87db0e5e329425289b90252245c30481af003d00465118015009200445658093085a239c5b18647010500462169369018e)))) (q (q (ReplayFast.packedGroup 6 0x1561d08fc5230224ac0d18054816702dc07480b327162a12059c161015f10bc057914d146902be07480a713de00744b9842f135a291c0508a07084602dc31f825f01a60e64542861107fe2074074865f0cc24cc430985a114b229fc9408106814303a44d68a47087609841aa87cd13de070c0668a67014229cc037801d0d9e450c5428457266228d409c881d0732140452c40a181d226b452380cd14ce10741aa89ef015e271c0598a2301960282059c0e906aa27bc1fa80cd14ce02bc4e380b3027e29fa066c0e906aa27bc05789c704c226b452380bf14e602cc20c8a7f0197032c0cb8ee0817f00742e19142816703a431f8022815f03a405780e90876507c00a89ef1e16299c51180b314e64cac2688a5901d629fa059ca85039a21c451340af8c2e209c32081cb031102a615a831311a2037204dc0b901d101fe03f81a480a7101c0298454812b24f4074408d88760032045c0d301f10016002902c810f03345214045808a11da03ec7eb015d011642b804480d72a144fb80a5147901863c281f480bf26b4074404185ba4dd4020405d81c2486a02ac1971469012e09d80f4805b172c4e3400b808e1c74005401181d2029c01693ad138e2a1c558812b151e181c2578011142618640518a710276012c31e81ec8097288c0b987eb022637040bf402d81da028c0168055002203a49d689c7014e186442b8a85142229bc00f813b219a143402540559a72115c029c01d035d00b607480a700aa04dc02e80e9003a115c69c88b5156204ac05380110c3212bc016805314262a3c538881d0c1a05fc0308a22805b1cbc016405d86ca2a1a02ac0e9014e047c0f58a26809712bc07a808714a100c607493ad138e00c410b860914ea03a40258a7b00b201f40fd404b81d2012c03e93e0806303a400d8a0500622f1c9c58054809721a4021c0b7144d00c605b81a4803703a400d85190061006e008804301d2006c30c808c808703a4025809b023202a40d9840b0af6271c008804300be02cc02e808b132601ac993925905ae418480e8a1b14560d041b683cb20fd01ae045801110fe01ac04a82d71f4e26748304095802206d4835405d8166017c021805d0096026c09381b3081615ec30c89c7002207240a88157017e2ebc8358dcb1e6202540cf8dbe8167017c021805d0096026c09381b3081615ec30c89c7002207240f2815102ae2eb405f8baf033a48d404a83df0b09017e02581b303b5010e025840b0af6026c08c8011024e06cc02f804303ca0c2a057c1130001017e00881a8809702bc091805f002203a402580b328620d54068404b81d21864091804b03ca36b40ab92b503a64b1c06a92bd22f102be091801101d2186450e814f02a2103c057808b22f2285c45882f50876289c51589b110ba28a20a8ceb5256a12ca0a7c011024603a450e80b3142a0bdc1aa8a26824703a446291b100be271c00883550e3a1bc41e0878f20f9034618a821880bf079407489c70022017402f83551a460c5438e83c10f1e053c0688eb5040d034630c93cd0302209c32081c901a2048c0db414f8e3a1bc40ae405f81d200440f2805f1d6a08cc852405f83ca03a40ab805d0c32271c0088151029e2eb402f81e3078203a400882090b8a1f1c3c7928103b105460f280e902ae017430c8641138e004496384b3108e05448bc828d061636b482f83b702ea394c2dc819c82af1864320815684130fac074405f80be00448d880b7018506760ce90ff03363d020cec199033a3d0a02fc03101d1017602e805f176e269c918405d8c824c9c916805d079e346a103c6f12205079607488c5015e02cc207861922f222c421d801103d1076e00883be82e302f4717817083630f3c5b441a18c2603a2080c0f90177289c43b8a7a805f084409e86350b5a02ec08083ab03b606841e488b90fe6395a001c003159a00bc7a74105820a07940d8417d9ebe060c0c69053202a05ae6d8928e825304a40b5818d02fa3cb20b5c16b1fcd08161028850840321a445a801d144d07f62f085e303f907fe30c80e883fb4a8c2ca40d3803a115a01ac3030856098c2019225045a00d4746919d05460d147fb40b78a3e03a2021c0d3016e010c5d741598eda05620fcc35b0cc500ee768803a802b005451141f5a29a100c1ed837883e70e1405840d7873a1ccc3a740178192035c00b40d98b9603a2032c0db01b201948a141c58a22289a013c43f13de009c4e38217140d065e0748877144e26c4101418b878a152a0c4c4d1036d02ae24180ab1e72062481340bb842202ea088c44b2491027628f809c81e708440b140a1927a29fa016c85714a10076074801d0c7e28ac079802d218e03a400e8641060e0bbc05080e9003a18f43e88a2281e700b486380e9003a18fc1848a3d10ae28fa050c85714a2045c05040579422215c509402d81d200b400e863d1446190431f86270a3e0c2418382ef0cc2171402b89fb138e04f40e280f31492291c52985250c0e096c257881f135103ce12f8a2b0fa203ca02bc0e90c7a288c320863f13fa28d45168a3f146e07140cb401d803a03a4011802d0a3e0c24183865f158e4b542fe86191446015c52489e7148e29445168525038618c43d8818a80af288c074865f0c3217a411c89c705de015c088809f027a08444fb89ef13e2149401f409f9412284450389e1013e) (q (ReplayFast.packedGroup 6 0xa2030c1dd011600746c7801d02a2288c0ee80d9138e022c09980a100c2288c050809104ce079206ac167279d024609b928122ed01863f987d108ee04dc7ed4029a71e0daca1280068007100c22b84550852000c1de802901b20772014cad1080611541ed800306f22474347842908ae0ef44938e2b007a09bc24d80611a064e3c24884850ce60dac0a68157000e17ac3e4817f0052069c09b811314463f748a2916721da06a488f8749229d000e20184550852115c7158ad1076a271c00181dd016e07746fc8d03093e12140a6817300e304dc0974003880611542148e2b000637e4681840308aa10a422b83b503aa271c7158ad103ca288a001c0b701c2115c1da89c7080611542148e2b0006035402b81d501e601f2001c4570942022c1da8ad10806115421489271c5600f404881ed03622b5424481d502e601c400181ff04ed000e0ea81730116271c027811d000601f2048c45709420ed44e3831d069204343c9813b074605bc09481d51446044c00f85272086130482440038fd603940ad809109ee000c0c1949d1ea90396072884304222e1c3ea8b98823b1fac045811d022605f20f6c6bb072d07960bd81730a4e044c09b905282072a3408189f683c727ec10889e283c31f444fc41db803a1e520ecc0890409074e03c8086815f11a405741d18ee23dda0dbc6bb0dbe19dc0db87408393396c1a841c383a2070c0e441d183a2070c88a41d183861d7c8b541c98ee21d5c88d41c38ea21dac3b19116818725d406141b782ba03241a741839e7e418c0c1902e83670eb453a4193832609ca0d6c9891da106a6818857521e5068e87a915d057e3f4a0cfce1b01961f1a0cec4cb003d02ee51388710175065634b8910808301ac0ca886d0081065e0bf80e9a84a02d201dc6c9007502fe05f80e8815302a4074418d86aa03a20c4d1c701d100b601680e8802f005c0744081810203a206bc0d701d1027604e80e882ff4f8c0744175a02603a2032c06501d1033e06780e882d711b4074414d829a03a20b4c16901d101be03780e8821b0434074406380c603a2033c06701d1024e04980e882c32c1c0744109821203a2064c0c901d101ce03980e8814f029c0744145828a03a20aec75501d1055e45580e882a32b1c074405b80b603a20a7d0cd01d1008e01180e8821f043c0744115822a03a20a4c8d101d1050e50f80e8827f1144074413b956203a2095d14301d1001e00380e8824f0acc074412389a203a208cc3dd01d1041e9ea80e881eb4e2c07440ed8a7603a2075c14901d103864d880e881ab222c07440d18e0603a2066d16501d1032e2fc80e881733c2c07440b3a55603a2057d2d101d102b64b980e88143489c07440998c7a03a2047c5c701d1022e2e280e8811318fc07440878cbe03a203fc65d01d101ee32c80e880f318540744039a16e03a2008c0e90bce17bc32e801100f203a441285cb093a171424d87c7138e04c401c807b1b22201c6cf407b831a376c4038de2807320943e3803880f303a40088829104e172c2df849d0b8a02dc4e3814301464ca403c811319f101e64138113000206340c18da102d6370a028cbef144d00e69818ce8802300e40748825104e02dc28c8011018500e607485c501d2179c95091790072026495e849d138e20943e3805080ab08e40744051a5020142029ca230f8e05cc9408271207d01467ca8de280870dac9c7403d95a2036a017c5250b4e01e2015ca150056289a013c0f910ae074400f801d039a009c017842d0d9e4cc450a82e125020782017c857039a009c4e383ff03a200f4017821106ae027a01eca1314e207dc547402f81d226b406d89fb01d226b41ff803d005e04ec5348221148500f60e882e125021f1c0988f99007a0144043403d94aa07dc52d402f803a0bfc1cc8abb1441009e4e380e90c26009c01e80b721b605cc0178a230b5a03a453887eb0b8a023a01ec0e90c26284c017c08901d1009e0748613016e4f5200fc0e9004e29cc0178a8712e62a1400f8a5910d2080451380b314cd00be00f8a59004e29cc00889ef00fe281c074885710be2a1451389751362007453f8a35116a0fec53381f7138e0ed4069402790c6007c52c8a87004e10d40068202804f2a1c53380b30349007e03f8a0701d2007c539802f0426009a017c01f14e601fc50380e9005e27bc4318a8700aa299c21a8063040500be00f8a73005e29fc431807b041a2a1c511883d14cd00be00f8a7310da2a140178a2710c62a1c059826b14cd00be00f887714e5007e03f8a0701d200f44e3801f13de01445338429005e2a144b98053150d00be03f8a0700a2299c1fc8857005e06b4543401f807a271c00f807f140e03a40538a870df6022a00fc07f140e03a401e89c7042227bc30c80a7150e007c42f80432199007e03f8a0701d200f44e3821113de029c543801f0117299c42b842900a62a1201ec07f140e03a40458a7f0c26171c8098a870142288c42b8a85253e198453380b706320e7c01e8a26814303a40458a7f0c26171c8098a870172327a045c0a114ce4a7c1d9808b150902860508a8510ae2a1c05780f8814303a405c8099144603ac4f7407f81d201fc539806f150a02b454380a101f102b603f8a7301d201bc64f407f80fe218c543407f8142069202ac20301d2018c0568439138e291c02a807f1445) (ReplayFast.packedGroup 6 0x38141f686e323b900ee0a48050805b000c06780b48017014c00a8003039a0774084847b00160ed41d9802d009e010c01d84bf028219cc093805480870ed40298bcd23aa02240338eb08077112c226816b03ba00441f68149007611e4758805101da1b8c078403b88960774008816b0ce203a4093815523ba03b2016c44b089a0ecc1da81dd002205ac0298003034e01b488984790ce638141f68025038e05e407b8196804b025c16280648017014c2ae8003037e06f4077806d222611e4005817900de048c01d400b88520e3c1e885548007010c00183b3253e07340e781090e3a015c023824e8007050c01680430292014c21f81cd02f637e4014811300fa002c1818927026e43f47af915b009a12448a2802500ee225c46a812103e2000a005c48b01da002a016c043029207340ee8457076a12440228691024e00b422a805d07a612ec493402d800e05240e68df900a610ac0164045829207340ee8df903de124402986d928ca0174215842d026e000c06d823b01da011202ec14908ae07340ee8df90922014c1da91c908aa015c1e9812705ca00b2021c053039a010c98e8d04808701ec02e805303ba07340f7804300fd020e0239281010301cc8b1407f8d7a1b6409980a102cd010e1d9929f00a600540e6902d04ce015c02180470182240409392811f2501ee02981cd1a09017624881dc80ab3ac423c40538136073407c8a2880831f1c05a4033811e049402083b50065013e07e8049037501060d0808f02ea0734061403381022622017c08b025900b6089809080230f5c008402383be01548e240219b9a004e0e68021005a0f04017805f0066004c3bc81cd005a00840448023008202745118083138d010606d81cd0f221f1c06a80e48067073401680210f2200bc044802300be1d3c019830b01c200fc02940338112214c1e7874f02ba073401680210f2200bc01180b70f2a1b5401f805303be0172017c013031a00b4010802f0e0e1c2420a402f8112098499c81cd018a1ccc06b88ed00fd00b60098089004602dc0e6812d03aa00b40628261087607040738779032a00bc06b86990d36129c019835907020582019c43b031a0734019923d02c100be0208013005a09840628733025a075405b8b9b005d0106044802d025a075421d81cb0812081413285f2805b02dc09680ab03aa288c02f80210026022405b81cd0326033407a802d00821c2406b8173036a0efc293804e80830c2c75a80c100823db2017c0cd01ea1c7a010c0890046004c0a480ad032a029c21780a1003a02dc0e681dd02a203348a680d3266200b451192bb02622e6c1c080bf25020b840c8809e8027004c04486d701ae008406282610e6623b404c40218112004c36b80d7039a00841cc81b5003a271c17f83828043022400986d701ae073401f817300be02dc3a6802f00420efc81d9039009e07fc03d8495094240dc79481590d0a0094260903308c61e041858935207a09bc687404f83264072010c08900261b5c06b81cd004100fe05b8150805f02dc0a88a230026022436b80d7039a149c4e34021803a0f0a009c0cd015e02dc0278021003e051c3fd80b70f2e007c0e689c701e604b40ea8a23003a0224011805f0026281453a8059007d004e01080af016e013c3cb801f020a116c0e689c701e604b40ea8a230b420bbc3c687230112008c02f802f141229240098217031500be01780ff027a085c20d833881ff2784436911d142102be079804f016e1e5c09681d514460074044802300be07340da80d7023202bc3e689c7003e1e3c0c481b3007e0eb4502403f8a4a04f431a8ca912d6234c7e28a7b007e2912079c0b70f2e007409681d5004203cc070818d0112008c02f8827039a02642a3854d0f22052a079c05f016e1e5c00e830a809f013c07f80b7015503967e488071f95013e05b80ab016e1e5c010812d03aa00740448023039a039401680cd009e339c0b892510f35039605b879705120a6414a80e1025a07543c687370e66022401188270396098421d933503b21e9c3e3820f0cee3edc35180bc804302dc3cb801d00be073407280f303960c2c144802081e7039407980e1223a03fa079c12d005a039405b80f30f2d03fe06680c081e7017c06d801d104e07341df830b02320dd40f380d51a75039605b8797025a0754511801d05de1e3439180890046017c0e683c1077e0c2c0c480d702320e0411b87cd138e097499c8a1d01fe2f1c10b828f0a962eaa06ac11710da0bb2055c1ff01d502660e6822280ff2b2c2f940718c1a181c5464061854e08fc50a4055879e043a01ec1f3031100a60e2801e800700f456880030266015424f801d0936100c2488029014212140308071008b011451140579c12480c1da81ac808b028402b804500e616b409389c71c120ed44c440738b4a03e45464045808a3f52038c1330142007409b40618132053403f8d03085207f422940298006007402a849b02d6124424f840300222b4409980a103be055c5e9800701da17ac04c86d926a60a2c339806108960444596802902fe12fc2aa837300e2271a030c0a108a610a409b8113227a205c8b3405595a2000c09980a1003a100c0ee815101b212844e3805508a610a40b98137015501560ee808b000600740a8805515a204cc050803d080603540308073000e03b42f8828b0222))) (q (q (ReplayFast.packedGroup 6 0x4c46ce8d9b1fe61cb40128a08801b00140334007800a003c0a480a7015a000c095800d0fca0e040518067000d003600c894f11122534484800f014e02b40088003138e003400d80952502005c0058a6101be27da00dc005025604e49118011038e0b440a487cd015a10bc413800314461ea431881a121be005c54640198002001400792230022071c16880c70256072c39180a7029202b44138003138e007c51389850c62288c41e80950b1e0774006819f02d20b84940900d1fe6066c792849f10260062006c0050002060409581c70396488c2178827000610049988da52456021418792b9001a26ca007c001001e29f4080800f00b229d404580ca800f001c0a5401980060b8400192810f8e04c48074017800203e2008c00500210056508821113b9004e00081ae801f00040d2400d8efa02a2002c001144e217c0448a2a8003003400090c7001d00060178001001a10ac08f801d00be0734002801f002604ac367806f08ae0a1c00c9427070228543e3928102620b8451190171ed202940f04013800a007c000800d023e00bc00e805f039a005450a8017116a04c417080130f8e4a047b480a502c5005e000800d085600740e68018802b0014000800d023e073400a400580020034215811f003a030405e8263205a1b3c00280351546441c1714015a05a001419083bc802700046dd800c801f000402f90a4801b004c0f44001802607a4000806f039a02dc00e842d0032509c511810703424cc400d80130216007c3678a1501f6058c05283e114410006000801d0026003401f800f002a4722007c001007e04b4009800d003a003c2028455002b10a403e400f8026007404581cd00fa22d4098815e801b4294000801d08ae07348e48429138e0ef469c81e2800304b404580b7039a00040c981ff01d637349bd84c50062394a000c013001e036c05b8dcd03be0384043814f0616288c00681c90001003e75a80e1004100368378fa509fa41da000c0db000200547d2400b93d6009c5374007800e002c0068003138e02b41d28bc110d22f0a006c00b036a002c0448007102e202c3ff881501b2003406493b1002e2e6c92d915e801b03640448101001a213401191610d1e06da006c0d903be04546c18b9b001a457c3cf80750fda1b2c06c80db0346289c43b8a44801b077c35e921b0e8a00e2005c007102e202c40a800f00560034080806901b202243a7811901a204fc188948f22164444248800b00b6442488680c1033a3df2006c02b001a00cc0078435000e205401680d100c6032c0c98311291e03d424d907280570034007879101121d3c08c87df1416003c21a8007102e202c40a802b028a0402015c0d900561a4401b402b81b20c54015910a801b003c0038a1d086a003405d4037862a00ac8884033801e001c05c8033011a0a5c1d68a2710d229ea019c0b9001e00cc1d583a913a100ce007800714be21dc52b402d800e0a5c1d683ab02ee21a4624400f800e000c4e380ad0756028c52f886914c1001e00988151016205c0198007039a00f401681f8800f00dc0768007015a002c9a9800e806f07344e383ad002600dc020808b008e220c36480b70f3e3c243ca803b106a059c3e487eb104a01148a38ead229613f40218fcc808b02dc3cf8f090f2a00ec41a81670f921fac412804522ae3b1428480431f9d011627c84f70089011ea0280b102620594807404582ce1fac41280b70f3e00ec78487c9106a1e547eb8ef100874d444c3836701b5010605b915322be1e7c4418f090d92457427b914880771e7c05b8f0926a61e32019c1cd138e20543ff803b007a00ca01dc03b007b0e64069403b839a00ec00981f88077004c016c3ad01c600b2019c03302f600de36a803d0f2100ce0ef80b7000205ec0c2818f0332021c82790111eb6075c9f6402d875a29f2005c6df0015009610889f0802b1f4423b401183de074a007c0b703b5002e34b8074800703640298003001e004408987eb039a002c024801503ba101c24f86af060604dc06e916f1026459a00ac1cd144e2fbc008c00f00a6000c5118049039a02840a480ad02ea4cac91580931736068403c8403002e46bc041400f801e4a7c0298a23039a05d499581cf034201e43e392810e3a011c040400fa53e0734028400b8006012422b400380a60734005800f002a055c0088003014e02840ba8e2b1f22068403c85051446030403980608007000c008c00b217d000e02980110fd6000c00a815700ce010200ac053002a0ed41cc80110112075c0e68a27144627ec50d8a2b143207ac0d540158016115a008c00b2639003e0298003095a12a4005843f039a115c1d991c103de003c5e68011085610b406e80db026e044c7ee916f223e074487e401180a6115c0e683b3001e472422a83d3080605b438e80dd0386289a007c42f0db6024c1e981868017000c00584ab03de12a40078033076a49eca00837720cd003e0b5800300a6003c05c806f0256071c216812302a600943e380111ade387c3f580b48023000c00584ab03de00442548053002a11c409a866f037e381408d400f8006002c25581ef00a6005400783b3039e0ddc06089011f05003e001800b0952014c00787eb173605d401b80b2801f05ac001800b095607bc00884a900a6073401681bf03721134225800f016a42bc01d80ed0f72) (ReplayFast.packedGroup 2 0x269c0944017800a0004008800f015a000c0538015080248ac21793312446209c4e38ad1058e1bc438e80c10012005c9dc810300d63d9a00ac001001e029c0568003144e4a0417087c702623fcc434801513ed0066008801f001e02b40068071000e12bc05381490006271c3f280a3144618c494082e10f8e)) (q (ReplayFast.packedGroup 1 0x10bc4138003138e289c0068019002a1004998922b0016005c9c18cb301260c3c13f80090dde28440258a50801300044e38009277244ec4d980bd02de) (ReplayFast.packedGroup 0 0x4c51580050002001c008801f095e00a400792230e46052436180a7015a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44087 : (runProg 6 (evenMask 217) (s44087,get4 s44087 0) p44087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [12] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [60] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [60] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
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
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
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
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h8 h20 h60 h64 h72 h80 h84 h100 h103 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z3985 u8 8) u20 20) u72 72) u84 84)
  have u81 := (R (R (R (R Z3986 u8 8) u20 20) u72 72) u84 84)
  have u33 := (R (R (R (R Z3987 u8 8) u20 20) u72 72) u84 84)
  have u97 := (R (R (R (R Z3988 u8 8) u20 20) u72 72) u84 84)
  have u39 := (R (R (R (R (R Z4791 u8 8) u20 20) u72 72) u84 84) u103 103)
  have good : Claims4 f s44087 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u60 Z3060 60),Z7245,(R u1 Z3 1)⟩,⟨Z750,(R (R Z4771 u8 8) u72 72),Z750,Z750⟩,⟨(R u93 Z1527 93),Z5477,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2331 45),Z6374,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u100 Z176 100),Z3318,(R Z7441 u80 80),(R u100 Z176 100)⟩,⟨Z1113,(R (R Z4871 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u100 Z1848 100),Z5749,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2526 49),Z6526,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z471,Z3546,Z7637,Z471⟩,⟨(R (R Z1227 u8 8) u20 20),Z5010,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u39 Z1990 39),Z6038,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2768,Z6678,Z2768,Z2768⟩⟩,⟨⟨Z569,Z3759,Z569,Z569⟩,⟨Z1396,Z5249,Z1396,Z1396⟩,⟨Z2217,Z6196,Z2217,Z2217⟩,⟨Z2873,Z6984,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u45 (R u29 Z3124 29) 45),(R Z7299 u80 80),(R u1 Z37 1)⟩,⟨Z793,(R (R (R (R Z4792 u8 8) u20 20) u72 72) u84 84),Z793,Z793⟩,⟨(R u29 Z1566 29),Z5533,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2363 109),Z6424,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z256,Z3373,(R Z7484 u80 80),Z256⟩,⟨Z1140,Z4904,Z1140,Z1140⟩,⟨(R u100 Z1864 100),Z5858,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2558 113),Z6562,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z498,Z3591,Z7685,Z498⟩,⟨(R u93 Z1286 93),Z5062,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6076,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2786,Z6757,Z2786,Z2786⟩⟩,⟨⟨Z588,Z3826,Z588,Z588⟩,⟨Z1419,(R (R Z5322 u20 20) u84 84),Z1419,Z1419⟩,⟨Z2242,Z6228,Z2242,Z2242⟩,⟨(R u113 Z2927 113),Z7066,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3211,Z7351,(R u65 Z70 65)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z4813 u8 8) u72 72),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1623,Z5587,Z1623,Z1623⟩,⟨(R u109 Z2412 109),Z6460,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3454,Z7525,(R Z297 u72 72)⟩,⟨Z1172,Z4936,Z1172,Z1172⟩,⟨Z1936,Z5966,Z1936,Z1936⟩,⟨(R u113 Z2605 113),Z6602,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z524,Z3645,Z7751,Z524⟩,⟨Z1337,Z5127,Z1337,Z1337⟩,⟨Z2150,Z6114,Z2150,Z2150⟩,⟨(R Z2834 u103 103),Z6818,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z618,Z3892,Z618,Z618⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5359 u20 20) u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2275,Z6287,Z2275,Z2275⟩,⟨Z2991,Z7093,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u64 (R u60 Z3270 60) 64),(R Z7412 u80 80),(R u65 Z117 65)⟩,⟨(R u29 Z1056 29),(R (R Z4836 u8 8) u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z1734 u33 33) u36 36),Z5694,(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6496,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z406,Z3496,Z7547,Z406⟩,⟨Z1194,Z4972,Z1194,Z1194⟩,⟨Z1969,Z6000,Z1969,Z1969⟩,⟨(R u113 Z2713 113),Z6638,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z548,Z3715,Z7821,Z548⟩,⟨Z1362,Z5192,Z1362,Z1362⟩,⟨Z2182,Z6154,Z2182,Z2182⟩,⟨Z2850,Z6887,Z2850,Z2850⟩⟩,⟨⟨Z696,(R (R Z4751 u8 8) u72 72),Z696,Z696⟩,⟨(R u93 Z1493 93),(R (R Z5402 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),(R Z6336 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3042,(R Z7173 u80 80),Z3042,Z3042⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 (R u60 Z3064 60) 64),Z7272,(R u1 Z9 1)⟩,⟨(R Z772 u80 80),(R (R Z4777 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1531 93),Z5504,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2335 45),Z6390,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3333,(R Z7451 u80 80),(R u1 Z195 1)⟩,⟨Z1124,(R (R Z4884 u8 8) u72 72),Z1124,Z1124⟩,⟨(R u100 Z1852 100),Z5800,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u49 Z2530 49),Z6538,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z480,Z3564,Z7645,Z480⟩,⟨Z1242,Z5040,Z1242,Z1242⟩,⟨(R u39 Z1996 39),Z6052,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2773,Z6683,Z2773,Z2773⟩⟩,⟨⟨Z573,Z3765,Z573,Z573⟩,⟨Z1404,Z5259,Z1404,Z1404⟩,⟨Z2222,Z6204,Z2222,Z2222⟩,⟨Z2882,Z6989,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u109 (R u93 Z3150 93) 109),(R Z7305 u80 80),(R u1 Z42 1)⟩,⟨(R Z802 u8 8),(R (R (R (R Z4797 u8 8) u20 20) u72 72) u84 84),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u93 Z1580 93),Z5540,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2383 45),Z6432,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z269 u8 8),Z3385,Z7493,(R Z269 u8 8)⟩,⟨Z1145,Z4917,Z1145,Z1145⟩,⟨(R u100 Z1868 100),Z5879,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u49 Z2577 49),Z6574,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z503,Z3613,Z7707,Z503⟩,⟨(R Z1304 u81 81),(R (R Z5079 u20 20) u84 84),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2110 109),Z6084,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2796,Z6768,Z2796,Z2796⟩⟩,⟨⟨Z595,Z3861,Z595,Z595⟩,⟨(R u60 Z1426 60),(R (R Z5331 u20 20) u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2248 60),Z6246,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2942,(R Z7080 u80 80),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3255,Z7375,(R u1 Z89 1)⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z4819 u8 8) u72 72),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1627,Z5606,Z1627,Z1627⟩,⟨Z2435,Z6468,Z2435,Z2435⟩⟩,⟨⟨(R u39 Z315 39),Z3460,Z7533,(R u39 Z315 39)⟩,⟨Z1179,(R (R Z4943 u20 20) u84 84),Z1179,Z1179⟩,⟨Z1942,Z5974,Z1942,Z1942⟩,⟨(R u113 Z2615 113),Z6610,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z533,Z3675,Z7776,Z533⟩,⟨Z1347,Z5139,Z1347,Z1347⟩,⟨Z2155,Z6126,Z2155,Z2155⟩,⟨(R Z2838 u103 103),Z6834,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4736 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1473 29),(R (R Z5368 u20 20) u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u100 Z2283 100),(R Z6302 u80 80),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R Z2996 u124 124),Z7122,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 (R u60 Z3275 60) 64),(R Z7421 u80 80),(R u65 Z127 65)⟩,⟨(R u93 Z1082 93),(R (R Z4842 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1750 100),Z5721,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6502,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3503,Z7553,(R u1 Z420 1)⟩,⟨Z1198,Z4977,Z1198,Z1198⟩,⟨Z1973,Z6008,Z1973,Z1973⟩,⟨Z2731,Z6646,Z2731,Z2731⟩⟩,⟨⟨Z555,Z3722,Z7830,Z555⟩,⟨Z1374,(R (R Z5204 u20 20) u84 84),Z1374,Z1374⟩,⟨Z2186,Z6160,Z2186,Z2186⟩,⟨(R u64 Z2854 64),Z6914,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4755 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1497 93),(R (R Z5410 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2317 109),(R Z6343 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3047 u124 124),Z7185,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u60 Z3068 60),Z7281,(R u65 Z20 65)⟩,⟨Z778,(R (R Z4782 u8 8) u72 72),Z778,Z778⟩,⟨(R u93 Z1535 93),Z5512,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2339 45),Z6408,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3341,(R Z7464 u80 80),(R u65 Z221 65)⟩,⟨Z1131,(R (R Z4889 u8 8) u72 72),Z1131,Z1131⟩,⟨(R u100 Z1856 100),Z5810,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2550 113),Z6546,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z485,Z3570,Z7670,Z485⟩,⟨(R Z1251 u72 72),Z5045,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u39 Z2033 39),Z6060,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2777,Z6694,Z2777,Z2777⟩⟩,⟨⟨Z578,Z3794,Z578,Z578⟩,⟨Z1409,Z5267,Z1409,Z1409⟩,⟨Z2231,Z6212,Z2231,Z2231⟩,⟨Z2889,Z7024,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3183,Z7330,(R u65 Z62 65)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z4801 u8 8) u72 72),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u93 Z1590 93),Z5557,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6440,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z282,Z3417,Z7504,Z282⟩,⟨Z1149,Z4925,Z1149,Z1149⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5942,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u49 Z2587 49),Z6582,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z508,Z3632,Z7716,Z508⟩,⟨Z1318,Z5093,Z1318,Z1318⟩,⟨(R u109 Z2122 109),Z6092,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2809,(R Z6781 u80 80),Z2809,Z2809⟩⟩,⟨⟨Z605,Z3878,Z605,Z605⟩,⟨Z1440,(R (R Z5338 u20 20) u84 84),Z1440,Z1440⟩,⟨Z2255,Z6262,Z2255,Z2255⟩,⟨(R u60 Z2958 60),Z7085,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3260 u128 128),Z7390,(R u1 Z99 1)⟩,⟨Z979,(R (R Z4824 u8 8) u72 72),Z979,Z979⟩,⟨(R Z1654 u128 128),Z5645,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u64 Z2454 64),Z6476,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨Z340,Z3465,Z7537,Z340⟩,⟨Z1183,(R (R Z4948 u20 20) u84 84),Z1183,Z1183⟩,⟨Z1956,Z5984,Z1956,Z1956⟩,⟨Z2628,Z6618,Z2628,Z2628⟩⟩,⟨⟨Z538,Z3684,Z7794,Z538⟩,⟨Z1353,Z5146,Z1353,Z1353⟩,⟨Z2166,Z6136,Z2166,Z2166⟩,⟨(R u64 Z2842 64),Z6854,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z671,(R (R Z4740 u8 8) u72 72),Z671,Z671⟩,⟨(R u93 Z1485 93),(R (R Z5384 u20 20) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2298 45),(R Z6314 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3005 60),Z7147,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨Z139,(R u64 Z3279 64),(R Z7427 u80 80),Z139⟩,⟨Z1096,(R (R Z4848 u8 8) u72 72),Z1096,Z1096⟩,⟨(R Z1763 u97 97),Z5734,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2511 113),Z6508,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3530,Z7599,(R u65 Z440 65)⟩,⟨Z1203,Z4990,Z1203,Z1203⟩,⟨(R u39 Z1978 39),Z6016,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2749,Z6658,Z2749,Z2749⟩⟩,⟨⟨Z560,Z3733,Z7840,Z560⟩,⟨Z1388,Z5213,Z1388,Z1388⟩,⟨Z2191,Z6178,Z2191,Z2191⟩,⟨(R u64 Z2858 64),(R Z6938 u80 80),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z724,(R (R Z4761 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1501 29),Z5419,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),Z6358,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3051,(R Z7198 u80 80),Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u60 Z3072 60),(R Z7294 u80 80),(R u65 Z28 65)⟩,⟨Z784,(R (R (R (R Z4786 u8 8) u20 20) u72 72) u84 84),Z784,Z784⟩,⟨(R u29 Z1555 29),Z5523,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2359 109),Z6416,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3355,(R Z7471 u80 80),(R u65 Z233 65)⟩,⟨Z1135,(R (R Z4897 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u100 Z1860 100),Z5838,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2554 113),Z6554,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z491,Z3578,Z7676,Z491⟩,⟨(R u29 Z1255 29),Z5053,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u100 Z2067 100),Z6068,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2782,Z6704,Z2782,Z2782⟩⟩,⟨⟨Z582,Z3813,Z582,Z582⟩,⟨Z1413,Z5302,Z1413,Z1413⟩,⟨Z2238,Z6220,Z2238,Z2238⟩,⟨Z2893,Z7050,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3206 u128 128),Z7345,(R u65 Z66 65)⟩,⟨Z928,(R (R Z4808 u8 8) u72 72),Z928,Z928⟩,⟨(R u93 Z1594 93),Z5576,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6452,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z293,Z3433,Z7515,Z293⟩,⟨Z1160,Z4931,Z1160,Z1160⟩,⟨Z1925,Z5958,Z1925,Z1925⟩,⟨(R u49 Z2591 49),Z6590,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z512,Z3639,Z7724,Z512⟩,⟨Z1327,Z5106,Z1327,Z1327⟩,⟨Z2144,Z6106,Z2144,Z2144⟩,⟨Z2820,(R Z6789 u80 80),Z2820,Z2820⟩⟩,⟨⟨(R Z613 u80 80),Z3883,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5343 u20 20) u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2269,Z6274,Z2269,Z2269⟩,⟨Z2978,Z7089,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u64 Z3266 64),(R Z7403 u80 80),(R u1 Z103 1)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z4829 u8 8) u72 72),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5654,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2482 u128 128),Z6484,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3488,Z7542,(R (R Z349 u72 72) u103 103)⟩,⟨Z1190,Z4962,Z1190,Z1190⟩,⟨Z1962,Z5992,Z1962,Z1962⟩,⟨(R (R Z2676 u84 84) u124 124),Z6630,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z544,Z3707,Z7810,Z544⟩,⟨Z1357,Z5179,Z1357,Z1357⟩,⟨Z2177,Z6146,Z2177,Z2177⟩,⟨Z2846,Z6866,Z2846,Z2846⟩⟩,⟨⟨Z688,(R (R Z4746 u8 8) u72 72),Z688,Z688⟩,⟨(R u93 Z1489 93),(R (R Z5389 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2306 45),(R Z6326 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3015,Z7165,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),(R u64 (R u60 Z3283 60) 64),(R Z7432 u80 80),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1107,(R (R Z4855 u8 8) u72 72),Z1107,Z1107⟩,⟨(R (R Z1817 u97 97) u103 103),Z5741,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2522,Z6516,Z2522,Z2522⟩⟩,⟨⟨Z455,Z3540,Z7615,Z455⟩,⟨(R (R Z1222 u8 8) u20 20),Z5003,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u39 Z1984 39),Z6024,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2758,Z6666,Z2758,Z2758⟩⟩,⟨⟨Z564,Z3739,Z564,Z564⟩,⟨Z1392,Z5236,Z1392,Z1392⟩,⟨Z2204,Z6188,Z2204,Z2204⟩,⟨Z2867,Z6951,Z2867,Z2867⟩⟩,⟨⟨Z742,(R (R Z4767 u8 8) u72 72),Z742,Z742⟩,⟨(R u29 Z1506 29),Z5455,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),Z6367,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u60 Z3056 60),Z7207,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u60 Z3061 60),Z7250,(R u1 Z4 1)⟩,⟨Z767,(R (R Z4772 u8 8) u72 72),Z767,Z767⟩,⟨(R u93 Z1528 93),Z5490,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2332 45),Z6378,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u100 Z182 100),Z3319,(R Z7442 u80 80),(R u100 Z182 100)⟩,⟨Z1114,(R (R Z4872 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u100 Z1849 100),Z5752,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2527 49),Z6528,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z472,Z3547,Z7638,Z472⟩,⟨Z1229,Z5011,Z1229,Z1229⟩,⟨(R u39 Z1993 39),(R Z6042 u80 80),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2769,Z6680,Z2769,Z2769⟩⟩,⟨⟨Z570,Z3760,Z570,Z570⟩,⟨Z1400,Z5254,Z1400,Z1400⟩,⟨Z2218,Z6198,Z2218,Z2218⟩,⟨Z2876,Z6985,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u45 (R u29 Z3125 29) 45),(R Z7300 u80 80),(R u1 Z38 1)⟩,⟨Z796,(R (R (R (R Z4793 u8 8) u20 20) u72 72) u84 84),Z796,Z796⟩,⟨(R u29 Z1567 29),Z5535,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2364 109),Z6426,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z257,Z3375,(R Z7486 u80 80),Z257⟩,⟨Z1142,(R (R Z4905 u20 20) u84 84),Z1142,Z1142⟩,⟨(R u100 Z1865 100),Z5864,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2574,Z6564,Z2574,Z2574⟩⟩,⟨⟨Z500,Z3594,Z7689,Z500⟩,⟨(R u93 Z1287 93),Z5069,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,Z6078,Z2083,Z2083⟩,⟨Z2787,Z6759,Z2787,Z2787⟩⟩,⟨⟨Z591,Z3829,Z591,Z591⟩,⟨(R u60 Z1420 60),(R (R Z5323 u20 20) u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2243,Z6238,Z2243,Z2243⟩,⟨(R u113 Z2928 113),(R Z7068 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 Z3216 64),Z7360,(R u65 Z71 65)⟩,⟨(R Z934 u81 81),(R (R Z4814 u8 8) u72 72),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u64 Z1624 64),Z5599,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2420 109),Z6462,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z298,Z3455,Z7529,Z298⟩,⟨Z1175,(R (R Z4938 u20 20) u84 84),Z1175,Z1175⟩,⟨Z1937,Z5968,Z1937,Z1937⟩,⟨(R u113 Z2612 113),Z6604,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z525,Z3647,Z7761,Z525⟩,⟨Z1343,Z5132,Z1343,Z1343⟩,⟨Z2151,Z6118,Z2151,Z2151⟩,⟨Z2835,Z6822,Z2835,Z2835⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4733 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1468 29),(R (R Z5361 u20 20) u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u100 Z2277 100),Z6288,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R Z2993 u124 124),Z7100,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u64 (R u60 Z3271 60) 64),(R Z7415 u80 80),(R u65 Z118 65)⟩,⟨(R u93 Z1070 93),(R (R Z4837 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1735 u33 33) u36 36),Z5718,(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6498,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R u1 Z408 1),Z3498,Z7548,(R u1 Z408 1)⟩,⟨Z1195,Z4973,Z1195,Z1195⟩,⟨Z1970,Z6002,Z1970,Z1970⟩,⟨(R u113 Z2714 113),Z6640,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z550,Z3716,Z7824,Z550⟩,⟨Z1365,(R (R Z5193 u20 20) u84 84),Z1365,Z1365⟩,⟨Z2183,Z6155,Z2183,Z2183⟩,⟨(R u64 Z2851 64),Z6910,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z714,(R (R (R (R Z4752 u8 8) u20 20) u72 72) u84 84),Z714,Z714⟩,⟨(R u93 Z1494 93),(R (R Z5403 u20 20) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),(R Z6340 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3043,Z7177,Z3043,Z3043⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 (R u60 Z3065 60) 64),Z7273,(R u1 Z12 1)⟩,⟨(R Z773 u80 80),(R (R Z4778 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1532 93),Z5505,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2336 45),Z6394,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3335,(R Z7459 u80 80),(R u1 Z206 1)⟩,⟨Z1125,(R (R Z4885 u8 8) u72 72),Z1125,Z1125⟩,⟨(R u100 Z1853 100),Z5802,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2531 49),Z6540,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z481,Z3566,Z7667,Z481⟩,⟨(R (R Z1248 u72 72) u84 84),Z5041,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u39 Z2001 39),Z6054,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2774,Z6684,Z2774,Z2774⟩⟩,⟨⟨Z574,Z3767,Z574,Z574⟩,⟨Z1406,Z5262,Z1406,Z1406⟩,⟨Z2223,Z6206,Z2223,Z2223⟩,⟨Z2885,Z7016,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u109 (R u93 Z3151 93) 109),Z7311,(R u1 Z43 1)⟩,⟨(R Z803 u8 8),(R (R (R (R Z4798 u8 8) u20 20) u72 72) u84 84),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u93 Z1581 93),Z5541,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6434,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3408,Z7494,(R Z270 u8 8)⟩,⟨Z1146,(R (R Z4921 u20 20) u84 84),Z1146,Z1146⟩,⟨(R u100 Z1869 100),Z5907,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u49 Z2578 49),Z6576,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z504,Z3614,Z7712,Z504⟩,⟨Z1307,(R (R Z5084 u20 20) u84 84),Z1307,Z1307⟩,⟨(R u109 Z2115 109),Z6086,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u39 Z2797 39),Z6772,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z599,Z3866,Z599,Z599⟩,⟨(R u60 Z1429 60),(R (R Z5333 u20 20) u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2249,Z6254,Z2249,Z2249⟩,⟨Z2946,Z7082,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3257,Z7379,(R u1 Z90 1)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z4820 u8 8) u72 72),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1637,Z5607,Z1637,Z1637⟩,⟨(R u64 Z2445 64),Z6470,(R u64 Z2445 64),(R u64 Z2445 64)⟩⟩,⟨⟨(R u39 Z316 39),Z3462,Z7534,(R u39 Z316 39)⟩,⟨Z1180,(R (R Z4945 u20 20) u84 84),Z1180,Z1180⟩,⟨Z1943,Z5978,Z1943,Z1943⟩,⟨(R u113 Z2616 113),Z6612,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z534,Z3680,Z7783,Z534⟩,⟨Z1348,Z5141,Z1348,Z1348⟩,⟨Z2156,Z6130,Z2156,Z2156⟩,⟨(R Z2839 u103 103),Z6835,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4737 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1476 29),(R (R Z5371 u20 20) u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u100 Z2286 100),(R Z6304 u80 80),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R Z2998 u124 124),Z7125,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 (R u60 Z3276 60) 64),(R Z7423 u80 80),(R u65 Z128 65)⟩,⟨(R u93 Z1083 93),(R (R Z4844 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1751 100),Z5723,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2506 113),Z6503,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3505,Z7559,(R u1 Z421 1)⟩,⟨Z1199,Z4978,Z1199,Z1199⟩,⟨Z1974,Z6010,Z1974,Z1974⟩,⟨Z2734,Z6648,Z2734,Z2734⟩⟩,⟨⟨Z556,Z3724,Z7833,Z556⟩,⟨Z1377,(R (R Z5206 u20 20) u84 84),Z1377,Z1377⟩,⟨Z2187,Z6162,Z2187,Z2187⟩,⟨(R u64 Z2855 64),(R Z6917 u80 80),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4756 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z5411 u20 20) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2318 109),(R Z6344 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3048 u124 124),(R Z7191 u80 80),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 (R u60 Z3069 60) 64),Z7285,(R u65 Z21 65)⟩,⟨Z780,(R (R Z4783 u8 8) u72 72),Z780,Z780⟩,⟨(R u93 Z1536 93),Z5517,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2356 109),Z6410,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3351,(R Z7466 u80 80),(R u65 Z226 65)⟩,⟨Z1132,(R (R Z4890 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u100 Z1857 100),Z5812,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2551 113),Z6548,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z486,Z3572,Z7671,Z486⟩,⟨(R (R Z1252 u72 72) u84 84),Z5046,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u39 Z2038 39),Z6062,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2778,Z6696,Z2778,Z2778⟩⟩,⟨⟨Z579,Z3795,Z579,Z579⟩,⟨Z1410,Z5281,Z1410,Z1410⟩,⟨Z2235,Z6214,Z2235,Z2235⟩,⟨(R Z2890 u128 128),Z7028,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3201,Z7332,(R u65 Z63 65)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z4802 u8 8) u72 72),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u93 Z1591 93),Z5568,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2394 45),Z6442,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z290,Z3422,Z7505,Z290⟩,⟨Z1154,Z4926,Z1154,Z1154⟩,⟨(R u109 Z1905 109),Z5947,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2588 49),Z6584,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z509,Z3633,Z7718,Z509⟩,⟨Z1321,Z5101,Z1321,Z1321⟩,⟨(R Z2133 u97 97),Z6094,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2815,(R Z6782 u80 80),Z2815,Z2815⟩⟩,⟨⟨Z606,Z3880,Z606,Z606⟩,⟨Z1445,(R (R Z5339 u20 20) u84 84),Z1445,Z1445⟩,⟨(R u60 Z2258 60),Z6264,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z2959 60),Z7086,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3261 u128 128),Z7393,(R u1 Z100 1)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z4825 u8 8) u72 72),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5648,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u64 Z2455 64),Z6478,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z343,Z3467,Z7539,Z343⟩,⟨Z1184,(R (R Z4950 u20 20) u84 84),Z1184,Z1184⟩,⟨Z1957,Z5986,Z1957,Z1957⟩,⟨(R (R Z2651 u20 20) u36 36),Z6620,(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩⟩,⟨⟨Z539,Z3689,Z7797,Z539⟩,⟨Z1354,Z5147,Z1354,Z1354⟩,⟨Z2171,Z6138,Z2171,Z2171⟩,⟨Z2843,Z6859,Z2843,Z2843⟩⟩,⟨⟨Z682,(R (R Z4742 u8 8) u72 72),Z682,Z682⟩,⟨(R u93 Z1486 93),(R (R Z5385 u20 20) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2299 45),(R Z6316 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3006 60),Z7152,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨Z141,(R u64 Z3280 64),(R Z7428 u80 80),Z141⟩,⟨Z1101,(R (R Z4850 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1765,Z5736,Z1765,Z1765⟩,⟨(R u113 Z2512 113),Z6510,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3531,Z7603,(R u65 Z441 65)⟩,⟨Z1205,Z4991,Z1205,Z1205⟩,⟨(R u39 Z1981 39),Z6018,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2750,Z6660,Z2750,Z2750⟩⟩,⟨⟨Z561,Z3735,Z7844,Z561⟩,⟨Z1389,Z5222,Z1389,Z1389⟩,⟨Z2197,Z6182,Z2197,Z2197⟩,⟨Z2859,(R Z6941 u80 80),Z2859,Z2859⟩⟩,⟨⟨Z729,(R (R Z4763 u8 8) u72 72),Z729,Z729⟩,⟨(R u29 Z1502 29),Z5431,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2323 109),Z6362,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7199 u80 80),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3105,(R Z7295 u80 80),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z787,(R (R (R (R Z4787 u8 8) u20 20) u72 72) u84 84),Z787,Z787⟩,⟨(R u29 Z1556 29),Z5525,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2360 109),Z6418,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3357,(R Z7472 u80 80),(R u65 Z239 65)⟩,⟨Z1137,(R (R Z4899 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u100 Z1861 100),Z5841,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u113 Z2555 113),Z6556,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z492,Z3585,Z7678,Z492⟩,⟨(R u29 Z1260 29),Z5056,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u100 Z2068 100),Z6070,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2783,Z6748,Z2783,Z2783⟩⟩,⟨⟨Z583,Z3816,Z583,Z583⟩,⟨Z1414,(R (R Z5313 u20 20) u84 84),Z1414,Z1414⟩,⟨Z2239,Z6221,Z2239,Z2239⟩,⟨(R u49 Z2895 49),(R Z7053 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3207 u128 128),Z7348,(R u65 Z67 65)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z4809 u8 8) u72 72),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u93 Z1595 93),Z5577,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2398 45),Z6454,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3434,Z7522,(R Z294 u72 72)⟩,⟨Z1165,Z4932,Z1165,Z1165⟩,⟨Z1928,Z5960,Z1928,Z1928⟩,⟨(R u113 Z2602 113),Z6592,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z518,Z3641,Z7725,Z518⟩,⟨Z1330,Z5111,Z1330,Z1330⟩,⟨Z2145,(R Z6110 u80 80),Z2145,Z2145⟩,⟨Z2822,(R Z6791 u80 80),Z2822,Z2822⟩⟩,⟨⟨(R Z614 u80 80),Z3884,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1462 u124 124),(R (R Z5345 u20 20) u84 84),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u100 Z2270 100),Z6278,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z2979,Z7090,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u64 Z3267 64),(R Z7404 u80 80),(R u1 Z104 1)⟩,⟨(R Z988 u81 81),(R (R Z4831 u8 8) u72 72),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1712,Z5656,Z1712,Z1712⟩,⟨(R Z2483 u80 80),Z6486,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3489,Z7543,(R (R Z350 u72 72) u103 103)⟩,⟨Z1191,Z4966,Z1191,Z1191⟩,⟨Z1963,Z5994,Z1963,Z1963⟩,⟨Z2681,Z6632,Z2681,Z2681⟩⟩,⟨⟨Z545,Z3708,Z7813,Z545⟩,⟨Z1358,Z5182,Z1358,Z1358⟩,⟨Z2178,Z6148,Z2178,Z2178⟩,⟨Z2847,Z6872,Z2847,Z2847⟩⟩,⟨⟨Z693,(R (R Z4747 u8 8) u72 72),Z693,Z693⟩,⟨(R u93 Z1490 93),(R (R Z5398 u20 20) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2307 45),(R Z6328 u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3018,Z7167,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R u64 Z3284 64),(R Z7437 u80 80),(R (R Z165 u20 20) u36 36)⟩,⟨Z1108,(R (R Z4857 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u100 Z1845 100),Z5743,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2523 49),Z6518,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z459,Z3542,Z7625,Z459⟩,⟨(R Z1223 u20 20),Z5005,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u39 Z1986 39),Z6030,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨Z2760,Z6668,Z2760,Z2760⟩⟩,⟨⟨Z565,Z3741,Z565,Z565⟩,⟨Z1393,Z5243,Z1393,Z1393⟩,⟨Z2207,Z6190,Z2207,Z2207⟩,⟨Z2869,Z6952,Z2869,Z2869⟩⟩,⟨⟨Z746,(R (R (R (R Z4768 u8 8) u20 20) u72 72) u84 84),Z746,Z746⟩,⟨(R u29 Z1508 29),Z5457,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2328 109),Z6368,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7208,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u60 Z3062 60),Z7258,(R u1 Z5 1)⟩,⟨Z768,(R (R Z4773 u8 8) u72 72),Z768,Z768⟩,⟨(R u93 Z1529 93),Z5493,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2333 45),Z6382,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3320,(R Z7445 u80 80),(R (R Z188 u72 72) u84 84)⟩,⟨Z1119,(R (R Z4874 u8 8) u72 72),Z1119,Z1119⟩,⟨(R u100 Z1850 100),Z5797,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2528 49),Z6534,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z475,Z3550,Z7640,Z475⟩,⟨Z1231,Z5025,Z1231,Z1231⟩,⟨(R u39 Z1994 39),Z6046,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2770,Z6681,Z2770,Z2770⟩⟩,⟨⟨Z571,Z3762,Z571,Z571⟩,⟨Z1401,Z5256,Z1401,Z1401⟩,⟨Z2219,Z6200,Z2219,Z2219⟩,⟨Z2878,Z6986,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u109 (R u93 Z3141 93) 109),(R Z7302 u80 80),(R u1 Z39 1)⟩,⟨(R Z798 u8 8),(R (R (R (R Z4794 u8 8) u20 20) u72 72) u84 84),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u29 Z1568 29),Z5536,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2365 109),Z6428,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z267,Z3376,Z7491,Z267⟩,⟨Z1143,Z4910,Z1143,Z1143⟩,⟨(R u100 Z1866 100),Z5865,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2575,Z6570,Z2575,Z2575⟩⟩,⟨⟨Z501,Z3595,Z7692,Z501⟩,⟨(R u93 Z1292 93),Z5071,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),Z6080,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2791,Z6761,Z2791,Z2791⟩⟩,⟨⟨Z593,Z3830,Z593,Z593⟩,⟨(R u60 Z1423 60),(R (R Z5325 u20 20) u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2245 60),Z6242,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u113 Z2933 113),(R Z7070 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨Z87,Z3237,Z7363,Z87⟩,⟨Z936,(R (R Z4815 u8 8) u72 72),Z936,Z936⟩,⟨(R u64 Z1625 64),Z5601,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u109 Z2421 109),Z6464,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3456,Z7531,(R Z299 u72 72)⟩,⟨Z1177,(R (R Z4939 u20 20) u84 84),Z1177,Z1177⟩,⟨Z1939,(R Z5970 u80 80),Z1939,Z1939⟩,⟨(R u113 Z2613 113),Z6606,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z528,Z3649,Z7764,Z528⟩,⟨Z1344,Z5136,Z1344,Z1344⟩,⟨Z2152,Z6120,Z2152,Z2152⟩,⟨(R Z2836 u103 103),Z6827,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4734 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1470 29),(R (R Z5364 u20 20) u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u100 Z2279 100),(R Z6294 u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R Z2994 u124 124),Z7111,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u64 Z3272 64),(R Z7416 u80 80),(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),(R (R Z4838 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1736 u33 33) u36 36),Z5719,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u49 Z2490 49),Z6500,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3500,Z7549,(R u1 Z414 1)⟩,⟨Z1196,Z4974,Z1196,Z1196⟩,⟨Z1971,Z6004,Z1971,Z1971⟩,⟨(R u113 Z2719 113),Z6642,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z551,Z3718,Z7825,Z551⟩,⟨Z1368,(R (R Z5194 u20 20) u84 84),Z1368,Z1368⟩,⟨Z2184,Z6156,Z2184,Z2184⟩,⟨Z2852,Z6911,Z2852,Z2852⟩⟩,⟨⟨Z715,(R (R Z4753 u8 8) u72 72),Z715,Z715⟩,⟨(R u93 Z1495 93),(R (R Z5404 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),(R Z6341 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3044,Z7181,Z3044,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u60 Z3066 60),Z7275,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z774 u80 80),(R (R Z4779 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1533 93),Z5508,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2337 45),Z6402,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3337,(R Z7461 u80 80),(R u1 Z207 1)⟩,⟨Z1127,(R (R Z4887 u8 8) u72 72),Z1127,Z1127⟩,⟨(R u100 Z1854 100),Z5807,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2532 49),Z6542,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z482,Z3568,Z7668,Z482⟩,⟨(R Z1249 u84 84),Z5042,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2030,Z6056,Z2030,Z2030⟩,⟨Z2775,Z6690,Z2775,Z2775⟩⟩,⟨⟨Z576,Z3773,Z576,Z576⟩,⟨Z1407,Z5264,Z1407,Z1407⟩,⟨Z2224,Z6208,Z2224,Z2224⟩,⟨(R Z2887 u128 128),Z7017,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3158,Z7312,(R u1 Z44 1)⟩,⟨Z883,(R (R Z4799 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1582 93),Z5552,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2385 45),Z6436,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z273 u8 8),Z3410,Z7495,(R Z273 u8 8)⟩,⟨Z1147,Z4922,Z1147,Z1147⟩,⟨(R u100 Z1870 100),Z5935,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u49 Z2579 49),Z6578,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z506,Z3615,Z7713,Z506⟩,⟨Z1309,(R (R Z5086 u20 20) u84 84),Z1309,Z1309⟩,⟨(R u109 Z2116 109),Z6088,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u39 Z2803 39),Z6774,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z600,Z3868,Z600,Z600⟩,⟨(R u60 Z1432 60),(R (R Z5334 u20 20) u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2252 60),Z6258,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z2947 60),Z7083,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3258 u128 128),Z7381,(R u1 Z91 1)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z4821 u8 8) u72 72),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1643,Z5618,Z1643,Z1643⟩,⟨(R u64 Z2452 64),Z6472,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R u39 Z320 39),Z3463,Z7535,(R u39 Z320 39)⟩,⟨Z1181,(R (R Z4946 u20 20) u84 84),Z1181,Z1181⟩,⟨Z1948,Z5980,Z1948,Z1948⟩,⟨(R u113 Z2617 113),Z6614,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z536,Z3682,Z7789,Z536⟩,⟨Z1349,Z5142,Z1349,Z1349⟩,⟨Z2158,Z6132,Z2158,Z2158⟩,⟨Z2840,Z6836,Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4738 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1483 29),(R (R Z5372 u20 20) u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2291 u124 124),(R Z6310 u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z2999,Z7139,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u64 (R u60 Z3277 60) 64),(R Z7425 u80 80),(R u65 Z129 65)⟩,⟨(R Z1091 u81 81),(R (R Z4845 u8 8) u72 72),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u100 Z1753 100),Z5724,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2507 113),Z6504,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z429,Z3506,Z7562,Z429⟩,⟨Z1200,Z4979,Z1200,Z1200⟩,⟨Z1975,Z6012,Z1975,Z1975⟩,⟨Z2736,Z6654,Z2736,Z2736⟩⟩,⟨⟨Z557,Z3725,Z7835,Z557⟩,⟨Z1380,Z5209,Z1380,Z1380⟩,⟨Z2188,Z6170,Z2188,Z2188⟩,⟨Z2856,(R Z6934 u80 80),Z2856,Z2856⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4757 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5414 u20 20) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2319 109),Z6350,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3049 u124 124),(R Z7195 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 (R u60 Z3070 60) 64),Z7288,(R u65 Z24 65)⟩,⟨Z781,(R (R (R (R Z4784 u8 8) u20 20) u72 72) u84 84),Z781,Z781⟩,⟨Z1552,Z5519,Z1552,Z1552⟩,⟨(R u109 Z2357 109),Z6412,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3352,(R Z7468 u80 80),(R u65 Z227 65)⟩,⟨Z1133,(R (R Z4894 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u100 Z1858 100),Z5813,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2552 113),Z6550,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z488,Z3574,Z7673,Z488⟩,⟨(R (R Z1253 u72 72) u84 84),Z5047,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2044,Z6064,Z2044,Z2044⟩,⟨Z2780,Z6701,Z2780,Z2780⟩⟩,⟨⟨Z580,Z3799,Z580,Z580⟩,⟨Z1411,Z5294,Z1411,Z1411⟩,⟨Z2236,Z6216,Z2236,Z2236⟩,⟨(R Z2891 u128 128),Z7029,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3202,Z7341,(R u65 Z64 65)⟩,⟨Z926,(R (R Z4804 u8 8) u72 72),Z926,Z926⟩,⟨(R u93 Z1592 93),Z5571,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2395 45),Z6444,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z291,Z3427,Z7513,Z291⟩,⟨Z1155,Z4928,Z1155,Z1155⟩,⟨(R (R Z1920 u97 97) u103 103),Z5954,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u49 Z2589 49),Z6586,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z510,Z3635,Z7720,Z510⟩,⟨Z1322,Z5103,Z1322,Z1322⟩,⟨Z2136,Z6096,Z2136,Z2136⟩,⟨Z2817,(R Z6786 u80 80),Z2817,Z2817⟩⟩,⟨⟨Z607,Z3881,Z607,Z607⟩,⟨Z1451,(R (R Z5340 u20 20) u84 84),Z1451,Z1451⟩,⟨(R u60 Z2261 60),Z6270,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z2962 60),Z7087,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3263,Z7395,(R u1 Z101 1)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z4826 u8 8) u72 72),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5649,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2457,Z6480,Z2457,Z2457⟩⟩,⟨⟨(R Z347 u72 72),Z3471,Z7540,(R Z347 u72 72)⟩,⟨Z1186,(R (R Z4951 u20 20) u84 84),Z1186,Z1186⟩,⟨Z1960,Z5988,Z1960,Z1960⟩,⟨(R u100 Z2660 100),Z6622,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z541,Z3690,Z7800,Z541⟩,⟨Z1355,Z5158,Z1355,Z1355⟩,⟨Z2175,Z6140,Z2175,Z2175⟩,⟨Z2844,Z6861,Z2844,Z2844⟩⟩,⟨⟨Z685,(R (R Z4744 u8 8) u72 72),Z685,Z685⟩,⟨(R u93 Z1487 93),(R (R Z5386 u20 20) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2302 45),(R Z6318 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3009 60),Z7154,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R u64 (R u60 Z3281 60) 64),(R Z7429 u80 80),(R (R Z162 u8 8) u20 20)⟩,⟨Z1102,(R (R Z4852 u8 8) u72 72),Z1102,Z1102⟩,⟨(R (R Z1789 u33 33) u36 36),Z5737,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u113 Z2515 113),Z6512,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3538,Z7612,(R u65 Z446 65)⟩,⟨Z1210,Z5000,Z1210,Z1210⟩,⟨(R u39 Z1982 39),Z6020,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2754,Z6662,Z2754,Z2754⟩⟩,⟨⟨Z562,Z3737,Z7846,Z562⟩,⟨Z1390,Z5224,Z1390,Z1390⟩,⟨Z2198,Z6184,Z2198,Z2198⟩,⟨(R u64 Z2860 64),(R Z6944 u80 80),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z733,(R (R Z4764 u8 8) u72 72),Z733,Z733⟩,⟨(R u29 Z1503 29),Z5439,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2324 109),Z6365,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 Z3054 60),(R Z7200 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u45 (R u29 Z3115 29) 45),(R Z7296 u80 80),Z35⟩,⟨Z789,(R (R (R (R Z4788 u8 8) u20 20) u72 72) u84 84),Z789,Z789⟩,⟨(R u29 Z1564 29),Z5526,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2361 109),Z6420,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z247,Z3359,(R Z7477 u80 80),Z247⟩,⟨Z1138,(R (R Z4900 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u100 Z1862 100),Z5845,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2556 113),Z6558,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z496,Z3586,Z7680,Z496⟩,⟨(R u29 Z1266 29),(R (R Z5057 u20 20) u84 84),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2070,Z6072,Z2070,Z2070⟩,⟨Z2784,(R Z6749 u80 80),Z2784,Z2784⟩⟩,⟨⟨Z584,Z3820,Z584,Z584⟩,⟨Z1416,(R (R Z5316 u20 20) u84 84),Z1416,Z1416⟩,⟨Z2240,Z6223,Z2240,Z2240⟩,⟨(R u49 Z2902 49),Z7054,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3208 u128 128),Z7349,(R u65 Z68 65)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z4811 u8 8) u72 72),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1604,Z5580,Z1604,Z1604⟩,⟨(R u109 Z2409 109),Z6456,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3451,Z7523,(R Z295 u72 72)⟩,⟨Z1166,Z4933,Z1166,Z1166⟩,⟨Z1931,Z5962,Z1931,Z1931⟩,⟨(R u113 Z2603 113),Z6594,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z519,Z3642,Z7728,Z519⟩,⟨Z1335,Z5113,Z1335,Z1335⟩,⟨Z2146,(R Z6111 u80 80),Z2146,Z2146⟩,⟨Z2828,Z6798,Z2828,Z2828⟩⟩,⟨⟨(R Z616 u80 80),Z3885,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5354 u20 20) u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2272,Z6284,Z2272,Z2272⟩,⟨Z2989,Z7091,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 Z3268 64),(R Z7409 u80 80),(R u65 Z115 65)⟩,⟨Z1042,(R (R Z4833 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1729,Z5659,Z1729,Z1729⟩,⟨(R (R Z2484 u80 80) u128 128),Z6488,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3491,Z7544,(R (R Z351 u72 72) u103 103)⟩,⟨Z1192,Z4967,Z1192,Z1192⟩,⟨Z1966,Z5996,Z1966,Z1966⟩,⟨(R u49 Z2682 49),Z6634,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z546,Z3710,Z7819,Z546⟩,⟨Z1359,Z5188,Z1359,Z1359⟩,⟨Z2180,Z6150,Z2180,Z2180⟩,⟨(R u64 Z2848 64),Z6876,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z694,(R (R Z4749 u8 8) u72 72),Z694,Z694⟩,⟨(R u93 Z1491 93),(R (R Z5399 u20 20) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2308 45),(R Z6330 u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3037,Z7168,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),(R u64 Z3288 64),(R Z7439 u80 80),(R (R (R Z166 u8 8) u20 20) u36 36)⟩,⟨Z1111,(R (R Z4858 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u100 Z1846 100),Z5745,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2524 49),Z6520,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z460,Z3543,Z7628,Z460⟩,⟨(R (R Z1224 u8 8) u20 20),Z5006,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u39 Z1987 39),Z6034,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2762,Z6674,Z2762,Z2762⟩⟩,⟨⟨Z566,Z3756,Z566,Z566⟩,⟨Z1394,Z5245,Z1394,Z1394⟩,⟨Z2209,Z6192,Z2209,Z2209⟩,⟨Z2870,Z6975,Z2870,Z2870⟩⟩,⟨⟨Z747,(R (R Z4769 u8 8) u72 72),Z747,Z747⟩,⟨(R u29 Z1509 29),Z5463,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2329,Z6370,Z2329,Z2329⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7241,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 (R u60 Z3063 60) 64),Z7263,(R u1 Z8 1)⟩,⟨(R Z771 u80 80),(R (R Z4775 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1530 93),Z5495,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2334 45),Z6386,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z194,Z3328,(R Z7448 u80 80),Z194⟩,⟨Z1122,(R (R Z4875 u8 8) u72 72),Z1122,Z1122⟩,⟨(R u100 Z1851 100),Z5798,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2529 49),Z6536,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z478,Z3563,Z7641,Z478⟩,⟨Z1236,Z5036,Z1236,Z1236⟩,⟨(R u39 Z1995 39),Z6050,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨Z2771,Z6682,Z2771,Z2771⟩⟩,⟨⟨Z572,Z3763,Z572,Z572⟩,⟨Z1402,Z5257,Z1402,Z1402⟩,⟨Z2220,Z6202,Z2220,Z2220⟩,⟨Z2879,Z6987,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u109 (R u93 Z3147 93) 109),(R Z7303 u80 80),(R u1 Z41 1)⟩,⟨(R Z799 u8 8),(R (R (R (R Z4795 u8 8) u20 20) u72 72) u84 84),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u29 Z1569 29),Z5538,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2382,Z6430,Z2382,Z2382⟩⟩,⟨⟨(R Z268 u8 8),Z3382,Z7492,(R Z268 u8 8)⟩,⟨Z1144,Z4912,Z1144,Z1144⟩,⟨(R u100 Z1867 100),Z5871,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u49 Z2576 49),Z6572,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z502,Z3596,Z7706,Z502⟩,⟨(R u93 Z1293 93),(R (R Z5073 u20 20) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2090 45),Z6082,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u39 Z2795 39),(R Z6764 u80 80),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z594,Z3854,Z594,Z594⟩,⟨Z1425,(R (R Z5328 u20 20) u84 84),Z1425,Z1425⟩,⟨Z2246,Z6244,Z2246,Z2246⟩,⟨(R u113 Z2934 113),(R Z7071 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z88,Z3254,Z7373,Z88⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z4817 u8 8) u72 72),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u64 Z1626 64),Z5604,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u109 Z2424 109),Z6466,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z300,Z3458,Z7532,Z300⟩,⟨Z1178,(R (R Z4941 u20 20) u84 84),Z1178,Z1178⟩,⟨Z1940,(R Z5972 u80 80),Z1940,Z1940⟩,⟨(R u113 Z2614 113),Z6608,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z531,Z3651,Z7770,Z531⟩,⟨Z1345,Z5137,Z1345,Z1345⟩,⟨Z2154,Z6122,Z2154,Z2154⟩,⟨(R Z2837 u103 103),Z6832,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R (R Z4735 u8 8) u20 20) u72 72) u84 84),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1472 29),(R (R Z5366 u20 20) u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2281,(R Z6300 u80 80),Z2281,Z2281⟩,⟨(R Z2995 u124 124),Z7114,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 Z3274 64),(R Z7419 u80 80),(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),(R (R Z4840 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1749 100),Z5720,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2491 49),Z6501,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3501,Z7550,(R u1 Z415 1)⟩,⟨Z1197,Z4975,Z1197,Z1197⟩,⟨Z1972,Z6006,Z1972,Z1972⟩,⟨(R u113 Z2720 113),Z6644,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z554,Z3719,Z7828,Z554⟩,⟨Z1369,(R (R Z5199 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2185,Z6158,Z2185,Z2185⟩,⟨Z2853,Z6912,Z2853,Z2853⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4754 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5407 u20 20) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2316 109),(R Z6342 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3046 u124 124),Z7183,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u60 Z3067 60),Z7280,(R u65 Z19 65)⟩,⟨Z776,(R (R Z4780 u8 8) u72 72),Z776,Z776⟩,⟨(R u93 Z1534 93),Z5510,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2338 45),Z6404,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z218,Z3339,(R Z7463 u80 80),Z218⟩,⟨Z1128,(R (R Z4888 u8 8) u72 72),Z1128,Z1128⟩,⟨(R u100 Z1855 100),Z5809,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2549 113),Z6544,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z483,Z3569,Z7669,Z483⟩,⟨(R (R Z1250 u72 72) u84 84),Z5043,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u39 Z2032 39),Z6058,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2776,Z6692,Z2776,Z2776⟩⟩,⟨⟨Z577,Z3793,Z577,Z577⟩,⟨Z1408,Z5266,Z1408,Z1408⟩,⟨Z2225,Z6210,Z2225,Z2225⟩,⟨(R Z2888 u128 128),Z7019,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 Z3169 64),Z7324,(R u1 Z45 1)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R Z4800 u8 8) u72 72),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u93 Z1583 93),Z5555,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2386 45),Z6438,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z281,Z3413,Z7503,Z281⟩,⟨Z1148,Z4923,Z1148,Z1148⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5939,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2586 49),Z6580,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z507,Z3620,Z7715,Z507⟩,⟨Z1315,(R (R Z5087 u20 20) u84 84),Z1315,Z1315⟩,⟨(R u109 Z2121 109),Z6090,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u39 Z2807 39),Z6775,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z601,Z3875,Z601,Z601⟩,⟨(R Z1434 u20 20),(R (R Z5336 u20 20) u84 84),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u60 Z2254 60),Z6260,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z2949 60),Z7084,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3259 u128 128),Z7386,(R u1 Z92 1)⟩,⟨(R Z962 u17 17),(R (R Z4822 u8 8) u72 72),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1653 u80 80),Z5633,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2453,Z6474,Z2453,Z2453⟩⟩,⟨⟨(R Z321 u8 8),Z3464,Z7536,(R Z321 u8 8)⟩,⟨Z1182,(R (R Z4947 u20 20) u84 84),Z1182,Z1182⟩,⟨Z1954,Z5982,Z1954,Z1954⟩,⟨Z2626,Z6616,Z2626,Z2626⟩⟩,⟨⟨Z537,Z3683,Z7792,Z537⟩,⟨Z1350,Z5144,Z1350,Z1350⟩,⟨Z2159,Z6134,Z2159,Z2159⟩,⟨Z2841,Z6840,Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4739 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1484 93),(R (R Z5383 u20 20) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2297 45),(R Z6312 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3000 60),Z7146,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u64 Z3278 64),(R Z7426 u80 80),(R u65 Z130 65)⟩,⟨Z1095,(R (R Z4847 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u100 Z1754 100),Z5732,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2508 113),Z6506,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3527,Z7571,(R u65 Z434 65)⟩,⟨Z1201,Z4980,Z1201,Z1201⟩,⟨Z1976,Z6014,Z1976,Z1976⟩,⟨Z2748,Z6656,Z2748,Z2748⟩⟩,⟨⟨Z559,Z3729,Z7838,Z559⟩,⟨Z1383,Z5211,Z1383,Z1383⟩,⟨Z2189,(R Z6174 u80 80),Z2189,Z2189⟩,⟨(R u64 Z2857 64),(R Z6936 u80 80),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z722,(R (R Z4759 u8 8) u72 72),Z722,Z722⟩,⟨Z1500,(R (R Z5417 u20 20) u84 84),Z1500,Z1500⟩,⟨(R u109 Z2320 109),Z6354,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3050 u124 124),(R Z7197 u80 80),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 (R u60 Z3071 60) 64),Z7290,(R u65 Z25 65)⟩,⟨Z783,(R (R (R (R Z4785 u8 8) u20 20) u72 72) u84 84),Z783,Z783⟩,⟨Z1553,Z5521,Z1553,Z1553⟩,⟨(R u109 Z2358 109),Z6414,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3353,(R Z7470 u80 80),(R u65 Z232 65)⟩,⟨Z1134,(R (R Z4896 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u100 Z1859 100),Z5816,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2553 113),Z6552,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z489,Z3575,Z7674,Z489⟩,⟨Z1254,Z5052,Z1254,Z1254⟩,⟨(R (R Z2056 u8 8) u36 36),Z6066,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨Z2781,Z6702,Z2781,Z2781⟩⟩,⟨⟨Z581,Z3800,Z581,Z581⟩,⟨Z1412,Z5299,Z1412,Z1412⟩,⟨Z2237,Z6218,Z2237,Z2237⟩,⟨(R Z2892 u128 128),Z7039,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3205 u128 128),Z7343,(R u65 Z65 65)⟩,⟨Z927,(R (R Z4806 u8 8) u72 72),Z927,Z927⟩,⟨(R u93 Z1593 93),Z5572,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6450,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z292,Z3432,Z7514,Z292⟩,⟨Z1158,Z4930,Z1158,Z1158⟩,⟨Z1924,Z5956,Z1924,Z1924⟩,⟨(R u49 Z2590 49),Z6588,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z511,Z3637,Z7721,Z511⟩,⟨Z1323,Z5104,Z1323,Z1323⟩,⟨Z2138,Z6102,Z2138,Z2138⟩,⟨Z2818,(R Z6788 u80 80),Z2818,Z2818⟩⟩,⟨⟨Z611,Z3882,Z611,Z611⟩,⟨(R Z1460 u84 84),(R (R Z5341 u20 20) u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R Z2264 u36 36),Z6272,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z2965,Z7088,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u64 (R u60 Z3265 60) 64),(R Z7402 u80 80),(R u1 Z102 1)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z4827 u8 8) u72 72),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5652,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2466,Z6482,Z2466,Z2466⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3475,Z7541,(R (R Z348 u72 72) u103 103)⟩,⟨Z1187,Z4955,Z1187,Z1187⟩,⟨Z1961,Z5990,Z1961,Z1961⟩,⟨(R u100 Z2666 100),Z6624,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z543,Z3691,Z7804,Z543⟩,⟨Z1356,Z5172,Z1356,Z1356⟩,⟨Z2176,Z6142,Z2176,Z2176⟩,⟨(R u64 Z2845 64),Z6865,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z686,(R (R Z4745 u8 8) u72 72),Z686,Z686⟩,⟨(R u93 Z1488 93),(R (R Z5388 u20 20) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2303 45),(R Z6322 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3012,Z7159,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R u64 (R u60 Z3282 60) 64),(R Z7430 u80 80),(R (R Z163 u8 8) u36 36)⟩,⟨Z1106,(R (R Z4854 u8 8) u72 72),Z1106,Z1106⟩,⟨(R u100 Z1800 100),Z5739,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6514,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3539,Z7614,(R u65 Z447 65)⟩,⟨Z1216,Z5001,Z1216,Z1216⟩,⟨(R u39 Z1983 39),Z6022,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2757,Z6664,Z2757,Z2757⟩⟩,⟨⟨Z563,Z3738,Z7849,Z563⟩,⟨Z1391,Z5233,Z1391,Z1391⟩,⟨Z2199,Z6186,Z2199,Z2199⟩,⟨Z2863,Z6950,Z2863,Z2863⟩⟩,⟨⟨Z741,(R (R Z4766 u8 8) u72 72),Z741,Z741⟩,⟨(R u29 Z1505 29),Z5443,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),Z6366,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3055 60),Z7206,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u45 (R u29 Z3121 29) 45),(R Z7298 u80 80),(R u1 Z36 1)⟩,⟨Z790,(R (R (R (R Z4790 u8 8) u20 20) u72 72) u84 84),Z790,Z790⟩,⟨(R u29 Z1565 29),Z5531,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2362 109),Z6422,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z255,Z3366,(R Z7481 u80 80),Z255⟩,⟨Z1139,(R (R Z4903 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u100 Z1863 100),Z5852,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2557 113),Z6560,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z497,Z3589,Z7683,Z497⟩,⟨(R u93 Z1281 93),Z5059,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u100 Z2073 100),Z6074,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2785,Z6753,Z2785,Z2785⟩⟩,⟨⟨Z585,Z3823,Z585,Z585⟩,⟨(R u60 Z1417 60),(R (R Z5318 u20 20) u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2241,Z6224,Z2241,Z2241⟩,⟨(R u113 Z2921 113),Z7061,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3209,Z7350,(R u65 Z69 65)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z4812 u8 8) u72 72),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1606,Z5582,Z1606,Z1606⟩,⟨(R u109 Z2411 109),Z6458,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3452,Z7524,(R Z296 u72 72)⟩,⟨Z1167,Z4935,Z1167,Z1167⟩,⟨Z1935,Z5964,Z1935,Z1935⟩,⟨(R u113 Z2604 113),Z6596,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z522,Z3644,Z7730,Z522⟩,⟨Z1336,Z5116,Z1336,Z1336⟩,⟨Z2147,(R Z6112 u80 80),Z2147,Z2147⟩,⟨Z2831,Z6810,Z2831,Z2831⟩⟩,⟨⟨(R Z617 u80 80),Z3886,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5357 u20 20) u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u100 Z2273 100),Z6286,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z2990,Z7092,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u64 (R u60 Z3269 60) 64),(R Z7411 u80 80),(R u65 Z116 65)⟩,⟨(R u29 Z1044 29),(R (R Z4834 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1733 u33 33) u36 36),Z5662,(R (R Z1733 u33 33) u36 36),(R (R Z1733 u33 33) u36 36)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6494,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R Z352 u103 103),Z3495,Z7546,(R Z352 u103 103)⟩,⟨Z1193,Z4968,Z1193,Z1193⟩,⟨Z1967,Z5998,Z1967,Z1967⟩,⟨(R u113 Z2708 113),Z6636,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z547,Z3713,Z7820,Z547⟩,⟨Z1360,Z5189,Z1360,Z1360⟩,⟨Z2181,Z6152,Z2181,Z2181⟩,⟨(R u64 Z2849 64),Z6879,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z695,(R (R Z4750 u8 8) u72 72),Z695,Z695⟩,⟨(R u93 Z1492 93),(R (R Z5401 u20 20) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2312 45),(R Z6334 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3038,Z7170,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u20 20) u36 36),Z3317,(R Z7440 u80 80),(R (R (R Z167 u8 8) u20 20) u36 36)⟩,⟨Z1112,(R (R Z4869 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u100 Z1847 100),Z5748,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2525 49),Z6524,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z466,Z3545,Z7636,Z466⟩,⟨(R (R Z1226 u8 8) u20 20),Z5008,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u39 Z1989 39),Z6036,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2764,Z6676,Z2764,Z2764⟩⟩,⟨⟨Z567,Z3758,Z567,Z567⟩,⟨Z1395,Z5247,Z1395,Z1395⟩,⟨Z2212,Z6194,Z2212,Z2212⟩,⟨Z2872,Z6982,Z2872,Z2872⟩⟩,⟨⟨Z748,(R (R Z4770 u8 8) u72 72),Z748,Z748⟩,⟨(R u29 Z1510 29),Z5474,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2330 45),Z6372,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7243,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44087 ok44087)
