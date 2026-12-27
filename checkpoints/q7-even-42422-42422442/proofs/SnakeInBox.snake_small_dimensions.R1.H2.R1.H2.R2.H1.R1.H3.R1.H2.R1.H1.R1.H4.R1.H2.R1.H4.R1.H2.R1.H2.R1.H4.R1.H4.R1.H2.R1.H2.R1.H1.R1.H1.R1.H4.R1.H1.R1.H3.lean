import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s23976 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98966515908636) (lf 57349) (lf 57349)) (node (lf 6509830175) (lf 1153055653616320539) (lf 6509830175) (lf 6509830175)) (node (lf 14295916691) (lf 7969822192339821985828) (lf 14295916691) (lf 14295916691)) (lf 13724904574675183108148)) (node (node (lf 110511187370117) (lf 109963377180726) (lf 110511187370117) (lf 110511187370117)) (node (lf 134702591025317) (lf 8560172030501967134728) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307448473) (lf 9002902928456405270596) (lf 119311307448473) (lf 119311307448473)) (lf 17249067233)) (node (node (lf 83417800140907063963435012) (lf 1130493675550572552) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16980091037) (lf 7231862345302922264590) (lf 16980091037) (lf 16980091037)) (lf 70925010280529) (lf 3522875)) (node (node (lf 18143619768329) (lf 1130531060825522212) (lf 18143619768329) (lf 18143619768329)) (node (lf 128106595147973) (lf 9076680872263355498518) (lf 128106595147973) (lf 128106595147973)) (lf 15638257863) (lf 3195253))) (node (node (node (lf 4630585349) (lf 117658213859356) (lf 4630585349) (lf 4630585349)) (node (lf 12215181446) (lf 7231790284410349322248) (lf 12215181446) (lf 12215181446)) (node (lf 121510330671253) (lf 8781541981979301953572) (lf 121510330671253) (lf 121510330671253)) (lf 13798732086116386390102)) (node (node (lf 9887797112474035109892) (lf 117661166649416) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 101717107957927) (lf 8707908112678497615880) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827037) (lf 9076843028238220197958) (lf 1827037) (lf 1827037)) (lf 3547567)) (node (node (lf 117110136348821) (lf 738667312957390860) (lf 117110136348821) (lf 117110136348821)) (node (lf 11953868503918762827780) (lf 738671705165398036) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 1153045214564942040) (lf 3227975)) (node (node (lf 84628054252200188107210772) (lf 1130522266074546232) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 7969930299079227113608) (lf 882806686598234144) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906726059) (lf 3441021))) (node (node (node (lf 13221798021) (lf 7822338308443889827870) (lf 13221798021) (lf 13221798021)) (node (lf 7315169293) (lf 936823494652723208) (lf 7315169293) (lf 7315169293)) (node (lf 135804250415303) (lf 8707908128071660404772) (lf 135804250415303) (lf 135804250415303)) (lf 1040507)) (node (node (lf 9597722761) (lf 9371900864724097204300) (lf 9597722761) (lf 9597722761)) (node (lf 1515577) (lf 6125057699778824273932) (lf 1515577) (lf 1515577)) (lf 6241820749) (lf 3326229)) (node (node (lf 47832447049751) (lf 1130531059349127182) (lf 47832447049751) (lf 47832447049751)) (node (lf 1468220762355195910) (lf 8707691946493453205524) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 133056612319460) (lf 3178841)) (node (node (lf 972878684850651272) (lf 1130522267014070342) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 130305886871749) (lf 936857579513495584) (lf 130305886871749) (lf 130305886871749)) (lf 8523735147) (lf 98966247473176))) (node (node (node (lf 13355786375) (lf 100067638165556) (lf 13355786375) (lf 13355786375)) (node (lf 16308953267) (lf 7969741112153366380552) (lf 16308953267) (lf 16308953267)) (node (lf 53332287332377) (lf 7674728341350577111096) (lf 53332287332377) (lf 53332287332377)) (lf 70927023792239)) (node (node (lf 12013707411) (lf 2064508) (lf 12013707411) (lf 12013707411)) (node (lf 172631513251866) (lf 9076626823570268815372) (lf 172631513251866) (lf 172631513251866)) (lf 6510338135) (lf 3178785)) (node (node (lf 118208171532435) (lf 138001997414432) (lf 118208171532435) (lf 118208171532435)) (node (lf 57729796874311) (lf 1062931982679539734) (lf 57729796874311) (lf 57729796874311)) (lf 15906676901) (lf 3260771)) (node (node (lf 990895282651873420) (lf 1130534362850115672) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1513262256791060552) (lf 1108016358136594464) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 1908945) (lf 138548666662936)))) (node (node (node (node (lf 1161938600137375748) (lf 8265042150715703230492) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 6509830169) (lf 5534653800828964536328) (lf 6509830169) (lf 6509830169)) (node (lf 48933972369477) (lf 9076626836764408348708) (lf 48933972369477) (lf 48933972369477)) (lf 139104664461525)) (node (node (lf 5033287691) (lf 9298077847537477845046) (lf 5033287691) (lf 5033287691)) (node (lf 134702322458773) (lf 7969885227341442498568) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008925627905638552) (lf 9002947964452679057476) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3187075)) (node (node (lf 99516071190675) (lf 1130512367248523272) (lf 99516071190675) (lf 99516071190675)) (node (lf 17114325151) (lf 8560027918612425900046) (lf 17114325151) (lf 17114325151)) (lf 106390194929471084095537232) (lf 3440961)) (node (node (lf 48929945346057) (lf 1130512369261789222) (lf 48929945346057) (lf 48929945346057)) (node (lf 114912455614601) (lf 882795691481792544) (lf 114912455614601) (lf 114912455614601)) (lf 16040911015) (lf 3162487))) (node (node (node (lf 4630683653) (lf 9372080982320913285148) (lf 4630683653) (lf 4630683653)) (node (lf 126456052375686) (lf 8559955857719852957704) (lf 126456052375686) (lf 126456052375686)) (node (lf 9003002018649834406036) (lf 7969930278730879074340) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140204310421719)) (node (node (lf 10537246853) (lf 7896161336625625464904) (lf 10537246853) (lf 10537246853)) (node (lf 135802102669479) (lf 6051171644292049518604) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827027) (lf 9076843033735778336848) (lf 1827027) (lf 1827027)) (lf 3178765)) (node (node (lf 7822230220957885309074) (lf 1130517865075179532) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 117111747322053) (lf 1062930883167911956) (lf 117111747322053) (lf 117111747322053)) (lf 843877) (lf 3244363)) (node (node (lf 119307280507029) (lf 1130537659237564472) (lf 119307280507029) (lf 119307280507029)) (node (lf 1663051) (lf 1044936275599491104) (lf 1663051) (lf 1663051)) (lf 1941613) (lf 3359103))) (node (node (node (lf 1543577607) (lf 116558836432926) (lf 1543577607) (lf 1543577607)) (node (lf 164933992218636) (lf 1107960283042938888) (lf 164933992218636) (lf 164933992218636)) (node (lf 9076798002144061571270) (lf 9076861023945032040484) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056427)) (node (node (lf 14026924169) (lf 123158993305676) (lf 14026924169) (lf 14026924169)) (node (lf 466999) (lf 7674584201973245181964) (lf 466999) (lf 466999)) (lf 6241755165) (lf 3326231)) (node (node (lf 84023517546408279848181766) (lf 1130494775867523092) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 118210990497927) (lf 7674728321559367811092) (lf 118210990497927) (lf 118210990497927)) (lf 7047258181) (lf 3342681)) (node (node (lf 1302683) (lf 1130537660177088582) (lf 1302683) (lf 1302683)) (node (lf 8707854109071898132676) (lf 1153030364848504864) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17114718439) (lf 109961363914776))) (node (node (node (lf 11208417415) (lf 112162266251316) (lf 11208417415) (lf 11208417415)) (node (lf 64324987412517) (lf 9445480638052814864392) (lf 64324987412517) (lf 64324987412517)) (node (lf 103971162662587912732344344) (lf 7674737348549831868472) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 9445881521099734106334)) (node (node (lf 7748434236364146507923) (lf 138552693194836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548443) (lf 9445615748240659480588) (lf 1548443) (lf 1548443)) (lf 6376054815) (lf 3457325)) (node (node (lf 118209782210711) (lf 138004682096672) (lf 118209782210711) (lf 118209782210711)) (node (lf 57729259986953) (lf 6789140491931134230550) (lf 57729259986953) (lf 57729259986953)) (lf 1892455) (lf 3211625)) (node (node (lf 10551960966121102983190) (lf 1130534363923857512) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 15101206733) (lf 7231871364596804927524) (lf 15101206733) (lf 15101206733)) (lf 7986913395) (lf 123155503644696)))) (node (node (node (node (lf 1138823) (lf 9298077833243826683932) (lf 1138823) (lf 1138823)) (node (lf 3557072901) (lf 8559919828922833928200) (lf 3557072901) (lf 3557072901)) (node (lf 64327135043605) (lf 7969876235535350530084) (lf 64327135043605) (lf 64327135043605)) (lf 1135041812513980628)) (node (node (lf 11476787339) (lf 139650191573046) (lf 11476787339) (lf 11476787339)) (node (lf 9002839869819446395028) (lf 9445624753240890982408) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778333) (lf 9076843027138708570180) (lf 778333) (lf 778333)) (lf 3260675)) (node (node (lf 86321931657349) (lf 1130533257969762312) (lf 86321931657349) (lf 86321931657349)) (node (lf 21475885112) (lf 7674728318260832927758) (lf 21475885112) (lf 21475885112)) (lf 106390194929471083827036192) (lf 3547567)) (node (node (lf 48930482233365) (lf 1130533259983028262) (lf 48930482233365) (lf 48930482233365)) (node (lf 119311039013061) (lf 1044925280483049504) (lf 119311039013061) (lf 119311039013061)) (lf 1908841) (lf 3309943))) (node (node (node (lf 10000343173) (lf 8264952079822667284510) (lf 10000343173) (lf 10000343173)) (node (lf 3825524745) (lf 7969669054559328321544) (lf 3825524745) (lf 3825524745)) (node (lf 1761367) (lf 9002947946860493013028) (lf 1761367) (lf 1761367)) (lf 140204310192311)) (node (node (lf 918820095354028164) (lf 116561923440716) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 105015642742935) (lf 6051207673089068548108) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056403) (lf 9076870070726705397868) (lf 2056403) (lf 2056403)) (lf 3326221)) (node (node (lf 1237015) (lf 1130533258238197772) (lf 1237015) (lf 1237015)) (node (lf 117111747289221) (lf 7231862348601457147924) (lf 117111747289221) (lf 117111747289221)) (lf 942187) (lf 3211601)) (node (node (lf 101715094446217) (lf 1130522266879852612) (lf 101715094446217) (lf 101715094446217)) (node (lf 128656552321162) (lf 1153022668266995744) (lf 128656552321162) (lf 128656552321162)) (lf 13429788191944845590604) (lf 3539327))) (node (node (node (lf 2617368583) (lf 116558836432926) (lf 2617368583) (lf 2617368583)) (node (lf 1466419) (lf 7674584199774221926408) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 9445561719338782097446) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14020102025499227553884)) (node (node (lf 1712269) (lf 1736788) (lf 1712269) (lf 1712269)) (node (lf 3825639449) (lf 8781388846397831544844) (lf 3825639449) (lf 3825639449)) (lf 16980386013) (lf 3391773)) (node (node (lf 118207768879251) (lf 1130517865612050452) (lf 118207768879251) (lf 118207768879251)) (node (lf 1035945575462789254) (lf 8560226080294565445652) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7852564549) (lf 3375457)) (node (node (lf 18143888187405) (lf 1130531063778312272) (lf 18143888187405) (lf 18143888187405)) (node (lf 8707854107422429315212) (lf 1107999865461932064) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1958121) (lf 112160387203096))) (node (node (node (lf 1122313) (lf 1474612) (lf 1122313) (lf 1122313)) (node (lf 64324987297813) (lf 8560117987306438590472) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622509781) (lf 9076734934150581715000) (lf 123709622509781) (lf 123709622509781)) (lf 9408965512754617893054)) (node (node (lf 29139004465171) (lf 139652339056726) (lf 29139004465171) (lf 29139004465171)) (node (lf 2056383) (lf 9076861010750892507148) (lf 2056383) (lf 2056383)) (lf 15101321375) (lf 3375413)) (node (node (lf 7896026202252887867526) (lf 1130494776941264932) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 57730333745221) (lf 7969732112650693017622) (lf 57730333745221) (lf 57730333745221)) (lf 7047274535) (lf 3195245)) (node (node (lf 999903581552459926) (lf 1130534364192292972) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15101206729) (lf 8560036937906308562980) (lf 15101206729) (lf 15101206729)) (lf 16443662515) (lf 6641539521041959993372)))) (node (node (node (node (lf 1089541) (lf 138548935098396) (lf 1089541) (lf 1089541)) (node (lf 15302172804) (lf 666607513789169672) (lf 15302172804) (lf 15302172804)) (node (lf 117112149942421) (lf 7674737337554715590692) (lf 117112149942421) (lf 117112149942421)) (lf 1135041811574325428)) (node (node (lf 1946263563) (lf 112163608428616) (lf 1946263563) (lf 1946263563)) (node (lf 31339772698647) (lf 9002947931467330224136) (lf 31339772698647) (lf 31339772698647)) (node (lf 778315) (lf 9002947965552190685254) (lf 778315) (lf 778315)) (lf 3350935)) (node (node (lf 117108257235077) (lf 1153059502443986952) (lf 117108257235077) (lf 117108257235077)) (node (lf 1613893) (lf 6789077440436839301140) (lf 1613893) (lf 1613893)) (lf 141302345474265) (lf 3260741)) (node (node (lf 31338296188937) (lf 1153059504457252902) (lf 31338296188937) (lf 31338296188937)) (node (lf 128106595131529) (lf 1153011673150554144) (lf 128106595131529) (lf 128106595131529)) (lf 128108541542600) (lf 3219847))) (node (node (node (lf 11074117765) (lf 100066161770526) (lf 11074117765) (lf 11074117765)) (node (lf 7046897701) (lf 747672307484590088) (lf 7046897701) (lf 7046897701)) (node (lf 65426915254295) (lf 8707836070477622345764) (lf 65426915254295) (lf 65426915254295)) (lf 1144050111280234678)) (node (node (lf 1215988393071165446) (lf 7896161338824648720460) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 9076653869361651925142) (lf 891789696731185164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6510321749) (lf 3260687)) (node (node (lf 30238650343447) (lf 738675560569667598) (lf 30238650343447) (lf 30238650343447)) (node (lf 1026937276696404100) (lf 8560027921910960783380) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1990885) (lf 3424597)) (node (node (lf 828746454143238280) (lf 1130537660042870852) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 44535388872717) (lf 1044942872669356064) (lf 44535388872717) (lf 44535388872717)) (lf 15906676941) (lf 85772107743256))) (node (node (node (lf 4765048839) (lf 123155906297886) (lf 4765048839) (lf 4765048839)) (node (lf 12282405043) (lf 9002749773083725561864) (lf 12282405043) (lf 12282405043)) (node (lf 48934106603545) (lf 8707908129171172032550) (lf 48934106603545) (lf 48934106603545)) (lf 9445872513900345000124)) (node (node (lf 1543675923) (lf 1753174) (lf 1543675923) (lf 1543675923)) (node (lf 101717040857240) (lf 9076545758776975998988) (lf 101717040857240) (lf 101717040857240)) (lf 14832803997) (lf 3522845)) (node (node (lf 100615582834823) (lf 1130531059885998102) (lf 100615582834823) (lf 100615582834823)) (node (lf 48933166964805) (lf 891795194289324054) (lf 48933166964805) (lf 48933166964805)) (lf 15638241477) (lf 3539297)) (node (node (lf 10478164980977407000588) (lf 1130538760359821392) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1513262256791060552) (lf 1153040260453302304) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 1941737) (lf 116558433779736))) (node (node (node (lf 10268778631) (lf 117659824472116) (lf 10268778631) (lf 10268778631)) (node (lf 103916265447589) (lf 9445561702846107680776) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709622509721) (lf 9445777902016500924472) (lf 123709622509721) (lf 123709622509721)) (lf 8658083937)) (node (node (lf 46732801155093) (lf 1130480481410842632) (lf 46732801155093) (lf 46732801155093)) (node (lf 2056347) (lf 738668406630514702) (lf 2056347) (lf 2056347)) (lf 1144037465621446814) (lf 3359031)) (node (node (lf 18143619768341) (lf 1130512369127571492) (lf 18143619768341) (lf 18143619768341)) (node (lf 48933703852041) (lf 7231871356900223533078) (lf 48933703852041) (lf 48933703852041)) (lf 7986798663) (lf 3285391)) (node (node (lf 2214846493) (lf 1153059509154873452) (lf 2214846493) (lf 2214846493)) (node (lf 5839167571) (lf 9445480653445977653284) (lf 5839167571) (lf 5839167571)) (lf 2007157) (lf 86871887822876))))) (node (node (node (node (node (lf 90117) (lf 100066027552796) (lf 90117) (lf 90117)) (node (lf 2214830105) (lf 1153059509691744372) (lf 2214830105) (lf 2214830105)) (node (lf 14430134419) (lf 8560118002699601379364) (lf 14430134419) (lf 14430134419)) (lf 13724936101521842143284)) (node (node (lf 13490135177) (lf 7822338321638029361206) (lf 13490135177) (lf 13490135177)) (node (lf 134702591025301) (lf 9002893888271801679880) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622395033) (lf 9445624786226239815748) (lf 123709622395033) (lf 123709622395033)) (lf 17249050849)) (node (node (lf 83418980732527781374738436) (lf 1130494775062216712) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 138551150149788) (lf 7305649321597894688782) (lf 138551150149788) (lf 138551150149788)) (lf 53332287299617) (lf 3350935)) (node (node (lf 31338296188951) (lf 1153059504323035172) (lf 31338296188951) (lf 31338296188951)) (node (lf 110514274869385) (lf 9076861016248450646038) (lf 110514274869385) (lf 110514274869385)) (lf 15638257831) (lf 3228021))) (node (node (node (lf 1409392645) (lf 123155772080156) (lf 1409392645) (lf 1409392645)) (node (lf 15436529831) (lf 7305577260705321746440) (lf 15436529831) (lf 15436529831)) (node (lf 134704470204565) (lf 9002902910864219226148) (lf 134704470204565) (lf 134704470204565)) (lf 13798732086116386258998)) (node (node (lf 10537246859) (lf 123158724870216) (lf 10537246859) (lf 10537246859)) (node (lf 105015777091751) (lf 9003056017858387312648) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810643) (lf 9076861042636729712710) (lf 1810643) (lf 1810643)) (lf 3178761)) (node (node (lf 117110136283269) (lf 1130494775330652172) (lf 117110136283269) (lf 117110136283269)) (node (lf 11953940561512800755716) (lf 828743699054985236) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1153045214564942032) (lf 3260743)) (node (node (lf 84628054252200188107194376) (lf 1130531062167699512) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8560226109437932765320) (lf 891813885987192864) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040943819) (lf 3473789))) (node (node (node (lf 7231862348606289805445) (lf 7896125284738862252062) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 20132954124) (lf 972852292208558088) (lf 20132954124) (lf 20132954124)) (node (lf 119311441649815) (lf 8781695104366632828964) (lf 119311441649815) (lf 119311441649815)) (lf 2072827)) (node (node (lf 1171597) (lf 8265105227498765598796) (lf 1171597) (lf 1171597)) (node (lf 3825655861) (lf 6789140486433576091660) (lf 3825655861) (lf 3825655861)) (lf 8389369941) (lf 3162391)) (node (node (lf 84022336846697872777953286) (lf 1130533258372415502) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1468229558448218118) (lf 9002839851673342902292) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 1876069) (lf 3211609)) (node (node (lf 237595) (lf 1130531063107223622) (lf 237595) (lf 237595)) (node (lf 130305886871693) (lf 972886377069330464) (lf 130305886871693) (lf 130305886871693)) (lf 8523735143) (lf 98966247473176))) (node (node (node (lf 10134610055) (lf 109963242962996) (lf 10134610055) (lf 10134610055)) (node (lf 1089971177462849682) (lf 8560036922513145774088) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 48933972287513) (lf 8707746009480191049784) (lf 48933972287513) (lf 48933972287513)) (lf 14093889002893577470046)) (node (node (lf 14161191059) (lf 2080894) (lf 14161191059) (lf 14161191059)) (node (lf 1564861) (lf 9445561705045130936332) (lf 1564861) (lf 1564861)) (lf 8523620447) (lf 3211553)) (node (node (lf 118209782145171) (lf 118755510911008) (lf 118209782145171) (lf 118209782145171)) (node (lf 44535120453641) (lf 1107967979624333334) (lf 44535120453641) (lf 44535120453641)) (lf 16443547845) (lf 3309923)) (node (node (lf 8117414155484147122316) (lf 1130537661385048152) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 123709085556937) (lf 1108019656671526944) (lf 123709085556937) (lf 123709085556937)) (lf 2105553) (lf 139648178307096)))) (node (node (node (node (lf 1106053) (lf 109961632350236) (lf 1106053) (lf 1106053)) (node (lf 10625756950164884652056) (lf 630578716770140168) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 64327403610181) (lf 9445561718239270469668) (lf 64327403610181) (lf 64327403610181)) (lf 139104664461493)) (node (node (lf 9597722763) (lf 116560447045686) (lf 9597722763) (lf 9597722763)) (node (lf 6936804533563976614036) (lf 8560181037701221892104) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 977398781112287384) (lf 9076734940747651481668) (lf 977398781112287384) (lf 977398781112287384)) (lf 3195139)) (node (node (lf 117108257235091) (lf 1130517864806744072) (lf 117108257235091) (lf 117108257235091)) (node (lf 139650796011678) (lf 8707601871202370748430) (lf 139650796011678) (lf 139650796011678)) (lf 106389051217826615441096736) (lf 3473729)) (node (node (lf 48932092846103) (lf 1130517866820010022) (lf 48932092846103) (lf 48932092846103)) (node (lf 128107668906183) (lf 891802890870751264) (lf 128107668906183) (lf 128107668906183)) (lf 16577781959) (lf 3211639))) (node (node (node (lf 4630814725) (lf 6715425577628246376478) (lf 4630814725) (lf 4630814725)) (node (lf 3825524773) (lf 8707529810309797806088) (lf 3825524773) (lf 3825524773)) (node (lf 9002984002601856041108) (lf 8560226089090658467876) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140204310421687)) (node (node (lf 13758472325) (lf 117661166649416) (lf 13758472325) (lf 13758472325)) (node (lf 135802102669463) (lf 5534689831825006821388) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827019) (lf 9076861048134287851600) (lf 1827019) (lf 1827019)) (lf 3195149)) (node (node (lf 7822230218758660702340) (lf 972862741059141644) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 125907840344261) (lf 1107966880112705556) (lf 125907840344261) (lf 125907840344261)) (lf 876645) (lf 3391821)) (node (node (lf 101715094462601) (lf 1153059505665212472) (lf 101715094462601) (lf 101715094462601)) (node (lf 1486246156249423882) (lf 1062950674377408544) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 7315742797) (lf 3383707))) (node (node (node (lf 2617319431) (lf 117658348077086) (lf 2617319431) (lf 2617319431)) (node (lf 7449403407) (lf 1152996279987732488) (lf 7449403407) (lf 7449403407)) (node (lf 8191327264458147414166) (lf 7674674288259443916838) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 70926889558125)) (node (node (lf 1712271) (lf 138552156323916) (lf 1712271) (lf 1712271)) (node (lf 3825655833) (lf 7969732107153134878732) (lf 3825655833) (lf 3825655833)) (lf 8389369885) (lf 3424537)) (node (node (lf 84023517546408279781031942) (lf 1130504671472320532) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 126458200129735) (lf 8560172037099036901396) (lf 126458200129735) (lf 126458200129735)) (lf 7047258149) (lf 3359067)) (node (node (lf 1269907) (lf 1130538759688732742) (lf 1269907) (lf 1269907)) (node (lf 8117504253868195217548) (lf 972891874627551264) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139654017663206) (lf 7822320290746845429784))) (node (node (node (lf 13355901063) (lf 9298077846437966217268) (lf 13355901063) (lf 13355901063)) (node (lf 31339638464533) (lf 7231952413996934955016) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691760790363645214744) (lf 9076689898154307928120) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 9445881521099734106302)) (node (node (lf 1220629) (lf 139652204838996) (lf 1220629) (lf 1220629)) (node (lf 2056381) (lf 7969930265536739541004) (lf 2056381) (lf 2056381)) (lf 8523603999) (lf 3359023)) (node (node (lf 118209782145159) (lf 135250333057056) (lf 118209782145159) (lf 118209782145159)) (node (lf 48933703852101) (lf 7231862349700968775702) (lf 48933703852101) (lf 48933703852101)) (lf 7449944167) (lf 3228009)) (node (node (lf 10551960966121102983182) (lf 1130537662458789992) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 15101206733) (lf 7305658340891777351716) (lf 15101206733) (lf 15101206733)) (lf 7986896947) (lf 138548666662936)))) (node (node (node (node (lf 1204359) (lf 116558702215196) (lf 1204359) (lf 1204359)) (node (lf 6778429477) (lf 9076428662987640897544) (lf 6778429477) (lf 6778429477)) (node (lf 102762974726248130400632900) (lf 8560172045895129923620) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1135041812513980596)) (node (node (lf 13624270987) (lf 116560447045686) (lf 13624270987) (lf 13624270987)) (node (lf 9002857884217955877012) (lf 7969930263337716285448) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761931) (lf 9076861041537218084932) (lf 761931) (lf 761931)) (lf 3293443)) (node (node (lf 99516339658901) (lf 1130534357481406472) (lf 99516339658901) (lf 99516339658901)) (node (lf 175930450837536) (lf 9076861011850404134926) (lf 175930450837536) (lf 175930450837536)) (lf 106390194929469984315408416) (lf 3178821)) (node (node (lf 31337759285257) (lf 1130534359494672422) (lf 31337759285257) (lf 31337759285257)) (node (lf 114912455598217) (lf 1062939679260966944) (lf 114912455598217) (lf 114912455598217)) (lf 1621353597059760200) (lf 3342711))) (node (node (node (lf 11074084997) (lf 98966650126366) (lf 11074084997) (lf 11074084997)) (node (lf 7046897703) (lf 8707538817509052563464) (lf 7046897703) (lf 7046897703)) (node (lf 52232775720983) (lf 9076734923155465437220) (lf 52232775720983) (lf 52232775720983)) (lf 135805189939383)) (node (node (lf 1171471) (lf 1671244) (lf 1171471) (lf 1171471)) (node (lf 135801968320663) (lf 738667307118886924) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056395) (lf 9076897092324469669996) (lf 2056395) (lf 2056395)) (lf 3162383)) (node (node (lf 17044108140563) (lf 1130534357749841932) (lf 17044108140563) (lf 17044108140563)) (node (lf 1026937276964864197) (lf 7305649324896429572116) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1594336947366314084) (lf 3244369)) (node (node (lf 119307280490633) (lf 1130531062973005892) (lf 119307280490633) (lf 119307280490633)) (node (lf 1679437) (lf 891820483057057824) (lf 1679437) (lf 1679437)) (lf 16980484331) (lf 5829873772398985314328))) (node (node (node (lf 4764852231) (lf 9298113863140357341214) (lf 4764852231) (lf 4764852231)) (node (lf 3691421747) (lf 7969732104954111623176) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 7674728331454972461094) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020088513050675347548)) (node (node (lf 1712265) (lf 138552693194836) (lf 1712265) (lf 1712265)) (node (lf 466969) (lf 9002749775282748817420) (lf 466969) (lf 466969)) (lf 15101304989) (lf 3440925)) (node (node (lf 87421443301511) (lf 1130522263658627092) (lf 87421443301511) (lf 87421443301511)) (node (lf 126458200121478) (lf 9076861015148939018260) (lf 126458200121478) (lf 126458200121478)) (lf 6778560549) (lf 3408225)) (node (node (lf 85837127537679366701088780) (lf 1130533262801600592) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8707854109071898083468) (lf 1153035862406725664) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2105583) (lf 8265060162915189489688))) (node (node (node (lf 1677795333) (lf 138550545711156) (lf 1677795333) (lf 1677795333)) (node (lf 11363716797751741530132) (lf 8707691939896383438856) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 119311441764553) (lf 9445669815625443835960) (lf 119311441764553) (lf 119311441764553)) (lf 2105473)) (node (node (lf 46731190509587) (lf 138553498501216) (lf 46731190509587) (lf 46731190509587)) (node (lf 1466539) (lf 9445795892225754628108) (lf 1466539) (lf 1466539)) (lf 17114587351) (lf 3391797)) (node (node (lf 7896026205551489900678) (lf 1130504672546062372) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 48933166948361) (lf 8560027923010472411158) (lf 48933166948361) (lf 48933166948361)) (lf 7986864231) (lf 3244397)) (node (node (lf 999903581552459918) (lf 1130537662727225452) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1712329) (lf 8707610890496253411364) (lf 1712329) (lf 1712329)) (lf 16577880275) (lf 7526983236581629083676)))) (node (node (node (node (lf 872488965) (lf 139648446742556) (lf 872488965) (lf 872488965)) (node (lf 125356406513796) (lf 6051198663690790535176) (lf 125356406513796) (lf 125356406513796)) (node (lf 134704738771141) (lf 7969885242734605287460) (lf 134704738771141) (lf 134704738771141)) (lf 2023543)) (node (node (lf 42333143932933) (lf 9298077857433082495048) (lf 42333143932933) (lf 42333143932933)) (node (lf 65424767508503) (lf 9076734907762302648328) (lf 65424767508503) (lf 65424767508503)) (node (lf 1007711) (lf 9076734941847163109446) (lf 1007711) (lf 1007711)) (lf 3416479)) (node (node (lf 117110136316053) (lf 1130481581190922252) (lf 117110136316053) (lf 117110136316053)) (node (lf 46734412161093) (lf 7969669061156398088212) (lf 46734412161093) (lf 46734412161093)) (lf 141302345474257) (lf 3293509)) (node (node (lf 48930482233353) (lf 1130511270958104632) (lf 48930482233353) (lf 48930482233353)) (node (lf 119311039013001) (lf 828753594659684384) (lf 119311039013001) (lf 119311039013001)) (lf 7449976939) (lf 3375485))) (node (node (node (lf 13221601413) (lf 109961766567966) (lf 13221601413) (lf 13221601413)) (node (lf 7046733833) (lf 828737101985218568) (lf 7046733833) (lf 7046733833)) (node (lf 65426781003799) (lf 8781623046772594769956) (lf 65426781003799) (lf 65426781003799)) (lf 1112522164304265398)) (node (node (lf 10671480971) (lf 8265096220299510841420) (lf 10671480971) (lf 10671480971)) (node (lf 9076626847213796245654) (lf 936825693675978764) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510321741) (lf 3326223)) (node (node (lf 47830836387863) (lf 1130494775464869902) (lf 47830836387863) (lf 47830836387863)) (node (lf 1026937276964839556) (lf 6789149498030877360148) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1925351) (lf 3539285)) (node (node (lf 972861642219094152) (lf 1130538759554515012) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 59928820162573) (lf 1062957271447273504) (lf 59928820162573) (lf 59928820162573)) (lf 16980484301) (lf 86871619387416))) (node (node (node (lf 9597689991) (lf 138549069316126) (lf 9597689991) (lf 9597689991)) (node (lf 12148170899) (lf 9445471630853560107016) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348809) (lf 9003056034351061729318) (lf 53332287348809) (lf 53332287348809)) (lf 9445872513899808129212)) (node (node (lf 3422724115) (lf 138552827412566) (lf 3422724115) (lf 3422724115)) (node (lf 101717040857240) (lf 7231952416195958210572) (lf 101717040857240) (lf 101717040857240)) (lf 16980353229) (lf 3359007)) (node (node (lf 118207768879239) (lf 1130533258909286422) (lf 118207768879239) (lf 118207768879239)) (node (lf 57729259987013) (lf 936831191234117654) (lf 57729259987013) (lf 57729259987013)) (lf 15638241445) (lf 3162467)) (node (node (lf 846763051944411276) (lf 1153059507275825232) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 184723389907016) (lf 1108013059601661984) (lf 184723389907016) (lf 184723389907016)) (lf 2105581) (lf 117657945423896))) (node (node (node (lf 13490004103) (lf 138550545711156) (lf 13490004103) (lf 13490004103)) (node (lf 103916265447573) (lf 7305793433487435923464) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441666201) (lf 9076861034940148318264) (lf 119311441666201) (lf 119311441666201)) (lf 8658067553)) (node (node (lf 29139004465157) (lf 1130481580922486792) (lf 29139004465157) (lf 29139004465157)) (node (lf 9224227824150015983770) (lf 1107963581577822222) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1843297) (lf 3424567)) (node (node (lf 13745439023113) (lf 936838892849070116) (lf 13745439023113) (lf 13745439023113)) (node (lf 57729796874249) (lf 8707610882799672016918) (lf 57729796874249) (lf 57729796874249)) (lf 6912794663) (lf 3309935)) (node (node (lf 53328528793629) (lf 1130537662861443182) (lf 53328528793629) (lf 53328528793629)) (node (lf 7718232147) (lf 7231952429390097743908) (lf 7718232147) (lf 7718232147)) (lf 68727329415253) (lf 9297870667660967264284))))) (node (node (node (node (node (lf 155653) (lf 100066027552796) (lf 155653) (lf 155653)) (node (lf 53328528777241) (lf 1153059509825962102) (lf 53328528777241) (lf 53328528777241)) (node (lf 1089988771796639890) (lf 8707691955289546227748) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 139104664576213)) (node (node (lf 900803497552822404) (lf 7896125297933001785398) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 134702859460773) (lf 9445615746041636225032) (lf 134702859460773) (lf 134702859460773)) (node (lf 1008925627905638600) (lf 7969930296323065118788) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 141304291885280)) (node (node (lf 83418980840614172431630340) (lf 1130504670667014152) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819292319) (lf 7674584203072756809742) (lf 12819292319) (lf 12819292319)) (lf 70925010280481) (lf 3375425)) (node (node (lf 48930482233367) (lf 1130504672680280102) (lf 48930482233367) (lf 48930482233367)) (node (lf 119311039013063) (lf 747687700647411744) (lf 119311039013063) (lf 119311039013063)) (lf 16577847527) (lf 3277173))) (node (node (node (lf 2483134469) (lf 138548935098396) (lf 2483134469) (lf 2483134469)) (node (lf 15436406918) (lf 7674512142180183867400) (lf 15436406918) (lf 15436406918)) (node (lf 9003002018649834406084) (lf 9076689887159191650340) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13798700558169410289718)) (node (node (lf 13758472331) (lf 1638472) (lf 13758472331) (lf 13758472331)) (node (lf 105015777091735) (lf 9445777875628221857800) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810635) (lf 8560262142076933308496) (lf 1810635) (lf 1810635)) (lf 3211529)) (node (node (lf 6641530511650192507012) (lf 1130511268005314572) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11953940565910847266820) (lf 972858889278324756) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1153045214564909264) (lf 3293511)) (node (node (lf 84122774184073) (lf 1130533261190987832) (lf 84122774184073) (lf 84122774184073)) (node (lf 8560262142083443769480) (lf 936849882931986464) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040943787) (lf 3506557))) (node (node (node (lf 1105927) (lf 112160789856286) (lf 1105927) (lf 1105927)) (node (lf 20133543972) (lf 1044909887320227848) (lf 20133543972) (lf 20133543972)) (node (lf 135804250415255) (lf 9003056033251550101540) (lf 135804250415255) (lf 135804250415255)) (lf 2089211)) (node (node (lf 14026924173) (lf 117661435084876) (lf 14026924173) (lf 14026924173)) (node (lf 3825655861) (lf 7231862344203410636812) (lf 3825655861) (lf 3825655861)) (lf 6241820701) (lf 3211543)) (node (node (lf 84023517438318590189256710) (lf 1071941932995690510) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12027736550504451858438) (lf 9076626827968315326484) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 7315726437) (lf 3277145)) (node (node (lf 253979) (lf 1130533262130511942) (lf 253979) (lf 253979)) (node (lf 130306960629957) (lf 1044943972181000224) (lf 130306960629957) (lf 130306960629957)) (lf 1648386740300103782) (lf 100065759117336))) (node (node (node (lf 11208351879) (lf 112162266251316) (lf 11208351879) (lf 11208351879)) (node (lf 1482805) (lf 8707610875103090622472) (lf 1482805) (lf 1482805)) (node (lf 53332287234073) (lf 9076680890955053170744) (lf 53332287234073) (lf 53332287234073)) (lf 14093889002893577404510)) (node (node (lf 12013723795) (lf 139654889193596) (lf 12013723795) (lf 12013723795)) (node (lf 1548467) (lf 7969876222341210996748) (lf 1548467) (lf 1548467)) (lf 6510338079) (lf 3277089)) (node (node (lf 100615985488007) (lf 138004279394336) (lf 100615985488007) (lf 100615985488007)) (node (lf 57730333745223) (lf 1153003976569126934) (lf 57730333745223) (lf 57730333745223)) (lf 16443547813) (lf 3342691)) (node (node (lf 1302559) (lf 1153059507812696152) (lf 1302559) (lf 1302559)) (node (lf 14027432137) (lf 1153055653616320544) (lf 14027432137) (lf 14027432137)) (lf 1153052362330144976) (lf 116558433779736)))) (node (node (node (node (lf 1138821) (lf 112160655638556) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 7305541231908302716936) (lf 1351717) (lf 1351717)) (node (lf 48933972254741) (lf 7305793448880598712356) (lf 48933972254741) (lf 48933972254741)) (lf 139104664330421)) (node (node (lf 11476770955) (lf 1490998) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424759972) (lf 8707754990291166740488) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008925627905540248) (lf 8560262135479863541828) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3219847)) (node (node (lf 99516339626131) (lf 1130522262853320712) (lf 99516339626131) (lf 99516339626131)) (node (lf 8657510433) (lf 9002749776382260445198) (lf 8657510433) (lf 8657510433)) (lf 106390194929471084095537184) (lf 3506497)) (node (node (lf 18143619751945) (lf 1130522264866586662) (lf 18143619751945) (lf 18143619751945)) (node (lf 119310502125705) (lf 936838887815544864) (lf 119310502125705) (lf 119310502125705)) (lf 16577781927) (lf 3252619))) (node (node (node (lf 78582687194285503361908741) (lf 98966650126366) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 2617548809) (lf 675614713043927048) (lf 2617548809) (lf 2617548809)) (node (lf 9003002017000365523092) (lf 8707800041680603316260) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204310323415)) (node (node (lf 13758603405) (lf 138551887888456) (lf 13758603405) (lf 13758603405)) (node (lf 100617327796375) (lf 666609712812425228) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056415) (lf 9076861052532334362712) (lf 2056415) (lf 2056415)) (lf 3244301)) (node (node (lf 7822230220957683957892) (lf 1130522263121756172) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 112713432342661) (lf 6125057704176870785044) (lf 112713432342661) (lf 112713432342661)) (lf 942181) (lf 3440973)) (node (node (lf 119307280507017) (lf 1130512371275055172) (lf 119307280507017) (lf 119307280507017)) (node (lf 15772262603) (lf 1098979471933243424) (lf 15772262603) (lf 15772262603)) (lf 8389501029) (lf 3408255))) (node (node (node (lf 4764803079) (lf 1294366) (lf 4764803079) (lf 4764803079)) (node (lf 20267188238) (lf 6125057697579801018376) (lf 20267188238) (lf 20267188238)) (node (lf 9076798002144061571222) (lf 8560118003799113007142) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14020102025499227619436)) (node (node (lf 1155209) (lf 139651667968076) (lf 1155209) (lf 1155209)) (node (lf 466997) (lf 8560027917512914272268) (lf 466997) (lf 466997)) (lf 15101305045) (lf 3490073)) (node (node (lf 87421443301523) (lf 1130511268542185492) (lf 87421443301523) (lf 87421443301523)) (node (lf 117661167575174) (lf 7674737328758622568468) (lf 117661167575174) (lf 117661167575174)) (lf 7852630117) (lf 3391835)) (node (node (lf 1269899) (lf 1153059506604736582) (lf 1269899) (lf 1269899)) (node (lf 8707800064226900869260) (lf 1044949469739221024) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040960233) (lf 8265042148516679974936))) (node (node (node (lf 13356032135) (lf 116560312827956) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864357) (lf 7674674271766769500168) (lf 64325255864357) (lf 64325255864357)) (node (lf 12691792317210438467608) (lf 8560226100085774745656) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 9445881521099733975230)) (node (node (lf 15944596496403) (lf 9372081013107238862932) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564851) (lf 9445669791436188024844) (lf 1564851) (lf 1564851)) (lf 15101321431) (lf 3506479)) (node (node (lf 7895918115861830975622) (lf 138005219033120) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 57729796874309) (lf 7305649325995941199894) (lf 57729796874309) (lf 57729796874309)) (lf 7986815079) (lf 3260777)) (node (node (lf 855771350710796430) (lf 1130538761970434152) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1712333) (lf 7674593222366639472676) (lf 1712333) (lf 1712333)) (lf 16577896691) (lf 139648178307096)))) (node (node (node (node (lf 1204363) (lf 117658213859356) (lf 1204363) (lf 1204363)) (node (lf 12080947332) (lf 9445363544462503018504) (lf 12080947332) (lf 12080947332)) (node (lf 102762089264516544363790356) (lf 8707745998485074772004) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1135041812513849524)) (node (node (lf 7453250302387237781643) (lf 139650191573046) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424645268) (lf 8560226073697495678984) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1007709) (lf 7969930297422576746566) (lf 1007709) (lf 1007709)) (lf 3318163)) (node (node (lf 117108525703317) (lf 1130537656016338952) (lf 117108525703317) (lf 117108525703317)) (node (lf 21475885088) (lf 675621310113693716) (lf 21475885088) (lf 21475885088)) (lf 141302345490649) (lf 3195205)) (node (node (lf 48929945329673) (lf 1130537658029604902) (lf 48929945329673) (lf 48929945329673)) (node (lf 128107668906181) (lf 1098968476816801824) (lf 128107668906181) (lf 128107668906181)) (lf 15638257865) (lf 3449251))) (node (node (node (lf 13221568645) (lf 9297969747952281223198) (lf 13221568645) (lf 13221568645)) (node (lf 7046750217) (lf 9076473698983914684424) (lf 7046750217) (lf 7046750217)) (node (lf 65426915254343) (lf 9445669804630327558180) (lf 65426915254343) (lf 65426915254343)) (lf 1144050111280365782)) (node (node (lf 2080497675) (lf 138552156323916) (lf 2080497675) (lf 2080497675)) (node (lf 7010591510958326464662) (lf 828739301008474124) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9224371956932425629850) (lf 3211535)) (node (node (lf 47830433718291) (lf 1130537656284774412) (lf 47830433718291) (lf 47830433718291)) (node (lf 954875284611965060) (lf 7674584206371291693076) (lf 954875284611965060) (lf 954875284611965060)) (lf 1892581) (lf 3342673)) (node (node (lf 119309428007061) (lf 1130533261996294212) (lf 119309428007061) (lf 119309428007061)) (node (lf 44535388921925) (lf 936856480001851424) (lf 44535388921925) (lf 44535388921925)) (lf 15906726093) (lf 7379400274593406222360))) (node (node (node (lf 2617434119) (lf 117658348077086) (lf 2617434119) (lf 2617434119)) (node (lf 7717953587) (lf 8560027915313891016712) (lf 7717953587) (lf 7717953587)) (node (lf 1777753) (lf 8560226090190170095654) (lf 1777753) (lf 1777753)) (lf 9445872513900345131228)) (node (node (lf 114358739894408) (lf 139652204838996) (lf 114358739894408) (lf 114358739894408)) (node (lf 101717107974297) (lf 9076536751577721241612) (lf 101717107974297) (lf 101717107974297)) (lf 14832804045) (lf 3473693)) (node (node (lf 100615985504407) (lf 1130531059751780372) (lf 100615985504407) (lf 100615985504407)) (node (lf 1646665) (lf 738672804677025814) (lf 1646665) (lf 1646665)) (lf 15906709733) (lf 3490145)) (node (node (lf 10478164982626875818004) (lf 1130534362313244752) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1712209) (lf 1044953867785797664) (lf 1712209) (lf 1712209)) (lf 1958097) (lf 112160387203096))) (node (node (node (lf 4899151881) (lf 139650057355316) (lf 4899151881) (lf 4899151881)) (node (lf 101716973740197) (lf 9002839845076273135624) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441764505) (lf 8707908139066776682552) (lf 119311441764505) (lf 119311441764505)) (lf 70927023841377)) (node (node (lf 29139004497941) (lf 139653010145376) (lf 29139004497941) (lf 29139004497941)) (node (lf 2056371) (lf 6051198666989325418510) (lf 2056371) (lf 2056371)) (lf 14967038111) (lf 3424565)) (node (node (lf 7896026205551422750854) (lf 1130511269615927332) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 57729259970569) (lf 8781388851895389683734) (lf 57729259970569) (lf 57729259970569)) (lf 7449927751) (lf 3162479)) (node (node (lf 8191210140077751713934) (lf 1108015261108060268) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1843409) (lf 9002758795676143108132) (lf 1843409) (lf 1843409)) (lf 16577880243) (lf 86871887822876)))) (node (node (node (node (lf 1409359877) (lf 116558702215196) (lf 1409359877) (lf 1409359877)) (node (lf 125356406513796) (lf 6124985639985762959368) (lf 125356406513796) (lf 125356406513796)) (node (lf 119311307415701) (lf 8560181053094384680996) (lf 119311307415701) (lf 119311307415701)) (lf 69826975260759)) (node (node (lf 5167489029) (lf 9371864833728054919240) (lf 5167489029) (lf 5167489029)) (node (lf 65424633159703) (lf 9445669789237164769288) (lf 65424633159703) (lf 65424633159703)) (node (lf 680011) (lf 9445669823322025230406) (lf 680011) (lf 680011)) (lf 3424517)) (node (node (lf 99516339626117) (lf 1130484879725854732) (lf 99516339626117) (lf 99516339626117)) (node (lf 55530505150469) (lf 8559964871516177481748) (lf 55530505150469) (lf 55530505150469)) (lf 9445746397716005191888) (lf 3162439)) (node (node (lf 48932092911641) (lf 1130512370469748792) (lf 48932092911641) (lf 48932092911641)) (node (lf 128107668906121) (lf 1044926379994693664) (lf 128107668906121) (lf 128107668906121)) (lf 16040960235) (lf 3391869))) (node (node (node (lf 11074183301) (lf 109961766567966) (lf 11074183301) (lf 11074183301)) (node (lf 7046897673) (lf 882780298318970888) (lf 7046897673) (lf 7046897673)) (node (lf 65426780905495) (lf 9076770951952484466724) (lf 65426780905495) (lf 65426780905495)) (lf 1144050110474928310)) (node (node (lf 10671480967) (lf 116561923440716) (lf 10671480967) (lf 10671480967)) (node (lf 9076653869361651826838) (lf 1062926485121400844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8389402717) (lf 3195157)) (node (node (lf 47832447000599) (lf 1130511268139532302) (lf 47832447000599) (lf 47832447000599)) (node (lf 1630279) (lf 7969822183543728963604) (lf 1630279) (lf 1630279)) (lf 1990887) (lf 3359063)) (node (node (lf 972878684850667668) (lf 1153059506470518852) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 59928551661581) (lf 1107993268392067104) (lf 59928551661581) (lf 59928551661581)) (lf 1135037413930598604) (lf 86871619387416))) (node (node (node (lf 10134560903) (lf 139648580960286) (lf 10134560903) (lf 10134560903)) (node (lf 16308936883) (lf 6789149491433807593480) (lf 16308936883) (lf 16308936883)) (node (lf 53332287348761) (lf 9445777892120896274470) (lf 53332287348761) (lf 53332287348761)) (lf 9335178535360133824700)) (node (node (lf 3422740499) (lf 139652339056726) (lf 3422740499) (lf 3422740499)) (node (lf 12416630936) (lf 7674674273965792755724) (lf 12416630936) (lf 12416630936)) (lf 14832738461) (lf 3408159)) (node (node (lf 118209782161559) (lf 1153059503383511062) (lf 118209782161559) (lf 118209782161559)) (node (lf 40136939708425) (lf 972859988789952534) (lf 40136939708425) (lf 40136939708425)) (lf 16443613413) (lf 3195235)) (node (node (lf 990878240020267148) (lf 1130531064315183192) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 184724396580940) (lf 1153049056546455584) (lf 184724396580940) (lf 184724396580940)) (lf 1941713) (lf 123155503644696))) (node (node (node (lf 10268778629) (lf 139650057355316) (lf 10268778629) (lf 10268778629)) (node (lf 134702859493557) (lf 7674728314962298044424) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709622493385) (lf 7674737355146901635140) (lf 123709622493385) (lf 123709622493385)) (lf 17249067261)) (node (node (lf 46731190509573) (lf 1130484879457419272) (lf 46731190509573) (lf 46731190509573)) (node (lf 12685058205) (lf 6125057700878335901710) (lf 12685058205) (lf 12685058205)) (lf 70925010329681) (lf 3359035)) (node (node (lf 31337759301653) (lf 1130517866685792292) (lf 31337759301653) (lf 31337759301653)) (node (lf 57730333745161) (lf 7674674279463350894614) (lf 57730333745161) (lf 57730333745161)) (lf 16040927463) (lf 3482023)) (node (node (lf 2214846489) (lf 1130538762373087342) (lf 2214846489) (lf 2214846489)) (node (lf 14430150867) (lf 7305739405685070168100) (lf 14430150867) (lf 14430150867)) (lf 68727329169461) (lf 98966515908636))))) (node (node (node (node (node (lf 155659) (lf 109961632350236) (lf 155659) (lf 155659)) (node (lf 6509830173) (lf 5460866824533992112136) (lf 6509830173) (lf 6509830173)) (node (lf 1744981) (lf 9002839860469435924516) (lf 1744981) (lf 1744981)) (lf 139104664576181)) (node (node (lf 1006739467) (lf 112162400469046) (lf 1006739467) (lf 1006739467)) (node (lf 134702859460757) (lf 7674737322161552801800) (lf 134702859460757) (lf 134702859460757)) (node (lf 8265118743802991411352) (lf 8560226106682844512324) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3162371)) (node (node (lf 86321931657363) (lf 1130511267736879112) (lf 86321931657363) (lf 86321931657363)) (node (lf 17114325175) (lf 7969732108252646506510) (lf 17114325175) (lf 17114325175)) (lf 70925010214945) (lf 3408193)) (node (node (lf 31337759301641) (lf 1130511269750145062) (lf 31337759301641) (lf 31337759301641)) (node (lf 128107132035271) (lf 828752495148040224) (lf 128107132035271) (lf 128107132035271)) (lf 16040911047) (lf 3309941))) (node (node (node (lf 4630618117) (lf 139648446742556) (lf 4630618117) (lf 4630618117)) (node (lf 126456052375686) (lf 7969660047360073564168) (lf 126456052375686) (lf 126456052375686)) (node (lf 8117540287063797563540) (lf 9445624768634053771300) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13798732086115580952630)) (node (node (lf 112710479093899) (lf 139651399532616) (lf 112710479093899) (lf 112710479093899)) (node (lf 101717107859607) (lf 9076861008551869251592) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056413) (lf 8707836094666878156880) (lf 2056413) (lf 2056413)) (lf 3326217)) (node (node (lf 7822122132367603810436) (lf 1130512367516958732) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11953940565911115702276) (lf 1044916484389994516) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1153045214430691536) (lf 3342663)) (node (node (lf 101715094462613) (lf 1130534360702631992) (lf 101715094462613) (lf 101715094462613)) (node (lf 8560262142083443753096) (lf 972878680487821344) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9224444023324234301610) (lf 3539325))) (node (node (node (lf 1006706695) (lf 9298077834343338311710) (lf 1006706695) (lf 1006706695)) (node (lf 20133543948) (lf 1062924286098145288) (lf 20133543948) (lf 20133543948)) (node (lf 135804116066455) (lf 9076843009546522525732) (lf 135804116066455) (lf 135804116066455)) (lf 2056435)) (node (node (lf 1171593) (lf 9298122895628379537484) (lf 1171593) (lf 1171593)) (node (lf 31339772813337) (lf 7305649320498383061004) (lf 31339772813337) (lf 31339772813337)) (lf 8389369933) (lf 3277079)) (node (node (lf 84023517546404981246148614) (lf 1130534357884059662) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1468229559387742214) (lf 7305793440084505690132) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 7852597349) (lf 3293529)) (node (node (lf 1286299) (lf 1130534361642156102) (lf 1286299) (lf 1286299)) (node (lf 130305886822541) (lf 1107994367903711264) (lf 130305886822541) (lf 130305886822541)) (lf 17114718443) (lf 100065759117336))) (node (node (node (lf 13355835527) (lf 7822338320538517733428) (lf 13355835527) (lf 13355835527)) (node (lf 31339638579237) (lf 9002758780282980319240) (lf 31339638579237) (lf 31339638579237)) (node (lf 12691792317210438565960) (lf 9445615772429915291704) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 141304358953199)) (node (node (lf 14161207443) (lf 117661971955796) (lf 14161207443) (lf 14161207443)) (node (lf 1548459) (lf 9076680866765797359628) (lf 1548459) (lf 1548459)) (lf 8523604055) (lf 3391789)) (node (node (lf 118208171532423) (lf 138004547862560) (lf 118208171532423) (lf 118208171532423)) (node (lf 48933166964745) (lf 6125057705276382412822) (lf 48933166964745) (lf 48933166964745)) (lf 15369543845) (lf 3178857)) (node (node (lf 18144022421519) (lf 1130533264412213352) (lf 18144022421519) (lf 18144022421519)) (node (lf 14027432137) (lf 6789149506826970382372) (lf 14027432137) (lf 14027432137)) (lf 1990771) (lf 117657945423896)))) (node (node (node (node (lf 1204357) (lf 112160655638556) (lf 1204357) (lf 1204357)) (node (lf 434213) (lf 7674476113383164837896) (lf 434213) (lf 434213)) (node (lf 64327403610133) (lf 7674728330355460833316) (lf 64327403610133) (lf 64327403610133)) (lf 134705544077493)) (node (node (lf 13624254603) (lf 138550679928886) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424759956) (lf 9002902895471056437256) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008925627771322520) (lf 8707836088069808390212) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3227907)) (node (node (lf 117108525670547) (lf 1130531058946473992) (lf 117108525670547) (lf 117108525670547)) (node (lf 21475295264) (lf 9076536752677232869390) (lf 21475295264) (lf 21475295264)) (lf 106390194929471084095471648) (lf 3522881)) (node (node (lf 31338296188949) (lf 1130531060959739942) (lf 31338296188949) (lf 31338296188949)) (node (lf 128106595147913) (lf 972867685371379744) (lf 128106595147913) (lf 128106595147913)) (lf 15503777959) (lf 3277175))) (node (node (node (lf 9463472261) (lf 7822230222052832739358) (lf 9463472261) (lf 9463472261)) (node (lf 7046750245) (lf 6789077433839769534472) (lf 7046750245) (lf 7046750245)) (node (lf 9003002018649834291348) (lf 8781587017975575740452) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 140204310323383)) (node (node (lf 112710479093893) (lf 139651399532616) (lf 112710479093893) (lf 112710479093893)) (node (lf 135801968418967) (lf 6051198665889813790732) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728715) (lf 9076861061328427384936) (lf 1728715) (lf 1728715)) (lf 3260685)) (node (node (lf 7822230220957885309060) (lf 1130531059214909452) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 125908377247941) (lf 6789140490831622602772) (lf 125908377247941) (lf 125908377247941)) (lf 942183) (lf 3178833)) (node (node (lf 119309428007063) (lf 1130517868833275972) (lf 119309428007063) (lf 119309428007063)) (node (lf 13758980235) (lf 1107986671322202144) (lf 13758980235) (lf 13758980235)) (lf 8389501005) (lf 3506559))) (node (node (node (lf 1543626759) (lf 138549069316126) (lf 1543626759) (lf 1543626759)) (node (lf 20267778062) (lf 6789140484234552836104) (lf 20267778062) (lf 20267778062)) (node (lf 9076770979996205891734) (lf 8707691956389057855526) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14020102025499227619420)) (node (node (lf 14026907785) (lf 117661971955796) (lf 14026907785) (lf 14026907785)) (node (lf 3825639449) (lf 8707601870102859120652) (lf 3825639449) (lf 3825639449)) (lf 15101305037) (lf 3375389)) (node (node (lf 100615582834835) (lf 1130512368053829652) (lf 100615582834835) (lf 100615582834835)) (node (lf 126457260597382) (lf 8560181044298291658772) (lf 126457260597382) (lf 126457260597382)) (lf 7315693637) (lf 3318163)) (node (node (lf 1286173) (lf 1130522267685158992) (lf 1286173) (lf 1286173)) (node (lf 8707854109071898132620) (lf 1062963868517138464) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1958125) (lf 109961363914776))) (node (node (node (lf 7305658333200028598407) (lf 117659824472116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64325255864341) (lf 7969822176946659196936) (lf 64325255864341) (lf 64325255864341)) (node (lf 12691792317210304249880) (lf 8707800052675719594040) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 9445881521099197104318)) (node (node (lf 46730922074131) (lf 138552827412566) (lf 46730922074131) (lf 46730922074131)) (node (lf 1564843) (lf 8707836057283482812428) (lf 1564843) (lf 1564843)) (lf 17114603743) (lf 3277107)) (node (node (lf 7896026205551489900690) (lf 140754333728800) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 44535120437257) (lf 7674584207470803320854) (lf 44535120437257) (lf 44535120437257)) (lf 7047274567) (lf 3309929)) (node (node (lf 999886538786652302) (lf 1153059508886437992) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15101206729) (lf 7969741127546529169444) (lf 15101206729) (lf 15101206729)) (lf 16443662547) (lf 9372080980121890029592)))) (node (node (node (node (lf 80273610948740) (lf 1277980) (lf 80273610948740) (lf 80273610948740)) (node (lf 15302295717) (lf 5534689829625983565832) (lf 15302295717) (lf 15302295717)) (node (lf 102762974726248130400632852) (lf 9445615761434799013924) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1103514964915290292)) (node (node (lf 1155085) (lf 112163608428616) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 8707800026287440527368) (lf 1499191) (lf 1499191)) (node (lf 778323) (lf 8560226107782356140102) (lf 778323) (lf 778323)) (lf 3326211)) (node (node (lf 99516071190661) (lf 1130538755527983112) (lf 99516071190661) (lf 99516071190661)) (node (lf 175930450837536) (lf 6051207677487115059220) (lf 175930450837536) (lf 175930450837536)) (lf 123709890961617) (lf 3227973)) (node (node (lf 48932092846101) (lf 1130538757541249062) (lf 48932092846101) (lf 48932092846101)) (node (lf 119310502109321) (lf 1107975676205760544) (lf 119310502109321) (lf 119310502109321)) (lf 15638241481) (lf 3187075))) (node (node (node (lf 10000375941) (lf 7527091324072197799966) (lf 10000375941) (lf 10000375941)) (node (lf 3825508361) (lf 738665108095631368) (lf 3825508361) (lf 3825508361)) (node (lf 48934106488855) (lf 8560262117887677497380) (lf 48934106488855) (lf 48934106488855)) (lf 1144050111280365750)) (node (node (lf 2080497671) (lf 139651667968076) (lf 2080497671) (lf 2080497671)) (node (lf 9076653869361651925158) (lf 882782497342226444) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1810525) (lf 3244303)) (node (node (lf 17044108140551) (lf 1153059502712422412) (lf 17044108140551) (lf 17044108140551)) (node (lf 1026932878649892996) (lf 7969732111551181389844) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1925349) (lf 3391829)) (node (node (lf 119309428007049) (lf 1130534361507938372) (lf 119309428007049) (lf 119309428007049)) (node (lf 59928820162629) (lf 972885277557686304) (lf 59928820162629) (lf 59928820162629)) (lf 16980484325) (lf 85772107743256))) (node (node (node (lf 4764917767) (lf 9371909846634584522782) (lf 4764917767) (lf 4764917767)) (node (lf 11289920813158069854226) (lf 8707601867903835865096) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 53332287348821) (lf 8560262118987189125158) (lf 53332287348821) (lf 53332287348821)) (lf 9445872513900345131196)) (node (node (lf 1204243) (lf 123159664394326) (lf 1204243) (lf 1204243)) (node (lf 12416630964) (lf 7231871351402665394188) (lf 12416630964) (lf 12416630964)) (lf 16980353237) (lf 3490077)) (node (node (lf 118208171548823) (lf 1153059503249293332) (lf 118208171548823) (lf 118208171548823)) (node (lf 44535120453701) (lf 828744798566613014) (lf 44535120453701) (lf 44535120453701)) (lf 16443580645) (lf 3514795)) (node (node (lf 10478164982626875817996) (lf 1130537660848177232) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 53331750395977) (lf 1108004263508508704) (lf 53331750395977) (lf 53331750395977)) (lf 17248919785) (lf 9371864807339775852568))) (node (node (node (lf 9740205143286557491204) (lf 116560312827956) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 134702322573461) (lf 9076626821371245559816) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709622509769) (lf 9076843020541638803512) (lf 123709622509769) (lf 123709622509769)) (lf 8658083965)) (node (node (lf 46731190542357) (lf 139654889193596) (lf 46731190542357) (lf 46731190542357)) (node (lf 2056363) (lf 6051207674188580175886) (lf 2056363) (lf 2056363)) (lf 17114587295) (lf 3473717)) (node (node (lf 1253401) (lf 891802896575283236) (lf 1253401) (lf 1253401)) (node (lf 57730333810761) (lf 9002749780780306956310) (lf 57730333810761) (lf 57730333810761)) (lf 7449927719) (lf 3244399)) (node (node (lf 18144022470681) (lf 1130538762238869612) (lf 18144022470681) (lf 18144022470681)) (node (lf 1728595) (lf 9076545771971115532324) (lf 1728595) (lf 1728595)) (lf 9224480056519836713138) (lf 7822131141761518780444)))) (node (node (node (node (lf 2483101701) (lf 9298113862040845713436) (lf 2483101701) (lf 2483101701)) (node (lf 450599) (lf 6789068426640514777096) (lf 450599) (lf 450599)) (node (lf 134704738771093) (lf 8707755005684329529380) (lf 134704738771093) (lf 134704738771093)) (lf 69826975031351)) (node (node (lf 5167620109) (lf 116561655005256) (lf 5167620109) (lf 5167620109)) (node (lf 11437512781245968695318) (lf 8560262102494514708488) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 104576584825608356753915930) (lf 8560262136579375169606) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3514795)) (node (node (lf 117108525670533) (lf 738667307118845964) (lf 117108525670533) (lf 117108525670533)) (node (lf 11953940565911115726917) (lf 8707538824106122330132) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 1013431976714764496) (lf 3211591)) (node (node (lf 48932092846089) (lf 1130517868027969592) (lf 48932092846089) (lf 48932092846089)) (node (lf 8560262142083443769540) (lf 1107976775717404704) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15906726091) (lf 3416479))) (node (node (node (lf 13221666949) (lf 112160789856286) (lf 13221666949) (lf 13221666949)) (node (lf 15704875146) (lf 891787497707929608) (lf 15704875146) (lf 15704875146)) (node (lf 103367511432038939215151126) (lf 9445705833427346587684) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1024123)) (node (node (lf 86871016292486) (lf 9298113888429124780108) (lf 86871016292486) (lf 86871016292486)) (node (lf 9076653868811560468630) (lf 1107962482066194444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510321693) (lf 3277077)) (node (node (lf 47830836371475) (lf 1130517865209397262) (lf 47830836371475) (lf 47830836371475)) (node (lf 1468229559387750471) (lf 8560117993903508357140) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 1990891) (lf 3490135)) (node (node (lf 972878684850667656) (lf 1130517868967493702) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 100344237589254090412032012) (lf 1153029265336860704) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1957999) (lf 7379508360984463310872))) (node (node (node (lf 11208302727) (lf 100067638165556) (lf 11208302727) (lf 11208302727)) (node (lf 12282388627) (lf 7674593206973476683784) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332425) (lf 9076861025044543668262) (lf 53332287332425) (lf 53332287332425)) (lf 2089087)) (node (node (lf 10134659219) (lf 1835104) (lf 10134659219) (lf 10134659219)) (node (lf 12416614552) (lf 8707691942095406694412) (lf 12416614552) (lf 12416614552)) (lf 16980353181) (lf 3440927)) (node (node (lf 100615985488019) (lf 138001863180320) (lf 100615985488019) (lf 100615985488019)) (node (lf 48933703852103) (lf 1044917583901622294) (lf 48933703852103) (lf 48933703852103)) (lf 15906676933) (lf 3228003)) (node (node (lf 990895282651873428) (lf 1130533263338471512) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 184724396580936) (lf 1108015258624950304) (lf 184724396580936) (lf 184724396580936)) (lf 2105577) (lf 1245208))) (node (node (node (lf 13490004101) (lf 109963377180726) (lf 13490004101) (lf 13490004101)) (node (lf 101716973625493) (lf 7969876220142187741192) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622493337) (lf 8560181070686570725444) (lf 123709622493337) (lf 123709622493337)) (lf 141304359002337)) (node (node (lf 46732801187861) (lf 1130485978969063432) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091061) (lf 6789140487533087719438) (lf 16980091061) (lf 16980091061)) (lf 53332555735073) (lf 3391803)) (node (node (lf 48929945346069) (lf 1130522264732368932) (lf 48929945346069) (lf 48929945346069)) (node (lf 119310502125765) (lf 7674728322658879438870) (lf 119310502125765) (lf 119310502125765)) (lf 16577798375) (lf 3178869)) (node (node (lf 53328528793625) (lf 1153059509289091182) (lf 53328528793625) (lf 53328528793625)) (node (lf 16309199059) (lf 7674674287159932289060) (lf 16309199059) (lf 16309199059)) (lf 13724936101522781667380) (lf 8264952078723155656732))))))
set_option maxRecDepth 524288 in
private def p23976 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x177c2e88c35185e34746894de9809a10dc1a2871d0e461e5c3bc86a30d8e37a26e7cded02ee0b746168ded1baa379c5f6857b1bde30cc6fa85590aae303c61885e91be21c6c3a787631b9d37c65f68c2d06460ef45648df11bef17446174df5985a379c5f68ded1bde30cc2bd85990bbe17441ca8c351a3a30bc60786611bea1c6c3a787631be2179c56483bd119a15041d683cc9beb30b42e88c2f1bce2fb42cc8395181e37546f9c323077a2b246f8c24b01862c126f7c2ab1b422dba6f6cdd51bce2fb40268deb80ee1a9c38187271ab9179e2f38dcf8a6617446e74de7809a160c68f822716de0a5c1548c331b3610f438e87230f2e1de435186c71bce30a40c48de980ee00140a34de7809a37546d080769bcb08c468d8bec9bc70aa41134de1886210dc5b78d11834e344231ec021064a1144206863d18620a0c59a4d538da21b72313cd530e29188e313852f0c45377e01084508c7b00841928451080e30c42ab863c9bbb16041c5834e9bb7179c2f48c310aae185a6e9c03f1ba537662c18d1e9baf101c20e8325181d375600c8021003a2cd4607841d0ab2374e1ca83389ba310c431d430d986a0c345c64dcf8b3630ba6e6c579086a0d126e5c3091b9313dc0f84dc7852e0b726e2cceb0e3d370e00580131b83107c141812a9b7f05dc0db81b118522cd421b80d9028936f63928db79b6e164a6ddc4ab079136e629f85ca9b6f1d3c3b74db5855630ca6d9c19b171936c629f861088a315442058324889f113c25484509b5f01b46814dad88ea36ae1fe844c9b5317b42b185409b4f00a46d2c40d064936766cd8d9d028d368e2b1841b1a9536860c08b8c9b3f007c00d8ac8828b0d140a28d9d9b161c8a6cdc579087a0d126ccc1ad1b2f017404242bd8b1601841a842bb85760bb415e4d95809e079c0a24d938aae16626c8c04f010e002235bc78d0d6d363e22183509b1b002c0b64d8b8ef21b1a14ac067069d0a4614a82e50521362626684ed0a3d33a60368ce89b0f055c27a844c9b0b045426c84289b0711041a54d818a6618843ae87990f1535fe25384a1060e19b26bec173164606545d341738326067c592416f82e6004c0b74d7b9af635f45c88237175135f611d823d170d35ee5228a3b047228da6bcc039042935de2728d3e9aeb0b4c3e1412581be049230cc4cd08fa147a30ac6190a721852053c015014e33226b9c4d107de35c634185228efb1e8c374c77d0dd135be2b3821c8833106425a4d6d8bda184a6b5c2e905c613c40f94229860a08a26b4c0df02d9359e32286430d09098e2fa82628c7b17b430b46398c7214f431e40e78392039c25a4527821e359a292c52709421492380c2e10e221c0237dc7950df5359e26c8cb49acb071c0f04d6389e2147a6b0c3ff0bed1e063cc87809abf023c1d84d5d8af60d0a6adc05906891e163bc87849ab30a4c16f4d578b12355602f82249aa71e643524d519a921cba6a7c37b06c224226a6c7a10e731e5439c4d4b872e00d419c479d8a82191c2f984b48d371e7434d87530a1935263cb871c8c9b18fc3264b19831a06040cc8b188bdf191c2f74d478a920db419145ef8bde12d26a2c60d0cb1350e06f81269a8313dc184866e99870c146614d3f9a62143269ec4d506520f2a69dc64509e618c43364d39838a04e40f44d378c1218142a04d358b5e1942699c50f1a630c54697c7550eae1c320f8c1c903e134b60e1850d081e075232dc4db0cb504be32186590cb617b42ae8540825304a4007812e9a5700cc694c5650502086a693c03f06693496004868d8d1a1a2a67dc06b19f5348e3d487508d971e543654cfb888e33ea690c5590665347e15382269a3b0c1c3354d1b8b06089268cc26105f5345e26a83ce856f096415b4d15807e04aa689c6610fd9344606f81708ce319143384d0f87fa12d24a3c3810d810f162af83c506751e1e3cc86bc8eeb1e5c3ba46958d2a1e1a4a2c947128a12d2686c56700820cda685c5ed0c753426221838506990e1e1c386c18b020d3a34cc6990d81341e00b8095839a02523a2c7790e8933fe00a81748db733fc36d4d058c8a08a42c4858d0ce1340e2c7834e9a03163411343e387c6147a67fc7ab0ea1047e08f810f002d04660858119002d077e26c81de99fb13542134cfb8b160d4a67cc58f06a533de38b86ad8f1a1ab267ac7190d7f1de435f47738f1a1dca679c4d109a62042678c4cf079533be26882ff19db190c32d4ceb8f321c52674c58f044d1cf63d5873c99cf1b443a946e78f3e1b9a39fc7570e7d33860e38ce099cb1c543cc874299c7055c0df4ce189be3382335c6450cd5338618081e099bf1bd43ca87a099bb14d431b4cdb8d3e1e92663c63f198d3366666831299af1c1c368c79f0da13356666831081cf039c0f846f38f3e1bca669c3f9087d334607585f90851333e0e184cb03a9333665e870699970bf40898cb4999307840ee82fd02550a7e129829e998f132c3274cc582360702661c1c902aa07c23adc56306711c3e3d883110d431a8438746898d121d6c29946eb8f561baa660c0df002d32fe0e481f2997b1e7c3ce4cbb8e0a32e63d586da8f531eac3d446d789ca213234fc69f0dad077e0e3811503bd32de29f853b039207c40ab81550c7532d60e381de8a27070c25f820703a914460e284e503d1124628984910a21) (q (ReplayFast.packedGroup 6 0x40c59a8dd7024e122426980c31991067e0bb8c190f262fb42bd8a51033e01141c081af02b605640d38b8d18522cd400e80770d4e1c0c39387491b9a0b6c1a28c33185e342c31c8c310cce103c61a850508dd0e0660c879317da29440cf804516de01bc1c08d9e9ba330a42ef8dd11869367e5288c190af630a421b83450e3a1e5c351817700ee030c6cf438182ee375403b81b5166a2e345b781770d4a1a9c3cc87030e2a1af43938d9b1866040e2bf80d91baa030c56481d102060e042cc83950bb2303c61683bd0a9e0c8a1c0c5590aae0e04607479394a2067c02280691bd201a45b78df71852067c60c82dd052e0aa43c98c329bef01a45b78da1033e37540348b6f1832011403b86a70e061c9c6cd8c3305520b726f4cc1916de29446fb8c2902ee37a270cc01d1c2b385403b4df782ee160c6ea80771c2a10f461982a90445067e0cf86c380be37c20cfcc1914a21b0c6fb8c2917fe067c3ef4df797fe37dc034823117d937de5ff8b6f030e375402280770d4e1c0c39382db1bed375e20f8dd69c2f0c94294c5290685385635387030e4e0d02361c6c300d22fb45ff823114a1367621e829b1b391b0e36181be9bd3160c2e88c2f0aea37a414b82228d8701145ff8a5116de08c45f68065160a160c0bb8dd500ee1a8c3cb86b30d862e340f3822300ca2c1402282971c27050c00380b89c031544208832481831c743cb874108d501ce0398a51185603043c8c581071e0d3a217c1a5010910ae21584a3085d1d1e206802908d61d0c3a387990e9e1c543c883250a5a18923dfc4a108910c3659a8bff18620a4413787be818301cc5288c2b061a38040604e099c1e2cd2702c4511c0a30c2700ce091c022dba708cc291c1f06445c64e099c120e74706cc291c1706145c64e0982ee02140188e07966a36fe0bc8b8c9b6b10c421a8db502e111a621b8057068a1c743cb87410e3e1e6435e81b11b7e2cd45c680d90052103408181fb08d10306615807314a20c340608e019bb237c2060cc2b00e6294460c830d01820e6460780cd1592009c041839d18522dbc02b84371c0215ec1a2871f0f321c5435e845118622e347018b351c0b0a0c16f4e03804e036420681d10205380660c8c2916de10dc6158bed0b06089c154844f0fcd342e2188435186615fc68540c181822dbc0d58085006a00c40178e04818338045f6857b00b203045648e03010a00d40188e05981e2cd4564897b171a38140e88c290f6a10340ee84d90f95381659a8ac912f62e340e887b503ba1364269848e9c0706dc0d8807d18522cd45c6843701b2008c0e883450e3e1e6435e8103080e103c2068c31181e155c19c40c1805e03040428b8d160a079c6df4e018b06347c1138d9316de0a5c1548c3100ae30cc2f48579087a1a546cd4dff831e2e326fecc291bf706745c64df9818e092c5824df58d6e1c82186c30d17fd37ce26c81dc861b177c1864df197da031c6f2c5d11bca2c126f7c5830c4f0e643134de18f2e1b0a6eec03b1bc11a5639286950c49107e20e841f1bba303a6f6c715081a1e643a1846e9bcf17446f2c24b185d363e2c0838b1b1d37861e383368703104461842db8aea0d0a039cc2b00e60b6c6e78dec85b70e046f08bed04622ffc60c85d905b53746282846c8c43024411f42db9866012c2a1852d0a5225f4616854d0a9e30c460786210a7a344c6148dcd086a1c9438e874f0f2e1e4435186251866012c14b829d1ba22dbc03b801d166a0a0c0d382da9a270e5420d86171a4218442ef82ff0cb518862cc85df0ba20e5461a8c2f185219846e684350e4a1a5431043819bc22fb41188bff0096150c294857f0bb21664616854d0a9e30c46078395070230a460c8d131a1610c41a282d705ba1c7414181770f2e2cd4351801d00ed37862a18583044e166414b8de1186637945ff8d1f16de379c6f6cc0f0a9e17646164de7872a0e046148793183137862c18227055237945ff4ddd8aa230c26edc04d1b9936ce2f882fa80e701cc6154793831215e46f447898e061e4a039c5d900e51d763cc875d0a651a563a787908c7b1a5438d45e78f2e1e22039c0730bce373c607863d1b662fb46ed823117fe012c0108c2d0ba230bc6e880770d4a1e6438a8df29bb730cc61485df0ba230d468e8c2f0cc22e34292850511e936ce6ed80728c7b373c60780211852376c5f6804b04622ffc31e87150f321a946d980769bb716041124dcf8b020e04313c5590b31188e31380768bcf3774039cc19009a30b46f28bff1bce2fb42f3853d0a6a15f42bf8c2f0b36188c0398dcf1b6630a26e8c17705b9373e616857d185e166c2bf8c330a6a14f42bd8d5d0e3e1e643ae87150a66092c582827d181e0c8c1de80c3159109f62f48c3112fa0e5420d8ddb0c2234842ef827d0cb51dee33088ae8c4730cc2bd804d0c4630a46e6871f0e3a1e643cb875d0d4614cc03b85e9004200746188c0f166a108c14186168c4701346ea8dea8bcf30b46e78c291b66379c5f6804d0bce30cc6e684350e4a1d3c3c885df0ba230d46178661043e188a2f3cde717da15ec689804d1ba201dc00e8b351bc20d1438f87250f321d3c3ae877b0bce18dc32f85d1185e166c2e24dd18d4a1a9c3cc87030eba1c9c2f38dd10689344e6d98297009a37a45b782ab1866373438e87970d4601dc00e8b35034e) (ReplayFast.packedGroup 6 0x11a600281b308d22fb45288bff1bc637960028b6f12f6031c5c68b0503ce1ef40f6830505b9378e2348bed14a22ffc00281b30f9e0e5c03780450ade37e406680c7185e0b741528dbd1592001402e8c0f008a15bc4bd8345086235a40f984a109560f2c3ea83bd0b9e30b26e3c2a105f51b26182822088d3001402f806f1bc60112037c005008a150c2a4806e861b011460c8e1f06ca0c3459a856f000a1b240d58b6f08d210dc6078345006a1c743cb874108d6101c2078c310ac637da364c0451832387c1b284551bca2fb41868b350ade16443e7839f0d922dbc21b83450e461de43638dc702051b263648c330556087c3e346c9800a00d40228365086a373438f871d0f321e5c355874108d6101c2078c310ac60cec1d986c89c47074405041478bd210f414e81469c3f387c6144e21806a0e5c6cc4e1f800a0c340db87de9b3b36743894de5861a2cd40228c19000a017c13e8c331bca30a41b284351b9a1c7439187970ef21d04363846b080e103c2068c31181e158c01a83391c3e020c16e4e1f852e0a9c0818b6e9bcb0014186805f183201140db8de51c3b0d541ad8085006a303a6f2c30d166a3064002805f04fa30cc70e8b6f01b210f46cd87230ef21b1c6f24e1d800a386e02f8e19854e08826f8ca5117fd0c3660c830d1be137de04183389be330a45ff80451bce01141b28b350ade001402f8df1186616346fb8b6f086e0d1439187790d8e040c14b82269bef2cd46f88c33000a017c6804df1808a0d9400284351b9a1c7c38e87990f2e1aac3a0846b080e103c2068c31181e158c01a833b07660014364cb8d019a031c5648b050046074404380a0861b2ffc59a8045183215bc002830d06b6303c6d18c31052209bc6f881ad16de03643648c331bce00140d68b6f171a25ec02f858d018e2c14114878983ce20b2364c5e9053610f40a3c1470c4a1e243644df1966a2ffc002804518320d6c6078da3186209bc14887c2861b2ffc022830d1bcf08cc5f64d9d8f2e1c741a1430d800a36745b781ad061a303c6f38c189bd3031c0024de7808a1524002805d1bc715bc6eacdbd05b608942c48c2e861b00146d18397061936765ff8b351832001406c8d9d186629445f6805f0f25294611980448f2716341124229845207b2002c04514a208f45ff8005009a1e4c60c400594a2011411a8bed000a36860368d958b1e08920a2c1e7109900160228a51046a2fb411e8bff000a37545b7400594a236840228c190ade29441b4814508620d1439187790d8e1c743cb86a3046a2fb46f18065160a01dc0028d949bc7011460c856f14a20da40a28431068a1c8c3bc86c7046a2fb46f180051bcb051c14b82209bc73064022856f14a20da40a284311b3e0d126cacd95171905160228a51046a2fb411e8bff028a37561538dd380d208820a2c04514a230641b4856f046a2fb45b78de500ca2c146e98c29031210dc1a2871d171a1e5c0f386a3028a001403b4dd394a22dbc6d0804516de375459a8a51047a2ffc0da8c19046a2fb46e98de29bcb2dbc0228a5118320da411a8bed047a2ffc2c8827d186610f46f283a5115537965288da114a2011411e8bff1baa2cd40da8c19046a2fb413e8de3986610f43ed40a789ba029a6eacc191bc637546194de3808a29440bd8369087a38626eac04514a208d45f6823d17fe374e1548dd18b1a088a6cfc71d0f2e1a8c03b4c2b888630aa39bc79f0e6d363e2a48da49b07335c187442180da33e220cc421083136062c783509a2715bc1a14d0b80d234061598d00986b10dc1a24c2b80d60d324bec41d036a122a3c9c04b00922fb45b78771854e33a2047c08f0969199e033835284fb16346f1410381b205fc0a340459856040c2c0804506aa09f42828a508aab06c4333427d84fa30ac0818581008a0d546c98dcf0b3230c460785430aaa17442ef8373185a30bc61a8c290aee166c6c18c330bd219843b88d808eef01ac6c7444780d6111c1a8477188620d2a13ecc2b02061604022835504fa2fb23a4c5810a0b01841a7427d80da0d3a081c10304fa294402f8bed00b62c146f38c2a84fb30640228c2b06ce0d746148c0f0a0a160c5f6823104fa2ffa37ec7990ee11af62a884110c010e060f2816c8207306402283551856040c35e8c2906ce0d641c08a51181e2fb401a862700b215ec042857f02ee06ac0d88c3316de2cd421a80d9053a051c36387790e460d1a361c0c716091af60228c2b0ba230bc13e8c0f06ba29440638b051a36092c5f646b38f2e1aca13ecc2b008a0d542e88c2f0bb230b42cd85750bbe30d44be85590b3214f42bf8d13186630c4330827d0a9a14cc3af85c50f1a1dda0d3c015017d040e0d38c2b020637c452846a78366199e0188084833f15640cf4103834e040a282cc19185601141ae8c0f0ab20d542cc441f8d0213bc2914381808a30ac1b3835914a237bc60741a79a3630aa0cfc41d1ba501ce3d586fd05c101166158073008a019c582806d1bce2fb2081cbed04622ffa022c07318561b0c022406f883e352c6074045985601cc3c98bed008a018c6f2404594a22dbc6d0879316de2fb4022806f183215ec6148437068a1c743cb87411ba22e32037cb8d14a237543c9806f16de067c60c8bed0af60114005801312f601dc35286a70f321c0c38a86bd0e4e366c1a28c330862))) (q (ReplayFast.packedGroup 6 0x2cb40e88ac08ef313ec246476596720d8459946bf8d7e00223b1c37706be30723b0c58106a11d7e05a8d248eaf12fc6964755840235da3a7c1c7199108a60e482288e9b06447014173833205ca3a5c63f1a691c463218d4483ab070c0ea41eb838a07aa329c63f0ca5075e0e181d683b3070c0ec41d38386074a14fc2c3053d07a60e281e88cc71904331464f8c7e193a328c63f0ca11996320866483c30dc40f046d98e221b62381c7570ea91b363ab86cc8d2f1c0c34b46bb8e061aea358c7030d611a4e3a786928e4b1d3c392402d8f2a00b237ac7950de91a463cf869085c31e7c170472b8f3e1caa24fc7ab093d1be63d586f884af1de412b47338ef21e3a372c7790dc90eae3c683aa8e531e3439946ab8f321aaa343c7970d0d14ce3b285328dff1d8c29946ef8ec214ca34ec75f0a65127e3a5849e8d231d3424f43ab8e520eaa170c6ff05c1095e3778256805b1a7401640098d220022347c68f00111a1e34380088d271a4c00446978d2e00223e5c1c71be51efe2c3834a85b7014c16d4747836a370a38ec4711b111c561b38dda8d8b191c6b046c380b2357232dc6430cb51a560358d088d1b01a468f468b899e33ca074c1cb01d117de32385f68cd31914334466d8c8a19b2337c6450cdd1446100851083b7071c0ed41dd838e07720f1c1c703c5169e32485a68cb3190c32c46578c86195a32ac6430ca907be0e481ee83eb07240fa41ed839207b232ec6430cb9111e2c5844688d701a46ec43c580ca346a13dc3071a7501be3228d40808b014c02c8afc800b00140228c1900de014c36141f3829a005a022c045000a09ec1e2877117fe07cc1c68dfc878b2fb4002846b0706303c1c68c2906aa011470783c51669150e359871288d70114002827b00ba0d342218c291bf62ffc2aa8e08808b11ac002827b00ba340c235800504f601741a684431852150c0228bfe8a8729445f64045800a09ec0d5805d12f601140428555006a00bc59a8c0f159210345c6837103a21f2c6f987b488d700142358bed0b1e09ec02e822488d700141c18c0f071a30a41aa83c508d5123e05d8016878b00141e280450ae215241198bff019a2b24013871b1c0911ae002827b00ba11ac1c68c290706303c1aa8cfb186601142b88b350e8e10c41a98587185e092c6f48b0488d70a5c10f8ce917d90f16022827b000a06ac713430d871a0d3a13dcb6f061a09ec002805f00ae365460c430d800a09ec037805f1b2909ee5b78bed061a0f146148e0b16de2fb41868de5000a020c00286c300aa01bc0028061049609ea1e2c00500aa01bc030838d078a00142aa8e06878b0014361800500aa01bc0778c33053a00140db806f071a01842aa8085019a2cd400c8b8d159203640f381431b221a34362430d9be22fb213dc149185d07ce2c78505000907860148d8e8293161c1a740ef871a110415e406f829203bc6148e09000a07845b78045029205dc4bd803101be01bc2a185470a8a15246188c2d181e108c093833b078a0f1c664406f83c22dbc06f800500ba011460c80ef18520d94037814902ee15bc1198bff1b6a36f41a241e181de30a4705814881df00140228c1901de0d6c607803506aa11ac0a4817712f6388404280cd16de004c5c68179166a107468a8335091e049c13d84cf03c104d62af8ddc81df00140f98b6f1c42303c09a8b35061a05240228c190ade03340638ac9160a021c07787990e3e0d0a077c0290e2a1a2c19280ef001107ce09a8b351b7e052209ac005006205240bb846b026a2dbc06f8dc11862011460c856f05ba0a5c1558c330bd207cc34a834483e700140a4817708d604d45b7897b00ba031c16e82a51c42303c0668ac9004e3064022856f061a10c46b481f309e212246eb871b9b6e1c6a09ac14902ee00144bd8131026a016c582807b171a079c41e81ef09ea1b1e278848c826b00141868149008a30642b786a7072e03340638c0f15922c1401385930ed21d9c3cc87970d161c746c88135068911ae6f8806f829205dc0228c19000a2fb402f8e1d00dd11a601a808480df2fb40a48469166a1efc037800500be3834235406f8d8e1c943a7876f008a30642b7806f0b2534060f380b88f7f05245ff8dfd000a2cd402f8045183215bc0378dd488d32fb40a48045183215bc23486c70e4a1d3c3b78e11008a0c342c946c7800a0acc619805f1832366c235ce1916dd11a60a48dff17fd0c3600280450a8e15246188da3181d0ace02f827c82930c340228005056606c45ff8de7000a017c3c9800508d230a40228c1906ca0c3415981a516de10dc2b783450e461de43638b8d03622ffc619829b0292079c36142b3983211a4614830d056637c46f28df1008a0d9400280310ade017406f8db5068a1c9438e874f0f2e1dbc3a0846b080e04ac1418c310a8e164a159c469183230a40028bed00be0acc5b784370fce1e4c22742b388d2011460c8c2906ca00145f6805f061a00c44bd80df05661c743cb87411a0230cc06684350fce11ac2038d431992128c3df42b3800a017c02283650ade0d146e6843118660acc0b84469800a0c340228c19036611a41aa835b181e10746938d4b0abe37e46f28005061a00c40d98c1908d20d540228e2517da389e1198bfe9c4b001470fc05f010937e6018805d1bef037c6a18017015a13746f1c3af079d) (q (ReplayFast.packedGroup 6 0xf3c347814505791a3e01a8559066d189e3478b670c4e15f41258b748ecb1eec60087c4890f1b2400284ff027e1d8c2438c331aba2dbc3b280cd0f1d1d960f3804f181e021c05c86b90dca12344be84fb0eca05e40e8820a890f303c01a808500262cd46ae804f053208cc0668d3b16de1e3c0c1808701721ae46c5814301b21d9420e8487024e134c3a74c238ae215ec60e4b3597d60d845f8478f959a0d845634763827e00143c7876318522c1c5b4835f16051e3e3c780351c3d29462bf85988ec704fc27f86c90ec51aee35d87348ec700146118b3503ce1d8c2e88dbf06be29426dfcc1b172a06143ee8d8f0f7504fe066813e9b6f0d146dac7230e8a11b2600c30503d92dc66008b8a900f096c07442bd97120d5c5c5414784be03a209fc17709fe00140a382bd03662dc409f8aa916022bd457c83b903a2201c44b84dd03b904fe27f8147057a06cc002817716e21b24356813f1566079c41d807d00f22b2209fc00509fe051c15e81b302ee2dc43648db50d5a021c01383b9009e228403e8079159220ec0f3813f17161a1c34b87130e4e14a26dac6ad009e150e5628b311712021c06c802303ce150c05c4d9d809e2b146098b89181a021c2b781e71a030d0c61ecdf501711ab65588b6d16d6340404380270772014c05086a90d5a352438b852896e32dc46178b691a892dc6364868f009e2dc41ab8ac516622e24043802303a2079c05c86b50d721aac37280a107ae082a5b8c04f181a2b1c5c58d07004e0ee404381e7014236d4354468f96da0d5c5b545438d6e1a3a15ec14709fe00143c7854315522c0457b8b07057a2c0c02b843716e22c24002878f1b7d2dc6013856f183237141a248a3884e12bc1e545438a862da400281470f1e13fc4518c1b16e22e3c0f388a1107610f40f681ef09ee30f41828638914700142a18b69028e1e3c27f8d9d1b6e2e2c5ca81e71146375e6c7883a9b3b00145588b5516d6140c1dc88a3112e133c1e58d418956147a67ac027183215bc6ce474d95622dcc5b68b6b0ade014c0138d9d1831150e3648005028e1e3c27f8dd7009e1d340188cf51b6e150a67acc0d183a2b1c5ca8bed1b811d3600284ff028e1e3c3648dd7009e1d346088c3715962cdc0138c19010e03646a0474d9b6e303460e8ac717162ccc0138c1919ea1d326ebcab116aa2dc45b98b6b1bab140c6e1c3b91b83009c60c83d919e71ca438b4543982230dc5658b8f180e009c2a18c18962f2ac45b88b73162e34045b5808703c2008c1dc8cf701411e3e3c780610ec233cc608836d186d36fe58384ff15ee2da45818db7886e228215ecaf7057a2c3c21c88aa9b6b1acc05c4ac983de12a45644d01956234045aa4d9b866e0cd42b184289b232ac421b8aca9b1f13c40f74d07958e2e2c0e88b329a03074458b4c0795962dc40438d00828f051c4524c01971e10dc5aa4b959836140c5c54b77980230dc1198bee961b108c3ad46c980c20d320a3c035000a1b242ac8339028e2aa45b48b0306be2c1c0d981b71b462bd43e5829115f22bfc58681d104de20025b4c0610ec1051e03c86c91bde051a564c1ed03de0bb417784ab01d2341a162c4f703e9051e3648761006a156419c833709aa05dc27f8ac9036606dc6d18627052217642b4857f079e0aec25583af03de005c06b8b77058a2da45fe8c0917ce301c027814696ef0a445828d0300a22ddc0f38b8b172e051c5ca4b7796ee2c5c137887095931b243b08ac89a5b0ebc00b4c2396e20d7c5b646c989fe0014364806100be30c46968b6e8d9300143648b09185230c40db8d8115fe08cc57e46c989fe00141a6876316de06cc0db8da318660a446968d5d03ce1b246c883611666363c6114d91988a2ce46c7c26f10591b2636481ec9a97352c6c4c535044935861d7809492ef25dc4bc84b49abb2dcc1b08b6c9a5b1d8c0db8c33036605dc696836100a62dcc5668bf116720a6406c81e7010e008c0a180099b160022162c839058a20ca69dcb7303ce2e42696cc1d186608cc5f54d0396ce079c5c24b0596d2079c5c346c787720c8a294c529064513fe696805d160a003c0b8816d060a340c018802f006a001465f84a9094213c4363842709fe2e3c5908b89081a34ec3ec4d0380ba340c3b08b05006a003c002878f035a05b40b883050d8e32fa6a2cb0306ae2c02681cd2d00ba2c14007817102da0c140028035005e340c0188d3b0f91350634387129a77001465f84a1095613c40ee83cb1146201c44b820517120ee45594d358a8602e2696c07d1609340e02e8d029a3f2b041dc8be89a132fec1dc8ac29a070d34607cc0f183a0db46064cf386ee0dac6094cc9985a0b6a61dcc2d0d8530ce601836117f930c65848361160530be584836d160130b66a883de98532c1c1bb8b0898330ee46a34c0f86c20d5c6094bff804610341dc832097db0ecc1dc83bb181a307c2af8336971b008c6924b6f97220d845c54b35971e0d7c5c54b0580ba0d346cc8ac9114913fe45184ff0a062cdc56581d1100e07740ed84a105c632fc451883b0a0e140c3aa4ac9800a1d8c2e88d1b15922fac581824b18412b261af8b0714a32fbc1258c3a92f7028c00b47ab81be35a40b8879f860a1e662788cbe8f2f134c0ee47638ec6306c1b08c368f2b1624112478f8f1e306c1ab8c108f1f0dac1af8c0c8f1b) (ReplayFast.packedGroup 6 0x35a43d580df02e20c1465f84a109560f2c4644183958e009c5998d07081a028467b8320800f000c00280070506060c57e8b09160e2c0c1cb8b0106aa0334554814b0e2635243614299860e0bea0c1c283000e000c1aa80050d2e0e7c0c18bf117d62fa4029856f06861c7c675814b019a2b020c1c3550a86060c1aa8c230d861c7c39387210d6e35243b3829900a21cd469d80b9010e0334566473586aa03343618d490ece308c3a68d9d07bb15242c94299836e014402e80cd0dc2051414c80b90496021c56785cf15a10a66675805103ca05b46b480d7016a349414c8ac500522aba14cc14b00462cc20c1c7350d861c8c6c587210d6e01441ee8c0317222dcc69d81830532384a1eec051046603341ee47358d861c8435b872700a206b406683dd04661b822a1c051183a30341198bfd036e150c5c58b6d03ce1cd40668ac68e6b021c69a814a8a87303460e805100ba03342a18ac68d2f0d541cb8bef18362e3c02886c30e421c9c35b8b770d2e0334603469780ba06ac0668acb010e02e40f2816d1ad2035c34b8b368507001c0018455073e0a0c57e8b091606308c022800306aa001457c85030e6a2bdc0c284371b6d1d963a287228e6b01740028af9006a000c1aa87348ec737343a3c4351b691cd628183430e421c8c6a487290e8a1d9c1ec814507662c2c2af833b080e11bc233819d032210d457f8af50e6a2c3a141c003000e11541cf8355000a0a0c5f88beb00a615bc1a187210e46352439487450ece05145f9855f170a00d428183d907660cec203846f08ce06740c28191086a2f9c5b38b2d17ee017439ac2ab1a210a0e001800708aa0a0c1cf46e180ba03345668087017207940b68d6901ae2ce434bc0230d2d0e06268865485070014001835509fe0e041418c3b0d7711540028b8b16da079c6df428388aa001428182828d731b442894381806a017406683810d861c7c39086b70e5210cc359c50307bd10ce0288ab3010e02e40f2816d1ad2035c5c68b20870311545ca83810f56237a204c2e71ac90e06563808708aa2e545c580511a0e2ccc0c880230d5a0e041d983bb0e82307c237855f068f101c19d428396e223620a2c5450b25001e0018355000a0e341c1800717e22fbc066834717d22b0468f8dc0800f000c1c18355000a001c5848b010ae215240668aa902871c6c0a541258ed2164a04dc0cd1551001e001838300c20e340028051028a001c61b8c1101060334565814b0a861c4c3598c07171d001e028800307060e341aa8005013613fc0668125050603ac0038acd1a762e4404383b90a0602e435d83d8800f014435a8ab11242247c559818503ce10243598de10172001c10f81428813140c0c286e10e5e1d0410583d908de11b426481d9076a102421987788d6b052c1dc86a98e2e1a1e39483da85070334028828316e62ce43438acc8507014458b82831642375455742838d0e1ad2092c061019a1aa40188d1101be35a41528cbf095212842558017012a0b9c6b281251a860a0c21246a980c2033402886a9019a1ae2354c6a915991ae62a18aaf0d6b2acc358c50303221d8a2a1c0870296009c1c0871281370144001838306aa001427f80cd158a021c3588b6b0a8600c45c481e7030a140c05c86b50d721acc37287450e5e082c23783d9039e101c04d812701ae3492358c061019a2b1404380510e6a35a45c481e50a0602e435986b08e6b01840668ac51662008c04380511712140c1c086b18e5e0f7a356c3d901421ac439a414580a2000c1c18061071a0d540028b770e8e13fc3c78c03019a2b343548b7303160a640a287648d530ee401380870d5a0e04203840d0d522ce40508031039e350a356c08707720e04356478f846603343c78503170d1a1e014808707721a1a3c7cac31a1237023bcc49f0d9d1d8e6f681e08e8f304c1198bfa8d0f036420686870d5b1c4c19043818d661a1c05c80d7070113fe041800288d30e5c60643478a062e1209fc30900ab13dc65f402f899e0f22001c3470006017c02a813f09fe021401a802f0062360400284690d59121e6a883da87bb300c5618cf517f5052e0138c18800713fc0a58055027e13fc001846916cd000e27f813f00aa000c1ee84698f92228409e813b10fe300441d43dd849617445ba400380060d1e27f814b95ee015409f8af90f9e061458381fd1bae1232001c13f019a1b2402a84ff000a0d1c02783dd00062fc46818ac10ade021c6804003800a13fc09f80550d920d1c06683dd0f92013c361871f0e421c8c67586b71b1611a424380b90006001c043821f02962acc5668d9102f22abc2aa8747091625f456984071b3a151c192448780aa04ec4504469809e051405c80871566060c56143dd809e2e2c56381e7010e1f2405c8179030a1acc5998c1b0e5e00c45f6877907b10d1e09f80cd0d92015427f800516da2d9c5aa8ab100a61b0c04387210d6e1ca405c87cf03fe0f7a0a2cd3b160a08cc6814055827e00140a2805515fa017c6c084691a89015627f814515ee1d8c09f800500aa121c5b48b031a8a15ec2ac868f076629442468b0f09f610f41a38d5107b9121e6188c2f00c211a20a2c145090e189e02f8d1a890f051402f8d81027e00142348c0e857b0b8c15f4145827e121c364876309fe0014246848b1b1e13343138005019a177c2ec85230956)))) (q (q (ReplayFast.packedGroup 6 0x2bc401180c71626021c5ef81d101a632ac3bc80a119260ecc686868f189208bc657439d82fe0306003843701810d061418341072e0e341cd839d1926328c6558caf0d860f7c38f4341850602e45a980cd17be0f3463d81b7068232bc27f817917063664019822f189113fe5a98bdf15e207443da822f03b6312417e803304290f361a08233195d0a0e1e68355050632b41a3c37706be32bc3a48ca285070a0c6578341818e2c4c2e8824b19610a0e1aa836106da328c6498061006a02140db84fe817300c41418cad036602e46518061071a021205cc283195a00c40638b1300a6034c0668cab17be2bc41a0834718be355c05c82db19610d1e1418cad01a632ac1a080c7162603345788bdf00a600c405c86c286830d841ab8caf033e324a05cc0870e3e1c8467586b70172079c5c18d991c420e74649814b195d0a0e0638b1300620d045c181a50b42328c06980cd19562f7c578850306be365c1418c5f1aae33246584283810e0d7c02981a500ba00c436182830e421c8c1dc86b70e8a324c05c839903ca32bc6b48431045e31242b383468b4301745ef80d3019a32ac5788503010a0e3e655835507060e3c6498dc3195d0d065ef8341079b034c6554341879a32bc0638b1303ce033457880870682328c2a1c0610f210d06027835f086e30f41a043cd818e2c4c0f3804f08aa0ddc0668af1010e0f34651856f1a010f361ea8061079a14ae6ca8c5e879b01842958383079914ae2aa84ff846631ea228c11305fa10ce26e8cb4879b32ac64983cd19590f7e675814b07a7033457843cd845e08cc6248c7b00662f7c358814396a609fc10a40d7879a12941e9409b8052035a022c5490285001e02b8c34800701142198b0309fe001c57b8003160e10dc3ed818515f1000e0228003072e2c0400284331606001c57b805706aa11a404d40518bd2114431287330e31001e0228003000a001c2198b0309fe14ac583839d16120e5c5808d0b161e0d542a485790b261da43b3876b19d63524394834307be0004028452b95f20d546858b0f086a140c2bc8c2d067d02362d0808c88d3009c1dc84688a531434348875288d30f6c398872f19d63524294446781be3452130c259051508a613086c4830703a400b405183060c92022c22900a2014c001804506aa2e3c1ce839717222e242b783dd8a9236f41a14045800e189c1ee800300a2014c003805f06aa1e5462182db0e421c9c35b8083019a1b8402243dd84520144029800306aa15bc1a18d490ece0f74002805306aa15bc1a187210e520f7c00280530a0e11a41cb846688d3001428383550ade014c1a18d490ece051460b85db1829119e1aa856f068635243b38145187e176c61c43d988460cea114c051067a001c02f800308aa08a418c8d1b073d08a6002800307b2119c281800700a2014c02f835504520acc68d8c470ec606140c88b7316720a9c688446797120e645c842298006001c02883d900be0d5468d80050a06014c601819d08ce1d8c6238d0b16e634ec11484371095119e2b4858d06861d1c62343d980a2001400183550ade014c1a18d490ece0514390872907be140c2808b930bb62e62152c5a5011b023411f405180060a9402883d9183a0e7460d43d9871a0e3c61b405180060a940288355000a0f6406686b5158d0f661aa838d019a1ad456542a58006001c22a805f09fe119c1ec8b8b183a0e6435d846b054a06745fe4467800e017c066879500060d5400284670866308435d856b1a160f7c612872f0e521dd43b58593028a14ac60f85c50cc2176c613446788aa0d545ca850307062e2435a8ab28867001c1ecc05f19f10d1e141846707660d1a152c005172a1e3c6068c1b000a2e54599840d0fba1f6426686190952109a0c1c40709f61222093c3b71a8d0146028838d08d1014660d83831821011669d8acd010e02e2003c003000e0e3c0288afd160601142bd8003071e2c0c1ce8b0706aa001457c812715ee10dc39a87650689049e0028003073a2c1c57c850307322c041c78b0306aa01740c180cd1552009c1dc8127033a064457f8af51a220a946b487ab055632fc58784a1095610d41e588c2824f017449c83d9080e103457a80310f56037c09387d3014e005a1ecc46f19ca0c82141c6c31aa20f620c1c177034a060c57a40518006001c1c7805117d6014c002839d17de0d545c2828316ce10dc1a087650e690a0e0018051000e0e745f7839917d200145c2850301060d5402e80cd1582347c043802705061e3435641838052103423787430e8233ac6a48e1680a3001c028818281af1034190405180060d5400286c30e421ca435b871f0d5601441ce854301ae2e3c0668acb010e009c1dc80a1017207ec1ec40d7800a000c02883550d861c8439487230e8a150c041871f0d5633ac1cc807f00f60334219874d086e1cd45598697010e009c1dc80a11a4a0c840e780d7080e049a39ac503030a11b2219c6c30e461d1439087290d6e1c7c67584330a060f641dc8735033a06446848aaf1a221eac1558ad5086a235a39ac7350f1f1eac3ee47798052021c1dc8e228e9b2d54558850307720f6239ac6970a060f6423783b9081a2aba34bcb2117fe2aca2a1c399073a0d5460886b31711060e001800707320e3c1ce8355000a306c606808300f603345ca8ac7010e0ee40c186bb0507) (q (ReplayFast.packedGroup 6 0xd8c45246bd817e035231ec63d0d792e4e0198ab2971f0d844524b8d86ba22925c5cb890fea07f43db4b89840607e43dd4b8389d607aa5bbc00b017d2dd6679832296e720340fc883e96e3019405f4b6f8996194203fccbb062501ee03d807f002d2db6383830e8e171ba438546bf8d7e0412190cceb1a4a03cc190489d8cc222725b5c53b0b792da643d867710f92d9e22082b88e23135c17f871096ab0a0410b45b9813e075a2dac5b50b7215025a9c55f0aba109259cc67b097a336432846fb8df61c2259bc649166b168c25a4b3389b2024c04584b505d63592598c4bf0ec52cb6670803715a52c860b08167002d2c5e2db85b30a81181e303860b0a812c4e18284f502d207c2587c53d0a6a185a586c3a7074216041a94b0b860a05540f64b0989ea055c0f74b0789ea055c0f84b05860a05940f64b0383c613fc06b4b01895e12ac2264aff8db6143257ecc87152a0d7464b4af9860219624fac4df13e92b4e26f8ad294af295c620823517e52bd626f8af4876b12741da8414958304543e5477985fa2b023a5c4bb0ef21d2a57bc4d319952bd60898ad295e302b4670467f89a213bc33f852295a70c0465a4ad1815a0772567c3f5159b13b423c851e959717f41394ac780ca088246bc8d70f412b0e27586649583044c0ed4ab38ac20862558c4c10bfa1b643d389f6955f158410b424d843e0932554c3e9099e107a553c5650ac219724fbc5af098e194a4fac30119d925f6263874a92730c040ef492181d6105248fc4ed0a45235e39c84168e6b17f4327443f8e6a10fa464c0c70129230e1f584cf0a3d228625583ce90ff0f2c19cc55f0671202666a864e8fbb186c09882ba8fa70c443e6cccd0ca11f2621484af079d1ed6340878c8e9b1d3432747af8b12088a097c585025d1eae3d486648f231004074473b8db21cea3c7c6830f1b0fd4292477d82360a3a3bcc7a50e0614223bbc4f119851dd63be82448ecb162c1a5476381ea07523a6ccdf04e51d1e0908cb48e87187c331426984a601ca124c26904911306260809f01fe07623a0c58304451cd639f87ae8e67162c282472f876212d2393c03d04291c86098861b05711b962ad82168dc3134c6b246c78ab61aee01982188d6f018c66041a780c6069c0ba414980ce0522150c0650f2902e601c82188037006c65782a118be02e411a8aa68b8b159c2e2401b8ba2006a1cac03d07290a2601e85650512086a35ac03b06691ac62b3804106751abe11f82fa8543006c2c480b9154e27dc4fa82250446004400585d1195e08f411d8c7b18920a8c150846d0d5b0bec2d2c5a5047d1a3e29f85370c2d171602083388b43107469344ff807e2c321cac55b071709fc10d438780da251a192c55306450b6e2a986c6828715641ca859881371344676401b996202e45538143003213fc65785a100362bc401d8039006e324c6248b53045a08dc2a98c5f18f6160c1e2846b16262e0c02385c500ee0b6c3528ca319d60c946d28411195a32cc1c58d92803713fc6578019001602e45538d1b18be08b46248041007a324c5a9809b1946006c0c68bde81370e1c05c8aa70096026c03b452b8b020e2c2cc438781722a9c0bd819517061ddc656409b8d4a33ac1c386c119560e2c1dc809b195913fe00580b9154e08d411e823b18be31ec6248041007a00e46498b5315e20dd42958ca309fe38645c144ff81722a9c0bd801a828732c405c8aa709fe2bc40a185a1195e08d41b48c5f1b42328a2d0c0b9154e16842f08ca306c632aa2d0c0b9154e373c2f08c9306de32aa0a1c0b9154e1a3c0a18caf068e3124116823718be31ec23585a117051a5e0348d1a828702e4553868f046a08f411d8c5f18f631243488069170605ec0a14691844a14d410c468f81722a9c3478ca30d2232bc11a8da118bd1a4605c8aa7068e31241168c5f00da346a295c0b9154e08d4295468f81722a9c00dc575009a006c6cf834285b7011c16d44ff81722a9c27f8c49045a317c11d8caf046e31ec00f8cb117be11ac5c180b9154e06041e28d1b00da328c58980b9154e011c0688cab06c60b6a2e2c0b9154e16860c08bde89ff02e455385c518f613fc62f82350b41171605c8aa7047a16861a38cae89ff27dc4fa846d043235e429a853704ea08940088223047e0a8c17d42db9b3e0b6a236c27904290f7e2b2821a87a7128422643cd8a6a0d3a0a8c15101d10e3e02e81ab01090d1e2ad8218850712a428f40b981a632ac1418c5f0172017c1a38c9306da346c6574347868e32b405c83550506317c02f80351bde021465783611a96328c23a8d80868f02e41aa834681730a0c62f8d571962017c0638b130172328c16d871f0e4233ac39480cd15e2034c6558d1b044a32bc29a814b07b6324c1d98035066e0e5c65686b317bd0d062b3821881730f4c0698cab0506317c2c7805f17be02e4281830d195902e605c8b5317be07440638b1319560a0c62f8023010e025c02f86ad07660ee4649803507060cd46c087cb0e3a2022141c0b916a6031c5898283068232b406980cd19562f7c578819103a2140c61d8ca307be0e3c5c183cd03ce1abc372820a87bf0a0c0698cab17be03345788341195a02e45a9819103a2140c61d8ca300ba0e3c1e686af0e8a0f7c0d58c7b046611b465784310ec10f7e3da87970f990f3605c8b53019a) (ReplayFast.packedGroup 6 0x14f43084c958aae156c1464c7b90a2115c42a48f191e2115c4754bfd85fe181c32e425b89c62ff2055c0ab002d054612d815096d714d45b54c57840e1fe25c3c2f305ce36fa408c4bd097e12ec40846c585da1b123e7c7cf08ba119445545ff8bfe2e1a223cc430612111c0f84c4d897a12fc25c881e986f348c6374c03806e33325f8cc95194a0da454947f38402081c3f947b384121eca5f7c55f06652f9e2af8c7a95ff0bb4171829294ab1b6c0f44a4f89ca2bfc0f4427584f209d214cc64504b20a62526ca5514c2293c117823b1499298652a823d04662932527ca4f046a2f9a52aca5514c208ac11b8a4c94c331341168a7094ab300c5f8823114a9294e61b8a53045e08ec5304a5394a608d45f74c37986e2a7c1168c569bd337a46ffc7e708ae1f926fec25b021203a2423c4bd0976211a6fdc4bd0976232a6fcc2fd038e32cc17d4df58a7a14d43084c35986a193a6f9c7bd08c221425f6c0ad17d937c616488389bdf01fc0f54ded897a12ec25c88be8f9f1f9c22d87ce99ef369467b4de988ba379e23088e698bf004462f4cbb99e616e2411c1fd19751fa641181f70fd137966118aaf1af2035a6f0c4d71a6e196259fc25305c12cee2b286128d5b039417d42af802a097c356412f860204ba072c2af01c917ce2f984b4965f2cec59f822f165d098e2b2854081cb039413140af89ba0444057470f8e1e1d0a6efc22f1529193627a8daa84cf09b4133864c815f02bc0ee479d8b161e726dcc53d1b7137761618c928df70b0c37d4ddb8662010a2f8c5f10c2536b63188dac8e9b17f426180f90e9937666c88cdb0e69375e1678cd70ec533962dd86548bdb17b431b4671860e19c252ec5810a811c061828a5c83430684369464d8e021e9c32643e587ca3392137c6d1197a333c1378cc68df71bec14f4acb81fe2b2a37dc6fb061d37562e8806e9b23131407f81d48deb1b440ea46df8dea1b7a329c4cb0ca61062301c03907bd17fe6c88ba88a5b180c29685fe9b9f350c51c4dc5851e00f41464dc389d607a26e0c2ff0c1a135c32e4d3985fa34e26dfca3900660a2a69cc1131b6a1de265dc313197634e2534c23314d136de2ad85570521343e61180d68a7f14fc29d863a99fb11cc1fe8cab865233f23d8c7b10cc928e61458da5043128de1fe847309aa0ca4212416582ca057c00b48f58c8e32aa479c4d51a1d16965228a39045e28da048c0910b49167647a88f2825f137c4fa812f0b3a01ba47ac67711e933762f68cdd0c211b2e36f81a18d9606826dacda501720a2a390c4eb19721ea43904da5851615941474d9f81d62b4a657ccaf05f5367626d85bb0cb900ae1db802a94bb13d40b481f48ca71b643294a4d94ba293411c8a629b0336043c982b89b2b12c4253842699af335c1894c11898a30426c8c22f173504be5fb812f00dd36161ad8a869b03096415a469f812e1a7a329c7a70ca5018e0f88063197d35be4d589ef0472260a37cc6f90d9d2fe66288a69046e2fe26b4c23917091a7e34f84189abb01740b84c35986a1e9a6a8c251052530fe26c8c3e9a7313ac69c4d4b898e0eec328444f9ba233a41108069089d3516165831282cf059c0f747c989aa1f2202ac4f706120152338c6310ce134ee08d82909a6b16a41234c478c1a311a32dc5bb0cb530ee0d781f08f6330ec3d84721864a1c840f44d23877a318268fccdb0831228625088a09a2b12dc66541f382a607ca688c14d0f21342665d81e89a0f11d41fe8d849a0b132c0ea8cdb198d340e12386e90da93406034822499f313dc6614cf78c220a3a67ac10d023a005a679ccd70629339619480d699bf05045ab4cd3812e091a02acd0500ca0152666c109002d17de0f880e702e1097612e85f68c7b18f46124cc9851a0a3c660c03d04311b36366870c9967096c00b4c2d89aa0ca4616842499632f7c1494c3d8c5e30f2657c3ad075e08fa656c039068d32ae12e82fa8a7314e429a863a994701fc69c4c9399760c3a63dc03b0675317e00a81708be717cc2a04c4980be0882623c329090210aa13ac27505f5310e27b83090ce130fe09081e2987b18ac2a04c1589b2305261dc6a1062530e6382830e986b1a8418a4c338dd2091a618c13103791d1e17e8746985f050427481e8985b12bc1e44c2985a60c5a2fdc5fb0eb92cce17e8cb496071374581446986ae11a23a4c37d0e91124e0e38b32876b124c1da40a7801a029a5fdc4e117f52cc62b5814485b708145984025804a0b6a192c4eb0cc500ae015832496ab15945aa473589861cd2613c3731bbd30960148e008e8f13643a343d98ac60f62611c04106812be626f8af8984301b46c04c1f808235ba60eccb90f5213ac33181e90c3604c422645b9899216e260dc4c91b0616e260cc4f108fe148260bc4c90626335c2dc4c15996a3594045811e9827130c608c0f703a91d0e273874287d3133c1f4851c981f19e4271850c981b02b45604c0782721442496c4e1097e1432495c92d125612d2600c2fd03bd1afe04380230d7d2ffe274813b03d12ff62868d230cc52fee22b8cd297ef13dc184866c887f10fc33144198996075a19cc03f08320ce25f6c4dd1ac90b1618482c48e93152438d8dde87b300fc1ec439987321d225f5c13b027a20e25f4c37711491236229852309191ece10382010f652f7e01c8ab2972b))) (q (ReplayFast.packedGroup 6 0x116000804d0c6e216419e82150c92190c32280530686174c1ee804513ce27bc4a083fb1676031c4f583a30c96226a1fdc98f134608c4063890e808b013410a804487bb16242e543438c6e216413e405380a611a2000c63710b219243218001068616f44f840458ade01121a1c001009a08542a783b70686244c010832319d61da41ee8021042a177c4ff83e10a0e25a21eec9e90ade05121a1c04d076e000431b8859042a12cc25684a709620d0c4f480c7128a121c71b4343842a1924323855b1b450cfe0668930800318dc42c827d0c6e2164026833d0ef608542f280010a6a02e41a1893107720cfa1a1c04d0c6e216419e8215076e0cfe44b86bb07450006339804d0c6e216419e82150c8a0f741db88b7112e0e7c22a84870b36153c2ba800106860cfc389805709ce1a2430e83fb087d0f76026863710b20cf410a89e707ba24c41dc814b112e1c4c1d18d490d8635544c843dd8aea085406183dc8ef71924323855b0a8208542ca88a4809b085432486470c8a01344d9855b127a26d42e685d7136e26f42a0857f0b2a1dec4dd493d809a26cc2ad8637135e216410a86490c8e368c1dd893c9b47368c44b493d81722492026c63710b208542b7804d127a38dc392876f04fa05144da466187760f6a13ec6490c8616f2026c04d133608f471c404d8ade164431b833d042a191406389070746013411a8d13130e1c94032827d05421dbc4dd89b7114e198471d85929c73031c4834e3780a6344a495c9df17be24aa6d1c5950a81353e17584a704fe06c409480cd1ac92dd60138e388183062c0604b6781a6243a31bc3f305f1163632386450b1a0aa431b45478a8e15bc6de49cf846a261a4e0c2150b2526963b48b3087bb250c4da805307b90e2e01e838a927f17a43444905934a08f448848c98bba279a3cec6490c8e150217cc8a5042b08541aa88c91a1a0be43ce85e1120a0d8c1ae89ae920b242c1ab890685f308541aa88c91a1a0be43ce8909135a0dbc2f089be9193308c3ce88590966129c2ee8cad07a1216625984a707962f7c1e4479d8f3a085417c8c2316e91e7610a82f9184638dc484835b120d0a3e6a7890b06d226fa10ac21500b6017c17c80d30f3a308c14785d110b20d5c49f898b0496275242cc987127a092c4db428f9c660a3a3cec0d305f21aec2ad85671c66270a17bc9c3051f26cc1ab89d0842b0d54019808505ee12cc17582f510b2270410a8905051e307a10ac4b305ee0d5401988591382021417c82eb05ea1e7435381b7119236d410a48c989660bdc46488589383033c064809490b300cc1aa82f50962005c5b38858920b0be4611879c91ff0ddc1af89c290b30be41aa84b3094e2e4c06980cd079e34343cec79d10b227041ab89ce90b30dac1ac89be8f3b26b44d7835f13610be61aa82f70966129c17a84b105f223fc3ce803300c224145c980d3019a031c1e780951a1a005c42c8b679b321a9c074428f9b460a3a482ca5d120923fe17c8a5d11fe241661189b28eff1804344877e91ff0be41aa8235184636bc4c3479d85f2308c48346958466241217cc6490c8e39141ba8b670dfa15042c382f900ce018447d8e4912050be6722837516ce1bf41aa837106da1aec48186470c9215042c38913095a129c25982f90f3a245c485890d0ad2152434a834d11fe10c414e8233120a2cec48a85e90c4a1e2c3ae859b0bba2442147c6a7036e0a3a5b3ce4506da0dd418c835505e20bd41e6890b10b200cc03080851b3206dc5b3899f0466262a1e6c535052a0f340368061120623ec2ea8e498496244a722ca5d06aa39144878061079a297472286bb121d29762ad8a5c9c8b0dcc1b7835513a2277434a8e4519d217540658e479282263c12589e89c8b38fc17882f51b5e0afa5b3cce916ce3082721c3a7069d2f9e01081268dfb19243238be68bf71bf42fd85b09c7f191c3228e3e9c830d6c6124e3f8b16110431a4e318c9219147184b3b8c8e190c1408b3a94bb19243238a5c9c7b037c0d481709c7715242a289bd0bb626d271cc3bd0645106e20d86109c6f0da41ba89ac90b321644d8836d139d38d64d08365133921661b88377135d1fa63d987e910b138ce719836106da26b2719c9bf06b626ba718c5870b9538be2a6840b076e0c7a5bac9c313660d7448745478a92151c4dc43e1876e153c5ba83e09c5b19e4331400186ae0edc2a7834300020c8a715c27f1af12e162d2823b046a2e12714cd2f181d34062728d328eaf1c1c38686d1197a1c0c3ab8cc697f3086429a8d008c070a04301442f80ba00c42174a5b97f208c41158a5a9ab702b406b457b8af6356a713c513040e33ca712c4af094a1092711c4d50849074e0e98ce70a15387609c8a4e9aa71d8c6a98bfe8efb096416a877c9c3316ec33e86549c2f16041a548d78e6a17f446b4c478236311a053c1c7014d384e0fe8bfe9a23042c6884c19899a30623d5c4e30f561432708ca7f06da2a7a707c28d09fe0a2a706c011001602c20a8c10902a1215e27184e509c2215a705c5630675336e66d897c97cf163c2a043c7878e2f9a704c23b045a31523d5c7ab0ea1381e17682e3051934be69783169c0b0ef455d4e0389be197261fc2fd187d38061ba8c849b6333d465a45bd8ac216f20a8c40302a1348e68683331a4e158c1484ccd8aba36c42de4cc99992) (q (ReplayFast.packedGroup 6 0x26244e4823105022672026c00114ba26b42ad804507aa216410a86490c8e19145ef85cd124e175c4e383b9139a15042bf8595113a272a013c027000229743638908804f01141ea88590002085402689ad12120d0c4e280cd124e009c1db82eb095a0bc425389611aca0f840638cbf0fe5013602283d510b20134028812504fa2442092c343067e0c3418f81250686277c323864913e2161c2a0856513e6102c154804507aa21641dc88bc863f192432389b5136e15842c38540861b01141ea8859061a09f44da430d8ad6011410a8549024a164c3b48ceb02960c3425984ad094e12c4495430d842a15ac02285490b261dac39483d510b209f435989668553129c2588d9505121092092c21506190146026804507aa216413e89e6809b01141ea8859042a192432384a709620144092804d136627a41db85870a8215944f5830d13ba109420589dd07aa12b425389650a3e140c45d404d842a01344db830d0c8e19242c385410aca26e42a28215094e12c44d884251aae261c2b885930eda1d14154823313350aa602282151a9e257c4a68503081e0644237404d808a018401983d510b20bc425382f509620edc1548ce90dfa159418f84250f2a27ec02689e0863f01841c680ef010a36640db82b883c3078471742a9808a00cc10a82a913260c7c4f080cd126625a4013850307c10c7e030838d010a08cc0db89a6855301141db854507aa216410a86490c8e161c2a0856505520be4186c38d11490be64ca84a70c8612c4212898d081622fc2e9864b13310aa62b882330c8e19242c385410aca011410a82a90e36351a154c2150052009c154871b042a0c7c203830d08160be2186c9a11a9e254a154c061071a1a9c066891c824b014402282150c92191c4878913120e15142c383b70a82159448a82a911f204940a287690ece33ac2f38e2f184a0c7c48688fd0bf614c418689031af209fc34a430d8b0e33a4036829706a610c42208625122d0496092890e855315140a58ceb0ed2164c092c571120602e6036879480a301440228907076e0f5442c88b280a3014402282150d7614d428280b916621dac39480cd0cc2249205cc2150d761594028856b071a02e410a8045024a0aa4675814b05f3033449a42a9867a38ba092c045076e15ac2a2821513c6049418f81e199d602e2092c3b70ad615142cd8215166217ec3b440b98ed20512028c0330432018429a8565061a27ac02289b3076e0f5442c84a709622774212804d881622f2022c001008a01440268b6714ba0782026c051008a013400082150c92191c05c89ad1386153c2ad8125072a2cec4a789c9184a1c4c2a082638ad215f42bf89c71396166c49f412580022674092855b0f3904962c18231131102e60288a5d0172268c1188da1131d02e6022804d14ba014405c89e90b3626cc2a78b3b13d604944ee8c2708161c5c38c87730f0a178c4f7864b0b6214b41de82651af224ba05cc5d5008901460228051017217544db40b980a2011405c82630552175448942a9842a0e244524263800207860698908817301440228001017217544e340b980a20114026821501722cec2ea89fb0a8a078411a899283c333a414b82a913fa15b42f485930e921d9c4f085e7070a18942188c208173014402285d5047a269a028c04504c60d3c069856b009a014405c8ceb05f2049411e899b134226a40f0828912950be6022804d069e098c2b580d300a202e467582f9047a266c61389a085f301141a78125870a0be205cc56b0a8a08540924051809a151410a8125120e01342a2821519d61e045ba88f9017235e42b2805104ca2454205852d0b5e0c7a131c34f01a615ac0268545042a0f343b48ceb1676098c21f8907122a2dd461288f91c5623f221fcb3b19d601342a28215046a261c4ca8b75184a248c7158948879b01342a289c0869f034c2b5804d0a8a000410a89ad12120d3c38d821516ea249c3018d79139209fc612894e869f08f44ce433d99d62692131c4ad0962163c674806d0ee20aa41a78353070a1132028c90d070a0f32026c001009a17744e2404d94ba23242ea85dd136a27c42b585dd01a6244401082150c92191c48282351322163c674868d04c60a5c154895b13e6006c452838513be10e40284045800226fc52e89d110b20854022892904fa274c026833d13ad01364d78643077a232c4d7854916ea33ac3b48b3113aa192c2e989da808b00044df8a5d13a226bc10a80391af20864132856513ae013413f804512a1013600089bf14ba121c4e840458a92309431e8ceb0a5e0492000c637009a000402289d10a920cf44eb843f125235e4243827f12a2390467587690ade2702243c99f047a0334485443f8c6e21640268001008a274413e89d30ade08542a483fb8e362dd219ec56504322d54019899f047a242a022c63710b209f42ad8001009a18dc42c82150c92191c4e985d113aa15d42cd85410afe160c4ec898b008a32b449440458a9e19141de8b750e263524344857b0c3a2332000c0010ba2013402283b7077218dc42c821504fa279c49880b9018615944a185471c6d011631b885904fa00042e980450002013431b8859042a192432283dd067a0fec21f80c3124608d406388f8887f24ec48d8235019a23ea1fdc5490ade36f471b433d8c86279c4f7892f017215944f5864b1169) (ReplayFast.packedGroup 6 0x9b602d80e701df000413680ef12e509b60008239046625c2135c733089503be11c822f1309016e02d80ee837b0b2c41140ef8002260407389a301de08dc48740ef81ce03bc0de8e1f01a636bc01a82f7114906f60008981134608ac4c740ef81ce034c4e880011302268c17584ad094e0bd44b280ef034a06b41458955196a277428f826b0a061ffc0e880cd125d03be1788965095a22940f8895901ce034c4e880011302268c17584a705ea03bc4d9829b13ba147c0de850309fe0a344f5826d052620c214dc0e712ca12b417881f112b200044c089a305d60bd40d9828b12aa09ac0638789128103be4ac89d1000226044d182eb05e20bd418c836b05ee277407781b313da0ae41458955053609ac415829383ce031c4a040e780b2178c452805900b60cdc00080e71302263c14e8293045a243a14ec9d10966129c4ee836b06f223fc4d9890f00c200d41594293836e000425982eb094e0bd406682df05ba176c1e7829d05ee00d42068335083a0a4a14ec2f105ea38fc3648443057d039e19b805b06b2262c1a2829d06f60db471f8903130e1034073435980020d641178004856715542ed80cd05650d661b08059000212cc25684a70962359c20883591c7e08bc4bb435980b2359c1ac8411895a129c28f435986da0dec0008359081a08bc4ba440d8c8e190c2b1841a86b3016c19b840d01cf0bc417a81b706b20b7407382f6881b0004117890086b3000417582f500c206dc2aa8d58866f016402d88a5066e36bc17bce3305ed0cde2ed8daf06b210340668035066d103614789d1121e0d8c4e143378966129c1e780d5066e017c6c44359896612b417884a7018601941e78225044214d4153833703e2003405f42b3879e0aca1a2c98f13120d844c542b3894e12c46cd429d93160ddc4c640e79c420afa02dc5df00b300044c18411139a1a344f7805b12ae0a744de8553068a27941ac8da70e263524073899900b215ec6e684310d362812073c0e70822273434689ef068a279402d89570002260c14e89bd0aa60d646d387131a9210d448c840d0962129c213846b0d2a0acc4ae85bd115110d60008983045a1c544cc858d14090d1614e868d13de0d143308918868b039c34689ef036e016c17584ad05e2129c2f080c7197e25bc2c48cb50fd10a7634689ef0822039c0008983095a129c258855914a20a740a18583133208b448c8e21036e1784246429d8822273434689ef01ce15645288a050af2016c4ab80011306192432389e5086a1a9c1a287230a82362c2c18999045a016448c8035071e257414e81028d4f279434689ef082227341af85e113b51a6e32386450afe18d234ac4ad09621a521a2c57b068a266402b846b12b91a56235858d08a50da61b488a48d1b10444e68001130608ec48c80d3171e276a208c001130610444f7822f0d19104602d89570002260c17584a705ea12c42c08d9314060a4c1388695137a10b420888768d2b192432385590a811a366d789988d130dd445240e7935600044c180e7046e2462073c00101ce35ba02dc0011306016c4d58d6f046e2464073c5d9019a039a02dc00113061924323805b123208ec11689ef1332160c2a085590cc317844de89db0a8b0dbc452405b85d612b417884a70362155402e80d300b607d40668d6512de16243f440e793f200044c18241126d038e07180e705c632d21e0c2cf0a8902ae18084df09fe0f0432e40a5814a02aa31ec0a912f518de31b8b57147605ec59146379632287c0bc8a2e8bf7003c6c645e78cf223321dec5e7077a2bac1db8ae4877b0eec1de8c848bcf329c57783b9191d177616683168baf10f45e145d58e721cb22e6c6b90ea516f621e8a048b630b3c18945958e2212222c4c4a7095a148a125cb9f17c2092c57d45878d3619422bbc36106f629ea2bac4c307f203e446b43b587f203dc1da849e8adb324c709456598da31841ad8c6883a711840e9454f87720edc55e4547976a38145e7454580fe384a298c45d1a7d14be25f8d008a5b0da453e4487840211742438e128a4319ec327451d84023402282c5bb13e9121e36d850a88df2be42ed865c887f364439d841683c70c040f1443786122c1a212c4dd15a1102e0ae844a87bb138c71641d3840a03dc0e943cd809a2d721c2c4ed08950d3e27884d30a410d0e26884ed0a390cfe07b8b24867b0dd46c2432799b616e218fc6d30e721052186c3bb17750be63688cbd1a961062154c5f901d63412151c0971a3e2dba13ec411064d052e0a5836d0e35098e1518dc6842b017c2aa41458c1a1df2092c54f16e901465ae8b5b0a022d92026c04d16b210e45e3404d886e10d45b14045899a147a013c7030a19000661180011b4201340008a5d004e01c4022821500a226cc4c780210a9e0edc19187130462268c59d89eb1c6227a472385771366153c1ea80671c6227a42cd86890bd227b42c58e3f1c85014601389cf008a0134000802707aa216410a83b717ce33ac3b48235047a261459d81450ada15ac4cb89931c7e0be2026c343000201346d08990809b0d0c0008a5d13ce08d40134001808a0f5442c8001009a09f44e2404d800226b402689c3008a009c10a86490c8a2f9c67582350ed226241ee8b31138d013600089ad008a01344e283b7004e008410a854f06461c4c2ad86490c8e1b942a0858304c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0a014c1250081007e2f0802b1656001c5de862714922f441b7801f175e08dc5cb805b00520f146568afb157e011c04383b900ee1a9435582af0141007e3138a4908d62d8c0248007177a0dbc02d802b165600a403b86a519d630945f18065157e180c00f8b9680cb001c5de802516aa2e5a02dc627149200ac595819302f62ebc2358b62805700ac3138a48805717845e88007177a00841b7869716c601240158b97072a0a245d78be3030e154403b86a519d60c8c1db83b900362f7c55f402b800e2ef42f08bd106de1764015801a803f016c2ec801a800f001c5ed801f003b2924063839e800f00740328bc7000e2e5c03487250ede152c1aa856f0b2501a600f8a49003a0e4c5e88065178e17dc0638afa800f159c003803f0431019600f8a4907320e0c00e8bda803f001c0348bdb003e2e5c1ca8baf04622e7c68d80650989007e0348bdb003e2f1c1c386a8803f007c003806917b6067c5eb8367045a08dc5cf8baf078a11ac57d8b63031201b435140698286001c10d801d06560e445eb8235173e36845e3856f06aa159c10a838b0d6201a45d7840701822d8a195c21b046a2e7c6d0801d0b2201c400383a5047610743588b9684370074003832b04762e5c1c58340842b001c01f823b0d222e5a0a1c23b172d0076003801d175e050c5cb823b045e292410a8b9e8287159c1c5401d800e00fc11e8239046629245cb8b9f0ece159c2e2811b0435001e00e8bdb000e2ebc11e82391492050c5cb40b98ade02e45e34007800e308c5cb4007800e15f45cf83971492007411d8bda872f00d41cb81b71c3d15f600e8bdb184608bc5cb404181a22afa003c01d17b6001c5248041178e0e766d08235173d02e62b8856b173e02e45f04041800e292400e8bdb00820d0611e8bae808300745ed856f16562f5c0038a4906fa08ec5cb80411a522f8c207839d046a2d8c5fc8b9e800f2f5c0a18b970afa2f1c00e8bdb0ade0d042a58239175e36f400e8bdb0ade00d40038b63071e0e4c3b8c0c717a217dc57d457d82862e5c00e8bdb070608bc1a3cdaf173d0d0600e8bdb06ee092e0698bd0828700d41a0401d868e00740a1857d0b06092a361c231173d00761a3801d14920e7e2e88627049500765eb8347165600740ca87710bc22bec5e88379073e1a8e02380770d4635243618d1b173d1dc65958bd7032a00741a38afb008e1dc45b1806b00d22f1c5cf83671bd51dc65958bd7032a00741a3813117ae13145cb806d0d5308b45cf406d95f6011c0368bc7009a0d9c70a44c580e232b42f080d4868f13145cb8041068d131626283c5173d1316063822d14910e7e4a38bc687132f5c2c88bbd0712034c1cf438986aa0e245e884c5173e15c41178233172e2ebc5c98d2b003607845f144c58a92355c5f0856b0296033455f402b876e1aa40154417898a03fc20b476d80160d323b5c3011c050f060f781ed09420f020b8c00f001605c23b3c0331c3d1cee279873a8e9b0804382870719721b44288817f03a91d262dd874587da356a256c205095909f6014827c867b0db419e473b82ba36b22d3c67d0b4d140e27a85028e5b080c608414585fe05122fbc3611c6d0f0e2ab8d6c81cf0f0c07342678482099a190c0630bed0abe01483208397072c157472985fa36c2223c677186909d627b84468003000413a47238582298238dc4f3096219b238cc67d0cb515566e48555027d1c5e697850c8e2b377461742738586094c139446f8602137c23746fd89de19ba202c4050e5d1b6e0d782dc8d9b1a045fb46cb81a6149235fc3f907bd1ae627881f08d6f0fbc6b143e989de0fa2359c3f5083d0fa634083e88d4f11dc292469b84a61d32290c4bd0a411a5666b8c108d1b136c70c466589c61992330c4610689186625e8c3483c7137c0f142f787e218620cec46105ed05ce0b981910336067450f417382e629bc0c78a2682e705cc0c68b3c830b06143308181031a2c6a330c185144e05e451841858322066c0c28a168b4b2e142d28b9d045a2e421aec66106ba2d341b78b4686bb0d741b18b488cc3288c5108357144919761708b6c8c93080c6eb45a78b66192433784a1095633b417385a68c930b8c1778ced094a169a31acc3d1a3916f6316843480ff01fc0f4457b8022002c2bd449d877e127420a459f82761174527458d8976080433d85878b5e12322bdc4f103e602f40f7457988ba14322aac0bb0d6d154e27083448a07100c0b0844c896318b43148540895b117449644a7897e081c607448d8f9a0c52233c6790b61068e0d186cd062510fe65c8510886b13cc334441b83fa1b2c0f444118da232f46678cd10c9d103617f865887bf131407f843e811715bc2a4835b0b2500de04580370d6d0f1e65f83c185c635921acc06706990d1625c850c867f333c35f8418866f07f41e042f7840a0cfa17ac4cf07d6148a15cc14f02b20292159c4e514aa142a142c039050a0f7a14cc63b053218d214ec03b078e0cec077c5630cb9039e2cf8d5e80b70dbc015405981ce016c02c80ee851f10740d4846684db12f4271858680b3229402c80e700b609b46d78591053a178c147429d85e20bd402f828d1c42034c17b429b8986235a149c03506690a363c982b9044109b645280e700b609b41468001052608e44bf4293851a00041b28daf047225e2146cdaf1c69) (q (ReplayFast.packedGroup 6 0x2e922d1c68f0ed5024e2d180930761175613d85f70447088c2ea45f784f60b645d845e189ca20fa2eac7c7059e21822e9c8cb10d21f5412588bc87972fdc2e98c4285430a841e543d389460f4a1e5c259057d08f611e823086730f2c19c83ce8a5b2bf419e852d18f9157e2af8874849703e412545a7865e388a2cec4a50129100e00a84030e5d04ae006812b03c5164e46884610fbd164625c84bb1179157e44888d50abe23922bec2cf08c21c5a2b8c4b9097621022b7c8510ad717f4419456186920e822afc2c70d351556009800b0255038600a80e10d5d151e65c82cf1871123e6f4848e88db12e425d88b884230844109854688031004236426f84de0c4a2a8c4830511011623f80448a97152c43c454f865a035a2a5c5fd11cd1526272884a8a8f1a4c37f423d847a29a2295c6471a31012e02585468a431ad46938796853323d414c44c58596328a157c2af0c9d123e2448bd888db043c655446b89aa029419888a28827162c20942e989e60b8c174866f166e1c6a234c4f307fa135c321865519da182417182e90e362cd4337442789ae34dc32a441386a633ec03382c48813171c2d344078f9a16c21fdcc2314990fbe31e8ce0877f19ec66c8520872f0c242aa41df83be2b0417282e30152028c1cb4153884a02b426e80af020e054a178c11302a21de431e815b00f206ea047c4f507fa13640e381ef197e0f1c59082f1011d0e7e27a839303de0e7c1e3421587da0852093c157160e2c2417682e3077e049c65a80a9094603a41c943bf8222041c1c9413587fa13641df860d1b82048461f813508590f8e33e89f515f216cc69b83c18b9216f20a4c4f307fa0c245908c4303ea1934229847302910efe26f83fd0c1a04842398428873f028c590439d99aa25f21cdc40302c204344034399829e056431e43979a220e4c0f981ec872b0e4c1e04389882635344fb41539aca0b8c1c981ed078e054c1c481f2872702f4247439196160e3c247405b871e0c1426c81ed197e057c255863d00b60e2a1c7c0bd16090bce1798094871b12f433d850c8717047c3e543898956016a1aac0bd06a90a7618084df053a078c01f83d90676157c3b540379b9633845698037027d0e1e1df85d508290e0e1d6854084eb04fc0a4827486ab02ec08f8424869f046400b8331084d0d1e01d875a868310e4192432b85c61b82151c44b0b160a5214bc65f052e0a8a191c2cf1b061d8a186c2cb0563080c34a42a38c72187c00342638652098c2fc8c2d1c4a16a41518d3c855f17e432885a918590ab627884d30a450a6e269851e8513133c1f142818b3a19ec33c88f684fb37043068cb084f3190432e423198f22a941188c5c84c713546828cc701d61e9434f88a28497118439a829b0f4a125c381866084470b2c10dc2c30f850866455845f11cd016e31e84090129012e025805a842f041c31e4215815a0c0426f85bb1b3a1d2445083cf160612bc580837f08a5078626986b281c7071c07184b4833f16a433989f4830f05c41c7414b83fe38720a1cdb30cb1049e0ed81dd05c612840f8412589a21aca060c4db19c902e61f785248143134c566408b899a122a043c4f100ef13441fa8d7080db177c6ea406994ae01a462c822d154101a611d822f14c901962ef85d913e9017e17e8bec80b7153c55b4057859a306a029c09f1a0616e2025c5470a9e0c32024ca5b18a2302c1168a78808f25f42d787748083134c6b185e3069d00ae26684f1183211fc2f1851e805312f433d848c804b32e43d48dc30fba0c9200fc7af1ba219a200ec2b1055a0bea003c01d17b6001c5de801f06ea29241b6824a803f00a400d8025003e2922012c02b173e00745ed896b12da08f411d8baf00922e5a00fc029003600ac5cf801f003a2f6c0038bbd00822e5c11c8baf07120e341cd8bc717a2033455f80250e2635246898e1b00ae2d8a020c029008100ae00e8bdb046a08bc5248b93172d00a600f8007177a00745ed854900522e7c11a822f046629245cb8baf071234ac1c6839b018e2f8c5e38bd115f60edc2fb80530e3e2afc6758d7904fa09fc5954029803e001c5de801d17b61524014802b172e08ec5248389019a0e6c55f814b17a100a60038bbd003a2f6c2a480290f2a2f842b5869100720fec55f4029803a2f6c4b5896d0022002c02f8a49047a2ebc23682190a6a14dc111823f04c5007e0038bbd003a2f6c2a4896b12da007c524823d046a08ec5d78b9f172e00ac0238bd10092006c2c9876919d600a2024c5611566085c006800b04f2089429d823f04c60882023c049178e00745ed802b000e2ef401085490296022c55f8769008e33ac093801a809300741ce8bda808f00745ed823b17be2e5a015c01d01722f6a00fc01f178e001c5de80cd018e034c55f8afb00a62f4200fc347003a2f6c0038bbd0ae200ac5cb803304662ebc6958b9317c6006c00f8bc700c2034c0428bd1036e07845eb401f800e2ef40158b97003a2f6c5c9801b019a2afc09287131a92007a020cb93003500ae00e822f17b5007e0698770803b00740038bbd003e0dbc020401f808e00ac5d7801f173e012c0038bbd004208b45cb83950dca2cac140819517c6188c6124047803e2e7c023822d172d011e5eb855b0a562f1c00f8b9f0096001c5de8cad0bc22afc2348bd0808317845e8402b803e) (ReplayFast.packedGroup 6 0x74e408802d0396074c462438b8396203a152c491054a14c217cc2f911790a960e585e68427081440741d3893e15e20e5c02d0b3a19cc1c583b50396236422e89f50b6e2be40978409041213ec0e985950a0e181a0e9c8d9025e082442688710a8e384a0e5c3b50716167401684090ce6074c0378bf70b92084c17f86070cae16dc58b8c3d0395084e104881710e20b3c60d41d3841219cc25d84fb0dae236422e852b0e2216544b181d3102e234415285b883a712ec10987f903a62142295c4bb109a205c09a88708a0f172431a8506876b180c2ce438b85d21672152c6cf076a1b4a0d0c0f5034109f631d81cb80de171c5fb8309039219142fa82fb047e188413e416596ba16540b2412b8c6a17240e58de1162e14ac152812b047d059611182d916ad016e1c7805b017630541c5811f05ca02a431e81650f210ed639c81c3076915e627085788b3b12ec298c02d11b21384162c2090a6109f662f82c482430964090827d187d15d604885528abf173c31a448f89f6123a2a9c53f18850a662c282988a831384298425784ae1bba297c7590d4230a2070c64319c2028c569830109be071c182838f0c7a047c39480e10b66168a283c16f17d62d72280c743107113f6382831483170824422888709ca13120bec4bf09ca062c286871702fa293a24fc7530da2124e407876310d111a626b8b5308d10fde1fb849e887f18f401e43c78b721ee20cbc67b1051062e0cb83c706261b3c0c5843e832f144c1e3819706250b4616f8bb105a235d20ffc1ff108909262d7863f0b72027c36786d50ca601cc3748248890f1b4460844678c822cfa22cc4bd1195112641e84650f7910d623288a488371a54224417d82fa1732201c2050c1d0c8e1018322830f06ac0c3427d85fe09f21f1c67b0c310f1e25f874c82e705cc348439f8cfa150218ec4570aa50a5e218829685f311642ba42cb8412119a133c63f04cd09b60ff859e84bb19d4136421389d2121a0fbc1fb0a5d04d60fb8d5281c712fc3aa40dd897a1c5a016c02d1165031633e840904b900b6071809d005a182c470409d841208043dd402d818a038c016867309fa140433c884d0fbe238c13d888d059604e4603841b0dba03ac36886e70b72205c4fa81e30b52334a016c7df01c60be429388e30c8212ec218884d038a1d540de83150b261c14384813519721ea403988710a222e0c56183dd01ba17ac09b818902fe02d42e185c10c4a1e2c3ae8d2504260c7404e802c85f3100c204867d0baa172412ec2ff072a181c25186570b6e2c5c258825c856719ec46540e381c622ca10dc4bf0e2d038e06280e30566141c103820904361eda159c0e3018a13d427d82e9056604741cf8b1304460b6434283091b96018c0b0863d156a0eec2ed8baa8567038c06287df102e238417c87071851038e15982070412038c3db42b381c60acc30185268567038c3ef82b30ce609ec40b83c711190e5617f86070cb10ace33e83090925031621a80c5072a0acc174c67b11c10ace339860305660ff426b8469081216dc17485410a7a3782159c3e30fbe09ec2c88593056604e444643e38f7a211425d86d70abe37cc1f184690ff216a4029455f84f620e4165850b0eb21a841874491897622ca21ac8b3072a124427284bb1a65100e204867d086a16f431484b1162e100a248c0c51099074e25d81d2818b031433d859d11c10316459859d072a17dc248811d0abe2c4c0624491872a16742fb864d11c20c2427a811d1b9604fc0318161017618f41c5869f0922118443682cf07391a7e3a98cbd12f919363f0860b8b5e00a22afcb13023a12ec10d855f09c6143c3ac86a10b62351442f45f791c20c9c40b459d8bee1674301c67911c517de071859d072a180c40784bf0bed180e25d859d072a17de47184e31a6516761ca859d0ce609ec5fb862d0c52150458b84690736164c301459d916600dc1ca85279976205a249c4090e3616dc201c39b0ba90f1e1658c1a873f047432640c5818a17da0e9c09f03a50e6e17f860b0cad086e3f0811d16260e7410d87c4872b080410483950f79031627a83fd011e124c05e80c507150e56104821d01c62c4c1008395023a088c3f5839d0fa9038e27d80370806038a1cac6790cf61fb43de80370fd5087610481db840e1ee2047c4d909ea023c05483c6823b13d41cd811d0152028c1c98b2103dd047627a839b01ce0e5459083930439039e17e811d03b5038e27a864313ea137c6708b2d01ce038c1cf440389ea071c3428d6709be0c046708ad3165a0e7c086852701c6100c07385a2843b32fc177859d078d00f667a81e28073087401e803903c51a6e2508dba8ce313cc33845ed8b1617b234bc4bd097e209234acd0b089517fe6d78733057508f62ff823d046635a211ecb9104562e72118c231047a29e411a8c508d270014349823904563152349cc6d045e312a348cd7d143228ec0cb8a428a83102425885410b9210d2337c37d06e229f2307c66119ce304a2d3c60f0b4d19a61fe844900d636aa32fc61b0795197626d8bfc855328dc1548cfc8cab0a542294651897220722b7c56f10b50a8e0ab84f50546361a301c603088b11146e545d58cfa1752326cb1305b2088c5d8426f8ea61d64350826e8c4f00d401f81ba8c4700fc09646098a6a0cea301c2d904462e9a2fbc22305b2))) (q (ReplayFast.packedGroup 6 0x2bc440b40f789c603dc2dd8dc1040e164c29840f7840e129a014ce2701ee2352011c0230412081c01486790cf6065c05487ee8053081c01480db8152205a014c2090fc608243f082090052087417e8747005a12f427187d10fb61f644be85af073a011c22b83f90f361e843d182c1041a1d2c3d487390dd20f7412382f9077224841304029840e082402f87b8804713ec1408029004602a666587790152028c0f740238052036c011881b19762332222c445022e111a06dc029062a1c1c3688023104e13ec25f81d7012e23dc24685a90482036c082c3ed1a1d036e3428b9880470c5438287a90cca17042e188170e0a1ea41ee84e30c821c1c3688177038612fc71381d700e6008c06d85eb11c230d424687570a9a041434c8532888f11140ab807d037500a6014811d05fa1d1c5f6813b1bda111c18a870d0e0637fc60744478fae084c3f74029888e206c3db80291031111e22384a7827632ec3e8444787da0c542cf87e3097e1c1c36881d7012e1c343818e2701d6138c25387e108aa111c24687570bf216a43e487d88b3f238c01488e08b3b18346ce45958cf621ea2c0c5810b0f014409782a48adb138440b856d11a116060d087ec8aeb12fc32840298c1600a22b6c4570a61154e33d88248a8f0b243874531897e34fa014c67b062a1c1438683e300521ea4381854d0cf612f427183dd181e143c33085e908ca180434387828a0f0724322830900de2fdc09f85071b95135e31f807309f90d3e26a834e85730ae412f80a4830701f40d8818287a335e41e8438383fa15b2047c355011d0cbe06b8d17065e0e0a11ac4d714b2311411a8bf4898f132426342bd85ca0af2297c00f001605d2295ca73175606345a040cb819604fa283c0910d5913ae063813e89b3173c2ed806e89af135c117823b14cd135e62d822d154508ce26b8233047208ac62c4233988208cc5f944d798ea30141178c4e8993132433781ca89930dac1bb8379150106265928b15031228621b2ca9517e20d9454344c79c222a4a24fc00d16ed124e5638c4901a907d6074839303e90a3614682b48923030c09f447b80f20fcc23d856088d332846488ca908b30d5c4524445961205441c941ef83e6128c25081f103de0bb405e8393180603a20d0c67d072a068221fc67d087d068617f806f018a17240d0443f85fe102421b8298873709645858155071e0b5405d810902d736fc0dc416382d6058c21f4093839219f41b984f717ee01bc09f85c901260e6a213c5bb0cfa102438c842705c61724335857f0bc9097e12f810b0f210fde6798d9087bf228406b8da90cd908a633e8409092208a21e0c0a5078104ae33e812a87a3307c55783d08783035c1e783311a59091618a870b048900e618084df154e00e2151c2a31611015e0fc8056873f09cc0cfc6f70de61ba43838247033e0c421b9c4090cfa0dcc1cf871b096218143624229881219f42138d370b6e08a458b429f853e1be4260439b8812190c26b85390be50a660e4813f06122fdc03786210531031633e83c101890e56204867d072a35fc317839a876b01e400b438b84b234e2084c109022e005a1b9c47507fa11a2114cc3d04510cfe36684450f690c862d7897d18661e8a17cc7c50c3e1f6a163c4eb038a19041fb8c1c856717f41ef427d85921f1a086c2fd1666043431e8d6484f31cfc376423f99721c1410dc2c9061d084e263858683ff0b0c129827883a713240eb41cb990e32941b98a9483170e9c2c083a082cb319c57183b918e504f606c833e827701440908673054a072c01684fb03a604bc095816f027504ae4fa85b709be102418081c70c8a0c1c1ca812a80a3072c10981cb101e048433982a5039600b4028806f0b92074c0b2813d05fe068209ec4bf118a1174443813d031621a20b2c1d3005a014415281210ce62fdc03785c70b92072c27d85070c56231458b845d084e1224094849f164901460908673039600b427d805102de074c09dc8c508ba0be40b2405189f612fc0908673054a072c01685e103a61024462845d108a04ec70986dd19721b443a8850b09260f5417f87110b2a0e5412c80511afe17ec1558c3d1a8636920e9c12103960aca0d0c27d17ed062e16381a10ec5048615281390a5e04840e58037031504e6104813902420a9432281cb005a14ac46281d3061213dc6e5813f00c6317c0b88df90aea08fa0e9c459076904e60e982a5027200dc09081cb005a088c10488c508ba138410d880e8273072c1048121005a088c09c8869066e211209cc885108604e4272807e83a70484152802d03fe074c6e58c5f04120a9409f84f706120484322802d0a8e136419080930aa60ec20e9c38b03a507fe0e581ff0a610be609e813b106d0486152852f0242167409082a50a5e00b40e5803700b6231446582f910d116766e5838f027e057c31e80e781ce0e4a2afc7030af1151e0e585d28243151c29781cb005a157c0908845118a164413643958cfa10241ca84918a6a12422afc1cb108a072c2a3802d0a5e23143a38ded04d9151e10485310a5e0a9433e840913ea2be42ae855e8a63072c01688c5076a12f4423833710d514be295838b840a0e2a295c1cb005a203c462852f0959141e33e840900de2fdc2e4839b8c5630f458b839a893f03d407b88668923172431a43b58af21d4465c8e131089) (q (ReplayFast.packedGroup 6 0x238c44687430f5a119c0e1881682ab13546618b0b071e055425580bb0572097c1e88017023201f46ed404789ea055c23a83fd0896361c02385ed146d03861f288ae808f0ff4151403782c6011c00080e102a633e401b88e9117a222c161839c81c3011c21b88d9008e372c000813101c21cd43cd873d0cbe2fea070c163008e00dc470404791a2058c000815300aa038430a84fb0d0a22cc47085fd073a0c840238a0104cd03860b1800115a63384075809701c22234161819f062209cc38385f90dce34d43b5416391a2058c40b83f70001083638385dc83ab0b0c38741498292209a0b1c207102d051616188028227080462b405580aa099400040db8a5e383467f80b08103045c04081c080ab21341008054811309742d6808880ab036c0ea81450226036c132802309c200040b1885b0ff20c9c42280551a7d051609e80db1802051425f811304ca00043fc414581b604f460080db0c1a044c132813d0236008c00083ad08aa116c215883d06520982089c145041a1a5c089420d81b60756600813c822709940a2813d02ee23840898816828b099406d8023027a18346e081450b5230040ea83ad08b60c541228705041a32e469d8c2f058220144408c17188e221a0eac13d01b637042d4860d05fe071408d8495062a09143828073041a354206dc265004613842188001078e036c63d82811a7d036e1e383a904ca008c218813d07920eb406d84570716075444943ad84ca0eb401143c99a2a31321e3c3a9027a2bd43288265004610c41d4813d15ea036c1d6c4e11a7d090e18a870b04850ea6132802307520eae22b88d0875309940118d311259015622a845b10b6015441e439b80f232cc6df438b85aa0e2a113cce9044e160c1d24345992a166209ec265027902260e2850d0ea232e43d5825b1706370c2cd85730c3a10ec34e852901120eaa196c67b0fd50c76396885084af15cc65e8cc70bd232f431f8b6f198e01cc2a6859b04ad0c361f38d3c861713842a442fd89aa388c71283c907fe16d217cc6f50ea50bc61b18c9e858f37146e742478cf21fb211fc3c70fa90276000809d027b04f43ef42138cfa123a09ec0230002084c09e813a842708fc10982470e8e058c2a0424784260a042a04213842608fe1628bfe842704ec17f8d9d0c1a0c543868703063a21420eac23f185d056e03e83b4822719ec10084e5062a13f4383875719721b440ea85108047008c46c403d842623ba011c02305d203143014023848e008c163803d0402149a01ec4bb005a044c100815105e21de422a863d02b600f2163c0231165098e674841a843b22f422f889882b701e40ad82c10371008e46c8023027b19cc0fa82e8807b139438b4023848e08040008247004600f410e81770d2e1d5422a813d07fa135408d84290bf230d4470413d8d2e139416281eb0a22205c18a870704c61b4409e88d2858b32e427e421d88a200f6011821d07fa13543a386971aee115440b817d062a1f8420887068047136c011803d199615d46bb8455018a15d426d85bb07da205c4718cf303ae025c1e788a107520b1c27e403d804600f42ba85931aed09de33d885a82c712f425f87fa827312fc25c87f6807b071c17f8d9d018a136c2dd83ed0e9202b421984ff11420f3c13b84af075e0eb409c803d0cba0c2c1a4863302c6114a150cc310a210a0625e84b910a5098e3ab88e084c31fe465d8844848f00044264231897a12e4469421d89ca164c18a870d0e060e341a288d283ab07ac09ec04f027a07520fac2ff0cb507b60658de4821f016c1aa810f03da357406a41ef8bc6177c34941a180921b941184091827e13dc1848621012232dc62141698cfa1c420a4c61f100904e62598cae824710941cb803f09b21d12082c67d0209047622b8876820b01bc5fb858506120fb4204868d0b7612441ef4001800221c2011c2ff0b3900060118001087e068400040a987aa34ca02ac3e704c500a61f380bd072602942a7400185d213dc1848029015233e409f806300aa02ec08481051022205c21b813f01760c2427b80630212372c0f9816900fa33e402a81c9040e34fc22a81c1079601b429f862100021692082cdcb027e02ec0f9807d029a04c418484f700c610dc27d83ed014a13641e5806d01ae041430d8331065a12140e082c106221c1439e85a5040e20745fd8820805300a409c87de80530fb4014811d02d2017c41287b9104212f4162411d8052047440b4029840e00a40b481231bd214c2091c149024505a627088d88293081c25f84550f9e0c54131870d11de157c3f54029805205243ef88d1061a22320a4c3090e0219c43188169054100a610384bf038613dc18486450392135447983fd075e00a422a81230936238427e8c351c4e01cc2fc80eb04a210b41988b2103e9048e1038530805313dc32281c911e60ebc1d683fd0b4e12c40a486690a06048c23540238052008a06dc81508ae204a014c02915ea036c33c882705fe036c339865b0cf200a41cd8207119a22541648c1a81b700a44718af5102e036c0cbc20701ef32ec45940db95ea16ec6e080db040e138c298856d08aa111446c4029805219cc33c82ff0cb61602014c0f70052065c09087ec832f2bc44134029840e00a40908cbb0fad00a62dd87ed1b8200a207bc0f7032e048401687b90fce03842a387c6832f) (ReplayFast.packedGroup 6 0x24c5fb806f027e372c30d85bf016604c44098bfb04f2093a046c41317ed015633982e90a0a015404c8247011a079402a82e90ce627d42d9850515f210c427d84f90289023617486730a0a015404c824700aa0ba433c885d15a6041c5968001072219e43398af90bf22254161808c80ab19cc1748505025e015411481691272038c3de82010f861c543e3405585d219cc2828055013a038c0aa87c1040204ac28280e315f217e43e28d9f02ad02366708ad3012e03ac1cf405585d219cc4fa84df15f215742fc8301038e2bd46708ad3011a03ac0aa861700aa0c1c100888d10e2055e13986df185d05561748673025e21320a7c5fd071105360a7814681c70824071414592722bd42ae84df038e185c2f783b1002200541f740b7859e082406e4091821602440a28209029a117427084bd0a1a1d4465c80b71c2620ca0a6c14d023202b40858091028a082405b8155097221ec43b85bb0e921dac21181e282ab02dc1368832829b042c0488145041202dc40080e51065051600080918122042c25e845d09c2050c28687590d4216c209dc7590d420b2a087cbed05c61094056810e8123042c218814d0122051408c812302ad024608c8009020a02443d9813a80e3046421280eb015a0b3c71484b9034601c406a835511a505360a18265021613ec0a2814d0d0a05520abc33710b5055600482d0829b2bc408c41458286042c40b84ad097e339c3b141438412042a09dc11907da00242138212824300243f5411d8012076a08cc089021700243ef4103840237ba07ec4d5078103ee0c2818881ef07f426240f382ee161a078c455099103960fd817c81c705dc09d40b782ee04f204ec2650139008e1328022813305dc152408982ee0482028c17700a101563238142808f12e407f8036807b14bc0dc40399bb2234201bc4e503f60be4286402790ba140442a4009807200240aa858d11c1002600480390976009c044893915a633840758097006e011c01e851d07ae227a01ec03d114900de0048ad319c2009c04b80eb127200e40448037008e214401e883c808f2b4c670821712720a7423d403d89760f5c18d845f007a1d4c2848499092e0e1a01ec72b0e6e127201cc0270112002401b8039108a080401e8d070bf21864465403d80aa00dc0448039108a080443488bd007a0f8c465403d8bfa232a01cc00915a6338410b808912720a7401c802708f6087404c4039811200dc4224027801200dc0138115008e00e401e884b09ca02dc477403d8072011c013800900aa055410084e1022a02dc01e887a816f08044be80e50f4a1154381838c808f009c0448009006e0154422820110d200f608a87cb012e083c1214039801224e4013c08902aa08040138039007a231201cc089004e37b40aa83ab0ea9009e0aa808900120a7402384bb01e2011c25d81550012015401c8027016e19f4100820f173102de08e8754808f055404488c50112011c04cc5910ea9011e22b88bc804f00dc0448009016e038c08a884d004e011c46288dd0b5e039422a825c808f24e44774027806e022400480b71272213442b8dfb022a011c04c897d01ca1e9422a8026813324e404c88f6808f04543e589391196233414b8047110e22641cc8083090206ea072c97d0b5e1e6c59c8cb905820a82071c0b7006e022402a84fb01c6039407986850c2a2f942a588ee81e702242368009053a03c63aa845504323384569821700f20fcc03283a681cb022405b8591006e038c3aa809911e1038e42b857118f634fa04cc3150eaa026438240b7806e080442640a990e21cd4468409186021c62044c009011202dc5f682e7084a041c0578af1015a30342728231012202cc16281ea812302a404840b7806e00246068af10502022402a885b016e30d42fe8850816f20bc18a8707197a038a044c00915e2303401b80b701ca080404440e581ca1cd41668cd481cb080407240e38ad6193a05bc201006e216a048cd61076a0352044c03710a1013e0a7825e808f190422d80888013002404880f7102d0026027803700aa0fb400484270226038c04183290902011c0788b0d074e0e840c582fd00d6165c2fc83c30c2617c41ff8cab01d6053405b8cf30a2502de05b8825028a0efa071c15507da109c40b816301f622940e2845b11c2038c07940fb897e1394286826f11c103ce46c873b111903c604183290902011c21083a0801302440aa8817097e35dc4718055001221c2023c08307ce0ca41d0864507fa13cc67e80f10692042c0e6804681e3020c19483e719fa0e841a48118816f01543fe409999721ea41a08dc2809f02440aa881701e6013a004c0fd097e139418a8cf30e0a389c0eb8cb90f5203ec07880990a2207ac3318439016e002408140fd838a07fa079c15711a1038e12984d6809f205c027805519762192027c81700aa21dc1d984e501c6117c18a870503ee389c1ed8cb901e603f4398851103d6013c3af416380aa21c20abc0ff1c4d055601b884c829b0c1c15f40e580aa20ca048c0370225011e26a84b5075e0d3a01bc047029a33e401b809300aa077c6e58091061219140e4830305f603941e5414d806e011c18484f700c604fc05d8dcb03e601f41988119029a0294021805503d9054e4be880e808f011c0cb803703be205a023c03700aa055402388d9006e01540aa800102a6)))) (q (q (ReplayFast.packedGroup 6 0x12a4339884d11c207e42658411041902a6340850680ab0fe402a409d8002237a04cc6f11595013602685d7000d02461b688a4807307e401c408f90b623a40fc83f680ff01fc044c67711c101fe3bb81d5111901ee2dd80c10d360d1c450407381522382038c4c701e201c40e5836f191901c61bd8e00808f120c35b403787f2130c0624023890602e2004c67711d50006011814301d601fc0048001006e03741654037811203ac04c8177001200dc04480eb013205dc03f800900020fb409d859300120224075809915e201fc27180010046143425e8070806f023c1f6810e801300dc0118009013a20cc0238073006e008c2d887070da20b6c3fa40478046002404e80371066008c08c80ad00f601cc02384e3006e024425e80b7080e11942d483e51075024603d803700460464055884e80f701cc01b80230012027403d882d0046092c424407b80e6011c27180370046002404e807b0272024405a882f023a198205ac0230c91024609c84e30fe2042c3fb407b80e6011c01b80230012027408c807b106a048407b407b89c6212425c810a80e7008c00480370f79011e07f803789ca07140118009013a046403984bd008e01ec075826d08062344048886f0552218c23280370f5614340a5825b01da1d4412b8752812301ec03980eb0046002404e84bd04da039408c407b902e008c004809d00e603ac04884bd04da046405a886f00f61d542328862816b008c08c80ad00120274039804701d602441f684bd016a0ff43aa85b1080e115438285a91142307205ac02304da2362048c023097a024443684610ea90246011824b11a1011e03980230012027408c808907da0244089804710ea12f4044802305b603d436c80370f4e115423282af114d024603980890226024440d80230012027408c8089015a21d425e84e50112008c05b840708ca16a407040918046002404e80730226024405a40e585b61b4436c87530f4e03ca05ac08910e902460118089049623aa039c07301d6008c072407f8112238a023c0890046235443a8461008d01ce40b84e5038a008c004809d023202b408f864102460fb404880ab020a236c43983fd00f616c416781bd0e0a01fc3d88103111e1ea409881370266170c2e080b5064a01cc30d8255042209142d4874511423074229841d1b5e0af4219412380461394004809d023203ac07b812111a608c4085887282430fb405685bb0e920c040f18d9d0aaa00fc587868f1bee36a410a40f780460244004809d119e21bc25c80f6823f008c08c8089023e2394055c3ed015a16ec3a481e307ca02ac68b407b815a0f9c03d411f8046002404e8089022621d401184e5011216c438687030cc22352089c0230012044a08ec7590d42008c18a411381121fb2085c0230af903fe42e8089811203fa07bc2cf00460c2c6f38716811303dc104808901ee008c08e40f7804603ac1678089062e037638386d105b6205a044c02302322bc4044407b861a0ebc03d408981d60824044802301d6044c085408981d62384085811f0046022405682cf049612f426e81770626101c383870d0b5232f4381864f0dae17e406e850f08aa0f541e784af01ee214451b844881ef13cc07b807f0262113431686310c520cbc449411f804603ac470824b059e0c2c08f84bd004602240bb8579071a143c22a87cf07aa0c4c3838cbd055e239a08fc0231a5d044e091808880f733f42398329080201ec2b0811e821703ac0858023097a192440b410b81d6008c34b864910490416011812081ff008c0b140f3840a12f401186d70152236428682a9086903ae011810a81c7052441040c58636053a037cd790e4e0772028c6410c7e23da016cb0f1b25008e33c88e300a200b40378023018a21c2011c02310f101be0118594805b0144339826505d2102401683ed01d61c6434681050a0a16ec1718b0f07be0a1408988d904f61c6c2ab80cd05ae35ea016c40901c62364279827b005a01bc1b988d1111a205c1618d831b21038e20482070402038c279802d00de10dc62b40e390aa04bc410406f95f205144fa405180a2180a02ac0ff06360c7c260405180aa01bc07181e50f6604f40798817097e04fc0288e13026a03ac36e848710ed04fe0f287b3027a10c409f822904460b640b78cdf0f8d04fe09e87c309f612246f481290fca03fc59240f380de015407181e50f6604f42ca805500de0cb40718553097e04d2071c67300aa01bc07180f3040e027409f822901d6088c0288d83047d04fe339805500de038c079843109f61224094813f020a1ef40ce8850827f01443ef40f38ff21ee408280f281c701bc02a8553065a09dc34b83230001024e1fc82b280df0ba403780e3012504ae04f888681d70fb421340e3840205a4114888d0e2a21c2049c2e900de0eac3398055102e12fc10084090126196c2dd83ed03ea1a3417185f9161e0f7c04b81d70da61ce4468887107f2105a049c055102e024c1ca88b3097e080427088d110e20fe46c880ff0da61b4439c8753082a142c1db80528127015440b8201111a30bc36e86d10b7222ca037c2e900aa10c4339806f102e024c1f681f50d1a041421388330bf231ec35f885081272134339805505d2205c0378bf719f200046e5861b012604c407186fb110d038e468829f111901be17480550ce6081c62b8cf9020a) (q (ReplayFast.packedGroup 6 0xfc1cb40fb818e0a3c07f40f982a606340bc8a0881930484064818d02f228ca064c145163d02960cd8aa080c30b8c15b4009813a133c05287df099a072c00480610192348419985671a4e0a4c69180fb054e040a064c7df162604cc0a1815502e601d453f80d3019a14942ed83bc80c3002404e84cf099a1e3428d85df00c20ccc35a82930a6a035414a813480c3002404e85250ce6177c0514009813a133c26681cb01f2146428b827b039a07540648441088600245e981d7012201843608bdc801336840c282bb02aa0b040048c1b103d075e5e985451495032618c8089019107560e6809d0a3209ec28b84cd099e03e404481d4810f021c19985a10ac62bfa0eacbbf17a634841498bdd031e292a0e6cb13014a072c5c5414383fa2142064cbbf17a611645e440a5813a11e40ae82d5028606fa051c0a30a3603240524191832207345dc8459178907360488b8f1765072e269809c82d70b5412c816b05c60a320c8cbc1176a06445e641c582aa28f20e0cc8b19362e3454d41b18a720cca0d1c1a3036106f65478459153106c651e8a45032228fa0d5c47919c5068e0d18bb9171a2f120d1c3690d122eca052cbb9014a2f520cfccf70a7a0d120cbcbd3177e024422c819717b9067670680d483372a541dd8a10805f308c0178bdf19e106662ef8a44832f385c5e4419583f20504684821a81cf0c141c7810d094207c465f815f0186039a0bfc3fb01fd03a623c8036819303240488195179503265db8be9176902960bf8bcc81472f645df819517b90136041809d036e03a4364878d01460274340804d0c720b5401c404d813a1a0406480a3035606dc160804d000e029401c82d501c6051e60d88c48287128c1e987330709032606981b7013a032405280a30a4a19cc160818b03f203b61888707197a050a074c1b70356020c04e80d3019f13b4098826b01d90326064884c814b02740db83eb0a4a230c2548079099e06ac0d880b502b602942ed8de2816b37f40a382d6814702740d884d3196a0b943cb81b7019e028c09880b4819302740d581b7036213c40f882ed1b1e01f40648393026203a20cac3711149064e1bc88a483230d6c452418f86f62292076c47901d901de03b809c83171e3c04e416382c60272070c0e10139062614c8506830b233433b88ca81130224471403189a61e5c018874e830706cc0db839a82ff0dac452417388c622920b6c55b1981013602683cc810b2e04452836f1469017602e8d5d0f3e05b2009c1c102e61f7a007c00f002602120bec58f0b0603fa05fc015002602fa038c071074e22920bdc8a5091601c20b7c3bb186d046645281190ec20d720b4cb43175a063453a40f581ea2da20b3c2d304f9058e17f86830cb501d603a88a4826b0e9409a4157821e2b6c1db8adc81ff0e8c07f88a482ab0c6c4524119823205545a4837b169505561ba836f16a1054e5568a0703022aaa0a7c34d0022004c202414b8b8a383a03fc33f00fd04d609a88a4829304b40dd413d8d060d0a09cc141170104de27a80bd02cd02d603c80b4826b04d409c8137027a2a220a2c181145503e6268809c81eb03d407c881c81df0ccc5f780ee8287054c41240558406015209fc8ed00aa20a209ec13906c22a7a09dc0051c12377c52f4139826a04dc1bb835f151504de1bd837905e104d61b28bf106fa0d9c64b413384062032047cb89011d04c62518282825f08942d241038b4a040c52940ff81fe14b419e85768247203c15888bc82432d84523817b1651047e5af817b164d04760fe82030ff104665108a2506da28a208ac10f114a15941dd83b715b5044e1dd83b715ae2b141158ada821f318c63783b915bd021e0438d0c82170b7414541059172220c30f88c0820706440cd8a1d145208bc50d40fb830a03ec081817b032a2d72081ca4302fe28b207fc52d01fe0dbc1ab8a8a81ff2a041b18c7e81fb0e4c6c740f781a603746b140f3899e0bd445084ab10fd03c62528d4081db0f4c566401d803a374a075c5351991039657b87de81c3134420640dd80f201f40d681b3019a031c56440c589e20bda060c479088902e613f806e816f14ac05b8a47031e28aa05bc19303322ca205ac1ab0305008603c822480030dbc010800081570fac07e400180020f82054c0010415013e5608115009e11fc051839902b606ea04cc06b00ba0e8a049c3a5010e0e8a047c1fd0ff1022e33b8826810f11f4358407f89de1494045852280f711dc276828880af19cc48f4035866a1ad401a8a0e80ab360c396405389a62cca01cc09d006f00e4277807700720c0c054803710aa208443c88ef038a07e45548249118900de18180a9006e014c27783f5083e1a043da8aa9008a12dc011845500ae07e403d88cb11d20154456407b8386092404988bc80af216c4228ab110a1014e43d86811552141c43488330b5e07e402940379002209427783f50d021ed4554804500461154407881d006e202a01cc8d90072021c01c877700a200ac02b81c300f621f447b889511d60b0c1298269013101ee01c807f10e1015e4138801104a201433b81d48073213401c881707ea01dc3c7868308fe120c03d88b300ae21c201cc81710e20fd4055803910b621742b784cb0cee0b34404403983f200e4339852508aa23840498008807300e404740ab87ea11fc26680450a4a) (ReplayFast.packedGroup 6 0x8f429a86ba802300043ef809d0032008c241847f007a0fd401980ff007e19cc28a851900b21db41a683590696004406a853d0a7602c40e3814e807b0cd4693803c807f02741fa834d06b21efc1a58011001603542f280b116d60394587846e806702743ef8023090611fc2ec87410ba2177c00c803f037205b40248041005a0e0404e803303c200e2020c04101c2381c37e80888083364c143809b1be900fe2ef809d0e820fd400c8001034e035406d80e503c20194019c089034100ae0158c81172a2a0a015c5450379008e00c809d0fbe00040df801301be05d403583f50f1a00762ef813480331f7c04e847907ea1e3422785df003200741fd8070803b054404e847901e2031c066808302b6033c04a842f170d006604e8acf08f21e342ed85df0ce60fd4050871d0002006406680830526028c00e810f16e500766f881f900f500660df801300e2037c3114001813a000458980190fbe030458482d7018e06aa00cc019013a000409b8b1304420fd438e801d02ee0b740b3820300aa2e6c60d8007843e220a000c09d000e00743bb87df0002031400c802305a6015445840238032027400387770fbe080c1698c1a800f000401f8639003202742788077018a0fc400e81cf000e15ec04180470072120c0118227096e099433985df0bb604d40388353184615a429a8df5067600ec04082c106221c1c368802b003622cc09d83bb15aa2b641168a12805701c4611813b14a601a411a85e9116615341dd85ab03b2103c3bf40078c721f7c0b3820300aa001c60d810480030004014c3f50139000604e84f1000232fc18282ed1ad6363c00c81cf005203340c3842f008236fc01c4029813a13c40008cbf060a363c00e8019039e0354014802b006500a600c81cf003a027400080d51c1a00a42788cbf060a0bb46b58d8f0d6a01c40bd86db1c7a36d401c4029813a13c40008cbf060a0bb46b58d8f00ee00640e785df0a46149426686db1c7a122c0cf8038800302742788077003a00640e780c7018602f405d8359005200ac66181210072042402185df1a42176408c8045030a065c0e88000808b012c0e88089000328545768af300022ba2021c4f101fe04d46918087187500a61ac80c3018e00643ef8043040600a2021c01d0fbe01fc1ac80c70032027427880770406027c0c28075147e292c5208b8f033101066c780d5001e0172014cab915762e54505401d813a13c417a85db003a02742788077099e1acc02882f507d6006433988c300520c4438287070dd6238c65e81cf03862234470854708ce093466382e111b221c405985f904a211e438e8d8f1ad60b741634029813a13c417a83eb00c6177c46184cf0582059c2bd8483159e0d34110817e803b2c4c014801c80330274278805300320fac17a88c3102e040c61585df01f5007627888c3060a0e3c3bb81f10916057c055401980a602741fa80190bbe007402081031856010c38e8137024e0584290863d006203fa021c103013a010c6e986db09a60114015874702e201bc6cb8a4c808b0274269848b0a4203dc07f404396261ddc02d848a803b006404e867309e201dc00e87770fbe0b4c076401d813a006433984f100ee01ec0764019813a13c400c80c3197e0bb46b58d8f07ea1494156801d0fbe06bc0d48db501d100ce62f81710161007604e83f5055a13c41698077008a01b200cc09d07ea13c41568077008a00643bb87df10360b4c40c880d0cee0e7200cc09d003a0fd406a80bd09e2148c26684a30a4a0ab40298045006611e4071863906b20064021807b8592201200cc1e502ee027400380a90dc61e1c23c83f509e21b6c16b8c3b036a02d41328087023203f40e0801902020364042404398e229dc5ca8c6a806702741fa8493003a13c429184cd055a01dc3ef82dd02ce00cc6118043155e185409481a1016e043c0b4864b0d15010e0198c2302ce0b743ef809d003a0fd406a84f10a46133429282ad00ee014c02186b90c6e0bb4171816d01d60a5407f403382ce0b7404e83f509e2148c266852500a6122c2498045003a035405d84a3055a01dc01980430d720bb41718e0701d6337432a4043899a0b746918167185603fc2ec810f101d00ce3ef81290c6e29345908d210085007604e83f50a4a13c429184cd0b120ab403b8053008a072406380cd052603746c78d6b197e1f7c6cc842f05da0bbc1828033003a042c16e8167101e043c0b285d901ea2cba029c045013a13c41f88d7300a6031c06680831ad632fc370830502ce01b4031c09d018e363c06684f105ea230c2ed8e2101ad014e04e84f107e2011402982f50aa201ec2ef85db00520b740b3863900c6038c638801b14ee31dc000823b18ca308c6044063813a13c446183f101f60dfc6ad4053813a13c46b980c507e2205c26982ad0206011c33985df0fbe0b4c03980e7021a014c16e806301320f646118e0680e70c443838cbd00e501b6412808b01d90116022803f8196027433f8dcb09d62aa434081e100da0cfc1e587b509b21794046809301fe16142e3803f1b520624181829105561b6a022c4eb01960274278827500fe011421b8cc31552048603683cb036203fa03fc09d01961a0403f410f821e05bc0ab40fb820602745f6842500be03ec6b54103813a363c35c80c3065500a627883050f3207c40af8028807f))) (q (q (ReplayFast.packedGroup 6 0x15145d0401d803a2f3408f8b9508862f1200ec18d03022d4458e8b9508862d3a00dc0ad084a029c2aa86bc801f000c0bb809d019a003c018401785ba0b7c004891e802b205c02a88d0800f001c46c401383fa2132008c6cb0139003616980550ff1001e000884d00060b4c1c14003813a000c554809d0fbe000c26783eb159a23643ef809d0006133c1f58acd001a00e40b188e300022134273809d00060fac00387df001a133c5668039011211fc241881703f20c5414b870519721ea40f4888d0cc610f416a8259004a1c8461082e3179203ac0a585df0042068a006c09d000e1f7c23f84830006133c1f58acd0002071c5f68425015a003417581b3036a145406a83390bbe0d641d780ff16e20fea006c3eb015e02b407940078fbe0274001800701ca02741f585250ce603c41f488c3099e2b3400085db0bbe00bc450869b019a04d421083fb0b4a1c8c16a83110e0a1ea40138816800f027400183eb0a4a230c2678acd0bb622840568038800702743ef8003001a001c1fa80130022027400d80cd00e200ec0588015002e057438e814880370044009801b013a000406380710072057438e81bb0c4e02fc096401b81aa020c026801b0bfe0574364401b813a04c400b84ed0815005e01c80118022004e04e83f50bbe1492008c011013a013c00983f10a4a01c409a8673053a005c1cc81bf058201ca00bc0a101aa1e5c33381110c11004e04e852107ea01c2008c09d018e0334069807d00f21b8400880f1002e0b9c04a4007813a0fd43ef8003001a004c04e800701d20272009c7df00060034009809d08f211fc241801b003e177c00e80fe803f1f7c001800d0036004c04e847f0906000400f80ff005a17641c0802303c200a42b7802b011200cc22c8b95150900ce5488545190500ae07f86e5000a00ac11b822d00662e346348c9d036a2da41388b4c80672dfc5da8c5303ce0f14588402b81122a72014c02b19322a645c68c88804702743ef800d01d1007e04e847908fe120c00ec5210071006e04e801b09a6120c23c8c21003a06d465a87650579007604e848308f230843b282ba8037027424184790046004e04e8479019a06cc3cb8038801b000c3ef800d00f2004c0d681b302d5004e03c80d3019a031c04e813101e2004c0ad81090299004e16a8259012a0bbc1738dbf034a3602006c7df00060274072800d013a0fd404e8525003a0b540df81590026045c0ae8cc500462c3401b833a801b1f7c00182d504b20274072848308fe11e469183f50036007c07f803f001a1a0c1a8858b0065007e23f848305aa0964014801f0afe00ce03080ea803f0b5412c83450b320b8c6db81a90569006e610817d01fe08941e2819c801b019c0ce400783520e643cb40038fbe000c003800d003e06dc04e847908fe06bc24182c1000200e400d8855104200cc46240298bbe1764677401b813a134417f80ef05820004092863900520104428884510ba20e43fc8155013e187c573801b01a238342ec834d01fd010631c8041101e207440280e302aa04e2020c1f9061e1c1465c8c2f1836221a014c2ff09a216a43418cec804f07e4013401f801a1f7c00180070582007c01485af000200f6412885b006707e460d40298fbe02740038479001a0004462884509d2203c0ca8886803f027423c847f035e120c01482c1003e07e418787050e0e32e43688033083204ac6178146806707e40198c2f1836231a019cc1b1111007e412806d1042207404e84ef09861f4c3398805101e007c0a08155043e2dec5f78b7880530004426400d8006003404e4007813a000c003800d81ca0b5a003c0030fbe0034003809d07e2020c35385df00e2308c2ed813109da098c56684d10ce60bdc01480970b4a00045b9881703f20c84427402980e2308c00084b70582035424f8e0b0b4a04ec5298069046a0c4438386d1102e07e4428840f03b20eec5b94007801a000c3ef8029000e0274292804d0bbe176c227803300e1001e04e85250e3a01342ef844f00e2308c69386b50666158c09d8a53046a2fa40c98a290336298c20780068067308c034400d800602743ef803307ea0032011c34d06b20672006c001013a0134292800d00460cd401e4033800602743ef83f10106010429a804300660e82021c0410a6a02741f880830ab200cc09a4041800202741f880830a4a003401e833b0047000416b811b004606ea01ec5df00e10036006800b0a5e06ec08482d6806f14d4019c3530cce0672011c0db034e035200cc0131a4e01c2008c1070f2d000e04e87df0032004406380cd000601dc670818b095600dc0d9807d05fe28e417981828007034c04e80030f6a149433988e311b2151c44640038106033404e81b308fe1e5c00186c7006e36dc1488df50b31000e04e80c701a603340d987970006107c01b84a5094606cc0d68dfd02b62e1c04a4003813a0004069808300f2312406681b30f2e11fc1498023007a000c5c9803303f201ec03640339be204544224003813a0004069808300f2312406681b30f2e11fc1498023007a031c0018041006600e41488ccd0bca010c07181f903de08cc0898844808718e42348239168a01b40e88ae0806702742e58db90a6e18440194041813a37d4019403d813a03340d9879708fe01e404183510a6a37d435d8033852200da011c19106a2) (ReplayFast.packedGroup 4 0x27416f868319dd002e0058005003e0074010804b012e0274238847709da000c0bb82dd05be00242918673062e1c1c3688cbd03a625f440f80750389008604e8471001b000c000800c803b002c002809d08e211dc0018001019a003c025800d828607f4006400b803e0274238847709da000c0bb82dd05be0024005800f0a4619cc091400b813a000c0bb801f05ba11dc16f80090016177c48f400b813a000c0bb801f05ba11dc16f8009000a000407f8da100162ccc05c85a503fa2112005c47100ae048a002c09d08e211dc0018d210526171419a8333001614d42908005026604ba002c09d08ee11c45f785a10d6a0a4c6908003003a01d42e2800517de0a4c01a8241152d007604e8477000600740c78b8f0042110c01183bb0191008e22180f91415008650683bb1519007604e847700060074052401f813a11c423b801f1a420a4c19a8333001614d411283fa803f027423b8021003e2e945d0809108b22ea42a18ba2803f008404e84771476007c5d24021813a11c423b84ed000600040118c61004200940aa8142804b009c0014023804a008a013c00f0265009600181770002003c04740238006008c03a8a6b01220edc53885d914e5008e001809d0266134c29185df00ea29c40488a6a804329b46308181171a2df42218c68803f)) (q (ReplayFast.packedGroup 3 0x14276800302ee177c28f871d00320b7c00482dc801b001404e84ed07ea147c04e84cd001a12dc251800509da0fd414d813d000600043da85250ce6002c18a848d0e0a04fc009800e801b001404e84ed07ea0a6c00640138006080c04e84cd094600142768001062a1c143838c1d0da20c72007cc1d0fe9001604e83f5013a0014238847700160054009800302ee0004007801a802b0274002800b08e2017c009c0150005002e1698002800b000c1698005003e027423b800302ee176c00b4005800a007c04e84ed000605dc00e800b09a6148c2ef82df01fe2ccc6d0827f0006000400985a48017007c005800302ee) (ReplayFast.packedGroup 2 0x1c04e84ed000a230c04e84ed00120bdc0068005013a13b41fa829b027a000400580030b5e00f2001c005013a13b41fa829b0006002c45e8055101d0026002809d09da0fd414d800300020024008851f0e3a19cc2ef8293023a028a004c005013a0fd4292809d07ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23976 : (runProg 6 (evenMask 217) (s23976,get4 s23976 0) p23976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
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
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h39 h60 h72 h80 h84 h88 h103 h120 h124
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u17 := (R (R (R (R Z4637 u39 39) u60 60) u103 103) u124 124)
  have u81 := (R (R (R (R Z4638 u39 39) u60 60) u103 103) u124 124)
  have u33 := (R (R (R (R Z4639 u39 39) u60 60) u103 103) u124 124)
  have u97 := (R (R (R (R Z4640 u39 39) u60 60) u103 103) u124 124)
  have u20 := (R (R (R (R (R Z5394 u39 39) u60 60) u84 84) u103 103) u124 124)
  have u22 := (R (R (R (R (R Z5485 u39 39) u60 60) u86 86) u103 103) u124 124)
  have u23 := (R (R (R (R (R Z5563 u39 39) u60 60) u87 87) u103 103) u124 124)
  have u32 := (R (R (R (R (R Z5729 u39 39) u60 60) u96 96) u103 103) u124 124)
  have u21 := (R u29 (R u23 (R u22 Z1044 22) 23) 29)
  have u30 := (R u32 (R u29 (R u22 Z1502 22) 29) 32)
  have u31 := (R u32 (R u29 (R u23 Z1555 23) 29) 32)
  have good : Claims4 f s23976 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5124 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u32 Z787 32),Z6705,(R u32 Z787 32),(R u32 Z787 32)⟩,⟨(R u109 Z2116 109),Z7515,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2970 u60 60)⟩,⟨⟨Z182,(R (R Z5669 u60 60) u124 124),Z182,Z182⟩,⟨Z1348,Z6842,Z1348,Z1348⟩,⟨Z2283,Z7738,Z2283,Z2283⟩,(R u120 Z3298 120)⟩,⟨⟨Z480,Z5976,Z480,Z480⟩,⟨(R u93 Z1536 93),Z7085,(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2452,Z3596⟩,⟨⟨Z570,Z6380,Z570,Z570⟩,⟨Z1847,Z7360,Z1847,Z1847⟩,(R u113 Z2604 113),Z3843⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5180 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z983 u81 81) u84 84) u87 87),Z6754,(R (R (R Z983 u81 81) u84 84) u87 87),(R (R (R Z983 u81 81) u84 84) u87 87)⟩,⟨Z2180,Z7535,Z2180,Z2180⟩,(R Z3020 u60 60)⟩,⟨⟨(R Z269 u8 8),(R (R Z5762 u39 39) u103 103),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1388,Z6869,Z1388,Z1388⟩,⟨(R u109 Z2313 109),Z7785,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3339⟩,⟨⟨Z504,Z6047,Z504,Z504⟩,⟨(R Z1734 u33 33),(R Z7188 u80 80),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R Z2484 u80 80),Z3645⟩,⟨⟨Z588,Z6508,Z588,Z588⟩,⟨Z1866,(R Z7434 u80 80),Z1866,Z1866⟩,(R u113 Z2714 113),Z3876⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5278,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1114 22),(R Z6785 u80 80),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2223,Z7552,Z2223,Z2223⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u72 Z380 72),Z5801,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1413,Z6946,Z1413,Z1413⟩,(R u45 Z2334 45),Z3420⟩,⟨⟨Z531,Z6148,Z531,Z531⟩,⟨(R (R Z1787 u33 33) u39 39),Z7243,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3725⟩,⟨⟨(R Z617 u80 80),Z6576,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1956,(R Z7453 u80 80),Z1956,Z1956⟩,(R u23 Z2802 23),(R (R Z4983 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5595 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1293 93),Z6811,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2255,Z7689,Z2255,Z2255⟩,Z3216⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5835 u39 39) u60 60) u103 103) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R u29 (R Z1483 u21 21) 29) u30 30) u31 31),Z6990,(R (R (R u29 (R Z1483 u21 21) 29) u30 30) u31 31),(R (R (R u29 (R Z1483 u21 21) 29) u30 30) u31 31)⟩,(R u45 Z2383 45),Z3469⟩,⟨⟨Z551,(R Z6316 u80 80),Z551,Z551⟩,⟨Z1824,(R Z7302 u80 80),Z1824,Z1824⟩,(R u113 Z2555 113),Z3771⟩,⟨⟨(R Z721 u80 80),Z6640,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z7484 u80 80),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,(R u120 (R u88 Z2885 88) 120),(R (R Z5034 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5152,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u32 Z796 32),Z6715,(R u32 Z796 32),(R u32 Z796 32)⟩,⟨Z2138,Z7520,Z2138,Z2138⟩,Z2989⟩,⟨⟨(R u1 Z207 1),Z5678,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1353,Z6849,Z1353,Z1353⟩,⟨(R Z2291 u124 124),Z7745,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3318⟩,⟨⟨Z488,Z5996,Z488,Z488⟩,⟨(R u93 Z1595 93),Z7089,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2456,Z3616⟩,⟨⟨Z574,Z6416,Z574,Z574⟩,⟨Z1851,(R Z7401 u80 80),Z1851,Z1851⟩,(R u113 Z2614 113),Z3850⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5192,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z988 u81 81) u87 87),Z6758,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z2185,Z7539,Z2185,Z2185⟩,Z3037⟩,⟨⟨(R u72 Z284 72),Z5768,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1395,Z6887,Z1395,Z1395⟩,⟨(R u109 Z2318 109),Z7806,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3372⟩,⟨⟨Z508,Z6072,Z508,Z508⟩,⟨Z1749,(R Z7197 u80 80),Z1749,Z1749⟩,(R u49 Z2490 49),Z3665⟩,⟨⟨Z595,Z6524,Z595,Z595⟩,⟨Z1871,(R Z7438 u80 80),Z1871,Z1871⟩,Z2734,Z3880⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5285 u39 39) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u22 (R Z1120 u21 21) 22) u30 30),(R Z6791 u80 80),(R (R u22 (R Z1120 u21 21) 22) u30 30),(R (R u22 (R Z1120 u21 21) 22) u30 30)⟩,⟨Z2236,Z7559,Z2236,Z2236⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u72 Z386 72),(R (R Z5808 u60 60) u124 124),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u32 (R u20 Z1418 20) 32),Z6951,(R u32 (R u20 Z1418 20) 32),(R u32 (R u20 Z1418 20) 32)⟩,(R u45 Z2338 45),Z3430⟩,⟨⟨Z537,Z6184,Z537,Z537⟩,⟨Z1800,Z7249,Z1800,Z1800⟩,(R u49 Z2525 49),Z3732⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6592,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1971,(R Z7460 u80 80),Z1971,Z1971⟩,(R u120 Z2818 120),(R (R Z5013 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5622 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1316,Z6817,Z1316,Z1316⟩,⟨Z2264,Z7697,Z2264,Z2264⟩,Z3258⟩,⟨⟨Z455,(R (R Z5850 u60 60) u124 124),Z455,Z455⟩,⟨(R u93 Z1487 93),Z7000,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2395 45),Z3531⟩,⟨⟨Z557,(R Z6336 u80 80),Z557,Z557⟩,⟨Z1828,Z7309,Z1828,Z1828⟩,Z2575,Z3794⟩,⟨⟨(R Z747 u31 31),Z6660,(R Z747 u31 31),(R Z747 u31 31)⟩,⟨(R u120 Z2070 120),Z7491,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u49 Z2895 49),(R (R Z5048 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5163,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z900 22),Z6725,(R u22 Z900 22),(R u22 Z900 22)⟩,⟨Z2156,Z7524,Z2156,Z2156⟩,(R Z2993 u124 124)⟩,⟨⟨(R u65 Z232 65),(R (R Z5686 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1357,Z6855,Z1357,Z1357⟩,⟨(R u45 Z2297 45),Z7757,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3323⟩,⟨⟨Z496,Z6012,Z496,Z496⟩,⟨(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32),Z7129,(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32)⟩,Z2460,Z3620⟩,⟨⟨Z578,Z6432,Z578,Z578⟩,⟨Z1855,(R Z7405 u80 80),Z1855,Z1855⟩,Z2628,Z3856⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5242,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z997 20),Z6772,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z2189,Z7543,Z2189,Z2189⟩,Z3044⟩,⟨⟨(R Z298 u86 86),(R (R Z5789 u39 39) u103 103),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1403,Z6918,Z1403,Z1403⟩,⟨(R u109 Z2323 109),Z7844,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3380⟩,⟨⟨Z512,Z6084,Z512,Z512⟩,⟨Z1756,Z7205,Z1756,Z1756⟩,(R u49 Z2499 49),Z3690⟩,⟨⟨Z605,Z6544,Z605,Z605⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z7443 u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R Z2755 u56 56),Z3886⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5295 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1254,Z6798,Z1254,Z1254⟩,⟨Z2240,Z7587,Z2240,Z2240⟩,(R Z3182 u30 30)⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R (R (R (R Z5820 u39 39) u60 60) u103 103) u124 124),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u20 Z1427 20),Z6955,(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u109 Z2358 109),Z3452⟩,⟨⟨Z542,Z6204,Z542,Z542⟩,⟨(R Z1815 u97 97),Z7266,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u49 Z2530 49),Z3758⟩,⟨⟨Z682,Z6608,Z682,Z682⟩,⟨Z1975,(R Z7466 u80 80),Z1975,Z1975⟩,(R u120 (R u88 Z2873 88) 120),(R (R Z5021 u39 39) u103 103)⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z5629 u39 39) u60 60) u103 103) u124 124),Z141,Z141⟩,⟨Z1327,Z6833,Z1327,Z1327⟩,⟨Z2269,Z7710,Z2269,Z2269⟩,Z3263⟩,⟨⟨Z465,(R (R Z5861 u60 60) u124 124),Z465,Z465⟩,⟨(R u93 Z1492 93),Z7029,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2412 109),Z3563⟩,⟨⟨Z562,Z6352,Z562,Z562⟩,⟨Z1832,Z7313,Z1832,Z1832⟩,(R u49 Z2579 49),Z3811⟩,⟨⟨(R Z773 u80 80),Z6676,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u72 Z2074 72),Z7495,(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R u113 Z2928 113),Z5060⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5170 u39 39) u103 103),Z35,Z35⟩,⟨(R (R (R Z932 u81 81) u84 84) u86 86),(R Z6749 u80 80),(R (R (R Z932 u81 81) u84 84) u86 86),(R (R (R Z932 u81 81) u84 84) u86 86)⟩,⟨Z2171,Z7531,Z2171,Z2171⟩,(R Z2998 u124 124)⟩,⟨⟨(R u22 Z255 22),(R (R Z5758 u60 60) u124 124),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1368,Z6860,Z1368,Z1368⟩,⟨(R u45 Z2303 45),Z7773,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3328⟩,⟨⟨Z500,Z6028,Z500,Z500⟩,⟨Z1712,Z7177,Z1712,Z1712⟩,Z2473,Z3637⟩,⟨⟨Z582,Z6448,Z582,Z582⟩,⟨Z1860,(R Z7410 u80 80),Z1860,Z1860⟩,(R (R Z2678 u84 84) u124 124),Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5255 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1004 20),(R Z6780 u80 80),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z2199,Z7547,Z2199,Z2199⟩,(R Z3048 u124 124)⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z5796,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1409,(R Z6937 u80 80),Z1409,Z1409⟩,(R u45 Z2330 45),Z3386⟩,⟨⟨Z518,Z6114,Z518,Z518⟩,⟨(R Z1762 u97 97),Z7209,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u113 Z2508 113),Z3710⟩,⟨⟨(R Z612 u80 80),Z6560,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1937,(R Z7447 u80 80),Z1937,Z1937⟩,(R u120 Z2772 120),(R (R Z4918 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5304 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1281 93),Z6803,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2246,Z7618,Z2246,Z2246⟩,Z3207⟩,⟨⟨(R u1 Z408 1),(R (R (R (R Z5825 u39 39) u60 60) u103 103) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1462 u96 96) u124 124),Z6969,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,(R u109 Z2362 109),Z3458⟩,⟨⟨Z546,Z6272,Z546,Z546⟩,⟨Z1820,(R Z7298 u80 80),Z1820,Z1820⟩,(R u113 Z2551 113),Z3764⟩,⟨⟨(R Z696 u30 30),Z6624,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z7473 u80 80),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R u120 (R u88 Z2879 88) 120),(R (R Z5029 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z5640 u60 60) u124 124),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1344,Z6838,Z1344,Z1344⟩,⟨Z2275,Z7722,Z2275,Z2275⟩,(R u32 Z3274 32)⟩,⟨⟨Z475,Z5956,Z475,Z475⟩,⟨(R u93 Z1498 93),(R Z7068 u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R Z2433 u103 103),Z3572⟩,⟨⟨Z566,Z6368,Z566,Z566⟩,⟨Z1836,Z7322,Z1836,Z1836⟩,(R u49 Z2589 49),Z3823⟩,⟨⟨(R u32 Z780 32),Z6688,(R u32 Z780 32),(R u32 Z780 32)⟩,⟨(R u45 Z2084 45),Z7500,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2946,(R (R Z5070 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5130 u39 39) u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z789 32),Z6708,(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R u109 Z2122 109),Z7516,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2972 u60 60)⟩,⟨⟨(R u72 Z185 72),Z5673,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1349,Z6845,Z1349,Z1349⟩,⟨Z2286,Z7740,Z2286,Z2286⟩,(R u120 Z3304 120)⟩,⟨⟨Z481,Z5980,Z481,Z481⟩,⟨(R (R Z1552 u86 86) u96 96),Z7086,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,Z2453,Z3613⟩,⟨⟨Z571,Z6400,Z571,Z571⟩,⟨Z1848,Z7390,Z1848,Z1848⟩,(R u113 Z2605 113),Z3845⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5184 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z984 u81 81) u84 84) u87 87),Z6755,(R (R (R Z984 u81 81) u84 84) u87 87),(R (R (R Z984 u81 81) u84 84) u87 87)⟩,⟨Z2182,Z7536,Z2182,Z2182⟩,(R Z3022 u60 60)⟩,⟨⟨(R u72 Z275 72),(R (R Z5763 u39 39) u103 103),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1391,Z6871,Z1391,Z1391⟩,⟨(R u109 Z2314 109),Z7789,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3351⟩,⟨⟨Z505,Z6052,Z505,Z505⟩,⟨(R Z1735 u33 33),(R Z7191 u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R Z2485 u80 80),Z3647⟩,⟨⟨Z591,Z6512,Z591,Z591⟩,⟨Z1867,(R Z7435 u80 80),Z1867,Z1867⟩,(R u113 Z2719 113),Z3877⟩⟩,⟨⟨⟨Z87,Z5279,Z87,Z87⟩,⟨(R (R (R u22 (R Z1116 u21 21) 22) u24 24) u30 30),(R Z6786 u80 80),(R (R (R u22 (R Z1116 u21 21) 22) u24 24) u30 30),(R (R (R u22 (R Z1116 u21 21) 22) u24 24) u30 30)⟩,⟨Z2224,Z7553,Z2224,Z2224⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z5802,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u32 Z1414 32),Z6948,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u45 Z2335 45),Z3422⟩,⟨⟨Z533,Z6152,Z533,Z533⟩,⟨(R (R Z1788 u33 33) u39 39),Z7245,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,Z2522,Z3726⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6580,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1960,(R Z7454 u80 80),Z1960,Z1960⟩,(R u23 Z2805 23),(R (R Z4988 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5609 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1304 u81 81),Z6812,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2257,Z7692,Z2257,Z2257⟩,(R Z3234 u31 31)⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5836 u39 39) u60 60) u103 103) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1484 93),Z6991,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2385 45),Z3470⟩,⟨⟨Z554,(R Z6323 u80 80),Z554,Z554⟩,⟨Z1825,(R Z7305 u80 80),Z1825,Z1825⟩,(R u113 Z2556 113),Z3773⟩,⟨⟨Z722,Z6644,Z722,Z722⟩,⟨Z2067,(R Z7486 u80 80),Z2067,Z2067⟩,(R u120 (R u88 Z2886 88) 120),(R (R Z5035 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5154 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z799 u8 8),(R Z6716 u80 80),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z2150,Z7521,Z2150,Z2150⟩,Z2990⟩,⟨⟨(R u65 Z221 65),(R (R Z5680 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1354,Z6850,Z1354,Z1354⟩,⟨(R Z2292 u124 124),Z7746,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3319⟩,⟨⟨Z489,Z6000,Z489,Z489⟩,⟨(R (R Z1604 u87 87) u96 96),Z7090,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,Z2457,Z3617⟩,⟨⟨Z575,Z6420,Z575,Z575⟩,⟨Z1852,(R Z7402 u80 80),Z1852,Z1852⟩,(R u113 Z2615 113),Z3852⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5235,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z991 20),Z6759,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z2186,Z7540,Z2186,Z2186⟩,Z3038⟩,⟨⟨(R u72 Z286 72),(R (R Z5776 u60 60) u124 124),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1396,Z6901,Z1396,Z1396⟩,⟨(R u109 Z2319 109),Z7810,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3373⟩,⟨⟨Z509,Z6074,Z509,Z509⟩,⟨Z1750,(R Z7200 u80 80),Z1750,Z1750⟩,(R u49 Z2491 49),Z3672⟩,⟨⟨Z599,Z6532,Z599,Z599⟩,⟨(R (R Z1894 u33 33) u39 39),(R Z7439 u80 80),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,(R u22 Z2744 22),Z3881⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5286 u39 39) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1167 23),(R Z6792 u80 80),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2237,Z7580,Z2237,Z2237⟩,Z3169⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R Z5814 u60 60) u124 124),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u32 Z1419 32),Z6952,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u45 Z2339 45),Z3434⟩,⟨⟨Z538,Z6192,Z538,Z538⟩,⟨(R (R Z1812 u97 97) u103 103),Z7251,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u49 Z2526 49),Z3733⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6596,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1972,(R Z7461 u80 80),Z1972,Z1972⟩,(R (R Z2839 u87 87) u103 103),Z5014⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5623,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1321,Z6829,Z1321,Z1321⟩,⟨(R Z2266 u60 60),Z7703,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3259⟩,⟨⟨Z459,(R (R Z5851 u60 60) u124 124),Z459,Z459⟩,⟨(R u93 Z1488 93),Z7009,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u45 Z2398 45),Z3536⟩,⟨⟨Z558,(R Z6342 u80 80),Z558,Z558⟩,⟨Z1829,Z7310,Z1829,Z1829⟩,(R u49 Z2576 49),Z3795⟩,⟨⟨(R Z748 u31 31),Z6664,(R Z748 u31 31),(R Z748 u31 31)⟩,⟨(R u72 Z2071 72),Z7492,(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R u49 Z2908 49),(R (R Z5054 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5165 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z901 22),Z6729,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z2157,Z7525,Z2157,Z2157⟩,(R Z2994 u124 124)⟩,⟨⟨(R u65 Z233 65),(R (R Z5690 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1358,Z6856,Z1358,Z1358⟩,⟨(R u45 Z2299 45),Z7761,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3325⟩,⟨⟨Z497,Z6016,Z497,Z497⟩,⟨(R u32 (R (R Z1629 u30 30) u31 31) 32),Z7165,(R u32 (R (R Z1629 u30 30) u31 31) 32),(R u32 (R (R Z1629 u30 30) u31 31) 32)⟩,Z2461,Z3632⟩,⟨⟨Z579,Z6436,Z579,Z579⟩,⟨Z1857,(R Z7406 u80 80),Z1857,Z1857⟩,(R (R Z2649 u56 56) u60 60),Z3857⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5244 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z998 20),Z6774,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z2196,Z7544,Z2196,Z2196⟩,Z3045⟩,⟨⟨Z300,(R (R (R (R Z5793 u39 39) u60 60) u103 103) u124 124),Z300,Z300⟩,⟨Z1406,(R Z6932 u80 80),Z1406,Z1406⟩,⟨(R u109 Z2325 109),Z7846,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3382⟩,⟨⟨Z513,Z6088,Z513,Z513⟩,⟨(R Z1759 u97 97),Z7206,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3691⟩,⟨⟨Z606,Z6548,Z606,Z606⟩,⟨Z1924,(R Z7444 u80 80),Z1924,Z1924⟩,(R u120 Z2762 120),Z4904⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5296,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1255 29),Z6799,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2241,Z7589,Z2241,Z2241⟩,(R Z3183 u30 30)⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z5821 u39 39) u103 103),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u32 (R u20 Z1430 20) 32),Z6956,(R u32 (R u20 Z1430 20) 32),(R u32 (R u20 Z1430 20) 32)⟩,(R u109 Z2359 109),Z3454⟩,⟨⟨Z543,Z6208,Z543,Z543⟩,⟨(R (R Z1817 u97 97) u103 103),Z7285,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u49 Z2532 49),Z3759⟩,⟨⟨Z693,Z6612,Z693,Z693⟩,⟨Z1976,(R Z7467 u80 80),Z1976,Z1976⟩,(R u120 (R u88 Z2875 88) 120),Z5024⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z5630 u39 39) u103 103),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R Z1330 u30 30),Z6834,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2270,Z7711,Z2270,Z2270⟩,Z3264⟩,⟨⟨Z466,(R (R Z5866 u60 60) u124 124),Z466,Z466⟩,⟨(R u93 Z1493 93),Z7030,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2420 109),Z3564⟩,⟨⟨Z563,Z6360,Z563,Z563⟩,⟨Z1833,Z7314,Z1833,Z1833⟩,(R u49 Z2586 49),Z3813⟩,⟨⟨(R Z774 u80 80),Z6680,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u120 (R u72 Z2075 72) 120),Z7496,(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,(R u113 Z2933 113),Z5064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5171 u39 39) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z933 u81 81) u84 84),Z6750,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z2176,Z7532,Z2176,Z2176⟩,Z2999⟩,⟨⟨Z265,Z5759,Z265,Z265⟩,⟨Z1370,Z6861,Z1370,Z1370⟩,⟨(R u45 Z2304 45),Z7774,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3331⟩,⟨⟨Z501,Z6032,Z501,Z501⟩,⟨Z1723,Z7181,Z1723,Z1723⟩,Z2475,Z3639⟩,⟨⟨Z583,Z6496,Z583,Z583⟩,⟨Z1862,(R Z7412 u80 80),Z1862,Z1862⟩,(R u49 Z2682 49),Z3873⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5269 u39 39) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1005 20),(R Z6782 u80 80),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z2205,Z7548,Z2205,Z2205⟩,(R Z3049 u124 124)⟩,⟨⟨(R u72 Z328 72),Z5797,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1410,(R Z6938 u80 80),Z1410,Z1410⟩,(R u45 Z2331 45),Z3390⟩,⟨⟨Z519,Z6120,Z519,Z519⟩,⟨(R Z1763 u97 97),Z7216,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u113 Z2511 113),Z3715⟩,⟨⟨(R Z613 u80 80),Z6564,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1940,(R Z7448 u80 80),Z1940,Z1940⟩,(R u120 Z2774 120),(R (R Z4929 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5310 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1286 93),Z6805,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2247,Z7620,Z2247,Z2247⟩,Z3208⟩,⟨⟨(R u1 Z414 1),(R (R Z5826 u39 39) u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1463 u84 84) u124 124),Z6982,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u109 Z2363 109),Z3460⟩,⟨⟨Z547,Z6276,Z547,Z547⟩,⟨Z1821,(R Z7299 u80 80),Z1821,Z1821⟩,(R u113 Z2552 113),Z3765⟩,⟨⟨(R Z718 u80 80),Z6628,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z7477 u80 80),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,(R u120 (R u88 Z2881 88) 120),(R (R Z5030 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5650 u60 60) u124 124),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1345,Z6839,Z1345,Z1345⟩,⟨Z2277,Z7725,Z2277,Z2277⟩,(R u32 Z3280 32)⟩,⟨⟨Z476,Z5960,Z476,Z476⟩,⟨(R u93 Z1499 93),(R Z7080 u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2435,Z3575⟩,⟨⟨Z567,Z6370,Z567,Z567⟩,⟨Z1837,Z7327,Z1837,Z1837⟩,(R u49 Z2591 49),Z3824⟩,⟨⟨Z781,Z6692,Z781,Z781⟩,⟨(R u45 Z2095 45),Z7512,(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z2952,Z5071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5135 u60 60) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z790,Z6712,Z790,Z790⟩,⟨(R Z2133 u97 97),Z7517,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2978⟩,⟨⟨(R Z191 u84 84),Z5674,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1351,Z6847,Z1351,Z1351⟩,⟨(R Z2289 u124 124),Z7741,(R Z2289 u124 124),(R Z2289 u124 124)⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨Z483,Z5988,Z483,Z483⟩,⟨(R u93 Z1591 93),Z7087,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2454,Z3614⟩,⟨⟨Z572,Z6408,Z572,Z572⟩,⟨Z1849,(R Z7398 u80 80),Z1849,Z1849⟩,(R u113 Z2612 113),Z3847⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5190 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z985 u81 81) u84 84) u87 87),Z6756,(R (R (R Z985 u81 81) u84 84) u87 87),(R (R (R Z985 u81 81) u84 84) u87 87)⟩,⟨Z2183,Z7537,Z2183,Z2183⟩,(R Z3023 u60 60)⟩,⟨⟨(R u72 Z277 72),(R (R (R (R Z5765 u39 39) u60 60) u103 103) u124 124),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1392,Z6873,Z1392,Z1392⟩,⟨(R u109 Z2315 109),Z7797,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3352⟩,⟨⟨Z506,Z6064,Z506,Z506⟩,⟨(R Z1736 u33 33),(R Z7195 u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R Z2486 u80 80),Z3649⟩,⟨⟨Z593,Z6516,Z593,Z593⟩,⟨Z1869,(R Z7436 u80 80),Z1869,Z1869⟩,(R u113 Z2720 113),Z3878⟩⟩,⟨⟨⟨Z88,(R (R Z5282 u60 60) u124 124),Z88,Z88⟩,⟨(R (R (R u22 (R Z1117 u21 21) 22) u24 24) u30 30),(R Z6787 u80 80),(R (R (R u22 (R Z1117 u21 21) 22) u24 24) u30 30),(R (R (R u22 (R Z1117 u21 21) 22) u24 24) u30 30)⟩,⟨Z2225,Z7554,Z2225,Z2225⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u72 Z383 72),(R (R Z5804 u60 60) u124 124),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u20 Z1415 20),Z6949,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u45 Z2336 45),Z3424⟩,⟨⟨Z534,Z6154,Z534,Z534⟩,⟨(R Z1789 u33 33),Z7246,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u49 Z2523 49),Z3729⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6584,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1967,(R Z7455 u80 80),Z1967,Z1967⟩,(R (R Z2808 u39 39) u56 56),(R (R Z4994 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5617 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1307,Z6813,Z1307,Z1307⟩,⟨Z2260,Z7695,Z2260,Z2260⟩,(R Z3235 u31 31)⟩,⟨⟨(R u65 Z446 65),(R (R Z5837 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1485 93),Z6994,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2386 45),Z3472⟩,⟨⟨Z555,(R Z6328 u80 80),Z555,Z555⟩,⟨Z1826,(R Z7306 u80 80),Z1826,Z1826⟩,(R u113 Z2557 113),Z3774⟩,⟨⟨Z724,Z6652,Z724,Z724⟩,⟨(R u120 Z2068 120),(R Z7487 u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u120 Z2887 120),(R (R Z5039 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5157 u39 39) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z883,Z6722,Z883,Z883⟩,⟨Z2151,Z7522,Z2151,Z2151⟩,Z2991⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z5684 u39 39) u60 60) u103 103) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1355,Z6851,Z1355,Z1355⟩,⟨(R Z2293 u124 124),Z7748,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3320⟩,⟨⟨Z491,Z6004,Z491,Z491⟩,⟨(R u32 Z1625 32),Z7092,(R u32 Z1625 32),(R u32 Z1625 32)⟩,Z2458,Z3618⟩,⟨⟨Z576,Z6424,Z576,Z576⟩,⟨Z1853,(R Z7403 u80 80),Z1853,Z1853⟩,(R u113 Z2616 113),Z3854⟩⟩,⟨⟨⟨Z61,(R (R Z5239 u39 39) u103 103),Z61,Z61⟩,⟨(R u20 Z992 20),(R Z6764 u80 80),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z2187,Z7541,Z2187,Z2187⟩,Z3042⟩,⟨⟨(R u72 Z288 72),(R (R Z5786 u60 60) u124 124),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1400,(R Z6902 u80 80),Z1400,Z1400⟩,⟨(R u109 Z2320 109),Z7825,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3375⟩,⟨⟨Z510,Z6076,Z510,Z510⟩,⟨Z1751,Z7202,Z1751,Z1751⟩,(R u49 Z2492 49),Z3674⟩,⟨⟨Z600,Z6536,Z600,Z600⟩,⟨(R u109 Z1905 109),(R Z7441 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u22 Z2752 22),Z3882⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z5289 u39 39) u60 60) u103 103) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R u23 (R Z1169 u21 21) 23) u24 24) u31 31),Z6793,(R (R (R u23 (R Z1169 u21 21) 23) u24 24) u31 31),(R (R (R u23 (R Z1169 u21 21) 23) u24 24) u31 31)⟩,⟨Z2238,Z7582,Z2238,Z2238⟩,(R Z3180 u30 30)⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z5815 u60 60) u124 124),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u32 (R u20 Z1424 20) 32),Z6953,(R u32 (R u20 Z1424 20) 32),(R u32 (R u20 Z1424 20) 32)⟩,(R u109 Z2356 109),Z3437⟩,⟨⟨Z539,Z6196,Z539,Z539⟩,⟨(R (R Z1813 u97 97) u103 103),Z7257,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u49 Z2527 49),Z3735⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6600,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1973,(R Z7462 u80 80),Z1973,Z1973⟩,(R u120 Z2867 120),Z5016⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5625 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1322,Z6831,Z1322,Z1322⟩,⟨(R Z2267 u60 60),Z7706,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3260⟩,⟨⟨Z460,Z5852,Z460,Z460⟩,⟨(R u93 Z1489 93),Z7015,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2409 109),Z3542⟩,⟨⟨Z560,(R Z6344 u80 80),Z560,Z560⟩,⟨Z1830,Z7311,Z1830,Z1830⟩,(R u49 Z2577 49),Z3797⟩,⟨⟨(R Z771 u80 80),Z6668,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u120 (R u72 Z2072 72) 120),Z7493,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,(R u113 Z2921 113),(R (R Z5055 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5166 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z930 u81 81) u84 84) u86 86),Z6730,(R (R (R Z930 u81 81) u84 84) u86 86),(R (R (R Z930 u81 81) u84 84) u86 86)⟩,⟨Z2158,Z7526,Z2158,Z2158⟩,(R Z2995 u124 124)⟩,⟨⟨Z244,(R (R Z5706 u60 60) u124 124),Z244,Z244⟩,⟨Z1359,Z6857,Z1359,Z1359⟩,⟨(R u45 Z2300 45),Z7769,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3326⟩,⟨⟨Z498,Z6020,Z498,Z498⟩,⟨(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32),(R Z7173 u80 80),(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32)⟩,Z2467,Z3633⟩,⟨⟨Z580,Z6440,Z580,Z580⟩,⟨Z1858,(R Z7408 u80 80),Z1858,Z1858⟩,(R u120 Z2660 120),Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5245,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z999 20),Z6777,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z2197,Z7545,Z2197,Z2197⟩,(R Z3046 u124 124)⟩,⟨⟨(R u23 Z314 23),(R (R Z5794 u39 39) u103 103),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1407,(R Z6935 u80 80),Z1407,Z1407⟩,(R u109 Z2328 109),Z3384⟩,⟨⟨Z516,Z6092,Z516,Z516⟩,⟨(R Z1760 u97 97),Z7207,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u113 Z2506 113),Z3696⟩,⟨⟨Z607,Z6552,Z607,Z607⟩,⟨Z1925,(R Z7445 u80 80),Z1925,Z1925⟩,(R u120 Z2763 120),Z4911⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5300 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1261 29),Z6800,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2242,Z7606,Z2242,Z2242⟩,Z3205⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R Z5822 u39 39) u103 103),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1442,Z6957,Z1442,Z1442⟩,(R u109 Z2360 109),Z3455⟩,⟨⟨Z544,Z6212,Z544,Z544⟩,⟨Z1818,(R Z7293 u80 80),Z1818,Z1818⟩,(R u113 Z2549 113),Z3762⟩,⟨⟨(R Z694 u30 30),Z6616,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2030,(R Z7468 u80 80),Z2030,Z2030⟩,(R u120 (R u88 Z2876 88) 120),(R (R Z5026 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5631 u39 39) u103 103),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1335,Z6836,Z1335,Z1335⟩,⟨Z2272,Z7718,Z2272,Z2272⟩,Z3267⟩,⟨⟨Z471,(R (R Z5867 u60 60) u124 124),Z471,Z471⟩,⟨(R u93 Z1495 93),Z7039,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 Z2421 109),Z3566⟩,⟨⟨Z564,Z6364,Z564,Z564⟩,⟨Z1834,Z7316,Z1834,Z1834⟩,(R u49 Z2587 49),Z3818⟩,⟨⟨Z776,Z6682,Z776,Z776⟩,⟨(R u120 (R u72 Z2076 72) 120),Z7498,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,(R u113 Z2934 113),(R (R Z5065 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5175 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z934 u81 81) u86 86),Z6751,(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨Z2177,Z7533,Z2177,Z2177⟩,Z3011⟩,⟨⟨(R u22 Z266 22),Z5760,(R u22 Z266 22),(R u22 Z266 22)⟩,⟨Z1380,Z6862,Z1380,Z1380⟩,⟨(R u45 Z2306 45),Z7775,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3332⟩,⟨⟨Z502,Z6036,Z502,Z502⟩,⟨Z1731,Z7182,Z1731,Z1731⟩,Z2482,Z3642⟩,⟨⟨Z584,Z6500,Z584,Z584⟩,⟨Z1864,(R Z7417 u80 80),Z1864,Z1864⟩,(R u113 Z2708 113),Z3874⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5274 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1009 20),(R Z6783 u80 80),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z2209,Z7550,Z2209,Z2209⟩,(R Z3050 u124 124)⟩,⟨⟨(R u72 Z331 72),(R (R Z5799 u60 60) u124 124),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1411,(R Z6941 u80 80),Z1411,Z1411⟩,(R u45 Z2332 45),Z3413⟩,⟨⟨Z522,Z6132,Z522,Z522⟩,⟨Z1765,Z7241,Z1765,Z1765⟩,(R u113 Z2512 113),Z3716⟩,⟨⟨(R Z614 u80 80),Z6568,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1943,(R Z7451 u80 80),Z1943,Z1943⟩,(R Z2785 u86 86),(R (R Z4934 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5311 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1287 93),Z6807,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2249,Z7622,Z2249,Z2249⟩,Z3209⟩,⟨⟨(R u1 Z420 1),(R (R Z5827 u39 39) u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),Z6984,(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,(R u109 Z2364 109),Z3462⟩,⟨⟨Z548,Z6292,Z548,Z548⟩,⟨Z1822,(R Z7300 u80 80),Z1822,Z1822⟩,(R u113 Z2553 113),Z3767⟩,⟨⟨(R Z719 u80 80),Z6632,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),(R Z7478 u80 80),(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,(R u120 (R u88 Z2882 88) 120),(R (R Z5031 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R Z5651 u60 60) u124 124),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1346,Z6840,Z1346,Z1346⟩,⟨Z2279,Z7733,Z2279,Z2279⟩,(R u120 Z3292 120)⟩,⟨⟨Z477,Z5964,Z477,Z477⟩,⟨(R u93 Z1532 93),Z7082,(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2443,Z3589⟩,⟨⟨Z568,Z6372,Z568,Z568⟩,⟨Z1838,Z7345,Z1838,Z1838⟩,(R u113 Z2602 113),Z3830⟩,⟨⟨(R u32 Z783 32),Z6696,(R u32 Z783 32),(R u32 Z783 32)⟩,⟨(R u109 Z2110 109),Z7513,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2965,(R (R Z5119 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5149 u39 39) u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u32 Z793 32),Z6714,(R u32 Z793 32),(R u32 Z793 32)⟩,⟨Z2136,Z7519,Z2136,Z2136⟩,Z2979⟩,⟨⟨(R u1 Z195 1),(R (R Z5677 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1352,Z6848,Z1352,Z1352⟩,⟨Z2290,Z7742,Z2290,Z2290⟩,Z3317⟩,⟨⟨Z486,Z5992,Z486,Z486⟩,⟨(R u93 Z1592 93),Z7088,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2455,Z3615⟩,⟨⟨Z573,Z6412,Z573,Z573⟩,⟨Z1850,(R Z7400 u80 80),Z1850,Z1850⟩,(R u113 Z2613 113),Z3848⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5191 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z986 u81 81) u84 84),Z6757,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z2184,Z7538,Z2184,Z2184⟩,(R Z3024 u60 60)⟩,⟨⟨Z282,(R (R Z5767 u39 39) u103 103),Z282,Z282⟩,⟨Z1394,Z6876,Z1394,Z1394⟩,⟨(R u109 Z2316 109),Z7798,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3359⟩,⟨⟨Z507,Z6068,Z507,Z507⟩,⟨(R Z1737 u33 33),(R Z7196 u80 80),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R Z2487 u80 80),Z3651⟩,⟨⟨Z594,Z6520,Z594,Z594⟩,⟨Z1870,(R Z7437 u80 80),Z1870,Z1870⟩,Z2731,Z3879⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5283,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R u22 (R Z1119 u21 21) 22) u24 24) u30 30),(R Z6788 u80 80),(R (R (R u22 (R Z1119 u21 21) 22) u24 24) u30 30),(R (R (R u22 (R Z1119 u21 21) 22) u24 24) u30 30)⟩,⟨Z2235,Z7555,Z2235,Z2235⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z5805,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1416,Z6950,Z1416,Z1416⟩,(R u45 Z2337 45),Z3427⟩,⟨⟨Z536,Z6156,Z536,Z536⟩,⟨(R (R Z1791 u33 33) u39 39),Z7248,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R u49 Z2524 49),Z3730⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6588,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1969,(R Z7459 u80 80),Z1969,Z1969⟩,(R u120 Z2815 120),(R (R Z4999 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5618,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1309,Z6815,Z1309,Z1309⟩,⟨(R Z2263 u60 60),Z7696,(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3242⟩,⟨⟨(R u65 Z447 65),(R (R Z5840 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1486 93),Z6999,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2394 45),Z3528⟩,⟨⟨Z556,(R Z6332 u80 80),Z556,Z556⟩,⟨Z1827,Z7307,Z1827,Z1827⟩,(R u113 Z2558 113),Z3793⟩,⟨⟨Z729,Z6656,Z729,Z729⟩,⟨(R u72 Z2069 72),Z7490,(R u72 Z2069 72),(R u72 Z2069 72)⟩,Z2893,(R (R Z5044 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5162 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 (R u20 Z894 20) 22),Z6723,(R u22 (R u20 Z894 20) 22),(R u22 (R u20 Z894 20) 22)⟩,⟨Z2152,Z7523,Z2152,Z2152⟩,Z2992⟩,⟨⟨(R u65 Z227 65),(R (R Z5685 u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1356,Z6853,Z1356,Z1356⟩,⟨(R Z2294 u124 124),Z7749,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3321⟩,⟨⟨Z492,Z6008,Z492,Z492⟩,⟨(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32),Z7093,(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32)⟩,Z2459,Z3619⟩,⟨⟨Z577,Z6428,Z577,Z577⟩,⟨Z1854,(R Z7404 u80 80),Z1854,Z1854⟩,(R u113 Z2617 113),Z3855⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5240,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z993 20),Z6768,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z2188,Z7542,Z2188,Z2188⟩,Z3043⟩,⟨⟨Z291,(R (R Z5787 u60 60) u124 124),Z291,Z291⟩,⟨Z1402,Z6903,Z1402,Z1402⟩,⟨(R u109 Z2322 109),Z7835,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3376⟩,⟨⟨Z511,Z6080,Z511,Z511⟩,⟨Z1755,Z7204,Z1755,Z1755⟩,(R u49 Z2496 49),Z3689⟩,⟨⟨Z601,Z6540,Z601,Z601⟩,⟨(R u109 Z1906 109),(R Z7442 u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u22 Z2754 22),Z3885⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5290 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R (R u23 (R Z1172 u21 21) 23) u24 24) u31 31),Z6795,(R (R (R u23 (R Z1172 u21 21) 23) u24 24) u31 31),(R (R (R u23 (R Z1172 u21 21) 23) u24 24) u31 31)⟩,⟨Z2239,Z7583,Z2239,Z2239⟩,(R Z3181 u30 30)⟩,⟨⟨(R u72 Z392 72),(R (R Z5817 u39 39) u103 103),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u32 Z1425 32),Z6954,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u109 Z2357 109),Z3451⟩,⟨⟨Z541,Z6200,Z541,Z541⟩,⟨(R (R Z1814 u97 97) u103 103),Z7259,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u49 Z2528 49),Z3756⟩,⟨⟨Z671,Z6604,Z671,Z671⟩,⟨Z1974,(R Z7463 u80 80),Z1974,Z1974⟩,(R u120 (R u88 Z2870 88) 120),(R (R Z5018 u60 60) u124 124)⟩⟩,⟨⟨⟨Z139,(R (R Z5626 u39 39) u103 103),Z139,Z139⟩,⟨Z1323,Z6832,Z1323,Z1323⟩,⟨(R Z2268 u60 60),Z7707,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3261⟩,⟨⟨Z463,(R (R Z5860 u60 60) u124 124),Z463,Z463⟩,⟨(R u93 Z1490 93),Z7017,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2411 109),Z3559⟩,⟨⟨Z561,(R Z6348 u80 80),Z561,Z561⟩,⟨Z1831,Z7312,Z1831,Z1831⟩,(R u49 Z2578 49),Z3799⟩,⟨⟨(R Z772 u80 80),Z6672,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u120 Z2073 120),Z7494,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u113 Z2927 113),Z5056⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R (R Z5169 u39 39) u60 60) u103 103) u124 124),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R (R Z931 u81 81) u84 84) u86 86),Z6748,(R (R (R Z931 u81 81) u84 84) u86 86),(R (R (R Z931 u81 81) u84 84) u86 86)⟩,⟨Z2159,Z7530,Z2159,Z2159⟩,(R Z2996 u124 124)⟩,⟨⟨Z247,(R (R Z5753 u39 39) u103 103),Z247,Z247⟩,⟨Z1360,Z6858,Z1360,Z1360⟩,⟨(R u45 Z2302 45),Z7770,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3327⟩,⟨⟨Z499,Z6024,Z499,Z499⟩,⟨(R u32 (R (R Z1632 u24 24) u30 30) 32),Z7174,(R u32 (R (R Z1632 u24 24) u30 30) 32),(R u32 (R (R Z1632 u24 24) u30 30) 32)⟩,Z2472,Z3635⟩,⟨⟨Z581,Z6444,Z581,Z581⟩,⟨Z1859,(R Z7409 u80 80),Z1859,Z1859⟩,(R u120 Z2666 120),Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5249,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1003 20),(R Z6779 u80 80),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z2198,Z7546,Z2198,Z2198⟩,(R Z3047 u124 124)⟩,⟨⟨(R u23 Z317 23),(R (R Z5795 u39 39) u103 103),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1408,(R Z6936 u80 80),Z1408,Z1408⟩,Z2329,Z3385⟩,⟨⟨Z517,Z6100,Z517,Z517⟩,⟨(R Z1761 u97 97),Z7208,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2507 113),Z3708⟩,⟨⟨Z611,Z6556,Z611,Z611⟩,⟨Z1936,(R Z7446 u80 80),Z1936,Z1936⟩,(R u120 Z2771 120),(R (R Z4913 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5302,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1278 u17 17),Z6801,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2243,Z7612,Z2243,Z2243⟩,Z3206⟩,⟨⟨Z406,(R (R Z5823 u39 39) u103 103),Z406,Z406⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),Z6961,(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,(R u109 Z2361 109),Z3456⟩,⟨⟨Z545,Z6232,Z545,Z545⟩,⟨Z1819,(R Z7296 u80 80),Z1819,Z1819⟩,(R u113 Z2550 113),Z3763⟩,⟨⟨(R Z695 u30 30),Z6620,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2041,(R Z7472 u80 80),Z2041,Z2041⟩,(R u120 Z2877 120),Z5028⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z5635 u60 60) u124 124),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1343,Z6837,Z1343,Z1343⟩,⟨Z2273,Z7721,Z2273,Z2273⟩,(R u32 Z3268 32)⟩,⟨⟨Z472,(R (R Z5872 u60 60) u124 124),Z472,Z472⟩,⟨(R u93 Z1497 93),Z7054,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u109 Z2424 109),Z3568⟩,⟨⟨Z565,Z6366,Z565,Z565⟩,⟨Z1835,Z7317,Z1835,Z1835⟩,(R u49 Z2588 49),Z3821⟩,⟨⟨Z778,Z6684,Z778,Z778⟩,⟨Z2083,Z7499,Z2083,Z2083⟩,Z2942,Z5066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5176,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 (R u20 Z941 20) 23),Z6753,(R u23 (R u20 Z941 20) 23),(R u23 (R u20 Z941 20) 23)⟩,⟨Z2178,Z7534,Z2178,Z2178⟩,Z3018⟩,⟨⟨(R u22 Z267 22),(R (R Z5761 u39 39) u103 103),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1383 u31 31),Z6863,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u45 Z2312 45),Z7776,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3337⟩,⟨⟨Z503,Z6045,Z503,Z503⟩,⟨(R Z1733 u33 33),Z7183,(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R Z2483 u80 80),Z3644⟩,⟨⟨Z585,Z6504,Z585,Z585⟩,⟨Z1865,(R Z7421 u80 80),Z1865,Z1865⟩,(R u113 Z2713 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5277 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1091 u81 81) u86 86) u87 87),(R Z6784 u80 80),(R (R (R Z1091 u81 81) u86 86) u87 87),(R (R (R Z1091 u81 81) u86 86) u87 87)⟩,⟨Z2212,Z7551,Z2212,Z2212⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z5800,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1412,(R Z6944 u80 80),Z1412,Z1412⟩,(R u45 Z2333 45),Z3417⟩,⟨⟨Z525,Z6140,Z525,Z525⟩,⟨(R (R Z1786 u33 33) u39 39),Z7242,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R u113 Z2515 113),Z3722⟩,⟨⟨(R Z616 u80 80),Z6572,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1946,(R Z7452 u80 80),Z1946,Z1946⟩,Z2787,Z4981⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5590 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1292 93),Z6810,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2253,Z7625,Z2253,Z2253⟩,Z3211⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z5829 u39 39) u60 60) u103 103) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),Z6987,(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,(R u109 Z2365 109),Z3463⟩,⟨⟨Z550,(R Z6312 u80 80),Z550,Z550⟩,⟨Z1823,(R Z7301 u80 80),Z1823,Z1823⟩,(R u113 Z2554 113),Z3769⟩,⟨⟨(R Z720 u80 80),Z6636,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R Z7481 u80 80),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,(R u120 (R u88 Z2884 88) 120),(R (R (R (R Z5033 u39 39) u60 60) u103 103) u124 124)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z5664 u39 39) u103 103),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1347,Z6841,Z1347,Z1347⟩,⟨Z2281,Z7735,Z2281,Z2281⟩,Z3293⟩,⟨⟨Z478,Z5968,Z478,Z478⟩,⟨(R u93 Z1533 93),Z7084,(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2450,Z3591⟩,⟨⟨Z569,Z6376,Z569,Z569⟩,⟨Z1846,Z7354,Z1846,Z1846⟩,(R u113 Z2603 113),Z3842⟩,⟨⟨Z784,Z6700,Z784,Z784⟩,⟨(R u109 Z2115 109),Z7514,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2969 u60 60),Z5122⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23976 ok23976)
