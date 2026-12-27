import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s27138 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 57349) (lf 57349)) (node (lf 15637881001) (lf 117658348077086) (lf 15637881001) (lf 15637881001)) (node (lf 1044953874296258756) (lf 85222083526676) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13282128667113555558440) (lf 7305658340891777351716) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1543675923) (lf 86871619387416) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 116559775957036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8117540287063797563540) (lf 1130511270958104632) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041812513980628) (lf 9076861042636729712710) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118209782210711) (lf 8265105198911463276568) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288703129) (lf 9371909858729212428340) (lf 106115288703129) (lf 106115288703129)) (node (lf 1007711) (lf 1044925280483049484) (lf 1007711) (lf 1007711)) (lf 141304358772929)) (node (node (lf 18144022470681) (lf 8265060165114212745244) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114341567) (lf 116561923440716) (lf 17114341567) (lf 17114341567)) (node (lf 106390194929469984315408416) (lf 8781541974282720559126) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (lf 3359023))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 11068532865973856059404) (lf 7822230227550390878248) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 120960038027460) (lf 137998776270870) (lf 120960038027460) (lf 120960038027460)) (node (lf 68726792478765) (lf 8560181053094384680996) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 83418980840616371656237060) (lf 94568200896536) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002857885867424645268) (lf 9297969756748374245422) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103366625961301253300994070) (lf 1130531062973005892) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310323415) (lf 9445840982098098176110) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 48932092846101) (lf 7379409283991684235292) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564861) (lf 109963377180726) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 5368971278) (lf 1663131) (lf 1663131)) (lf 3449251)) (node (node (lf 10773348923201055662084) (lf 9372080982320913285148) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12953575609) (lf 139652204838996) (lf 12953575609) (lf 12953575609)) (node (lf 133056612319460) (lf 91264834125856) (lf 133056612319460) (lf 133056612319460)) (lf 3440955))) (node (node (node (lf 1368199) (lf 3506557) (lf 1368199) (lf 1368199)) (node (lf 16040452267) (lf 9371909852132142661672) (lf 16040452267) (lf 16040452267)) (node (lf 12322920488879407054862) (lf 130852286480416) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 9298226494919463764140) (lf 9076861023945032040484) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136283269) (lf 9297969744653746339864) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107859607) (lf 109962840309806) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 138004547862608) (lf 53332287348821) (lf 53332287348821)) (lf 114852675792889672658288700)) (node (node (lf 237595) (lf 6641602571436743295004) (lf 237595) (lf 237595)) (node (lf 4362575917) (lf 109964048269376) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 1071957873766367246) (lf 15101304989) (lf 15101304989)) (lf 3277079)) (node (node (lf 10847144912193109417990) (lf 95668115193886) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 954875284611965060) (lf 139654889193596) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16443613413) (lf 1044942872669356064) (lf 16443613413) (lf 16443613413)) (lf 3162439))) (node (node (node (lf 900812294652477572) (lf 7526974227183351070744) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 12282405043) (lf 9297969755648862617644) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610181) (lf 137999715794980) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 8781623057767711047736) (lf 16577896691) (lf 16577896691))) (node (node (lf 84023517546404981246148614) (lf 7822320290746845429784) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953558581) (lf 100067638165556) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441764505) (lf 1130537662861443182) (lf 119311441764505) (lf 119311441764505)) (lf 115457101795695841518534718)) (node (node (lf 85837127663780156267462668) (lf 9371729701549977747484) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091053) (lf 139650862661696) (lf 16980091053) (lf 16980091053)) (node (lf 778271) (lf 8781532965983954173972) (lf 778271) (lf 778271)) (lf 3244321)) (node (node (lf 57728185999399) (lf 105563719991326) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933703852103) (lf 2147704846) (lf 48933703852103) (lf 48933703852103)) (node (lf 6912794663) (lf 140746078945312) (lf 6912794663) (lf 6912794663)) (lf 3359063)))) (node (node (node (node (lf 1161938600137375748) (lf 3539297) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 11611234443) (lf 123155906297886) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 1130511268542185492) (lf 13758980235) (lf 13758980235)) (node (lf 1049465172316979368) (lf 8781397866791225835556) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013707411) (lf 7084306412609045069848) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573477) (lf 117659287601196) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834291348) (lf 972878684984377400) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041811574325428) (lf 1108015258624950352) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7896026202252887867526) (lf 9371909843336049639448) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 864792845495894168) (lf 138550545711156) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1810643) (lf 1062950674377408524) (lf 1810643) (lf 1810643)) (lf 1157564759124213952)) (node (node (lf 53328528793625) (lf 116558702215196) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819226783) (lf 117661435084876) (lf 12819226783) (lf 12819226783)) (node (lf 140752589668572) (lf 747687700647411744) (lf 140752589668572) (lf 140752589668572)) (lf 3506479))) (node (node (node (lf 1613957) (lf 3211639) (lf 1613957) (lf 1613957)) (node (lf 12684992677) (lf 9371765736944066543656) (lf 12684992677) (lf 12684992677)) (node (lf 129757137707204) (lf 1071941933532561430) (lf 129757137707204) (lf 129757137707204)) (node (lf 110016824868412175078228012) (lf 9076689887159191650340) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 99516339626131) (lf 6715398552731947221016) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508519) (lf 7896026214343152943150) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415303) (lf 1130537660042870852) (lf 135804250415303) (lf 135804250415303)) (lf 1144050111280234678)) (node (node (lf 10330573028833030774806) (lf 86871887822876) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 2056381) (lf 116560447045686) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 135247849324558) (lf 6510321741) (lf 6510321741)) (lf 3178765)) (node (node (lf 99517413499013) (lf 7822176178857304195102) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 1753174) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 882806686598234144) (lf 7047258181) (lf 7047258181)) (lf 3375425))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971431) (lf 139649252048936) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750395977) (lf 140747891277856) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523735087) (lf 9076861025044543668262) (lf 8523735087) (lf 8523735087))) (node (node (lf 7822230218758660702340) (lf 7527091320773662916632) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135801968418983) (lf 7896161322331974303790) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287348761) (lf 1044953871208480856) (lf 53332287348761) (lf 53332287348761)) (lf 139104664527037)) (node (node (lf 1269907) (lf 7895981168451274506268) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 7896161332227578953792) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 828743699054985236) (lf 16980353229) (lf 16980353229)) (lf 3375389)) (node (node (lf 100617059360903) (lf 7084360459103108497438) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 90170355646476) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 1107993268392067104) (lf 16443547813) (lf 16443547813)) (lf 3293511))) (node (node (node (lf 24740957888523) (lf 85772107743256) (lf 24740957888523) (lf 24740957888523)) (node (lf 16308953267) (lf 100067101294636) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 828753601303609382) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 8781541999571487998020) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118207768879251) (lf 7822338305145354944536) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558553) (lf 105565196386356) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622493337) (lf 1071938082556772364) (lf 123709622493337) (lf 123709622493337)) (lf 9445881521099734106334)) (node (node (lf 120958896808090) (lf 7084369465202851627036) (lf 120958896808090) (lf 120958896808090)) (node (lf 4362592303) (lf 8265060189303468556360) (lf 4362592303) (lf 4362592303)) (node (lf 15101321375) (lf 8781695095570539806740) (lf 15101321375) (lf 15101321375)) (lf 3227941)) (node (node (lf 12416524455) (lf 7527172388865490616350) (lf 12416524455) (lf 12416524455)) (node (lf 57729796874309) (lf 90168208162830) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 1098997064119549984) (lf 15638257831) (lf 15638257831)) (lf 3211609)))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 1138823) (lf 1138823)) (node (lf 15771984011) (lf 138549069316126) (lf 15771984011) (lf 15771984011)) (node (lf 44535388872717) (lf 1130522263658627092) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 8781478931584518651940) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004497941) (lf 6420241640352802766872) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025317) (lf 138550008840236) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254343) (lf 1130534360702631992) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975031351) (lf 9076861052532334362712) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 18143619768341) (lf 1245208) (lf 18143619768341) (lf 18143619768341)) (node (lf 499755) (lf 7822284278442500816950) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 1153040260453302284) (lf 1827027) (lf 1827027)) (lf 3162371)) (node (node (lf 53330676293661) (lf 9298122869240100470812) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581121) (lf 138552156323916) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 90165322481696) (lf 942183) (lf 942183)) (lf 3424565))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 7896107275837910876200) (lf 1433647) (lf 1433647)) (node (lf 5436399631) (lf 107762541953056) (lf 5436399631) (lf 5436399631)) (node (lf 139104127590605) (lf 1071946878650286116) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 99516339658901) (lf 95667712540696) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633258007) (lf 9371765740242601426990) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 1044943975603830854) (lf 135804116066455) (lf 135804116066455)) (lf 1024123)) (node (node (lf 119307280507029) (lf 6641584557038233780252) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056383) (lf 123157516910646) (lf 2056383) (lf 2056383)) (node (lf 8389369941) (lf 882795691481792526) (lf 8389369941) (lf 8389369941)) (lf 3162383)) (node (node (lf 1026919682362613892) (lf 6420241643651337650206) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 11953940565911115726917) (lf 139652339056726) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 7315693605) (lf 1044936275599491104) (lf 7315693605) (lf 7315693605)) (lf 3506497))) (node (node (node (lf 1253509) (lf 3539327) (lf 1253509) (lf 1253509)) (node (lf 1433769) (lf 7822203208151649861676) (lf 1433769) (lf 1433769)) (node (lf 14430150867) (lf 882795697320525860) (lf 14430150867) (lf 14430150867)) (node (lf 1144045712696983726) (lf 8707746009480191049784) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 47830433718291) (lf 9371765728147973521432) (lf 47830433718291) (lf 47830433718291)) (node (lf 135801968320663) (lf 117659421818926) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287234073) (lf 1130537661385048152) (lf 53332287234073) (lf 53332287234073)) (lf 9445872513899808129212)) (node (node (lf 33537319477261) (lf 6641611578635998052380) (lf 33537319477261) (lf 33537319477261)) (node (lf 8389107741) (lf 9371900858127027437632) (lf 8389107741) (lf 8389107741)) (node (lf 6510338135) (lf 7305649324896429572116) (lf 6510338135) (lf 6510338135)) (lf 3490077)) (node (node (lf 819750800968704134) (lf 7379517371482252951582) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 117661167575174) (lf 10402529292) (lf 117661167575174) (lf 117661167575174)) (node (lf 7449944167) (lf 1071965570347876384) (lf 7449944167) (lf 7449944167)) (lf 3359055))) (node (node (node (lf 9887797112474035109892) (lf 6420178589958019465240) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 31339638579221) (lf 7822284272944942678060) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726246480931749908) (lf 91269867634726) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13724904574675183108148) (lf 8781623064364780814404) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 100615582834823) (lf 112160387203096) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339638497305) (lf 8265042163909842763828) (lf 31339638497305) (lf 31339638497305)) (node (lf 1008925627905638552) (lf 129749620097036) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 9408965512754617893054)) (node (node (lf 86440483642843358226989070) (lf 7896071240443822080028) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4228309023) (lf 117661166649416) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 1107967979624333334) (lf 1843297) (lf 1843297)) (lf 3227943)) (node (node (lf 128105521160359) (lf 9298059819944828796958) (lf 128105521160359) (lf 128105521160359)) (node (lf 13490512069) (lf 108862053597198) (lf 13490512069) (lf 13490512069)) (node (lf 16577781959) (lf 1071984262045827104) (lf 16577781959) (lf 16577781959)) (lf 3342681)))) (node (node (node (node (lf 1089541) (lf 3309929) (lf 1089541) (lf 1089541)) (node (lf 59926403964941) (lf 94569274638376) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947084) (lf 747682760361295894) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 8560172045895129923620) (lf 16040943819) (lf 16040943819))) (node (node (lf 83417800140907063963435012) (lf 7527046284777389129752) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424759972) (lf 9372080991117006307372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426781003799) (lf 138001863278660) (lf 65426781003799) (lf 65426781003799)) (node (lf 13798700558169410289718) (lf 9445831971600308535400) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 48930482233367) (lf 139648178307096) (lf 48930482233367) (lf 48930482233367)) (node (lf 516123) (lf 9298023804341949300790) (lf 516123) (lf 516123)) (node (lf 1728715) (lf 738672804676943886) (lf 1728715) (lf 1728715)) (lf 3260675)) (node (node (lf 10625756967207516225560) (lf 138548935098396) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 96718788228421268288241696) (lf 9298122900026426048596) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990885) (lf 1107975676205760544) (lf 1990885) (lf 1990885)) (lf 3178809))) (node (node (node (lf 2617434119) (lf 3391869) (lf 2617434119) (lf 2617434119)) (node (lf 11142112669538808283150) (lf 112161460944936) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7449698319) (lf 16844980256) (lf 7449698319) (lf 7449698319)) (node (lf 1135037413930598604) (lf 8560262117887677497380) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 117110136316053) (lf 7084360455804573614104) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855654) (lf 105564793733166) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076770979996205891734) (lf 1130534361642156102) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056435)) (node (node (lf 14563877013) (lf 7895963154052764991516) (lf 14563877013) (lf 14563877013)) (node (lf 2056363) (lf 138550679928886) (lf 2056363) (lf 2056363)) (node (lf 8389369885) (lf 1044925280483049486) (lf 8389369885) (lf 8389369885)) (lf 3277077)) (node (node (lf 30239724199943) (lf 9297933719155262193694) (lf 30239724199943) (lf 30239724199943)) (node (lf 117111747322053) (lf 139653010145376) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 1153022668266995744) (lf 15906709733) (lf 15906709733)) (lf 3195205))) (node (node (node (lf 1384601) (lf 6420169582758764707864) (lf 1384601) (lf 1384601)) (node (lf 1581225) (lf 9371729710346070769708) (lf 1581225) (lf 1581225)) (node (lf 14430134419) (lf 1130512369127571492) (lf 14430134419) (lf 14430134419)) (node (lf 1144045712696983726) (lf 1044936275599687736) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 47832447000599) (lf 7896071238244798824472) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 138550143057966) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691792317210438467608) (lf 1130534363923857512) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 115457138711704186634747998)) (node (node (lf 85835946946058649289785356) (lf 7527055294175667142684) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685058221) (lf 123158187999296) (lf 12685058221) (lf 12685058221)) (node (lf 778327) (lf 8707601874500905631764) (lf 778327) (lf 778327)) (lf 3440927)) (node (node (lf 1035927981531652230) (lf 9371765731446508404766) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1646665) (lf 138004547862540) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 127550328799264) (lf 7986864231) (lf 7986864231)) (lf 3391829))) (node (node (node (lf 2080497675) (lf 7526983234382605828120) (lf 2080497675) (lf 2080497675)) (node (lf 64325255864341) (lf 9371810775139363586092) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771093) (lf 1044926383417786406) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664461525) (lf 9076870048736472842308) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118208171532435) (lf 116558433779736) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719541) (lf 116560312827956) (lf 106115288719541) (lf 106115288719541)) (node (lf 778333) (lf 747687700647411724) (lf 778333) (lf 778333)) (lf 70927023611969)) (node (node (lf 104464276209814) (lf 9371810766343270563868) (lf 104464276209814) (lf 104464276209814)) (node (lf 8523341855) (lf 139651399532616) (lf 8523341855) (lf 8523341855)) (node (lf 106389051217826615441096736) (lf 8560027923010472411158) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3375405)) (node (node (lf 12416524453) (lf 7896161313535881281566) (lf 12416524453) (lf 12416524453)) (node (lf 128107668906181) (lf 127553751547918) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 1153051255569743904) (lf 1908841) (lf 1908841)) (lf 3490139))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 117658348077086) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 738675560972320788) (lf 1663051) (lf 1663051)) (node (lf 1621353597059530792) (lf 747687703466000420) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 3422724115) (lf 6346436649659320827928) (lf 3422724115) (lf 3422724115)) (node (lf 93091568025198314593222676) (lf 116559775957036) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834406036) (lf 891813891691561016) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041812513980596) (lf 9076870049835984470086) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 6715326495144419672198) (lf 117657945423896) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7084382990303170461848) (lf 1474612) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 679963) (lf 1071946878649925644) (lf 679963) (lf 679963)) (lf 141304224555201)) (node (node (lf 35736342749213) (lf 112160655638556) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819292335) (lf 9298113888429124780108) (lf 12819292335) (lf 12819292335)) (node (lf 141302345474265) (lf 1071939182068891670) (lf 141302345474265) (lf 141302345474265)) (lf 3408175))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 11611234469) (lf 98967321215016) (lf 11611234469) (lf 11611234469)) (node (lf 129756131049668) (lf 972862741730230294) (lf 129756131049668) (lf 129756131049668)) (node (lf 68726792233005) (lf 8707755005684329529380) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 86321931657363) (lf 9297933715856727310360) (lf 86321931657363) (lf 86321931657363)) (node (lf 1499191) (lf 9371756733043346669614) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 1130533261996294212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204310323383)) (node (node (lf 48932092911641) (lf 7822131141761518780444) (lf 48932092911641) (lf 48932092911641)) (node (lf 1548467) (lf 112162400469046) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 118753161641998) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3482023)) (node (node (lf 10773348927599102173188) (lf 6420223629252828135454) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12953559225) (lf 138552693194836) (lf 12953559225) (lf 12953559225)) (node (lf 1876069) (lf 1044926379994693664) (lf 1876069) (lf 1876069)) (lf 3506491))) (node (node (node (lf 1630343) (lf 3539325) (lf 1630343) (lf 1630343)) (node (lf 12819226791) (lf 123156577386536) (lf 12819226791) (lf 12819226791)) (node (lf 5436448841) (lf 138004682096672) (lf 5436448841) (lf 5436448841)) (node (lf 1135037413527748780) (lf 9076870031144286797860) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 6641530511650192507012) (lf 9371756720948718764056) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669479) (lf 112161863598126) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603593) (lf 138004682096720) (lf 48934106603593) (lf 48934106603593)) (lf 114852675792889672121417788)) (node (node (lf 253979) (lf 6715389547731715719196) (lf 253979) (lf 253979)) (node (lf 4362575901) (lf 109964048269376) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 1153040260453302286) (lf 14832804045) (lf 14832804045)) (lf 3326231)) (node (node (lf 100617059377319) (lf 95668115193886) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026932878649892996) (lf 16844439564) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906676933) (lf 1062957271447273504) (lf 15906676933) (lf 15906676933)) (lf 3211591))) (node (node (node (lf 1006739467) (lf 7895909108658213191704) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 9371756731943835041836) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 972867689868099620) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662515) (lf 8781695115361749106744) (lf 16443662515) (lf 16443662515))) (node (node (lf 84023517546408279848181766) (lf 8265042148516679974936) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 31339772813353) (lf 9371765743541136310324) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509769) (lf 1153056753127964699) (lf 123709622509769) (lf 123709622509769)) (lf 141304358953199)) (node (node (lf 103364630364308) (lf 7379508363183486566428) (lf 103364630364308) (lf 103364630364308)) (node (lf 16980091037) (lf 138551351017536) (lf 16980091037) (lf 16980091037)) (node (lf 8523603999) (lf 8781541973183208931348) (lf 8523603999) (lf 8523603999)) (lf 3277089)) (node (node (lf 57728185999397) (lf 105563719991326) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874311) (lf 10402136078) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 1044953867785797664) (lf 16040927463) (lf 16040927463)) (lf 3424599)))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 1106053) (lf 1106053)) (node (lf 15772000427) (lf 1294366) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 891797948303196180) (lf 1679437) (lf 1679437)) (node (lf 128108541313192) (lf 7305739405685070168100) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 7748434236364146507923) (lf 7379454317788934766616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 117659287601196) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 1130522266074546232) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 1153052355081388112) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551489900678) (lf 123155503644696) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 864792845361676440) (lf 139650057355316) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810635) (lf 972885277557686284) (lf 1810635) (lf 1810635)) (lf 1157564759124213952)) (node (node (lf 53330676293663) (lf 9298113862040845713436) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325167) (lf 123158993305676) (lf 17114325167) (lf 17114325167)) (node (lf 140752589668568) (lf 828752495148040224) (lf 140752589668568) (lf 140752589668568)) (lf 3522863))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 15906218149) (lf 105564391079976) (lf 15906218149) (lf 15906218149)) (node (lf 5436432455) (lf 90170355646496) (lf 5436432455) (lf 5436432455)) (node (lf 139104127639757) (lf 972867685371740196) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117108525670547) (lf 7379481339386699038744) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508503) (lf 100067235512366) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441649815) (lf 108862053679174) (lf 119311441649815) (lf 119311441649815)) (lf 1112522164304265398)) (node (node (lf 10330573028833030774804) (lf 9297870667660967264284) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1564851) (lf 117659958689846) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 140746078552078) (lf 8389402717) (lf 8389402717)) (lf 3195149)) (node (node (lf 810742502202318980) (lf 92369580261406) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 46734412161093) (lf 138552827412566) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 891813885987192864) (lf 7047258149) (lf 7047258149)) (lf 3408193))) (node (node (node (lf 1253511) (lf 3441023) (lf 1253511) (lf 1253511)) (node (lf 1071961176664260774) (lf 139649252048936) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1513262256791060552) (lf 140754333728800) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 140203773485231) (lf 9076870032243798425638) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7822230220957885309060) (lf 100065759117336) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135801968418967) (lf 116559910174766) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287332425) (lf 1130531064315183192) (lf 53332287332425) (lf 53332287332425)) (lf 9445872513900345131228)) (node (node (lf 1269899) (lf 94568469331996) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 116561118134336) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 972858889278324756) (lf 14832738461) (lf 14832738461)) (lf 3391773)) (node (node (lf 127005875364007) (lf 7896017198347805163550) (lf 127005875364007) (lf 127005875364007)) (node (lf 5839069255) (lf 91269867290636) (lf 5839069255) (lf 5839069255)) (node (lf 15369543845) (lf 108857020432416) (lf 15369543845) (lf 15369543845)) (lf 3391821))) (node (node (node (lf 42333143932939) (lf 9297861658262689251352) (lf 42333143932939) (lf 42333143932939)) (node (lf 16308920467) (lf 100067101294636) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632900) (lf 882796796832153638) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 972885277557784644) (lf 2007157) (lf 2007157))) (node (node (lf 87421443301511) (lf 7896125281440327368728) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772715033) (lf 105565196386356) (lf 31339772715033) (lf 31339772715033)) (node (lf 119311307448473) (lf 107756703186956) (lf 119311307448473) (lf 119311307448473)) (lf 9445881521099734106302)) (node (node (lf 1302559) (lf 7896026204447548293148) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 8265096218100487585864) (lf 4362592287) (lf 4362592287)) (node (lf 17114587351) (lf 9076861015148939018260) (lf 17114587351) (lf 17114587351)) (lf 3309861)) (node (node (lf 1384615) (lf 7896107270340352737310) (lf 1384615) (lf 1384615)) (node (lf 57730333745221) (lf 101165472088078) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 1108004263508508704) (lf 16577847527) (lf 16577847527)) (lf 3227993)))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (node (lf 1053937981860438154) (lf 139648580960286) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 59928820162573) (lf 1044920335634071572) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 7305793448880598712356) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190542357) (lf 6641602569237720039448) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025301) (lf 139649520484396) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 891820488761327684) (lf 48934106488855) (lf 48934106488855)) (node (lf 13798732086116386390102) (lf 9445804941206451241048) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 31337759301653) (lf 138548666662936) (lf 31337759301653) (lf 31337759301653)) (node (lf 1007677) (lf 7896071254737473241142) (lf 1007677) (lf 1007677)) (node (lf 1827019) (lf 1108015258624950284) (lf 1827019) (lf 1827019)) (lf 3187075)) (node (node (lf 53330676293657) (lf 9371909845535072895004) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356228129) (lf 139651667968076) (lf 35738356228129) (lf 35738356228129)) (node (lf 1594336947366314084) (lf 972867685371379744) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3506485))) (node (node (node (lf 1543626759) (lf 3187075) (lf 1543626759) (lf 1543626759)) (node (lf 25841409253391) (lf 8265042157312772997160) (lf 25841409253391) (lf 25841409253391)) (node (lf 6376005647) (lf 138001863180320) (lf 6376005647) (lf 6376005647)) (node (lf 139104127590573) (lf 1098968476817162276) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117108525703317) (lf 95667712540696) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638307581975) (lf 7822284274044454305838) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 1130531063107223622) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1040507)) (node (node (lf 12416393367) (lf 7084306414808068325404) (lf 12416393367) (lf 12416393367)) (node (lf 1466539) (lf 1490998) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 891802890870751246) (lf 6241820701) (lf 6241820701)) (lf 3211535)) (node (node (lf 1368103) (lf 6715389548831227346974) (lf 1368103) (lf 1368103)) (node (lf 11953868503918762827780) (lf 9372081014206750490710) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7852564549) (lf 1071957873766367264) (lf 7852564549) (lf 7852564549)) (lf 3522881))) (node (node (node (lf 1384581) (lf 5829873772398985314328) (lf 1384581) (lf 1384581)) (node (lf 1581231) (lf 95669054717996) (lf 1581231) (lf 1581231)) (node (lf 16309199059) (lf 891802890870751259) (lf 16309199059) (lf 16309199059)) (node (lf 131407344877742) (lf 8781532985775163473976) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 17044108140551) (lf 7379562404179991855128) (lf 17044108140551) (lf 17044108140551)) (node (lf 7010591510958326464662) (lf 117659421818926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103971162662587912732344344) (lf 1153040260453302299) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 9335178535360133824700)) (node (node (lf 51129505521677) (lf 6715398554930970476572) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953559221) (lf 117660629778496) (lf 12953559221) (lf 12953559221)) (node (lf 794719) (lf 738671708118220820) (lf 794719) (lf 794719)) (lf 3522845)) (node (node (lf 1035927981531660455) (lf 7896026205547059920926) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 126457260597382) (lf 16844980236) (lf 126457260597382) (lf 126457260597382)) (node (lf 7986815079) (lf 1107994367903711264) (lf 7986815079) (lf 7986815079)) (lf 3457359))) (node (node (node (lf 9887797121270128132100) (lf 6641539518842936737816) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64324987412517) (lf 105564659515436) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400518164) (lf 137999850012710) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664576213) (lf 9445705851019532632132) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118207768879239) (lf 9298077831044803428376) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953443865) (lf 109963242962996) (lf 35737953443865) (lf 35737953443865)) (node (lf 977398781112287384) (lf 130849265942540) (lf 977398781112287384) (lf 977398781112287384)) (lf 2105473)) (node (node (lf 86441664369572614550798358) (lf 105563585773596) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341879) (lf 117661166649416) (lf 8523341879) (lf 8523341879)) (node (lf 53332287299617) (lf 7231862349700968775702) (lf 53332287299617) (lf 53332287299617)) (lf 3260711)) (node (node (lf 15637749927) (lf 8265060166213724373022) (lf 15637749927) (lf 15637749927)) (node (lf 128107668906183) (lf 138001997414414) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781927) (lf 1108013059601661984) (lf 16577781927) (lf 16577781927)) (lf 3359067)))) (node (node (node (node (lf 1409392645) (lf 3342697) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 94569274638376) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871749) (lf 882790749182656534) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 8781532974780047196196) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980732527781374738436) (lf 7822194189957278826520) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424759956) (lf 6715425586424339398702) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641372183) (lf 972885282054144068) (lf 52232641372183) (lf 52232641372183)) (node (lf 13798732086115580952630) (lf 9076870070726705397868) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 48932092846103) (lf 9372080980121890029592) (lf 48932092846103) (lf 48932092846103)) (node (lf 1007679) (lf 9371810780636921724982) (lf 1007679) (lf 1007679)) (node (lf 2056403) (lf 90162369658894) (lf 2056403) (lf 2056403)) (lf 3285391)) (node (node (lf 1351717) (lf 139648446742556) (lf 1351717) (lf 1351717)) (node (lf 11806492703664705601568) (lf 9371909876321398472788) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925351) (lf 1153011673150554144) (lf 1925351) (lf 1925351)) (lf 3277113))) (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567594852390) (lf 116559507521576) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7449665551) (lf 118757658394656) (lf 7449665551) (lf 7449665551)) (node (lf 1135037413930598572) (lf 8781623046772594769956) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 99516339626117) (lf 7379508360984463310872) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 9298023799943902789678) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 138003205521488) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056427)) (node (node (lf 119309428007061) (lf 92369446043676) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056347) (lf 139650191573046) (lf 2056347) (lf 2056347)) (node (lf 15101305045) (lf 1071946878649925646) (lf 15101305045) (lf 15101305045)) (lf 3326229)) (node (node (lf 56628540203047) (lf 9371720695450234617886) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377247941) (lf 2064508) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 891820483057057824) (lf 16443580645) (lf 16443580645)) (lf 3227973))) (node (node (node (lf 1646745) (lf 6715317487938654404632) (lf 1646745) (lf 1646745)) (node (lf 105564794618024) (lf 7084360466799689891884) (lf 105564794618024) (lf 105564794618024)) (node (lf 16309182611) (lf 90165322481691) (lf 16309182611) (lf 16309182611)) (node (lf 7986913395) (lf 1062950674377605176) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832447049751) (lf 105563317338136) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 138550143057966) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691792317210304249880) (lf 1130537662458789992) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 115457138711704186634747966)) (node (node (lf 85837127537679366701088780) (lf 7895990175650529263644) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685058205) (lf 123158187999296) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 8781388850795878055956) (lf 8523604055) (lf 8523604055)) (lf 3473695)) (node (node (lf 1384489) (lf 7527136360068471586846) (lf 1384489) (lf 1384489)) (node (lf 44535120453701) (lf 138004682096652) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927751) (lf 129749620490272) (lf 7449927751) (lf 7449927751)) (lf 3424597))) (node (node (node (lf 3154370575) (lf 7895918115857467949080) (lf 3154370575) (lf 3154370575)) (node (lf 64324987297813) (lf 109962706092076) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206549) (lf 1130534359494672422) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664461493) (lf 9445831951809099235396) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118209782145171) (lf 116558433779736) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107974313) (lf 9298113875234985246772) (lf 101717107974313) (lf 101717107974313)) (node (lf 761939) (lf 891802890870751244) (lf 761939) (lf 761939)) (lf 70926889394241)) (node (node (lf 122056462254230) (lf 7527172387765978988572) (lf 122056462254230) (lf 122056462254230)) (node (lf 12953575607) (lf 139651399532616) (lf 12953575607) (lf 12953575607)) (node (lf 106390194929471084095537184) (lf 8781388851895389683734) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3391789)) (node (node (lf 15637749925) (lf 116558836432926) (lf 15637749925) (lf 15637749925)) (node (lf 14564270277) (lf 138004279394318) (lf 14564270277) (lf 14564270277)) (node (lf 1621353597059760200) (lf 1108016358136594464) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3539291))))) (node (node (node (node (node (lf 155655) (lf 3490145) (lf 155655) (lf 155655)) (node (lf 3154485291) (lf 9298122870339612098590) (lf 3154485291) (lf 3154485291)) (node (lf 630859) (lf 747682760227078164) (lf 630859) (lf 630859)) (node (lf 128108541542568) (lf 7969741127546529169444) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 5570207763) (lf 6641584554839210524696) (lf 5570207763) (lf 5570207763)) (node (lf 101716973740181) (lf 9298113870836938735660) (lf 101716973740181) (lf 101716973740181)) (node (lf 9002984002601856041108) (lf 101165472284728) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1135041812513849524) (lf 1062968266563715152) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7895918115861830975622) (lf 117657945423896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864792845495992472) (lf 138550545711156) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 104576584825608356753915930) (lf 882806686598234124) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304291885280)) (node (node (lf 53328528793629) (lf 9298077833243826683932) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819292319) (lf 8265105227498765598796) (lf 12819292319) (lf 12819292319)) (node (lf 123709958095064) (lf 8781695096670051434518) (lf 123709958095064) (lf 123709958095064)) (lf 3440943))) (node (node (node (lf 1220741) (lf 3195253) (lf 1220741) (lf 1220741)) (node (lf 15906218155) (lf 7379517376979811090472) (lf 15906218155) (lf 15906218155)) (node (lf 129757137707210) (lf 972859991139221526) (lf 129757137707210) (lf 129757137707210)) (node (lf 13429788191944845590604) (lf 8781541981979301953572) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 99516071190675) (lf 9371720692151699734552) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772796967) (lf 7084369475098456277038) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415315) (lf 1071964473856475204) (lf 135804250415315) (lf 135804250415315)) (lf 140204310192311)) (node (node (lf 10330573015638421454868) (lf 7895918118056491204636) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1548459) (lf 7896161326730020814902) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 127550328406030) (lf 1810525) (lf 1810525)) (lf 3514795)) (node (node (lf 10773348927599370608644) (lf 7084306415907579953182) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 17248559289) (lf 139652204838996) (lf 17248559289) (lf 17248559289)) (node (lf 7315726437) (lf 1107976775717404704) (lf 7315726437) (lf 7315726437)) (lf 3522875))) (node (node (node (lf 11208417415) (lf 3359103) (lf 11208417415) (lf 11208417415)) (node (lf 16040452263) (lf 1376296) (lf 16040452263) (lf 16040452263)) (node (lf 6510223437) (lf 134150821412896) (lf 6510223437) (lf 6510223437)) (node (lf 1957999) (lf 9002983976757023670310) (lf 1957999) (lf 1957999))) (node (node (lf 7822122132367603810436) (lf 7084369463003828371480) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669463) (lf 112161863598126) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603545) (lf 138005084799056) (lf 48934106603545) (lf 48934106603545)) (lf 114852565098911132447113276)) (node (node (lf 1286299) (lf 7084324429206577840156) (lf 1286299) (lf 1286299)) (node (lf 8389140541) (lf 112163071557696) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 1108015258624950286) (lf 16980353237) (lf 16980353237)) (lf 3408153)) (node (node (lf 100616656707719) (lf 9297942726354516951070) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026937276696404100) (lf 137998641561612) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15906676901) (lf 1071964470836232224) (lf 15906676901) (lf 15906676901)) (lf 3227975))) (node (node (node (lf 2885787659) (lf 8264843990133075312664) (lf 2885787659) (lf 2885787659)) (node (lf 16308936883) (lf 7084369473998944649260) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610133) (lf 1044925283906158628) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880275) (lf 9076861034940148318264) (lf 16577880275) (lf 16577880275))) (node (node (lf 87421443301523) (lf 109961363914776) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772813337) (lf 7822284277342989189172) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622509721) (lf 90162369511436) (lf 123709622509721) (lf 123709622509721)) (lf 140204310388959)) (node (node (lf 120956816408724) (lf 98966515908636) (lf 120956816408724) (lf 120956816408724)) (node (lf 1564735) (lf 139650862661696) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 1071938082557263892) (lf 15101321431) (lf 15101321431)) (lf 3178789)) (node (node (lf 11342766245) (lf 9298023791147809767454) (lf 11342766245) (lf 11342766245)) (node (lf 57730333745223) (lf 90162369617934) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 1062968266563715104) (lf 16577798375) (lf 16577798375)) (lf 3490135)))) (node (node (node (node (lf 1138821) (lf 3195235) (lf 1138821) (lf 1138821)) (node (lf 11745452171) (lf 138549069316126) (lf 11745452171) (lf 11745452171)) (node (lf 42336231399437) (lf 85222083919892) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108407095464) (lf 828752496758816804) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1220629) (lf 92369177608216) (lf 1220629) (lf 1220629)) (node (lf 134702859493557) (lf 9371909854331165917228) (lf 134702859493557) (lf 134702859493557)) (node (lf 48934106587207) (lf 1044936279022436408) (lf 48934106587207) (lf 48934106587207)) (node (lf 69826975260759) (lf 1153055653616320592) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7896026205551422750854) (lf 123155503644696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516157) (lf 9372080995515052818484) (lf 516157) (lf 516157)) (node (lf 2056413) (lf 118753162035212) (lf 2056413) (lf 2056413)) (lf 141304291655872)) (node (node (lf 35736342732825) (lf 117658213859356) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325151) (lf 1671244) (lf 17114325151) (lf 17114325151)) (node (lf 140752589652184) (lf 882795691481792544) (lf 140752589652184) (lf 140752589652184)) (lf 3375413))) (node (node (node (lf 13221666949) (lf 3309943) (lf 13221666949) (lf 13221666949)) (node (lf 130304812884133) (lf 105564391079976) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436432399) (lf 90168208162848) (lf 5436432399) (lf 5436432399)) (node (lf 139104127639725) (lf 1044925280483409956) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117110136283283) (lf 7527055291976643887128) (lf 117110136283283) (lf 117110136283283)) (node (lf 30239992635415) (lf 100067235512366) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 138001997496390) (lf 135804250415255) (lf 135804250415255)) (lf 1144050110474928310)) (node (node (lf 10268893333) (lf 9371657643955939688476) (lf 10268893333) (lf 10268893333)) (node (lf 1564843) (lf 117659958689846) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 747687700647411726) (lf 6510321693) (lf 6510321693)) (lf 3244301)) (node (node (lf 1026919682631073957) (lf 92369580261406) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 55531042086981) (lf 139652339056726) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852630117) (lf 101160438923296) (lf 7852630117) (lf 7852630117)) (lf 3440961))) (node (node (node (lf 1384583) (lf 3473791) (lf 1384583) (lf 1384583)) (node (lf 12953444525) (lf 6641611587432091074604) (lf 12953444525) (lf 12953444525)) (node (lf 1728595) (lf 747687708499165220) (lf 1728595) (lf 1728595)) (node (lf 140203773452463) (lf 9445804913718660546598) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 100065759117336) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 116559910174766) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332377) (lf 1130533263338471512) (lf 53332287332377) (lf 53332287332377)) (lf 9445872513900345131196)) (node (node (lf 1286173) (lf 94568469331996) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 116561118134336) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 1107966880112705556) (lf 16980353181) (lf 16980353181)) (lf 3440925)) (node (node (lf 127005338427527) (lf 98966650126366) (lf 127005338427527) (lf 127005338427527)) (node (lf 12027736550504451858438) (lf 138001863180300) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9003074085041038983332) (lf 972886377069330464) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457357))) (node (node (node (lf 24740957888517) (lf 9371648634557661675544) (lf 24740957888517) (lf 24740957888517)) (node (lf 1089971177462849682) (lf 9297978762848117375020) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 102762089264516544363790356) (lf 1130511269750145062) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329415253) (lf 1071964470836330564) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 100615985504407) (lf 8265060162915189489688) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953542185) (lf 9298023803242437673012) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709622395033) (lf 5368971276) (lf 123709622395033) (lf 123709622395033)) (lf 9445881521099733975230)) (node (node (lf 18144022421519) (lf 100066027552796) (lf 18144022421519) (lf 18144022421519)) (node (lf 8523358271) (lf 116561655005256) (lf 8523358271) (lf 8523358271)) (node (lf 14967038111) (lf 828744798566613014) (lf 14967038111) (lf 14967038111)) (lf 3162407)) (node (node (lf 15637749927) (lf 109961766567966) (lf 15637749927) (lf 15637749927)) (node (lf 57730333810761) (lf 107762541953038) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911047) (lf 1153040260453302304) (lf 16040911047) (lf 16040911047)) (lf 3277145)))) (node (node (node (node (lf 1204363) (lf 3228009) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 9372080983420424912926) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 85222217744406) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 882795692287361060) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801155093) (lf 6715389545532692463640) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 138550008840236) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254295) (lf 1130512371275055172) (lf 65426915254295) (lf 65426915254295)) (node (lf 13798732086116386390070) (lf 9445840970003470270552) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 48929945346069) (lf 139648178307096) (lf 48929945346069) (lf 48929945346069)) (node (lf 516147) (lf 105565330604086) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 738671705165299726) (lf 2056415) (lf 2056415)) (lf 3195139)) (node (node (lf 10625612834976808796184) (lf 123155772080156) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 11806208975238779568160) (lf 117661971955796) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892581) (lf 1044925280483049504) (lf 1892581) (lf 1892581)) (lf 3359031))) (node (node (node (lf 2617368583) (lf 3219847) (lf 2617368583) (lf 2617368583)) (node (lf 34637770711055) (lf 109962437656616) (lf 34637770711055) (lf 34637770711055)) (node (lf 7449747471) (lf 138001997414432) (lf 7449747471) (lf 7449747471)) (node (lf 130307497500845) (lf 1107975676206120996) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516071190661) (lf 9297942723055982067736) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633159703) (lf 7896071250339426730030) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 1130533262130511942) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2072827)) (node (node (lf 14563877015) (lf 7379454319987958022172) (lf 14563877015) (lf 14563877015)) (node (lf 1466523) (lf 138550679928886) (lf 1466523) (lf 1466523)) (node (lf 8389369933) (lf 90165322481678) (lf 8389369933) (lf 8389369933)) (lf 3244303)) (node (node (lf 30239724216359) (lf 94568603549726) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940561512800755716) (lf 1835104) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7852564517) (lf 1098979471933243424) (lf 7852564517) (lf 7852564517)) (lf 3547567))) (node (node (node (lf 1646725) (lf 6198808653873847435288) (lf 1646725) (lf 1646725)) (node (lf 1417385) (lf 95669054717996) (lf 1417385) (lf 1417385)) (node (lf 14295916691) (lf 891802896575283236) (lf 14295916691) (lf 14295916691)) (node (lf 139654017663150) (lf 891813886658396216) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 30238650343447) (lf 7527136356769936703512) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 9371909855430677545006) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210438565912) (lf 1130533264412213352) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 2089087)) (node (node (lf 33537050976269) (lf 7084333436405832597532) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559197) (lf 117660629778496) (lf 12953559197) (lf 12953559197)) (node (lf 8523620447) (lf 7969732111551181389844) (lf 8523620447) (lf 8523620447)) (lf 3359007)) (node (node (lf 1035923583082487942) (lf 100066161770526) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1035945575462789254) (lf 127553751547916) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7047274567) (lf 1153030364848504864) (lf 7047274567) (lf 7047274567)) (lf 3539279))) (node (node (node (lf 9887797121271134789636) (lf 7084261376612771282968) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 31339638464533) (lf 105564659515436) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771141) (lf 972868789379727398) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664576181) (lf 8781695121958818873412) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118209782161559) (lf 9371864807339775852568) (lf 118209782161559) (lf 118209782161559)) (node (lf 11511025036863824265240) (lf 112162266251316) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1008925627905540248) (lf 135247849324556) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 70927023841377)) (node (node (lf 86441664369572614550798350) (lf 105563585773596) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228243487) (lf 1638472) (lf 4228243487) (lf 4228243487)) (node (lf 70925010280481) (lf 7305649325995941199894) (lf 70925010280481) (lf 70925010280481)) (lf 3309863)) (node (node (lf 12416524453) (lf 112160789856286) (lf 12416524453) (lf 12416524453)) (node (lf 14564270279) (lf 10402529294) (lf 14564270279) (lf 14564270279)) (node (lf 15503777959) (lf 1153049056546455584) (lf 15503777959) (lf 15503777959)) (lf 3391835)))) (node (node (node (node (lf 2483134469) (lf 3195245) (lf 2483134469) (lf 2483134469)) (node (lf 11068316684945203691532) (lf 95668786282536) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130306960629957) (lf 1130511268676403222) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 891802891542118436) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83418980840616371656237074) (lf 7895981166252251250712) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9002839869819446395028) (lf 98967723868206) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 1130522266879852612) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421719) (lf 9076897092324469669996) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 31338296188949) (lf 6198817663272125448220) (lf 31338296188949) (lf 31338296188949)) (node (lf 417835) (lf 7896107283534492270646) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 101158828113934) (lf 1728667) (lf 1728667)) (lf 3293443)) (node (node (lf 29140078370853) (lf 138548935098396) (lf 29140078370853) (lf 29140078370853)) (node (lf 11806492703664705568800) (lf 1736788) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990887) (lf 828753594659684384) (lf 1990887) (lf 1990887)) (lf 3359035))) (node (node (node (lf 4765048839) (lf 3441021) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 117659019165736) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12322920488879407054918) (lf 127553751547936) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1067481769849749676) (lf 8781695104366632828964) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117108525670533) (lf 98966247473176) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957911) (lf 9371810776238875213870) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 127553751547984) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2072701)) (node (node (lf 14564139161) (lf 92369446043676) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150015983770) (lf 9372080996614564446262) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305037) (lf 1098968476816801806) (lf 15101305037) (lf 15101305037)) (lf 3162391)) (node (node (lf 10847144907794660253702) (lf 7527055295275178770462) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 117111747289221) (lf 2080894) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 107757508788256) (lf 15638241477) (lf 15638241477)) (lf 3260741))) (node (node (node (lf 1646761) (lf 7084252369413516525592) (lf 1646761) (lf 1646761)) (node (lf 1466419) (lf 98967589650476) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 90170356006948) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 1071957873766563896) (lf 7852679219) (lf 7852679219))) (node (node (lf 84022336846697872777953286) (lf 105563317338136) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 139649654702126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509781) (lf 1130534364192292972) (lf 123709622509781) (lf 123709622509781)) (lf 115457138711704186634616894)) (node (node (lf 85837127663781805736280084) (lf 95667980976156) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091061) (lf 1572928) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 8781478922788425629716) (lf 6376054815) (lf 6376054815)) (lf 3490079)) (node (node (lf 31338833174565) (lf 7822284265248361283614) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166964805) (lf 138005084798988) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798663) (lf 130849266335776) (lf 7986798663) (lf 7986798663)) (lf 3490133))) (node (node (node (lf 9961448981879698046982) (lf 8264852997332330070040) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93089501971846011145191444) (lf 112161729380396) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470204565) (lf 1130537658029604902) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664330421) (lf 1071965570347958342) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100615985488007) (lf 9298113859841822457880) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107974297) (lf 117659824472116) (lf 101717107974297) (lf 101717107974297)) (node (lf 1007709) (lf 90165322481676) (lf 1007709) (lf 1007709)) (lf 141304359002337)) (node (node (lf 999903581552459926) (lf 8265042150715703230492) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 8265096220299510841420) (lf 12953575599) (lf 12953575599)) (node (lf 106390194929471084095471648) (lf 9002839852772854530070) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3457325)) (node (node (lf 1515689) (lf 116558836432926) (lf 1515689) (lf 1515689)) (node (lf 15638012101) (lf 130852286480398) (lf 15638012101) (lf 15638012101)) (node (lf 1621353597059760168) (lf 1153052355081388064) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3318163))))) (node (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 11745468587) (lf 9371909846634584522782) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 882790749048438804) (lf 15772262603) (lf 15772262603)) (node (lf 1049465172316979368) (lf 8560036937906308562980) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10134659219) (lf 6715371531134182948888) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025331) (lf 9371900847131911159852) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002017000365523092) (lf 138001057972280) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1103514964915290292) (lf 1071984262045827152) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7896026205551489900690) (lf 9298122867041077215256) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 833265998702641304) (lf 139650057355316) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1827037) (lf 101160438923276) (lf 1827037) (lf 1827037)) (lf 141304291885248)) (node (node (lf 35736342749209) (lf 116558702215196) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325175) (lf 117661435084876) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214564942040) (lf 9076861016248450646038) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3457327))) (node (node (node (lf 1351813) (lf 3162487) (lf 1351813) (lf 1351813)) (node (lf 130303739125925) (lf 100066832859176) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097464516) (lf 1044920335768289302) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13429720636300764741676) (lf 9002902910864219226148) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117108257235091) (lf 6641611576436974796824) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772698647) (lf 7822239238048180518958) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 1130534361507938372) (lf 122610110881943) (lf 122610110881943)) (lf 1144050111280365782)) (node (node (lf 84628054252200188107210772) (lf 86871887822876) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548443) (lf 116560447045686) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 130849265942542) (lf 6510321749) (lf 6510321749)) (lf 3547567)) (node (node (lf 99517413531813) (lf 7379454321087469649950) (lf 99517413531813) (lf 99517413531813)) (node (lf 1153027620231151800) (lf 123159664394326) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 1153012772662198304) (lf 7852597349) (lf 7852597349)) (lf 3350935))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (node (lf 16040583343) (lf 138549740404776) (lf 16040583343) (lf 16040583343)) (node (lf 6510223433) (lf 135250333057056) (lf 6510223433) (lf 6510223433)) (node (lf 8523735147) (lf 9445705834526858215462) (lf 8523735147) (lf 8523735147))) (node (node (lf 7822230220957885309074) (lf 7379517368183718068248) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 100617327796375) (lf 9298077843139431333934) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348809) (lf 138005219033168) (lf 53332287348809) (lf 53332287348809)) (lf 141304224719085)) (node (node (lf 1302683) (lf 7822194192156302082076) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 112163071557696) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 675621310113693716) (lf 14832803997) (lf 14832803997)) (lf 3424537)) (node (node (lf 127005875314855) (lf 9371729702649489375262) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026937276964839556) (lf 10402136076) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16443547845) (lf 1098986069003108384) (lf 16443547845) (lf 16443547845)) (lf 3260743))) (node (node (node (lf 111062084173963) (lf 85772107743256) (lf 111062084173963) (lf 111062084173963)) (node (lf 12282388627) (lf 7822239236948668891180) (lf 12282388627) (lf 12282388627)) (node (lf 51132995510293) (lf 1107975678689460260) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880243) (lf 9076870042139403075640) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615582834835) (lf 109961363914776) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558569) (lf 7896071253637961613364) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709622493385) (lf 828743699054886924) (lf 123709622493385) (lf 123709622493385)) (lf 140204310388927)) (node (node (lf 990895282651873428) (lf 98966515908636) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592311) (lf 7896125307828606435400) (lf 4362592311) (lf 4362592311)) (node (lf 17114603743) (lf 8781623037976501747732) (lf 17114603743) (lf 17114603743)) (lf 3195173)) (node (node (lf 11342766245) (lf 9371810767442782191646) (lf 11342766245) (lf 11342766245)) (node (lf 48933703852101) (lf 90170355646478) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257863) (lf 1071975465952673824) (lf 15638257863) (lf 15638257863)) (lf 3178841)))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (node (lf 15772016811) (lf 139648580960286) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162629) (lf 137998642053140) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 8560118002699601379364) (lf 1925227) (lf 1925227))) (node (node (lf 46730922074131) (lf 92369177608216) (lf 46730922074131) (lf 46730922074131)) (node (lf 101716973625493) (lf 1409068) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106587159) (lf 1071957876786708536) (lf 48934106587159) (lf 48934106587159)) (node (lf 69826975260727) (lf 8781695132953935151192) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1253401) (lf 9371954879332323426328) (lf 1253401) (lf 1253401)) (node (lf 499763) (lf 7527136373262611120182) (lf 499763) (lf 499763)) (node (lf 1810587) (lf 1062968266563715084) (lf 1810587) (lf 1810587)) (lf 141304157438144)) (node (node (lf 53328528777241) (lf 117658213859356) (lf 53328528777241) (lf 53328528777241)) (node (lf 9371810785588483047582) (lf 138552156323916) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 942181) (lf 891802890870751264) (lf 942181) (lf 942181)) (lf 3391797))) (node (node (node (lf 13221798021) (lf 3342711) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763674276) (lf 7527172394363048755240) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7449747527) (lf 91269867290656) (lf 7449747527) (lf 7449747527)) (node (lf 130307900154029) (lf 1062939679261327396) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 86321931657349) (lf 7822203197156533583896) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633258023) (lf 9297978763947629002798) (lf 65424633258023) (lf 65424633258023)) (node (lf 122609976533143) (lf 972886381565771846) (lf 122609976533143) (lf 122609976533143)) (lf 9372058511608756486326)) (node (node (lf 101715094462613) (lf 6346436651858344083484) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564827) (lf 9371909859828724056118) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 828752495148040206) (lf 6241820749) (lf 6241820749)) (lf 3260685)) (node (node (lf 1026915284316102788) (lf 9371702681051725103134) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 46734412128261) (lf 138552827412566) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693637) (lf 972878680487821344) (lf 7315693637) (lf 7315693637)) (lf 3473729))) (node (node (node (lf 1646727) (lf 3506559) (lf 1646727) (lf 1646727)) (node (lf 1433773) (lf 6715398563727063498796) (lf 1433773) (lf 1433773)) (node (lf 5839167571) (lf 828752501791981604) (lf 5839167571) (lf 5839167571)) (node (lf 139654017663206) (lf 882806687403638840) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 17044108140563) (lf 9297978751853001097240) (lf 17044108140563) (lf 17044108140563)) (node (lf 135802505322663) (lf 9371900848231422787630) (lf 135802505322663) (lf 135802505322663)) (node (lf 48933972287513) (lf 1130534362850115672) (lf 48933972287513) (lf 48933972287513)) (lf 9445872513900345000124)) (node (node (lf 18143888187405) (lf 9297933718055750565916) (lf 18143888187405) (lf 18143888187405)) (node (lf 8389107757) (lf 9298113881832055013440) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 6125057704176870785044) (lf 1826911) (lf 1826911)) (lf 3473693)) (node (node (lf 127005875298439) (lf 98966650126366) (lf 127005875298439) (lf 127005875298439)) (node (lf 127008023060679) (lf 138001997414412) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 1044943972181000224) (lf 1892455) (lf 1892455)) (lf 3490125))) (node (node (node (lf 42334217805837) (lf 6198817661073102192664) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 9371765739143089799212) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 891803996086911014) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329169461) (lf 8707836088069808390212) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118208171548823) (lf 112160387203096) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953542169) (lf 7527172400960118521908) (lf 35737953542169) (lf 35737953542169)) (node (lf 8265118743802991411352) (lf 127550328406028) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 9445881521099197104318)) (node (node (lf 34636831121431) (lf 7822284264148849655836) (lf 34636831121431) (lf 34636831121431)) (node (lf 4228309039) (lf 8265105225299742343240) (lf 4228309039) (lf 4228309039)) (node (lf 17114587295) (lf 972859988789952534) (lf 17114587295) (lf 17114587295)) (lf 3211559)) (node (node (lf 12416524455) (lf 109961766567966) (lf 12416524455) (lf 12416524455)) (node (lf 119310502125765) (lf 138001863180302) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911015) (lf 1062977062656868384) (lf 16040911015) (lf 16040911015)) (lf 3293529)))) (node (node (node (node (lf 80273610948740) (lf 3260777) (lf 80273610948740) (lf 80273610948740)) (node (lf 24741897609229) (lf 6420241649148895789096) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 738675561106538518) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 7969876235535350530084) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801187861) (lf 7084324427007554584600) (lf 46732801187861) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 139649520484396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 47834326425623) (lf 107762542051396) (lf 47834326425623) (lf 47834326425623)) (node (lf 13798732086116386258998) (lf 9076861061328427384936) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 31338296188951) (lf 138548666662936) (lf 31338296188951) (lf 31338296188951)) (node (lf 516139) (lf 105565330604086) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 1071938082556772366) (lf 1826971) (lf 1826971)) (lf 3219847)) (node (node (lf 10625756950164884652056) (lf 1277980) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11806492703664705601592) (lf 117661971955796) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925349) (lf 1071946878649925664) (lf 1925349) (lf 1925349)) (lf 3424567))) (node (node (node (lf 4764852231) (lf 3375485) (lf 4764852231) (lf 4764852231)) (node (lf 61026049777679) (lf 109962437656616) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449698375) (lf 10402529312) (lf 7449698375) (lf 7449698375)) (node (lf 139104127393965) (lf 1153011673150914596) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108257235077) (lf 9371729699350954491928) (lf 117108257235077) (lf 117108257235077)) (node (lf 93694038668630720082395158) (lf 105564793733166) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571222) (lf 1071965573368102982) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2089211)) (node (node (lf 12416393365) (lf 7822176177757792567324) (lf 12416393365) (lf 12416393365)) (node (lf 2056371) (lf 139650191573046) (lf 2056371) (lf 2056371)) (node (lf 6241755165) (lf 972867685371379726) (lf 6241755165) (lf 6241755165)) (lf 3195157)) (node (node (lf 30239321546759) (lf 94568603549726) (lf 30239321546759) (lf 30239321546759)) (node (lf 11953940565910847266820) (lf 138553498501216) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 6778560549) (lf 1107986671322202144) (lf 6778560549) (lf 6778560549)) (lf 3178821))) (node (node (node (lf 13490135173) (lf 6346382606463792283672) (lf 13490135173) (lf 13490135173)) (node (lf 1581229) (lf 9297942734051098345516) (lf 1581229) (lf 1581229)) (node (lf 16309215443) (lf 891802894427799588) (lf 16309215443) (lf 16309215443)) (node (lf 139654017630382) (lf 8781541992974418231352) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 47830836387863) (lf 7822284261949826400280) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 1425454) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691760790363645214744) (lf 1071984265065775208) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 70927023792239)) (node (node (lf 51129237020685) (lf 7379481341585722294300) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980123837) (lf 9371909865326282195008) (lf 16980123837) (lf 16980123837)) (node (lf 6510338079) (lf 8560027921910960783380) (lf 6510338079) (lf 6510338079)) (lf 3408159)) (node (node (lf 1035927981128999046) (lf 100066161770526) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 126458200121478) (lf 138004279394316) (lf 126458200121478) (lf 126458200121478)) (node (lf 7047274535) (lf 118753162035232) (lf 7047274535) (lf 7047274535)) (lf 3244369))) (node (node (node (lf 25840603750411) (lf 7379409281792660979736) (lf 25840603750411) (lf 25840603750411)) (node (lf 64325255864357) (lf 9298023798844391161900) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307415701) (lf 1130522264866586662) (lf 119311307415701) (lf 119311307415701)) (node (lf 134706483601589) (lf 9076861041537218084932) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 100615985488019) (lf 7896161310237346398232) (lf 100615985488019) (lf 100615985488019)) (node (lf 11511056563710617518104) (lf 112162266251316) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1008925627771322520) (lf 140746078552076) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 70927023841345)) (node (node (lf 86441664369572064459407374) (lf 9298023790048298139676) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341871) (lf 138551887888456) (lf 8523341871) (lf 8523341871)) (node (lf 106390194929471084095537232) (lf 738672807629848598) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3326247)) (node (node (lf 1384613) (lf 112160789856286) (lf 1384613) (lf 1384613)) (node (lf 15638012103) (lf 16844980238) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266164902) (lf 1108015258624950304) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440987)))) (node (node (node (node (lf 4630618117) (lf 3244397) (lf 4630618117) (lf 4630618117)) (node (lf 11068532865973856059428) (lf 9371729708147047514152) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1062970472097464516) (lf 891797948437413910) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941613) (lf 7969885242734605287460) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840614172431630340) (lf 94568200896536) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857884217955877012) (lf 98967723868206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 1044942876092203076) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310421687) (lf 9445831973799331790956) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 48930482233365) (lf 7084261378811794538524) (lf 48930482233365) (lf 48930482233365)) (node (lf 94905178124558540946620442) (lf 109963377180726) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056395) (lf 107756703186958) (lf 2056395) (lf 2056395)) (lf 3350935)) (node (node (lf 10773348927599370633253) (lf 139648446742556) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 11806492703664571351072) (lf 138552693194836) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 1990891) (lf 882796790993436704) (lf 1990891) (lf 1990891)) (lf 3391803))) (node (node (node (lf 1237127) (lf 3473789) (lf 1237127) (lf 1237127)) (node (lf 11745452199) (lf 117659019165736) (lf 11745452199) (lf 11745452199)) (node (lf 12322848423588385046542) (lf 138004279394336) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1135037413930401964) (lf 9003074047650059616292) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 117110136348821) (lf 98966247473176) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015777091735) (lf 7527172397661583638574) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 138004279394384) (lf 1777753) (lf 1777753)) (lf 70926889558125)) (node (node (lf 972878684850667668) (lf 9297915703657241051164) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362575925) (lf 8265042170506912530496) (lf 4362575925) (lf 4362575925)) (node (lf 16980386013) (lf 1107975676205760526) (lf 16980386013) (lf 16980386013)) (lf 3211543)) (node (node (lf 10847144912192706764806) (lf 7895990176750040891422) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1026937276964864197) (lf 139654889193596) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15638241445) (lf 972885277557686304) (lf 15638241445) (lf 15638241445)) (lf 3293509))) (node (node (node (lf 13490266265) (lf 7379400274593406222360) (lf 13490266265) (lf 13490266265)) (node (lf 3691421747) (lf 98967589650476) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 90168208523300) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896979) (lf 1153022668267192376) (lf 7986896979) (lf 7986896979))) (node (node (lf 84023517438318590189256710) (lf 9298023787849274884120) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515577) (lf 9372080992216517935150) (lf 1515577) (lf 1515577)) (node (lf 119311441764553) (lf 1130537662727225452) (lf 119311441764553) (lf 119311441764553)) (lf 115457138711704186097745982)) (node (node (lf 85837127663781805736280076) (lf 95667980976156) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12684992669) (lf 138551351017536) (lf 12684992669) (lf 12684992669)) (node (lf 1040479) (lf 9076626827968315326484) (lf 1040479) (lf 1040479)) (lf 3211553)) (node (node (lf 57727112241189) (lf 7896071241543333707806) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 85222217662478) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 135247849717792) (lf 7986798631) (lf 7986798631)) (lf 3539285))) (node (node (node (lf 1204243) (lf 86871619387416) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 7896161321232462676012) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406084) (lf 882806692436803640) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134705544077493) (lf 8781695123058330501190) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118208171532423) (lf 9371900836136794882072) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719513) (lf 117659824472116) (lf 106115288719513) (lf 106115288719513)) (node (lf 778323) (lf 972867685371379724) (lf 778323) (lf 778323)) (lf 141304359002305)) (node (node (lf 122058542669978) (lf 9371846795140289593372) (lf 122058542669978) (lf 122058542669978)) (node (lf 12953575583) (lf 116561923440716) (lf 12953575583) (lf 12953575583)) (node (lf 106390194929471083827036192) (lf 8781532967083465801750) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3506477)) (node (node (lf 1908905) (lf 9298113863140357341214) (lf 1908905) (lf 1908905)) (node (lf 15638143177) (lf 138004682096654) (lf 15638143177) (lf 15638143177)) (node (lf 13282128667113555558440) (lf 1108019656671526944) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p27138 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa9c13c8f6d1f913fee2eb82a71f923e343574ff99e0e1f0a7fbc4791feb0a4c0644ff38d521aac2f58f509dc73b8c0e04ff18ffa1dd27f7c10f027a04dc7158d530926020406f46af8b4a180232cc5eb0d5e167c32c4fed858a38d27f5c59f0d013e1e2d98461076d12ee1f88f86897312e428884ba9fd3012478e4fe78cc2171c2d04fe588c60eda7edcfd91fb603827f1ce0d1fc3045c6c84fdf8b8e11d47c44fdd8f4e206c2fe40df879a037c7edc2a10f8d3f662ee849d07993f5e09a803f00c10b6e2f8804307a90b6616c832b05b53f56019816d01bd3f4e2dd86089fa300cc03180089f9f01f43b8882b0e693f36007800b02053f2e00581049f93175c01c81be9f8f020408982a7037e03843b982a190421d0214ec2a106460a727e2c53b1f8715942c24f0580923c12576c0ef0ada12da530c0b30a8e120a085c10b15da0d3c52d410b868a0cfc1a08a60820f042c00981069f830dac2ab8f569a9722fc1798aea9a8f351c6a58daf022635ba6a3cfc11a92046c6a34fc1824204546b64fbf810e030a344c53b09ce1612342c6890b321a12321c0151d9518fe32185970c7d3ef629e84288efb208c3be4fbb8b0a159c383858a9f7317543004fb7864e0c842b4817e83b30e141c481d89f6b0e0c1694fb3810e041275dc23d0d663aea7d8c01d043606827d7c08701911ab635b86b50e111aa6354859d0d59163629d853d078d162e2c685070b153eb642887a5863e1ed43d24fab8576212c3cbc8310f2d3ea60a281689f4f15a42c24fa588a619a27d1c7c31f4320d44124285850a030a7cfc6e30c9d3e7610480169f370aa40df4f998462194a7cbc03d07993e56130833c9f270a7c1854f91805a03127c7c5ef0b413e3632b88109f1720f43edc8310fb53e261fd8f8780520f12332c5a10d7219942914f858bc618127c1c0090eca20cc3884f8186d20e5a7bfc8010af53df641987c09ef7143c29084209ef304740a788669eef16a41f483b49eeb1cb43b44f738ca6081c19e4f7184ea16ac01081a29edf16a41f586009edb0bd43b688330f313dae33e86ce9ed3021c0624f678ade0e343774ec5870a3b127abcf570af53d962a183b908413d8e35b856b0d4a1bb27b0c14306e203540b94f5f82860dd403d81749e770da479d4f5d8cf219cc2d04f5b869e188c3614f598afa3d5e1cd8f55900a201c3d8417d828e05f2368c6b70702159c38086ed0bd60d5c29f86d11ea7184c0654f518ace1adc3808bb987021bba5dbc4a30e421d625accb5917721bdc5db4f4f828215ec232815c9e9b152436840cb8d6a1b3c36886610b821682063c0c7001e032a7a5c0070006104403841f9804e172414881f903613d2601683c08e2f1c5c38a4f43808e3d0a7a3c57d0dbe3d1642287fe8e8f20c43a34f43896217c41eb482787161bc20f8c2c103e2075a3cdc3870dd51c6e2f481ed03a9180e2e886028e271e643cd87130e36209c40b8f218d32163c300400180023c827a0c54308493cfe13082d49e7b00b40644f3b868a0e6a79cc83310213cde04381088de31adc3784f35805e005a799c4510a453cc622e84d69e5b170c20e83c69deb3cb43004005800a000477a4f2f906a1cda5fecbff17fa148a796c76710253cae2e5802f07853ca63fe87be9deb027c77a84d68ecf20d43b34f278cc21aaa39dc08906791c7e3f8809b0e3e1cea792c0171e47052c033423f848608fc19e4f218b52180477783b69dfb20843f647559dfa1d5278acf150ea910fe21f8f1f8e461d6a75fc5c50c791f4e75f87d29e3b17d41e94f1b8be6075a78cc08702053c5e1af81669e2b211c3ff40bd817a02ac00b40b7814e02dc00b41678a8e059a789c54309013c462fa83d69df7051477d4f0f8f761cb6415872c9e1b051477c47d1908e1f42785c7bd0e73208439c481f9056207a77acef50e6d3c2635a86d09e0f20d43dc4f058bea075a781c81f10561eea3f0c8470fc13c063a588008e471c8c3e9477b90761dea77fc83910013bf642388368fcb201c3f247218e421f8a776c1451dd93bee2a58ef986aa05a277bc7b91deb20d43f44ef38a961d42778c79110621d32757c5931d5e1eda776c54d1dd91bae35b86ea9ddf1ee441a88129ddb0d8c0b4460d8f2220c441e460b8c1616543064eeb8e4a2102774c0c1077a1222773c2dd1dcb0ccc1254ee38eda20cc3db4ee18d6a0d8431b86d29d8f1ac47634ec986ce3b2276fcecf07313b763d5874b90761d2a76dc7ab0f1f20ec3c74ed9889e128a76bc08d0cd6120a76ac2611da7081c1ac833c9da3050429c815c9d9f20e43d54ecd86b602c41cf4ecb82d205941ad80c89d93097c15d4ec78a721b02762c14701da05f2761c5c707893b063b2865790661db232ac6550b36195a3d9c851072e1c9e39387b28f171c9c3c5480b8e26202c2c94ebb9d761b7a75fc82310993af611e8ebb909a1e1e41187868f03211c3c04eb9828e05fa75bc451090520e641d88389d6b1ea4759c8470ea93ac6427875d900e1d72422c84710893abe419880a9d5b0e6c755c845108e1ea23a8c14506be05a2392c7250ea1059e0a280b302cd3aa62cf859b028e05f407780ed0d550e7e0a28166873b0e7c186839c9d4f0504296834303220572752c1430aae0dac0b94581880e107a2bfc445171913e62c084f90afd3a8e17483670739) (q (ReplayFast.packedGroup 6 0x7ac83847438cb60aac24e80e10d3240643a1445f9aa638340618e1d07be38547ef8e3304f20a7445f40fb897e38346a980c31c3a175462f8c5b20d635dc09a80fb1c2a16a48398e0303c241d47dc80231026204441a88330f721f041da83b7079a119c22f8559080a14143f184a2a0eb07842ef8f8d9f1a1802839d06b1aee00fc837ce1d20c307ac8308d349e370b4478d5061a0c210ec0ea85ef1c6103ee7ef83fb01f541ae7068d531c3a02042d98e3520d6380c020906f20e541ae06181e120d541ce70e85f320e341840ea506f9aa6383470e81db20d607ac701506d83b205e2835c0c3204a3db43bb8e330f4e3f7c40d8e150b523ee2321c54b0c8541a6255905c8fb320ec3ec4fe58b523f92833cedd07293f9e1c6833c8c07180c7184661805a030c30086af0b46169c7178e330cc211f47f383c70c561a02832c5a70c01418e2fa83d4a04b175c8125061848a4032790c5d7037e1ddc3d3881b105e3c8282fc4930799417602383d0827711dc09d84f2a0b714143f1c7e310621fda82cc2c11e09415e2d38fb8a00719842e39002a02317cc8084f9f8c263e7a82ac081022a0382821c1372085414e1ec83d2a0a300e47e3504f8a86120a826c1ff0c0d412e2f3904980860f4a823c4cb11f538b62ec86110d322034414481d906a2072398c8330e61030e06183d9207638b2822c1392087009403043f98b7a0fe2256c03d095940f62b3858887f311dc1fc479d908e1e7418f40c3818640f4716503f856a4052455c877207e22aa331c6631f123852820c56f02fd40261e680d9201140fe1c48178a07b013c81dc1ff0c1540e633190049fb7167c32945b3893a0aac7ed44698b6611a41db503780f6282a803c7c110661f9c26b40c39c5a030c7f8c5e707ee0f4a244c12d00c11216242850909111fbe231802309ae1fa43f788350ffa1ee441683b70b1e1a627ccc03d1fe13be628384b28dcf05b469a40fb9aa63834719829d04f222ea061ce1d1c5a03ec10080c30dce35dc8038e031f320ffc1fe8e2b1df238527f7cfed1aa53be62f0803d021e317402a8d91023e354c043847b079a1f0c41a87b919fa007c7c38e3305263efc18580c90a8e3be27f6c11f1b213e66100860a8dcf1b9c1ff8e2b0e6f04646c846e7821e080403080250dcb354c269c1111b2111ee24584911fda04220f8c49300760f343e088330fce1f0c41a8737026e3fbc6a98d910102008c231809b030a134a061ce2d1c3a03ec0f883fd1c2a0ffc715820100b633f400f80c3200e380c8058e310bc618142cb85bb1c663e1c7cc86e4818738b470e80fb03e20ff470a8cfd003e015402d83ff1c56080462e8d770076124c37385e1079a1f0c3e3883510421ee439b87411f0e38cc6c890331aa60a4c183830b0546038403f80c9018611ec77c5033803e0204231814f01351b9e70e8e2b1aee124c71682011c0617a40eb82c309722412372c5e11a6a00dc62e87bf0f6e1ff441987750f8207041e69001054610ec2458e351c621aa408385dd8dce1b940bf40df806e124c0b683cd01be1f14003882b0e6a01f20f8c20103e235dc099903283e308040f88e030bc200f467e85dd2067018401480251c2a354c67e8c5d1b223f4c0a78e2b10be118c0b2854711c13f4e6a98cfd18ba36440a7885f02ca151c2a084f68bbb04f409b80511c56354c6c884930102006c0a783cd0f8620d439b809b08ba11942318e331c2a16ec1e241f18bd207c40eb8fd31aee0a8c1618e33007638d432d85dd093a40547ec40fb9c1a03ec0ff9033021e018401290359aa604746c8503387fe40be715900f82463642256d0090bbe0a8c2568e3481f738348078d7703fe03ea771c54702c903ee70e860b205e380c1fe8e1507fe38ac67e8c5d00b634d48158ee30bc617947188e35046e0aa424888b301f62332771ce1d0bc200f400f90330462094c30288dd0b7638cc7c382e71dc540ce69a88b3046e38c430290318b2e194a817c3ff1c56387462e85e903ae07541688e35092203ee02d8055120a03ec00b820d00ce146428984b2a01f33f47068e1d019a00ec0ff900f1c061784153860b07fe0ff47158e150926007c1e687c3106a1ee47c38e330b7618142f282d909722cb2807d00f1c3940b60bc816d110140ae02d888ea05305b44d3501387fa404a813c02308c602041db80e10e7b1edc419873ca04b0a9c0df50158f92405434c466388ee11e43318e14a0470a4c23c86869fe340047f885de89630aa415384b11c6940863dc8463106a1fa426d501f8c22189a757c6111d5d40763df90150b213fc67f887c8895b12b408445758aea1362331c5b31c650b3e331833c85930b24167833ca037122c1eb50198f4e20ba80bc25315b9203641a880d0b2540563fe882ca02716f4304500388fa0a4c3434f9ba00638da2efc5df1f35404616181d69e6f184c329412f825e3cda0f6c5e90b7207b27f5cfeb0c7112c62588d768d371d2c3ab4697841e0cf22c8c69b0b221a5a807c71b201b38c4805c43b1a690fe601683f883db07b430250098bc206fa803c5e903e1401622e8477076e38521fcc3f90789400e2ba8d90a003177424883cc8e37091438d4fff9fbe38cc0208e03007e35dc0058013054e045c7b68fc91aa61db409c8477106603243cc826f05e93ff61c6856f02f93f767ee87769edb) (ReplayFast.packedGroup 6 0x21c7fb8e3303fa00fc0618e1d0baa317425382a3058a38d432d8735202a0f3239ac0df021e12b40688d7718ba07f401f84a7057e1a6470a8cfd003e387406185d50cb2122c7d9817f0ad213c43f1903881a3037c0878c5d019a034469a804f1b2205b44f7817b0ada198e2b484f48cc30e0c76a40d1895a07f432c87e701be030c70e85d5208a0fec8058e151c62364467e8d3502da007c33180d11c5e10541da87b710661c443304663818617542ce85950bd6408c62f40d180c603441e687c510561cd4331807c81a303640688fd10e3a1ff43ba81c10cc708c479b46618f823f4406883cc895b037c70e80c31c1a12b41ec83df1c2a40d40148e0d021e11dc1e283c10b86198c33044ad8fce383406f8e1d095a40d23d1c8070f451f9e701804120dd19867f08d768cb3030c2d385a91c663f7c70a45dd808207bc80841f18dc61aa207dc1fd074a0c2a06fc0fb018638742ea81f11c560f9406f8137025a38346bb8493079a1f243fe87750bba380c301c1e12049177602080c31c3a17540f88e2b07ca03ec06f812d1aee124c1e687c710421d046c881eb0c0617cc0eb82a30bb9180e0f88e2b018638741f280fb01be04b46bb84930baa0f343e388210e82364409b8e0d1c6a0aac2eec6e701c5037e0618e1d03e238ac1f280fb0bf2037c47384010bba0af42ee80c307ca00942ea803f010e11ec1e687c90f821ff441988190fce135c22e80c9052619622eec0c307ca38340f08f991c6a180c40888330eda40942ee8d768c07030c1f285d50cc217ac30142d18eda1f040df83cd0546122c08440df83e2030c2fc8e1d1c560f9447384011c06010407d85d505a235dc24983cd120a1f2425c87fd0be6206433081db03aa08c469a80df1b210b460f880c31c3a38ac1f28e03008203ec0128c5d010e0b443e088330fce07ac78d8e350922241426b845d1ed23b2c2848ef885a3010406183e50baa0f34800848b1c6a0b4408441f181f6030c70e813903e20f641ef8e1508ee3d247c485c30cc60af407d8025027238740f883d901860f7c70a84771f12170c27b87431c0613cc2b2848b1e9214f43318d7718c2317470681e1054e4094466877305b220846c884a50e823ffc29180e1081201fc00b474380821a4e0f580608cc7009401f8575810e3da400b854b081210920f8c1390aea380c2568e0d03e20af22c7d02d1b210af60fe8d7718ba364469a816d110205e41d08385061107c62ba8e03095a383409c88e707f638540f88025018617546308c5d007e021c0fe900b1c6233f400f84a705460afc15e858f0f861f2441a87fd0f721dd480283b503823da4064841504620d6c17c8e2f067a089412d458f804a00fc04380170186175462e83cd09163ecc0bf85130ade019c1208654894f04bc78c8309094e0e840bf457580824182256c1f10272030c2ea81e10c022044419876d204a35dc01f8087095907c606185a30b52198a07dc0c31c3a3db41f280fb1aa617542ba81331aee07c42498e15079a00a43e088330fce135c22e84651c66171c2c74575818638747b683e5097e15d470180fb1aa617542fc88e708021a4c6bb8493079a1f043e3883310421f9c3a084d920aa07f41518309074a3e6a349c7431c6a0b1446681fd0d26223a3a1c02901860f9424890010f861f0441a88330e561f9c26b845d08ca38cc2e387429f8f053c0384f6d9c5603ec09e89108d2706d4349830898bf38d4719865b093a40fc7ec47e38f7e1abe3fe88190bf51a6601483fb1fad1a4e12988b28aeb03ec6a980c31c3a01040f790111c6a15d43f18e2a8aeb03ec0f780411c3a030c09e857507b20f7c03080291c2915d607d8e1d03de01048088e35018617543498d770aea3f62349c1ef00820b040eb85ef201915d63e487fd103215d432cce330b67169c2fd4575818617547ef8e150b5217ea07dce1d01f615d470186591c1a16cc0618e2b07ca078402d8a368b67016432c45759c3a03ec32c80c31c1a38ac1f28d530baa01042ba8d770102124c2d983cd1c6a1f043e385f3106620843f3874109ae415422e846508c60a8c7198e1503ae171c014805f078915d60208e1d01f619640618e2b07ca354c2ba81db1e3638d424890010f8220cc3f384d708ba11942318e331c2a171c014858f80b60f122bacd910082030c71583e50baa07ac78d8e35092240043e487c10ffa20cc40c882d0fce180482b86af09b215d42c785a31c6638bc2b88e370d261a6436386d505461c2c0eb81d10b36093431d46599c5638346a980c30baa317c70181e10cb235dc2498fc68cb3030c7158e0d18be380c0f0888f018617546a983e51c1a317c70181e11e8e38547cc8e3518ba36442ee8833102218042d18cfd029e196477188688cb300a402e83c48bbb030c2ea876d0f8206fc0de83cd054608c424581071a6a317421d8e310bba196262fc0c307ca354c2ea804118be38d42f98f6d1aee124c1e687c710421d0482a82a303d6075a7b6cd5318be38d402081eb1e353d1e0118f6f1dde3f9262fc0c30fc70f9424890010f861f0441a88330e561f9c26b845d08ca118c7198e150b8e00a43a1c3c70816364467e8d350036053c031807088bf15547a340fb9c1a354c0618e1d0baa03ec1ef8e151fbe38cc22f81351aee02043a18e350fc6380c62dc1e11ed91f8e70e80410be6))) (q (q (ReplayFast.packedGroup 6 0x3c64031801f02d6076403e87310f6d06de061817f07e238541fa8e2b07b2380c2eb8001021e3d1c7b78d53102620d43dc81b71c1a076400f8cfc836f0fd4715900f000105fe7018001000e00fc1e883d3095617b47158e31201e38340de81db20863fba000c001000e00fc78e8001000e00fc70183d107a612ac2f68e2b1c6206dc706817f037b34d400381330186175c01f8035046e06f43bb87a710363dbc70a802903fa01820dbce03036e380c0008007007e0f4425880c303c20f4c2f68e31095638ac2ca848b1e8638d42ef8f210eee1db41f587a7106638543f8882f0f3212ec2c882f708ba1b5436b839109aa38dc2b8870c82ff001c099803f18ba030c0ed8061208600a46a98e1519fa118c6c883eb029e2384771885e80cf0fac7a34001800e0fd4715817f1c060af470681bf025a021c01285f50002030c1f88e150b520f6401f8f4307ae38d424585d300ce1804389881705ea208413787ed1e620322033c3f502fe380c2fa81bf000e00fc0128087002e0f5c257812d18ba076c78281d50202083412980671b22142c2c288db1216062c43f42bd83de41620dfc3f51c5605fc70185f501860fc470a83d9000e00fc6a9846308f61ee441a87e9094d05fe00083f11c2a0fd471583d902fe06dc0b4c0071e8638d40b480c30bae16a483a8e0d1a6a33f4031801f037e122c0ec87bf0ffa1dd441681c10b2208c411b86d50caa38c20ecc007010e009406185a90d2906fe06185d7000e00fc1eb8fb30bda05ac71882371f9e07020bfc0c30bae00041f88e1507ea38ac1ec8d5308f61efc3fe877502fe07040dbc0351a6905fe003803f00020fd471583f11c2a0f647a18e350186175c6a987ef09160f5c2f68e31046e34d202fc5d71f1a06fa000c0c307e238541fa8e2b07b2001c01f8c5d0546000470185f51e0a076c02f8f4307ae38d425785d31e8e354c78c81d902fd00061f88e1507ea38ac1ec80070186175c7a18e35055238340b482bd036e00047a3845d08c2354c7198025010e3fd215ec3d907ea38ac1f88e150186001c7a18e3502d20aa470685d7054616a401f82bd1aa60094043812f091612bc1d08601102e20843f684d708ba118432c43a18546001c01f8f1902d634d41548e0d018616a462e81db036a05fc67e83a107120e340318303116e01f413782930d1e1ccc719883508c2209433842bd87b20fd471583f11c2a030c2eb85a904871f8c23d41698186175c003812d0266354c70681e11e8d001e6bb82bd0486001c020808f02d217d482942438bba090c7158007008235dc01d858f1c3917761218e2b000e0104047858f8bea12b61fa83d2848735dc12182bd806634d2121cd770e6e36446bb8007011e01042fa82431a6a31740b6906d1101090e00381ef011e3c1415180410bea177471a8d77092a030c09b8d530b1e38541f883d2800f35dc7018007048638ac39b8d771c06001c25682bc8d2b0edc7c3845d0cb33fd471944ad80b612b2269c505063e1e8c3fc44ad848638ac32c81371aa6364469a80810072023c25680431faa1d0441087730d2a00e404780430186175c0e0823709a5196601c808f0086196434ac2b51c6a17c41e946598072090c71581fd011e12b402180c3208601846a980291c2a163e2d483eb204d090e01c808f00860fd412181fd20861b92121cd350072023c06f8e35056a04f404783f5008607f482180611aa600646c88cfd010205b406e8fd10e2e1cfa003cd771c0600e404780c31c1a05a40f082a707b23f243b787770eda1dcc41a87a71066208439587f10f321d041218e2b02360fac17b8e15005212b407180e10006001c6c8818b0306135422e83c1081601c467e42439aee380c70682a7018607847e4877310421d0401c808f01be0b647f18243027236446a980810dce0372121ce0304863832269c2d11c61090e15388cc82d305a47158d77011e030c706811b0486380c2eb81e1054e3f243bb87a70fe2206c7b786011c2a168c1f884bb08ba135c256c48b092a0b6c71a4243811e010c2fa83d300b6023c2fa804303d6075412181691c56383469a8d77023631742c744a7a036135a23dc0231fc905a66bb808f00860fd40b4813d03fa41146a98d9102223f4a1d1c04305a317b41e941698186023c06f8e350ba60fd432c80431c1a41d478e8e0281bf0fd425482da81a3184c31c408f81be023c7158fef01a235dc06180df021e3174012808702d2169c2d285a91c6638bc70a847d018a3cb4765416981a235dc043803f018638740478e2b07ca1f9c06f810f0baa05a40f08e0d08f60f3435787c882d317541688f391f7103460478e2b0e6e037a047c0c31c3a023c1ef8e1500520f6425680df021e31740fe869900c235dc0098d910222354c23b8f3d078213dc062828b0a7a05a2047cd91094e35dc25681fd0d3238540688d530cb21f9c06f810f018638742ea8c5d201638c467e8d35029e018c04788350e661dbc3e1881310520f34300848b0746041c183830902d60d4c03e8163036a25b21d1cd911aa633f40a78d3503fa1f9c06f810f018638742ea8c6118ba0a8c16282bf038238d4118807b0caa1b5434a865b1c660e8c185828d02c6410449443a3874a0e8c37681630ade24a2047c0230f721c541db808f0011129e0688d5309a6037a068c02501be043c25680d11aee) (ReplayFast.packedGroup 6 0x1f9c3d3827902ca152c5774155904200dc042800102aa04dc41587c9105e10c46ba8d8f105a05b4490482f8ad205ea416ccfb1b1e053c6a8482b800200dc014843119f620a441587e702ca152c5b4482b99f6363c4148d51029e25f20aac001104220ac020805902a920ae0148085027e208c0008821006e10c46ba8e211c1638047138033054e07842d3805e9053387c2b98d8e904b10d42188e24904711f4761482180860f4240dc0430eed20660bc817b06560cb428987b981163c9201bd03b010a00043dc804300821fe401b87c28f73043c04280010f7234e43f987f91a3204e409e8fdf20c634546978d3d18b634b23dcc059010a00041e887c3006e1ed440783e30f71203e2188e208f7f102479147a187c633ec6a8814f1251198e62a8c590a4508d66bc83e31ae900de3c8813d0ff604e4087823507c600dc6bc8d011c0e355c153808102da018c00d80dd0b770a8400444d387063b9a11ac10f1aea1e4471087fb1c0204e47ef8d5118b6389a042c4d3103600fc3d0800f021204141c28235010a1ddc01280011d7215a433185bb0862346a269c81b0f42003c11a8085004a000401f8109020a0e143bb8eb91b1e15a433185ba846b00fc04287770f4200a400780010f4604d40828109070a198c75c41579a660f6c69840858f4200a4007803f00022064407905d1036041408483850f7e02120aac431086a1ed4712408582d600940148019000202146728d311a2a104475c8d1b0a0e144c0a78165084225ea042c431085a10cc7108c5318ae33ec7098d511c02018c3fa80350f6e1eec34a87310e5a02140418f4b00fa055c0aa8233046a134a40dc0510f41203e01f880e9033014c3d048059dde2012407c3d10fdf1fbc71083e91c25201e1f683e71c311e8601f83d10f42000440780610266201a407c0010f4200fc1e881fd100f34bc2188e0a900b16a42ff43d58bda0f523fec23715811fee70783e31c151fe669c83e31a651fde69c83e91a611fce69b83ed1a711e8600087a10fe51fd62088f768fe700fc1e88d1b0fe310c46c747ef87c60f6c70c47e7881610442098e131c461f5e2e183c28f8736541f18d8e8f4300fc1e887c31fae018409687d70c161e823d3c2df053a354467d87a71c4d16ee3f387c508621cdc69b8d150b7a16ec2b98d31090a118c5b547e79a66387c6a88cfb086a15cc0a78e2512fa1cdc33485bb16d6119471347a187a200043d087bf8f6a1efa3d0c0010fde1e842188d2d1a72339468a81e1029e1f9a3d0c7ef0f4219a40b2854b078210c46968d371a72345469885e103c2019a3f7ce011c42387c6a88cfb03c215cc0a787ed94661f9e3e489348faf00043c887a30b7a1cdc3dfc7c50f7d1f0e0f587c28f9f021c7d981090f9b0e143e5c5691d711f0e0ed803f00021f0c02c825104b21f2c3e787c5086219543ee87e70ace1f5c67287cd1a291f9e27788e3167e04740c682ef1a2a25f405f8af08fbb23940c98b408f9f00043e284310caa34b469b8f990ae6048c69f88e30dc6162a3e5c3d100021efc32a87cb09ea159c3e787d7810e3ecc08483851d711f3e67d8d510f9b1f247bc47cb9c3e048c47347c98a8205923e2c431085e34ea3e1c1ff007e0f440008791026a1f041f183db1c3213cc68084770cd23de46ab47c180021e4471083e91c2613cc67d84770cd23de46a847bf9a661ee621a8e248f231e4470f83e31c711ed612285ef03a91e9e0a7827912c51e8e3d18e1f07b6385a3d1c3e707c2384a3d0c7a11aaa33fc7028e391c3e053c0f083e312691e862b98791146625f43d081e11aae053c68047a19a9e053c67c479f9aae0f8c6a847998e7200223cac8670322236a3c8c3ed07c238823bbc5e707a91dce2968f4e8edb062c7e04763828a3b2a3b0c5d720e91d4e08f90328e8307847fd473f87ca415a39bc5e320990a1604482848e6b1ac47ad47338d6a3daa368c6d11ea11cae2a18ee882bb05040ae4171828605c20bac14302e91b1635886c482bf05040af4161828205820acc14102b1056e0a0815a8e3b0b847644177828605da0b9c14302e51b6e35986da8dc31acc37046dd8d661b7236cc6b30db11b0635886c08d871ac436146df8d661b7a23dc3eb08f51c663da87528e2f201c4024715900e1f72389c8070f9d1a3e3fe868e8e23208c3e646ef90621e42365c83b0d951abe41d86ae8ddb20ec3e546cd908e1b32374c8470f291b9e41087628dcb20ac3eb46d790561d82369c8350e551a5641986948b27203c2c945058ff61412367c7f70a091b363f985048d971fd4282431f8f420c7a357c79f063d002638c80088d2b1c44004468f8e3a0022334c1451dc5196626e8fc48c3b1ae47d245df8b623ec22eec6b51e9916462b08f5e89af078c7b844d58d6e2ee2045c149011512ee35c866889631adc37444af8d6e1bb2253c6b70ddd0e860c58ea482c705140b14165828a059217bc6bb0c390bd635a86ce857b1ad436641d98d6a1b2a0bdc14702f505e60a38178837f1ad436941bd86a23b1a0dbc3871ec505fe35b8f6682d3152477040c3806e00f4696408f86660cb416a40018002387404780371a69001e07280168003000400380c3057a38347f483f5205d030e69a80071c06030c0db81e11c1a05fc1f88e1507ea38ac1ec8001021e00fc01a8fed1aa605a415181b519fa)) (q (ReplayFast.packedGroup 6 0x468d8573005200dc1ec87c502a234bc0998ce500fa047c23d8d1480fb054c69f9001092201f20a9c2c50bd604bc0848f271a2a01fc69e801b029e119423341519a3600dc0f08123205500260328001001203762188e00801300dc03284bf0802000424b8157101e0b6c01a8029097e00dc1ec8001086a10b42198431104a31546298c5718b2363c41483931aea04640b68cfb0012037440b815110622404417887a82a3400c2d98e2681bb046425f82a10dce3bf40cb84d909b605340a8815310621254247845d050a031c3658505018a0a2c424807f01ba0a8c15982ad03e21e94370858b0406243c7f3887c8013363c0b68d51010235446c7803519f620b4031801b032e1b9c0044393904a00a401f839308f7021c7d9812f070a3ae4289856f0caa09047924393886233ec03184bf1052363c4168d51023e006c23d81970ebe1b5c36987eb00e2136c2058413072511ee01a816b00f60414083807f05461a3c3ba81c087af1d2c753439388ba0f1c2e185c71ab2119471f42b5864a3ea20abc0650002203c032820105b6055a121c5a50bf5055e00087f10862382c0f08123111d0196000804300ca055c6964065806e0fc41ec800100ca34e469885d70b52038e67280758fc604ea01cc0390c05019601b804307ea00041c98065086a0f5c2f68e3a80cb00dc1f8804307ea0f64000806505b6090c03a8035086a0f5c2f885ed1af6365c7218d03023205b415a849502761cf407142438086090c012812f010e3ecc15f8eb90a22141c28980171e460c947d48fbf1ed20a4c23f4243808610d403a83d70bae16a42f682431ab50fe62b9811f07f1019601b83f10086019400044678e3e136a1fcd02108f50e4e000803707b20fc40218035086a01d41eb85f10bda390c70d87611c210b6e02d80368403017401b41f3871a15bc75c4157886a0f5c2f68e0880eb10d41eb85ed1c79019621a83d70bda386a01bc07500ca010401b906300021c6c412403780ca010483180370002055c0308019005200942188e211c2633ec09d841100c61eec396882d00e1055e0f5806482ab02b4045413b803e1fd2042c08513d6035458e408581b2035c4e8406580ca01d60428d19027600dc68d88e7023234dc0ab80d716e1019601b8065104204ec0428001086235d462a8e011b1e05b403a81550232387c0abc4f5105e27ba0aac877115605e40da8385118d01d60aa807502ad0196410813b006e021400081fd100e019412c84311c16363c3ee811711c620bc43b4157911628c406b89a682ab222c51880d9144904ee01b800102760554696804120c6055c3fc802903e601820aac085027634640aa803700020b6c40d8d3302ae080480985e30f890806042813b1a32000401b815505b6206c0ab83f91a2a34cc2f081db040234bc1e5905085b71fe469c87f700860b6c2eb80291fbe34fc0308d3d056a076c2d38fdd1f9104ee09d839303e6182a1c9c13b0082418c01b80010fde00a43494235805216f41e1413b8276182c0ff813b904200041c98085006e055423387fb046a1fbc3e1816d088e10c4710849b105e13cc09d86690f411ca6289858889371f0c3f784ef08ee19a43cf882d02222192233c46709360784407449b846a0a9c11a87c3022e05b4443807510dd0e4e0fe8392892f175c2f08e2088cf38041f18e068727000441087fb006e1f0c00084310f81055600081550fe634dc40d83e11a6506562f2860882ab0004410879102aa16f400087a70f2105be1aa839e81370dfc0bc4099879a01f63e38efd09b101d61c2817880cb10c46ba816d1b1d00de0878085000200dc03e8139027a20ac410872917d22f946728d311a32345468d8d2f1a6601943a98d3880cb00ec0a780810822007c42387f5092e126c3dd87bd0e5a1b5c39c807100ea026c04c842b00ca0d1c23382710a0a1e941c9816f03291ca600088210e5210c467d47298002021401b807d0272208441988070066018c00f841108623544416808100e21a5439448338862384a415c82b0fee206c0ab482b904220ac2188e1319f6363c416801f0822018c0b680710e5e1b9c2238196905735d41ed8d7280fb00dc042800102aa01f46728d311a3234dc4158d330076124c4238d39000205546988ce508222d9c69b8d1b106615cc2dc8fbd16dd211e00f85d50fea3fe41e6483b8a861f9e2408519084101f603e875380b2182a398c5130b0906660f580410f6901f64108001006e043c04288070ea6009409b84310066384c7108cfb1b1e20a43f38e0b003e1fd4031816d0f6e1eec39886570e5a1b5c03e860300e606641188e01042a0e440f5825a8ea7000404280371042201c3a988358862387a3a9c4311c26388467d8d8f1aa2007c3fa8f0b0ea520c624984951c51201e2188d748dcb1b943dd47a3854e078402c8a248ec316a43b041558f46010c3bb88071c2e0fa471c4037805200dc0aa8ce5106204e409e8fdf1a2a346c6978d3d053a053c13c89630cd205942a583c0906302140aa8037000234dc4188d390b7a20ce40d8d3300021cdc3e248319a32043c4158d330076124c2ea83cd0f8e3bf426c85731a3520ae68c82db1a7e12545b9415582aa16f4000881b0f4f1cdc4124155806e00a4000882102aa04e409e8fdf08621e9a40cc17b0a2220623d3c29d19f6363c7058d511c4e) (ReplayFast.packedGroup 6 0x6d415c47f18e6210923f7c0b905351fb642087170aed1fae78f84408fd315a476247bd8d661a4412f87bc8fcb0e243e547dd8c921b7a3eac69117511f3e048815c8c1b183414047c79f9a3f5a3e2c40508311f0e05f839e8f83188c4cc47bd9f5a1b823d3c64907963a0a3d1c55f07961a44261844f093d05be2a0816e8f431a4436e479f84be1e723c1c5650f051e461a3852f00de025c0b0478b89d214ec2c3478389ba161a3bbc5e30c0d1dd63c587d48e231c443a747618fca213a3afc5f120911d4e2e481ac8e8b1d2c3a2473d805a1f5a2cfc5c10d06167c31c47399de20a0a0d5c02b03551cbe066868b05ad1c7e2a08f0c8e3706b40d5859500160752373c07b15ad1b6e2a08fa88daf0dec17f83a68da704b47d946cf8b7e1a5601381ae8d270fdc40d46098d5e1e0c11e46058ace12ba300c5d70c01180e2cf86868bfb16747ed45b38f520e6a247c5cb091d168e2b68eb8854f172c01782a68aeb00ac2e4829503611366222890a8937172c01783c6892f167c2cb8686891f00bc1e2447b805a208a219c28f036109de13b843288cf16dc1da44338b6a068a17bc40705ed10a613082d687e7179c1f986088847010403044018fb61b3a1fcc26107060b5a1eac507096d0ede05c8eb6856703a404542ad8a221612153c1d703aa06c433081ae84eb172c0d841979f5a1b6a06ec5cb035d00d66a28e89076e00d46b58d4504ea3a447448df71a26047c0a7857308623a0415382ad1b0e03740b6872f0dce065a153cd4505660a9c7448df71a2609d474880351ad6047c0a7857308623a0401f82ad01ba1cbc77e87ed07aa04cc73281e109b23a5c245877687ab217c3e488e281bb00d46b58d13003635140318df7029e3a2415382b301ba01c473b840b00523cac11a83c11c823a5c33481df126901fe03f8493200d09d66a2827507ea0fe213ac2b3006a35ac7448df71a2609d473281fd027a182c74b83d50222361c7eb8699004e39dc1508e410822077c51743d59ad637dc689814f1116217c0ef81631c820d7c1ad83cd804e06aa13ac0351ad637dc689814f056604741e681f700b2390442f827502c60d6c45d43cd9bee00d46b5811d056635143058e9703c2222c0258051026a20648148d868767175c26b85ab1de90ace74483d905663a441f683e11d2e412c74042b387b200d46b582a70566182c74b42b387b20f8c1f48e811cee010c0148fdf0d32018474e8d87021e04f462d8e64854f00d46b581db03fe07f40fb8e971cca39042eb85ab09ae04663b388130bf900d66a2802502323a4409c82b31d02010c1fa806103b607fc0f581fd03ee3a246898e971c92399472080350b56007415383e91cee208c23b8e9d078209dc2ba81a30766361a153c2b31d02010c01281191d2204e41fa806103fa39940f58e491bee09446a287fd1d360f542558d87022e0a9a159c3cd1a8904666a280250232361c09682b307f33a041e6c4311d110ace01f84bf1a8a37dc7448d13055a01840ed81ff03d607f40fb82591d2e39247328e4107da00d42eb81230b56007415988d300be204c170876703450ab67448d4507b20fc41fb8e97055a0eda08ccdf71d12046474b8d4508623a041c9c0431fe104666a28119097e0fb41c984311d010e4e1538d4507260ede7248199086a3a6a1c9c04307260fc4156439383660334012904300c20e4c73242a7819a07ac0fe805900ba392416c8e65054e231a1d9cec10c050e4e16c87a285b702c41ad82bf8a960e7a159c1f71c8216ac30042ad9d1239dc74882ad0b52175c30088131e0e04ec68942ad83b6077c0f08e411cca009c6fb83f91ad60a3c0d58d131a8a085400f8063082204ec78780728543108c28584288517201409d40c3870a0b5a03ac5a900e901fe01d905e801300240cc807f0002030c3e28d32850b15ec365880084d3021c79e420184c20a5a0f8c5f303a9055e134861c82a71eec09d41518116005a097c47d078d038e2cd863880ff000400481eb00821ed403f88248187002403fc0411e2101f6488806589922ea201bc5e300fd0026100803700120fdc0328d2d1a66030c2f0803707ee34cc1ff8d3707b2000468d807d1a32124c0718151079901f6000803707fe34dc68d857307fa34c41fb8d3307b200fc03e8ce5003e10440a98123023e34bc68a812f057e3ecc3e782c51d7234fc2838513092210845c24153807e2f9c0a9845d08c6345401287cf010e03144768643002d054e26d8ef7076501f6087812d1a2a008c23184db0f8a1fa4783807d076d019601b800907ee01940a98e0080cb01940a9c4310001038e2b9811909b10376011806308223f1a03fc5b90c09019601a803700120ff41fb83ff04020f640008e1f1c26015402d804f1b1e20a467d8063003e104403280e31aea046441280dd003e1edc3dd87bd0d2a1cb477e84db00fe3d2c22e814d0189038e7d987cf010e04241c28eb90a0e144c2108b8a81bb0ed403ec5a31f09019667d801f1aa220b423180711e1e0eca004c03700020194004807d1a5a34e469b849707f634c42d483d901c502661c3833c80fb00240328037000201f406e843107b2384c71085a9092e01d467d407d87f620d2004c065040200dc25f8401001234b469c8d33092e030c01b83d90002346c2b9807d1a320464249809882a33bf43e3407d807e)))) (q (q (q (ReplayFast.packedGroup 6 0x4ea1d2c48b0a42145c287851d0cc612cc1f1803d0d32211c628416d807e000469d8ca51aa900de0b6801903b60104021803f17be306460f81df184e00dc21d8c2882db076c00c85170a3a0f4c1f9844908c60b14160816d09661a641d28b751a5a35ac233cd39196105b600c81db02da0f4c1f9844908c60b040d28d1b1992119c249806116ea00a469683e71809124e0ef8bd5199214840a285170a1e051c1f884210b0a34b460284110ae626044f9818111d9119e29085170a1e2f2c63c846707e21084638858518d610442b98b8a88cf2dd41f68c7088c7076c28b851d184e077c60c9011097a163c25b444983b6052428b851d028e040c61381df1832404478284bc87e705240a38105184e077c60c8f111a76306c60f83df1aa10f4e30583a580aa34620b6c1db034a00640a48147182a00fc0828103058a0b04615816d1ab5069601388f682db182c28b851d07ee0ffc259401983b62fc400c8029004e00941d285970b36184c0b682150c5e18b41e98bc7185630c42db8c3708220fcc0d2876b1e52119c09d83d90c0e30f21f9cc0104de09ec2cf8c4487a7002c012802900aa2dd430383d319262ff41f98cb7089105b65f883a50b36165c0ed8463001600940138029092601545ba860702da0f4c649446397e200a4290850f08422f1c6188c3708222e321d2cbf103b6118c29080290a1e00942108027064e0cd41d28c9e8927148419385170a1e0cd42108589074b0e9431f830b0d8e0a7a0b6c5210a1e10845ba83f302221124305816c889304440a2814717a2300c5fa416d828e2fb40b6887d089221e21f9cc07181a0f6c1f48c0b182616e41f9446397e2002c01280270052076c29085170a1e015412b84210926165431c8d790d8e1624305830b06120c0c27b8d770be240442314d77819a0cbc19a8d769af30c9c19a8f929aef0b742fa8d7599262dd2249cbf1004a009c0ed8327066a35d42e08f9288c7118c2494d75864e0cd431c8f9319fa0c2a5f8cbf11a31327e193850f0c7e18f42e082f497e3010c0208c9f03b6148428b850f0a3a013c3058bf10002198c6328d7387c62dd25f8cd2d16ea2fc46b58431196135ae0ef83e318dd332666481df18e9356e61781df187934b663881df1979327e0ed88f68ca717ac3294c03829e34b2231c51d0a1e120428b80cd096a300c6028c5508c6318c0ef8cc898ab32c40ef8c54980b31440ef8c9e9807304c0ef8c0291ef08ac3ba44938a3a143c2408517019a12d463a8c6f18d63014231c49308c6045447b4d598292052c02480169a6f05240a58d369aaf158c0ba46e58dca0ed266bc53906a21b0a5fcceb507312fc65fc83e317e132de21a8431196d3296652843517db2fe41f48bec994b335c1f48ca49aa305240a58d5116e935560a4814b16ea354e0278d5180aa005a6a7c7ab07291ebe3be87ae97fb148428b850f0a3a2fd45fe842f17e135163cc809e9a7f17b479b4caf881a1b3264dc5b90c0d324e6498d3f07be0fac6574c939926327c1f28c9a9a7f32c41ee8cc89a7b0f8c1f48c929a7705240a58029002d34e61ed8c9e9a6f009c00b4195832a12da69acf7500e534ce2f1864e9a6317ac7cf4d2f8c263e3a696c16d10a5346e0a481470956041268cc1490296005a68acb090dee2c2a689c55718b912a625482d69a070dac1cc47338dc20abc11d43038a8a0d7439942a78922401c80040bf8bea012415340b3817e02cc18147c580de057a388c4450a5201bc0af87110f89186635d86190a45340629687ce81ff03e407f801699ff155435981410a5a1b2a3e2c5290f8933f633a867b0b4133ee1c2856d020205f22cec59d0b2a1a1a076c38501da05e267cc56d01de05ea672c56d01de05f2630c38501fa05e262fcf010af531760ba8c599e2a15ea62bc36305e9314e22784c508dd221e2a6888696cf15345b34b6b8a9a2daa5f4c56b095d2f9e059866892170d6c48547358a521fb439a4be5889e1b324bdc6a512f52ee620286cc970b0e2c2534b6f8a823b325b5c0b116cd2da629f85670dfa16225b3c363073d2cfe03d864904792c762b284e50b092bc61c08701134d2bbe3248ebd0dc128ce337828093d70d5c38186d693a30d5c78441778ac60de43488176934f0d4c18083a6844301bc110483d840a06d411d468f8d1e20f24bdc0f505ad258e1bc85630dbd09fe377827e926b0e0437f83a6921f15ac26a490b8162058a3bac5c5035d110611e877508811fce04687f292030d343c8866f0e32210c36246038e060bd478485c10c0618f2472c54111c505de06d86e11d6205da471c701207923863ce8779043d234e455823c918f01140e848bb8b8a06b2455c75d0f11222e0da82388f0714ec3c14793811a058a38ac4bf0b15140e140878d0f261e7438a850308dd1b1631185350d89221e1b18f0890f714d439a48778cde1832432c5650b111a3e3ed846e839307247da45938d1e164a42fc36d0db920d61a5866f0d8120ce1af8163014602bc7d4850b009620c600b8f9d1e4520b629e85849057098414d48298c6e1fc2412c5130849208e21083c58b860f1240dcecf0d85105e2028416901f159c37e85868c1b0d2c30686c0900f1e5c3ac48058b8e0f0a3fec35f0db51fee42286de8ff3115404547df8e321f7a3fbc56100f605da3fac1a705311fce335829a8573) (ReplayFast.packedGroup 6 0x2fd2701c00b0189305e1ae8c17037d38062b1837902e537de1ae867d0a8a06fa423c379108d355e1bc8d569b2f0ef40608f12884f150c2138519090d36466ad8027052d363e1cc8eb518e1361e10687be9af70d9c1ca4d7989be11446bbc3b91e2535d62f986aa813b027436f4d6b900e0ada6adc2971a6e06ba370c6910dc11a5e35d869681fb114426f8543077211fa07bc0fd01ee005a158c3730ac6214c15881728cff1ae433f4d598a863cca664ccc90d9d35562a68887194a184c0bf4d518a9217743158ca49a7b0d041cd4d3b8eb234e63a381268e5f158c1bc8eb3108a1cba69bc2970b920a6a5e4c261179134b6093808d16cd305e14c85c5182d2bbe2af8aee9827304c19e41bb86da1bdc1cd41b9837606e42c9421d840a087268dc725109d346628d850d09013406066812699930a4c5b34cbd9dba0e623a2c44f0b8315742e0412b8e8a04aa658c5331961205640f8814996f14cc1a18cb181260572655c1df1b3907260e6824a81e303c40e44ca58a0a05fc2f580ca993f024c6294c9b86fe0e9a64bc3511da1318e1bc856318c6258a649c26105a5323e3248ea0991b0d6405dc0bb02c50a9641b88450f41065e152836f055208cc0cb4c8983c63622642c03f02112f2e5e588429907097414f4c7f87123b4a63cc4c51db131d606a82ba98e3158c7b04c6f86ce0ba41cc4c6b84c6021c14b4c69868a1b02633c6a50de11ab63568c4a86230c441ca4c6581720a723bfc3590efe0a5a0f6c2fd03d91f7633e8bfc8143157c3ee409d97be2142001c0a100060272631ceb102e51cbe429872f02e5313e1b68c4e98b710547274c57819a0b5a412c507104931562928ecc98a31aec105833c989f20dc421884717bd001e0758006863b1ba43c081b505ce0c72530c4e108a22982626c8390d85311629c835102ba3bac0de431d85720c7411c4c3d8d020a6a313cf030c4d30de05480bb002d30ae76e839a98533ad41cd4c27853a03742424c1f8b2a40c260dc0a5002d306613284ba982f0a6414d802b035d30561318016883f150c1dc841f08fd234e2c8837511a52fc63518bf09827101c2048212981b3b741ce467f84ca0cf22e6c67f0b99302e19e820b0b41301e5fc8f60980b3ad41ca4015802a0422601c6530a09300602081d097fb0ee4275848497eb19342d04bf18d3e16825f6c20b05ed2fae1b38ede97bf1c9c1cc4bd58aba05d25e8c64b05ed2f2e393839a97930e1419e47c386b61f0a5e3c0db0aba05ca20fc519083d20a6179839c8eff0ccc117466d8cda2032389c7130efd030e13080c28e230d6c1cf445f8d66117a321c34d0e2116d629f882885170fa4145400d801a190a291c5510a450f4e2e8824284f716d413d42c5858a0f4a4bdc38712f52ede0c78d008f9f0d243e747f586b21fd25c5c11318b51f161a687c490a7158c42947a186e61e82249c3510925075e0c981d6906b14c441a493586ae24d2234c02308d11b4e01f86d28d8b0d3c36247c38a8e1f0a407c53f101d27ce1bf87ca82cf0d540b3412f8b8e04ba06ec02f01b91b3e2a68c5683f707ec367423587fa08d24c0c5eb0d5523de1bf8ce48f8b14dc3e248ed8a6e419c3e245878ad213a42c3487d8a6e0e6476e87c490f31c9c79d485386f21b723f9c3510a721d2c41c815d0fe606f23d0c55b0f41211e2b18eb3108a05cc15586dc8ed71be42aa857a8d2703541d046638e1e05fa303c5510a5a15ea2e0cbb702e516e61ad81668b6f018c00d8d448b3f157406b81728b1f15ec7a286dc8a47130476c45058ade0e3425744a9880a14bc28244938a72057a233c54b1f51118e31b85dc8893158425784b106ca19143f58174883b0c741b38395054a08e220dc02703ee23da1f9c41b083a148a097c02d025d0e961fe904a825b00fc043812d02110cd62e08fea84f709ec0d142c59a7a32ac1ef8c9683af05140a381a58322062c4294195830a21720b6c5a90769040e01788f68033094c386400183b606940ca82c516ea040c0208d3b02da00642fa80008033076c0d28019020601041628b7502da0e9469d819503ae0cd4000c3d303c634f400043d388ce32f219ac041065e0cd41e98f10874b010469d8f1d192507b607a813e82db17a464d4103858a06540ed81a50032040c305816c832b00640ed81ed0332323c1d2819516ea0fcc641842f19090fce02a8d58832b32340208d3b18fe0cbc19a819507d63c147888c8907a712ac25443a5833216e42f4860717d60fdc65b8c8483db00645f5801903b606940818c8d0b7207b439b82c587b2013c6a841ed990a10d46474195991a320c1ef8c7e82db31940ee8c788207040c0f181e11899040e62781df18d100660ed85170a3a006409e813302da040c8088d3b096e07b402d90631ae9040e00c8133027a076c28b851d02060b142dc83f7032a1a4a162c16d1a6e006409e83a507a60b1402d8b7507ce0fac65e43d382da34ea1d2ccc918c50b166028c6a820705b400c81db0206182c02b8d188207006402d80190266145c28e813d096a05b40a4814b02062dd46498f350012315466483e11a5905b60258018820731e46378c75006f0f945ba40198032076c0a48147034a00dc60b803f020a040c16282c109160a8c6338c4d17920f4c632800102da184c1d28d1b0bda318c1f68b7507e2193c62886d5203a)) (q (ReplayFast.packedGroup 6 0x124635d86b50c710a3e194850d051e04dc7d480c6876b007c1da4401889e100462940058242124400282a680ff046c03f4437886e1b327cdc81307a510ce0158432901b20344094f998c922de25fbc51f0a1a1082336c66d07b23eac7d28f990b7e1cdc7cd83db17ee10ec6614f9b97de10ec6534f999f323e6a7d5c66d08360f640fb851f0a1a10947958f990c1632ca7cdcca107b632fa336c3d903ee0ce428f850d066e146c336802700863eac20d84251e463cac00b8f9b1fae41140454fab8bce32847d2cf2b1f3f07dc28f850d020610923dcc103198119b602187b907b20fac1f481f70672147c19b851b004e19b465d47b983ee179c1ec8043004e0ce428f83370a3632fc1f38ccb0cdb3f5c82287b88bcf16fc2f345f58d761ae42fa4625903a19b431246838d721ad43414eef9dde1802341c2910d05179e35d86b90bcd0ed620a83b49f373e6c64e83e919753e6e1f583ed193124360ca890d14113e667cc83e307d232527ccccad07be326201ecc73007a32b27cbc3f520d13e4e35d86b90b961682372c5ad08c2103c1d8444b881e16bc372844a9f1b0d540b1423386d60cfc12f839504661ea27c3c36b0aae3d627bcc7ab0f621d2c41c87170ee71dcc0de4489807e009424447718e5a1dc27bac46514413dc62f08f969edf3a9c0c88c2a9d6f3adc42f4e3786aa38da7b6c5190a1611fa7b5c1b51b4d3d9e2a1847e9c07004c7014f639e0215e27afc35705793d6e06a837118b13d3e64b869b02e53d363e7869b0b3d386e12f8e1a8fdf098417e87ee9e970b841cb4f4787161baa17bc62b05ed3d0e3188679037d1a3e41a866f0d1d1f7605c87dc9e431be45da400d828a003253bc34314ed2f460c38f20976f083c5e840a186ee02822c3c53b0b0d09ee010827a8f7b0d245db46038a7e180a1b9c3730f792a961b98aa48ff715543fd857a9e7b0db41b4836715613ce645084c915153cd626890469e670d3c3604f31869a057a53bc34d14ed31361a28c4c856702941594f2d8322278a794c5550aae15445034f278b8e0f1a775ceeb10f53c861b5859e9e3f01147d94f1d84c204322fac5f50b413c6e48c8f1989a22dea788c35d037d3ade75b884e8ff71fec3ff4f0f86563ae2786cf5507393c2e132861c9e0710546764ef98a9a06fa77bc36d08bd29de1a88a769deb003c13180ad1ab5055622a81548cef099433b4bc9828e2f2243ec34d10f93bc624782a0873f30dc1cf46418686057a0ddc345037511662e28640856711641594ee981ea324a61ec45b18790efe79583bf1e92171c14e4b4f8a56149c5a74ee78d222d52771ceb51a793b861a1834112992e662668ace920f241c46b84c91691241e26684c111b123f648388fd09922e62483c4cd0982241a476c34d11d93b7e5d884c117493b661ae8cfd037d163e2aa858e9dab3b3468142d384c20e1c169415584c6055234ac5c50d290ace13182b29da706140c589749da3278c0c889289d030dac1cd46778cee18725b9ce81099213445b94cab9956362a14ac0dd09020a5423f4c0b86b2302a62dc52b0a5a149c4c5487598b6396a0d2cb4714ea1f144ba4195834a06540d28875031e247a0d2c193034906560c481949837009460d80609d37278c74d89ac9d9b0d0c1a08345129d3b2e78a8172927f0d0c49f4c598aae31640b94ec997e21bc204cc6b704c2026273bc88f09a228da47dce77120a130447d4ec786660c9414f4ec384c63b0a762c4cd09a22db2761c0a501153b067598f609d7b305419e4eb78e2e15f25e5c345179631a2754c881099a27f2752c55706d63a762be8f1502e93a6e17389d69d2f23742668b4c9d230dd468949b986d23cec69e89b885730dbc15c4e898a5614a42938b8298bb155c1b58c5c9d03241426388e6987b34dc61e4e77899239962668b969c9313245aa401580220052721c5470ea13906707869b178d08ce1ba8143046538f63e28edd1a79363e0c38d8e921b26540c0890c8dd3081411d42b78a8a3d7417a42339d661ba43ce817104660ada71dc25f0ef506ae0d581629c731534065427386e209ca341c5c90d0538de2a38fa89aab0d8c6aa40af815e058a71ac5e320612e162b58b849c67097c403c371100d38c62a58e2f815e05923d9c7b30f4138ae7678f80917719ac0ec46e186e61b823a9c75311760af2703c25f1c0d38a619f828098eb0d1436146658be21992139c7590f2e09ca3bdc205068e1aba139c25f05ca31d210fc77b0d5e09cc10f446386c2118a606c2ef181a1f3a713c2e1180918e62e286389c0f0d247038e0e9c4b18b43198bf0994b3c243168ca48f3f0dbc3cf4e0b8692024470587ce9b1f0de46c7409d86da0272711c66f0a62025430646e18ab61b82710ce0f1dd620d270ec3511c39387e1778cbd0f9d387642488511c222f7a703c0971c0d386e06c8e14863f035c093427f84fe0c7a633c38718cd179e2f385a09c333ad45e344d38386134a69ccd390e9938461a88e10836706cc11d4e1782fe141475486529c2b0dcc3488fab0f41384e6bb85191ec938463a588391da209e40de4a33812e28ca707c3490a66025c0ae48778a72025c43b4e0d86ce0e625e3c371178d09d601782749c171d34377827c900f036c2ae82bb100e05ca703cef1050132ae6558db099930d7466483a69c0b0d0410f4bf58c96) (ReplayFast.packedGroup 6 0x15e22dfc3751e9916be17c83a68b4b0bac0ce825f1c15168e2c8840500f611143f5459b86d20e52237ce0f0fbe11ba2bac20500f6234a28dc38d19c905962a5816489cf0d7414d44db868a31ba256c553088a1cd2254cf0109f112460c98f5688d3200441c883488cb3d142bb44618e3212a222cc36b11d9112e1bf85a287cb0e2475c43d39dd61f121dac2fd1dd10ec61b683988677104c6e143398cd602346224329830a219a161c13b07d21f8a153c5950b3618f2148c095012224da147ca211262024c44242798082410a0a7c6571efa402206fc67d0fdd01fe0c1818d10dd01d62d783b48047008c6f18dd707c6373202fca03098627f2024c481100a120a01ec0811f05008e0118dd907ca372a011c3ed07c2373a002c53b0b09000e011828f009201d464382791976008c7c985cf03ee09d4137866d0a2a0cc419b851b000632fc2f385e50bd232b466384b305aa01fc0028c21025a303a001c04900ea321c13c8cbb00463e4c33681f700be15d460781210006330c2f685ef0bd632b401e82a7198d000e13c8049197601d464381f700be15d46078121004609d4137866d02062f4c66083d310263cbc001814f1871017e02482791976008c7c981f704ea09bc3368cc50b4e037c66182c3009219b40118f9303ee09d41378279197633142d3832900ea0cdc14d8c870b9e204c4088fa11efa19c432d8cc70be217cc6568c73007a01fc0f0805f1ee23084151848b025901d613c81f7004609d42e5850d0a360a44219848300e9037e2f685ef0bd632b401e80df198d0b0e1e987b8851f117403a427980460fec7d241fb87e2208206fc65b20023e8c33840679a360282024c04900463e7c28a850d0b0a019a03acf9f0935012601180491f3e126c27380678afe2ed2024cfa50047008c03a85e703f6085464a85bf00922fdc3368491196a2f3c2d7840f076a1eec40f86bb0d72407c7d58cb8804701245fb80750cda008c64a8cb31f5a32d45e7813b0f761cb45e7801f081e30d42258bf316ea018c02d8071031e23ba011c02300ce3eb45ec828f0586037c7d68ccd0d721aec66e85ed0b42172466f846104f201245fb841117010b0e35d86b91946329c2e282a98bda1682147cbf7051e1244651428f8cda174402485a90bf6204c783813b178509e60fb850d0a3634642ba847e81bf19b4161406780462fdc2488cd4804701245fb866d0d761ae4286851b00ce008c6508cd9081e17b42d085c919b60b0c665847f08c2332c28a850d187e16142b98b7c804719b40118ca705861ae435d85ed0b42172465485a50086009c33681f70672147c286851b193a11fc0cc8c6d0bae17ec40b8efd01be32040f08741183a09e40438f2484f332041948337181234dc13c8f7481bf0124336828f186630242b98465023e136a011c0490086009c5fb81f70662143419b851b081e008c78285f50b92037c23f87b519c20aa466740df80860fd406f80611fae04f416b424388d21b92011c049081e009c5fb866d03ee008c63d8243199e2f6c621801f0ae6112a121c04307ea28bc03081e1027a3242011c049081e16945fb866d0d761ae42f685a10b92008c12182c387ea2dd2121cc7d0a1a146c23f82a918ed008e5fb81f70bae008c0f08a3880471ae435d85ed0b421724024866d00461f8c7bb40238cda008c00f82430fc619b41d8845d058611845ee42c399160a3c6084243808607dc1fa90451789019e024833b0b2a4124033843517dd019e336833b0b920b0c2e883f5048619b4024845900ce3c1c09d8bdc80cf019c37244598092103c2e885a50cda334422c83b108d33c1c1214459881e17442d286110cda0f4c312881286770b0c01381f7035e08542d280490cda0cec5e6841307a6205480f433b804e07dc0d782150ba21694024866d081e407c40e82439026090a161c0270092184433681f7194216bc20782c3035e08542f18bd68587010c2ca85c9095a336c0248ca1081e2fdc286851b199611fc154c4611701019e7838f9a80932fdc02484911981012664c8075195a179c65f85a90cda11a40248c8700ea32b42f38cbf193216a433686bb0d6e17b42ed8651048a2f4c6398eef0769012603a8cad0bce32fc0338cc5193219b40fb82a918e63c1402482c3198e0cec3da8cc28677174c32d85a90c2220341e942a980ea32b42f38cbf00ce331422c8c990b5219b41548595067611a666183d310263c1c1da8bd286771aec35b824f0ca10aa62f38cbf0bae16a433681f70d76147c35c833b0a2a143433284330b42331c60785ed0cb611a47578cc280cf01d465685e7197e326433681f70d76147c35c833b0a2a14342e485750bea19942d08c0f0b9e1a0c6638c7306620cdc64382d503c20aa4512806707ea32ea22ccbf717a611642ea8cc08bb707840cc8c7288b31aec35a84588bab326420a8b8c80eb01d45e98bf70c7201d42ed8cbf092233042ea866d0b521f8c1da45e38c4e0ed22edcbf7092216fc03a863917ee19b435d86b91982178c66185db0c2216842f285e9198e31cc5e985af0d6e10541da87b71efa202c7b8868d1725178e35d85e30d6e193a03ac6bb0d6e2ffc699807497872fdc2488bd880eb2fec218807517852fee2188bfa80eb18e433680749f5b2fdc24840758baa01d25ffc42f08622ffa7d5c5e30b4118e664c843117dd))) (q (q (ReplayFast.packedGroup 6 0x175c6ff80bf20ca28dc409876703ee366400eccf5003a09da006c02d1e9200347b441199b6e07f40178cbd208502fe01781db017e36dc08c8d9903be07bc6d241198b9610ca05fc1db005e00b40f181e11b32369449985cb091e02e40d8402f817e374c08c8d71005e36dc1fe8df31a9a07a46ff8b8b1b4a06643728dfa83d33f7c1d94119805e36dc1fe8df3023232ec1d981e91fbe37fa0f4c02f1b6e0ff46f98d4d0232366426b8767102602fc6e981e920ca0f8c6ef4119876607dc34c40bf805e36dc1d983fd1be6353462383ef0232366405f848f1b4a11d46ff8b8b20d235c208cc1e9005e36dc1fe8df31a9a16ac26b81e3023107a61fe803d9be6175c2e88da5033237ea017c3b3005e3694018c1e900520fec09e8422805f00bc6cc83fd1be6077c6a68021076600a41fd8fdf03fa04f434c80611bfe34a46b8803119ea09ec031803c805f00bc0fa83b307f604f40308cbd9a52010c65e43b3876632e66618dd2876737ac65c8d99198e0ff46f98d4d199a076c0f581fd1b4a0ecc6db4ccd9bd632e46cc83fd1be6331c1f88a3703be332e7f48da4998f0ff46f98cc587da377a65cccc31ba60fc465c4cc39bbe33062188d289973377c0fb8cb91bd532fe7f48dd287fb34a41d28dd30b7a0ff439b843b1bf532f66e984311bbd0b0e6f58dc907b2377c1618da50bae077c0f08d991b6e106c0fc8035048637fa161c5a9033237ec2e882c319e932ee0f18d989973182c5ba83ed1be5310e5b38c4308f2203a65bc3631df128be0bd81790a0e28ba4d2c00f00160422070c0810556044c0704933804e108a406c7bd1e02181a03fc80d1266247403f89a4926706040c38932996b0d0c7ab4cb3868a30a263fc34303161ea43d58eb30e960e8408a815c863b0dbc18e4a2189822882113c003044d181e0c78606876f13841db45f5867e17d205fc003017d205e299881697db051c63f46b985ca386a317c18d196d09e61bd86b881bf0d7406f41ef83de09e220ec5491e8508de3178bec843f0d1c10f4197846e065a187c30f0839180e1ab860286e7156c1b9439f86b60e7a656c22b1de132a60c58ea498bb062c62e4c0d831a3032519c35114652bbe1bb8aee994b0d846524ca78ad6209c10786d88d1b15ac1ab838105831bfc5f7868c84970b0412545db8bb615ea5e2c6fd1789313662687aa994719246fe41a1803a34d40d04ca189da3e9a64ec36b1c4e2f1a620c2e104be38a2617c5531eb12f8e6178be3046e310264cc3431edd32561a1853702b932461a886fb03220b9c1cc4c8b889e11ba5fcc2fb17f1321e0c183b09903138c2c54c7d8e961ef261ccc39062a388a63dc5571ec1179629585e498ef0d0c65e8cb698e72114636c5550dbd310e37e86ce8b6f13342db4bcb8a562f2a0bbc64900f605da61fc0a11d563e023f8c53d0fe121de12f82e110ed201e3488806987320d476787de893b37ac24e8d6e986b1abc6a74c338692063470f4c2b8e1a3c22610c2e11c6530765f8879a97af1a845eb4c1185c2381a1dbc67d076d2fe60e18f3e89b315c426c88ee97ef2fe40b940118022002c5fb4c0f8d6214c43654bcd8ad224c217bcbcd0e91083e10782f698130db40f98b36980b035c2648c5897ff0e240bc4bfb9d6a16425fbc569000e05ea5f9c4c90af52fbe51184ae97bb15442db46d98d421a742d046078992181a215c6b3085610bc36588490db1206e1a2881b07352f6e37c87de845b314c116859e8b1f1be42c74bd99d660e825ebc56b09612f4e69d8172979f1d2c41c8c971dae1b025e6ceb30b212f162b3853f095e288c253458f86da163a237c533012e11ba116c7db0eb1089e113822d06792f0e2b3865496fb3ae4517c3211f511a5606e86950541109e14e80dd084d28961b186da944717ac7a98f088553184c15445b78a4e15ea249cc970b6e124a2fac1870be928862278551094124c629e85888d4f155c765857884d31aac04c86a6817f079405f413188ee04c413448d3808207ac822468f8a621a3a16bc029078107c60f882d703a122164428836911f0b84706475f8ebe12d2444c2e91b1d221642280a090df2b443248bac90ab3e64560481d9856057a2fac2ef0be9205e049815a902b0ccc192829690231ad435b87068523223c51182ef14590a3e148828e901b21bc444818310a9202e0078fca900b2e4c37c8b46882b201420a8d0d081e342a20ac413082a39aa402ce851a1e104473747ef8aae0d1c1b58f58886f0284758859087f30bf41fc43198ab61acc22785270aee1ffc42287e10dba1b6424f8319086d17ee29585fa8fd71c3418147e38aaa0db47ab43d787ae20023efc33f05de0e623dcc3450ed91ede2b683e48f6b159c25843b186860ec23a0c30309e11b962178dde8d770e1c253467186f619c235cc2f91e7d1a3637f84d48d070d34658467185f210a2336c4311a4d1996298844f012a1a3a32bc6f91ded19466028bd08c9f396472783df1ca912a60c784a90f7918f6208840f19e118e61b58d3c8c4f139436b8ff28c4b36f47818dda8bf70d147ab45c98a5a17222facbd11d6a340a2f9c4fb0b8117be29683431f0d04ae6588093025517a61e5843c8bcf062c26485c517a1179637d8c688bc7062c7c345db9eaa0e622eac4450af917260c785c88ba717142c845c98af23c043de45c59e2a) (ReplayFast.packedGroup 6 0x175e5ae86fb177516a62eb85a88e7b1d1c68044b380f6377a1dbc545076d0f3e228870f0e1a19f46fb85450ad618b4319847f09061b6439e84b308ae0f3a056c0ad1aed38461b6836713b1382e2a48ed89af32fd465346158c2a032a16cc6a505b10ce607e83391af1381e29389889bff14ac296897685a314b4293896e81e712dc25980f305a137ee2aa8eb68ccf200440487270ccd37ce26884a89bd70d0c1f843c5891e0f1411745998afe15f2136c69d0d6e16641368c510db116662ca85990b2e09b47b94ddf8aae3a721fbcddf07ee2c5a6f4c653094d377e1fb88cd05de2b826ebcaad15b6136c4594dd396720ba448b4dc995d62d8c3378b4c908f0db43ff8809108e1c9c51b43d58a120f5227bc4f71bd9370e13082dc97b70db45ed4db78dbe369e3248ab89b4b0db4552c3771549366657188d105c2230a6c7c34516192b8e17482ef15c510ce04a84329aeb0eec7b343cf879e16826b8c50b1e450fe607a83f8911f0cfc44740e981e603a26abc919099a2e926a7c529172535362bd88090e4e24643ef8b0a9a7703cc02184b49a6b149c2948b808cb7211442985e518ea180432d85ad108e38b2699c32d1d710ff6170866f07f934a633789ce81d303a400b4d1b910a20d205fc553088a02fa064c9050f7a2bfa005c0130016032268cc9091a1f13345cd44b19cca240a15dc8fb1bad08f6322857482e30da406a82bb02e21d6c759868b0f0e1ea411e84b09a1b23ec6634d0b9a7a2a2a055c455015533d6319862d0b4133c67df8d4896272d5c7738b1299c32eb43ea8b2a8ccf0d147088d0285930b243338d7499bf13b44164cdd89d20012238c66b08e10c461b68310815f0d7c057496b8a5615f477f887a8eab1d542c8493992b625ac0da89388453088c114833c847b191411e42bb86d60ba406a81710eb61d6475987870f2e1ea415d426986b209a266dc36d06ce2cba606cc0d15fd3366050899299ab02845d64cd19d560282312ceb31406164456941b183621892667c0d5199b024c7a74ad58aa60fc2188c36915a908f6188823c99971a146f442698cfe09a2603c2e9180d1b9637286c083a30744022809a999301ec5774c698c9231a2139c2731ec1331e2788dec998b0c2c16c4cc386da0d0475680a0997f14ac65f4cc1888a192432b4cbf90f63bfc2ea4cbd86d63b8c65c42b186f21acc0a18eb3108a0ac43ce40ab815635da65dc703199130462a28f5d03b122ee45d8c108c3b151417a81d9064618c43158bf1183a18745fa4c198686060c06d855d17ed1a7e1c3869f0de1115e22b8c189973060c2c846158c2a3c2264ec0f702f1313662687de98833b6c6204c778dc6288a334c54b1c6219a22a3c56d0a8e2df24bdc97b0dbd31a6102828a988f0d7c0b14b8b865a3c8a362ce2b10f511ae2358f8b0d8919a67d4832102f22df45c58006861f31841c285471d72144c0f4866885770c3c15d4c358a561bec2bd4beb8ade0b02334c0bd0cd12e2e28981e896b30dfc75c4a378df20e62220c205088125ee21a8d569267101c2d048bf816e005c1de8480903b19f40b4432f9c620cba24ac49510a5204e345849e8ecf1b5415187668fe30d0c17790670f9d1fb61c58bc4806b138c01a858b0fcf14fc383476f831a31da3b3c6a90d22003239fc26105fa25ea26bc3b909ae19ac7b68f648dcb19ac361861f083d1b262b485410b111a3e39386388c7b1d5c3a5862e8c030d1468145ff8a8216122efc727037517465ac85d10baf1bec37c8bc08ba32d642d4c5a916c5172e3358f328b531bd45b244ff86da1acc10283411869139e13084e689af150c622808d0fcd10ce26688350d1e210427f87170b6d108e6d48db107be36aa1fec34517d631a21fbc3f705ca0ba457543f7917e0b8446e42b58a7e06fa0f4c2b51e4506c60d881e8862f15a407b817c84330c5c10c881c87e30da47ac42c187020d5c2a482c087df083479143b386563b9219dc1891eb50b3e16782f4866b0c8c36484ba865f14f42c2851317ce0b3641187f0858f19242ba42c3872a3ad47b0428b86ee3aea13bc35b08cd090e5fd8f3a83f33d8475a8ea283eb0cfc64e41ef865e145c25341e98c7a33aa0f3c2ed11d9068603181a08363189431e833a823337d40ef8da6817f14ac3f6883480830d6404c403d8a561bec40d403981ba00ac242403589c63f0a013ce450d8e391a00ec2cd058e0cf2006c01d1be600346e4802707d2377a013c027001a372400e8df31bbe00d400e803c806b0a2c67a4027804e003400e8df305860fd465c402f8d8e0cd2013ccb9199600746f9800d1b92175c0178d99004e00e40ed81e11b6e07e420d8dff006a330c6e9804300c2377c09e82431bd500e60178d990072106c01a4039801a372400e8df30bae16a42ff88131e0e01d467a402f803a37cc0ef8039102600ba01cc00d1b9200746f98f071bbe04ec67a402f801a37242d48600803b40ec1fb8cb8801b377c0068cc11ba500361d283f11be60034017802d008200746cc85cb091e079c0d880b900c1007601c8deb001a046405f802f08f637fc0f4802f08f600746ff41e98ece204c39f8cbe80730034469802e801b369401781e908ee123c6cc802d078a00d408c80bf027200346b880390ede1d9c2ef8cf4801b00b4043803f001a005a0f4cdeb198a0464017847b1b4a)) (q (ReplayFast.packedGroup 6 0xd0c4c2402b8afe00aa070c35d19fa0bd2035c445168900ae56b806b0056075c5ae80e10b52038437d891714221bcc0db856b0df62ce46e9807b02e1038637c86f301c2284c1b486f90de6201448c83ad06062c2c177833f075f2fec1ca43ad8a521be42ab8d570ba50386505891101c20c0c2ab81b70ad62e345998b0304e61a2c22440e1941624440db856b1a6a03842668b2900f60ba40b840e18aae174a067c7c514f101ae0eb83c9075e0ff4035848b00562b1c06780e1158a155c1d6841795b625ac52a43ad8aae15f4404872715b6180417982551439038656389bd138e27141b68555068a15f44b5880913621c9c51b82f304aa268a067c8b5116e21c42aa86570afa1ffc400880910721c9c32d407985de0cfc04e406b875e01ac2948ac480d70eb41fe86c506d6155c1d781d70afa202439387df153e0ebc562806b0f86075c36283ad07fa03841d7836b0aae15f43ff8eb302e6033c654803310021f643768dfb0cae17643598143080a1b2c32f8acd099a01e21d6c3af116503861d783c915b901ae1d7806b0a5a14a44ac406b8916075c1d783fd0d8a0dac1e48add00d6155c2be87ff10022024759874b0e4e05cc25c895e80d70dac2ab88ad10b214a46fd857d19521ffc40088091d661d2c39381731d4e190464380810066038400d806b0b7501e629480790c8e0eb420b861f196e2d9c335808d08e512e61a18ea70226340a1d7c3c90056075c25c8d4f086e14a44fb43ad875e0eb42c944b987fa21e436243c9971a22440eb83fd0d8a155c294857d11261ffc75986930ad62ab463386a50c8a0dac2ab85290afa1ffc7598173019a1f440a18405087a0f2425c84bd097e113436683130ed9224e459889187fa1b14294887980f632a2362c02b13ee00ac36289c2845f0da411746c58a520ff401581d70d8a0da44db8341185d1b161fe802b03ae154c294857d10121c9c440882904aa26b2259cb1910f629921fecab9168e075c01585290aa60ff42be4497923e1f3c4e443fd8ffe3acc2c889e287e30dd425943b185d20ec2092c369057a125a07cc7c50f9e296a015cb5d00561bec0928bba805700ac562802b024a2d740eb8553172214ac1a283f0805700ac0eb8b5d024a03e41fe85290aa61754404872719f621e44b586c490f3295c5578793868231ba1fec8911ae222d207cc02b03ae2d7409283fd01f1183643c880887fb14a42a9860d0baa0d141a088090e4e33ec7518a6c845f188c01e40f98a52154c2ea88090e4e0af479d88a28057075c5ae8125045e14a472180bb19f603e479e802b07fa1e4c3d887170afa13e42aa8b988f271f7c54d84db15410ff645a88af114e0ff4454402b99f602ec294802b0a52154c66085d51b32202439387df1b1e0e62362c4db149d18361b48529185d125e1cc82e914d508be29485530baa33ec40487271bae14a42a985d519f6202439387930a52154c306412596ba08bc09283cf8df22ef2117ceed045d0af61b48d3c845f2d740eb822f158a260c1a1852d15a908be0928b5d03ae14a42a985d510021d2c2b8870d045e22c44ae862f0f9e2b341818a9e845f14a42a98deb132d04965c68eed16ba075c09286f3045e2b5c0db83691222265c144cb33151e0ba4476422f8a0a1a74350817f071a051c1b08ca519ea0af45f485450c36125c6288289045d049629481d70aa61754400874b1dda04941e7895f0f8a2952092c52903ae154c2ea8cfb10121c9c400874b1dda2d7436283cf024a0fdc44983430f9e383454d489392a6223c4a841258a52154c2ea88030e8e2004376874b0ae204944af862f15990f3e0eb8b5d1dda154c29485d510121c9c67d87930d8904962288545194a37dc33e83cf0c3e12fc20b83a91ffa121c066808d02491e4e6f58ea312d91b16459860d9bd621a207cc1470ae203e22a3c35d0cf60af2136c09315c900ae67d80bb04da151c05d8cfb0ada3ae40bd8321065a2df40b180ff005618346cc80a1109220e443d8c750c3e08bc44a82e1112518361a286c51f02334446888c311fe2294337825f06be1e4c306426d919e230448d82e1067e30fa0ebcaa50316064c4408aa5032638ac716857119f63bb405d81d707ee0c143848e5e83af2a940c98e2b1dda33ec71681d70ae202ec1fb891701f223c445086c5116503e67fe80f90ada0e3405d8cfb06be1c3c1364e2d8df63bb448b4e2b954a38a60c9819110d11b161a286c48a071ac433782e504be025428140bb8ada02ec5178b7d01fd119623280a0954b2a9467d8db791ba06244f14aa591ba2a940c489e303e62d9205dc35b01752a9646e818f168e155436a85710a5225d477685d1154a212442788390e2e15dc74b8b631c8621ec53a4aa58aaa2a946db4e279a7a2a526b8c55312d52df675c832d1ae22df2711ce7d1d0e0f7c736410182023ff22d7c37b0b5d0f1e01483c68903150c1dd848084db12bc13684a69c3f2b5c3248bbc97d319543298be89c373c2415e85450b39368e2b58c668faf120433c83c288f7082479141bf8fae11ec0df4d958a5614b44ce4cab90ce13344c34c8994921bd452341dd995607740f08c8883bb36540ee8da29b4300a47934d779bb236b40f08da081c7165407147738eae3acc3a588390ffe1dca39dc1490e753406295852911e52b1e2958529158d1126202807b0891) (ReplayFast.packedGroup 6 0x177c404466190721d2c1308359147e069c17d8299052e19ac04685e51d4e264230dc0cf1606064c2aa865f09cf1ec438b85d488db0c0c663431388da0c4c657440d8fb21d2c2648529089e024c40b8cff081a11b2258c67d09cd033e0678bbc863f13240c4831e819f12c4067892f00d615545a984c914f22adc1278a730e6a14567768b5e8963033c49782531c6e12c456b84c90aaa29e2258c555096229e4568424d811a19f441540cf977a0934067861b153e13242a885290af61ffc42287a1162a154426485290af620043a5814712e61f3c3e28a7915d229cc55b86610a2a0f9230dc879132e14a42a884c90af620043a587c504a6154412b8a7914a509364978bb1125e2d4c4978a5f0aaa26342ea87ff100221143a58cd50f8a2b441268a88819f14a44978f290c362eb426489ad0af6229c40089a10e96093c06748a78a523ca4264857b10021d2c52b8257114d295e29482b1202d224e5d5898d07a62a2230dc92f0a52186c52b8b528c3714a44e589e70c36272c29489e7088a095c44949cb925e2ea2492c9250f9e272a552cee7162d2a7e0c7897494f314a453bc44508c929b60c48a0292a71e84050895294bf063c4c744ef89de37b252cceed1c861c246634a5793ce278a51bc80110722ebc43d8a8a943b2534256899c93cf0de42df496b9a1e25aa4d0c9e7157a0ac45ab497792be263c158892892d72cbc19d8a0685630dd42df421986da25141a28c4f0562086466b49458f5234f24a0c70f036d046e1b58c0682270d0c296855706d6046c2bd85db02263162497c02b171909162a9896b177500ae122856d07ca00aa25ec5530baa12f4404836705d22f7a1d8c8090e4e25341d88a6a848b091448848a191421f14434412182421bec4d048f191e22ef2376c73514211a5e1c18f94897b2cf44b58a6e84933b341cd4245805615c4536824504921bcc34b856b07162e14257865b0c96193425e4697849229b43e042498492282a153c87b142109262ab81890baa09240c485570ffe3acc7b088090e4e0a9c31c8a9f14d50a9e53682490312155c3ff8eb31ec22c5a124ca1d0056091437687ff1d66093c1d080cd070605145368571125e1ad41b1894104c21a5c19e82a70e1a1a946d182491b85250601581890dda0dac12788090e4e1f7c69e8a5e925f062412788090e4e200441c85710e1e06dc52c836b0376389a376ca6d16b90a9e2a68887054e0382090c9770dea25e208dc34302421bb4681874902362f62090cea706861bb40908d02848b29b40158245049e282c2ab86f30f8206dc0ca892f14ae1d22497c195132e1f1454747c18ae218065ae8f21177909165368a9f048a282c0ca8557146e1752122ca0b00560e0c54f8a6d032a155c30086a51b4617543ff880101f23acc3a581a5074203341228dc281f32004404874b0e4e03e40d2836b0fbe12e631c894081f3202439388010e961ffc759852901f212e41d0460180560e0c54f8a6d032a15c43868a1d0ffe2004404874b0e4e2a841308601060609443e081a506d60e7469e82f3125d1f0653c87c105be1cba3e0c7c514f2321c539460190021d2c3ff863f1bf2180416f872f15261f143e0460190121c9c53b87c1129e18044a24a7790121c9c400874b14ee1f146818a729543094454e4a9f849e00aa543c7bd12e928de2ab87ff146e3acc4ba869312d9033e067897894f31f1453c862f150d2a761858db915370a441788d4a94db094c0154a5b899a2be252ccbc110f62a5a52bceb31ec22cca51bc7ff10023acc3a58f610f8a29aa50ec1890aae17524f7c8010e9626f63e789b18f8a297a4d6c18f031224b24d1c3d3151d20f61b7883c89ab01ec145402b922200ac22584d4930b2efc6ab8ba1017e2c1a26ac4d511cf06245054879831e265a42cc8f1133d0ca619488808d1b062430dc18f1251135656b898511ce21e401586f3036e135449a8259060d13562b58381095e1a84346850f09aa0d5c35a8be91e6e186c42c8f5e91cf239c5de4985971a239c43c86f300562ef42b58381095e135435082571e6e2a3c5dd86230afe376a4acc257151d25462228f628b47155c2d148f18dea2eea473c6d50afe19543248ddc91a30ddc3598e3a8a8f187c2a3487990f22e32467c6550e0a37f222fc649088e117a461c8a1099a2a0a460c5531e02175245bca0d10f626d245acadf10f62962458ca9d0f7a2572457c9ef09a22202456c9530f8a293a454c5911259229e4dd87c51259224e29485550afa20043a589b50f8a249a43cc4450a5221e42a9857d0ffe3acc505859115ad22462a985d490f3112c01548719d8a3cd44734859867a0a1c49a43d7899a2e72089c11307ad06fe01681be900b14a466047f1830632f23f7c37118311f460c687f083f3061c0fc47678df62f2a376c52d18fd175629485d4829f0bbc61c403b8076053a365c4c117b90c5e1c283168d8b122c3b34665898a199232fc19317b5196e2eb8bb48caf0dac708464787062fe22f7c18b0fdd10ae2af842a84670b8411941978d66065a2f0c36b17ed0c662608318829f17840a745e786a23de22ecc367192116fe0c48c04851f043c14745bb8aba179a2d4c1850bdd164e0c085be897b0d8c71c447386d20dac4de43fd86d20dac4e043c986ce30220ebc52b03ad0eb603d8d1283af0d142ed4171868a))))) (q (q (q (ReplayFast.packedGroup 6 0x13242bd88010e9603e424b40c9818224bc064814f04a614a44bb414f8a5213242a889ef0af503262a980c90ba904a63ff88011d661d2c0a740c18182095c067818903e6278a060c0c104ae04a2104c223102904a6294892f1c9209545aa85510af6200c58b874701b228b41758128839f14a455489d302af11141f8414f8b222492060c24f029e14a449782570182055c2a884c90af6200440187470fb205141308359019e0e1c294850d0f8610340e78b67011a314c3358cb7044e0a6416f8284839f14a428687c3081a132418f844f0aa224bc2b884f10e1e334c2028c0e82af14a455a850d0f86277c48382488183095c0a7892f16aa14a426485510af620043ec874b0ffe0d6406786b7049a055c5e481a9041203045a6820d12e9058e130838705f6058a060c2610cfa030414f4157819e093429484c90aa215ec401874710021f643a587ff06b20e1c497835f041a103433e8df70c6618b471281570b420c4c4158f3f0852073c7d943138cfa09841ac82df08760c4c14f443b845637da206c9dd05622aca126c26106b20e1c2b8824d028e3144331870f180503de15889e08183030407b41a98d6e0d645e48209035203de07b8ffc86bf2554158891e863f2aec15889e482c71fd467e86a3038e3cfa0a7c92f029e058c12b84c90ae20c7a0b1c25716a9053e0a7825702c5053e497814e863f3bb47218dc909e2332a126c52904990c4e0468285863e278a126c9e305622ae2124c07b1d2108360a0844f1962205c049831282c714a42a884c90af620043a58a8715d5053e12b897115ce392422284a8819320043a580c9131d049e1068696819f093412480cf032614a4497840d029e058c5d88551099215ec3ff880310123acc3a3872717a20d7c21d83890992064c0bc8eb9019a141c388808d050a049a21dc9bb0f2627621afc551032613242bd88090e4e3cf421d82e906bd10ee53782bd15610d7e2a88193099215ec40187470bb60d041a28a6f15320364696416386be058c57181930a5210ec2a884c90bb615ec32b88030e8e2ffc06684451a5a12f221dc19319b62cbc1cc87a90f623acc38b8693140e0f942a785d486bf058c57181930a523cf45d885510992176a0b1c341067e298a0a7c529029e10ec1af81930922154426485bf0af6200c40487470e4e139c0b1808d145e033412a81271d460bcc51444e783263a8c4ec44918f860d7c0c98b2f173625ac17484cd1dda2ecc0b184db011a1eb439e8a2e829f10ec57181930a52053c2a884c90bb60d1419f8eed1619053e0c98b011dda390c5d9814f173510361268249019e064c294892f092210345d88551099215ec3ff8eb317a2284c1cfc3e518c2141c28981e9073d103620681930a522ec42a884c90af6200440488390e4e3bb40c988b5057a3cec54c4491925e033c124824d081a064c2948bb10aa213242bd88090e4e064c2488251073a0bcc52444918326124455182ef073912461b482bd0fbe298a206c1930a5210342a884c90af61ffc4048eb30e4e2f44248819304aa139c286c35f191a1d440b18c610a1a02a47ce8bc889cf20a44d744919dda390c4c2440d8326154c248840d16021f0c5cd85b710121c9c12a8829148112461278310881b064c27387de849b09244cf8249019e24bc1268bb1019e064c2948551099215ec400874b04921f1454b43b18aa2064c264860d0af50936294824d17621544264840d07620d0c248843b849e3cf2206c551099210341a1899e881b064c2bd88090e4e0da41cc828585d22cea126c1930a5209341308bb10aa213242bd87ff10023acc3a58bd1081a0a1435a843b125a2fb44b0443b8d6a09840c983910ae20d0c658843b17da1fac567443b849e271a142c5290aa2132420682850763093c4b042858a52154426481930af61ffc7598bd1081a20041308359072215c421d83b1050a1ab45f6428584c22b7c1428a1e8877064c2948551099215ec4048727105110360c9857b10121c9c1b48829133e064c2bd88010e9609841ac83431d4e176c04682df052e069c52543b184c224b450a89af050b0bec3f9424d832614a412682850aa213242bd88010e96093c55187bd12c10a160c985291602264c46087ce849b064c2948369049a15442648d4c849b2c0461989928493033c0c985290e6a13243b588090e4e0db42ef861b0492093469e81930a5213243b587ff0fc2163c348836d0ff6279c2aa86b313661f0c533844f114e293c5ff80cd080a2884142843b17c109360678735032614a4264876b10121c9c1b68d3d0c36033c2ef8735032614a4264876b10121c9c2c7868b114e0e741798a530c8e2862124c1930a5213243b588010e96163c3488249049a1f144b6424d832614a41d8876a8493064c29484c90ed62024393836d1a7a064c29484c90ed62024393882904920d740c9852909921dac400874b129a286c2068ea705f60934541424983260db429484c90ed6202439382488e6b177c0678193125e1cd4067836d032624bc68548a7832620122efc5df0c36033c4978eed1752064c29484c90ed620041c885710e1a265c181840d1739177e2b880cf0722064c49788a7099229640c9852909921dac404872706da177c12a839d07360bcc49f45df832614a42ef48a783261cd40dd8baa8e6b14a43d8871700fa1daa2efc4c90ed6) (q (ReplayFast.packedGroup 6 0x1e720acc14102b1160633e80fc82b3024412f81588adf0d74615454f86ba288c7848d2f1e7d14162a482fd04c2083c7888c1709fe191a107c35d071619ec10743f98d160fe2238cbb70c3a304433c864d1839115e2fe869e877b0a8421283bd0812005a1d4c5490c5616040ec83a908e109f607e80f2843f087c31586311af21b6433a8456843f15247888bb71c1619ec3268ca6842f19e46ba41598f1e1d2c0ae815904fa0a0427e821b042e087a107c6750a0a2fd479f820f039633f2282c54918ee083c5f844ff8c5618c45f844e78c62382a26dc205057a1ebc70242c38ac20b0a248c6e10fa612420f3c18303cd0ae63cb82b886e719241b940f981f2164226aca2f01d620c2251c36d0f65113632a8ca28407113425f84a28367080c0d9808e871b012c00b435f8ade0e3470b40b583060d7a052c0a5016a005a25ec29d0d8e1dfa258c69111991106324807b088112962b184a4854b0a9443d44a98ab22f92252c64909a9125e25384af0bfa17ac32986ab094a1862249c35d178912462ac8405088617a2230c1410f22113c230446f90b61a44431431d863a1ea4206c369081911b618481dc887719bc237441786a22f3a206c2e707290fc612f8806879f0d6c7d443b185ee1f121afc7c50e923acc65c431f85c2097c27f431b84c20a7a186c85d11ae025c45c42e58c8a2f5a165c895036a220a153c08109250a163a08d6e848b0b9412287ce844f37dc33e86170532089c75f41958a8a19f460b412980ca2e32060c7270cbd01962b880c10de601941c883cf025206546aa865a832b24bc0328ba90a52282c2bf85ba8253030403285291396065426485510de6064c1c885710cb6265c1818b9d025218ba0cac4c90aa2265c581857f0b9103e675a83410b3501965ae80f91dda21e4497806504ae14a45d48a8f132e15440ca40f981f203040f988f0832b1f14094c74b100215fc2bc40f981f23bb406085710cb6239c14240f9859604a40ca89e301821bcc497897316a601ac06b84c90aae050c29485790b921a9c3ff8ae906360c0c07c41298d1a0304379892f054e04a450042a78182095c18f844501ae13242ab85290d4e0c341ba82a704a6257a153c5290af220043a586f3054e32c43e2830315050c7e49782570aae14a44c68a8900fa0c4e4a887c48253111449384c90aa214a42bc85c90ffe20044e6874b0fb20c0c09442cb81821a342eb8285925e0a145d442a78a5215e4400874b0b9226c2142ca0b0afe035c26485290d4e0dd4134c25315ad09160488d38845f093c56b420d87ee0c146b641a9888a174a0d2c0d90d2231e20bfc19d036a36220a7c69b034904962a88bf281930bec64940c181923bb406040cf868211142f140c18182064c0678529125e04940a7856f02fe1544264857b1002202441c872710f6064c15e856f07ca2b6a0bfc19307ca2ebc1178ad2829f064c294814f0aa213242bd87ff10023acc41c8bd1054d053e0c98553197e2eba092c1250182033c4978f39029e15bc545817f07ca294a0bfc529032615442bd88090e4e3cec54a414f832614a454585510af61ffc7598bd1136d049606480c103260e4449785711c8623ec278870f1bd9032609280c9018224bc4c781930a521544264857b10121c9c4a682bd12be20a4128893c824b0304064817f125e053c30388010e962024393812503263254046834318de18bc29487cf0f8a06a441481930f8a094450d41a9915a2934528835d105219f450b82fb105504960c98c95011a18bc3e283430a520da41cc8125137a2a0c16f84b0829f064c0a78a8a82ff0324060892f02fe132450e80c1019224bc0bf81930a5213242a8857b10021d2c3e2819313462a520bfc193112504a6493820d13f5032649780cf018203240c9812902fe14a426485510af6202439388010fb21d2c3ff824504d2265c1a1820d192a31bc046824f06c22b2c555867d04c206a414f42698a5213240c985510af620043a5824f1161091609485290992064c2a8857b0ffe3acc5e88a0a82ff15fc4cb8529032615446f54129888a14a40bf81930252263a0bfc24f15a5032649780cf018203242948551032613242bd87ff1d662f440bf81cf83e628420bfc3910ae21c3c06485290aa2064c264857b0ffe3acc5e888090e4e20043a586b709b6282c0a3838d02fe14142f581cf048a081c13485290aa2064c264857b10021d2c4cb87cf1605091632988b11556082c1ac8bc8839f14a41d8412986862b52064c24f01920e442b8870f0a0a05fc2f5838d028e1adc29485fd0ca63ff43558597131e0b2c6058c0c8193064c448824f048a064c404872709b6200429480c9039e20a43308128848b064c5028113132103260c989bf0226256a060c0cf03e60324060868d1dda24bc5368189136a1114264855103121bb20a7c8c10f8903260648b5c81f315442948b4b089e2ee2064c0f9019e0324060892f029e09142b884c90dfe11b2122ca8f088a09120a7c0c90182033c0a786ff060624bc126c5711a19053e294892f029e1f0c50188fb0aae28dc2bd414f8aa61754400874b10722a2c3e2887b1321032606080c916ba033c0a7856f16b1053e776814f04a63bb42948551099215ec4008839116e0ac42228416829f24bc2a98a370ba9032606480f983e6033a064c0c10a5224bc0648b530aa2) (ReplayFast.packedGroup 6 0xd443b943f3840a222a1dec56b0d6e0acc2288543017213847898d3b03560ef40a583f283db02e427081ec84732fec15e4083907206f466b85ad0d62006c1ba8143040a01a435786210472197404145b18a5614b449544cd8a5a149c491444993c21bec506431d86d20e6c79d8343133104860908b9e85cb14ac29389fe857f2b5c01c85b1175215c432d86f306061f042b581b714160dd45ae8b9d16660afc4cb82e5171a0d0c379818b0f8215fc03d80b508922a3c3458255063a2912172cb5d031615c432d835d0f821bcc2a484630bba18ac54780e105ca15d215fc18b0aae0d745b5892f12220afc26680d505d202345e945b18072174431b818b140618dc0c8818b0b6224a231bcb5513c606142d889748c53278c0c289748c2304a446c45d18c1e2b5c2e88b5d132e0d0c1ba8c290b21183e01c8a0a8bdb111c4f645d18b6209dc4858129120516c64858277125d148e2a1841685cf0b9c3f7449d854e05d21bfc4470af90a9e01982a702b908461088cfc86330e0437f89a68407155c759884512f5069e13b890c833f14ac3dc41638d7a069c0ed82150816207431b84f11bca364c2d8819f0ed2207c314860f0c22382c0b18de70bda041c371849d1b99040e42586910e420c6201ccad7160607cc01c40bb831e1a0c54a40a9914223ba04dc4c911b900e605480bb16ba2ef404d80cd06fe1954076825903a2095c1808353074e1bcc47b85710aaa0ddc35487050ba2194436e884b0e42148c01c8b290c92392c0da8a3a807302e433e85451bee0a743ba81030072080c24346518d222cca2e8c6a90caa21bc6708e4b165a06d451e446588ca2522259cb55098e2d0a246caa5191d10ae3d08b14863314b40a0844f09820c64215849e8897111c2638576855f13044c442138ffe200442288390f4212cc58740bb81520abc24680bb042623c205dc0bb10d202ec4cf8129091a02ec1bf825906a6112c2a482571d72144c2e8826105f2305c1d386c70849174632480a1109a1e1c4a685d104b224ea225c37f06a615c43828655074e0be4324844b0d52263c75086478d2225b22e8c83d12d9119649c86e88177123477d812912323bec0948eed0176154c77d87c31a0223ec26c8464891b123446e451f86ba191a246c12904ee25d2157c0a9055e23c41ae82130c8e04a446e421386ba1ad4379814706fe095c1d3891105f204a42a48212855f0abc2468910887b101421e448d8252063c2968bbd06ee19243fd84cd099213445ce8ba90b022dd2157c0a9055d10f667f848d08790abe2e888dd1232192405082af10a10b2e28f8c12855f0ddc359837f04b20d4c0a085710e0a195412b83a705f2074472682cb069a08143d2844b0d523a8415788ca884f20e43a58351192e1b0c046861f084d1746094818f0a5a174432883770c921fec5b184bf09a23a5c26b8b428ca32d942e8c18f0ae2174432488ce8ba309640c7857106a60dfc38283a705f207445248f6b166d15be3798463151d135626484c111fd02be6238751015e028c28584d481532c0c0548ad68a1b14ac09240a983e602a2226c12912210d6e37d89128243133448b40a9815204845de41978a9218dc2b7412182423bb44cb83910ae206443868463100a2e32090c39102421f040cb8bbc85572ccc3d0898c832f2dac4cb80ed0322065c53586c519f22a2a0cbc191198504861c887c1032e0484776899a82430da41c88571122a1fac0904197832e0a2e7768996832f06446618a8e81530e442b885d1032e064405480c39216265a054c1970322064c061828b125e219c2868c4701523214517428b9de621a211dc95319b1065e1c885710e1611345de41219932024c5d040c3872219440c9819101861be437d81211216246a061c1910186242c4cf80c3121606444a682050322030c2aa890b1d9a0da41c8857119f21c244c780a10c92213442880ed05161e1c393896d0d5208ec7c0869119c6065a061c1910326030c452891b10da02ec3e18277121223fc47a84c10959030e0c881930aaa0d6c29580c310ae02ec3e18277113a226c44c84c114ed030e295855503260d041028653125e19843e180a10c922124425884f10a20a2c41c87210e2e1c9c43d8f8111d623a416f84c1089e15dc2188a21093e0334155868b01862322330c1910326218432bc88510f5194e0c8819304ee21a21adc55510d602ec1ad87c308ce3a2447e8a7711e519461c885710ba2194454b83910ae21c2c226465199862ef2323c6f31aa21f020dcc52d1c0d020e04181b88c3b15c45b984f51bd90ae615c87848c370d0445146198a5a32d22f4c36b0bd10d561ba87f68357150c45f415186aa06aa09bc051026e0542306ce350eed17ae12f81b5178e036c6b545e9830e19422f1c2a11e820eec499450f834a1d8437041ef8a1e145c5f781ee8bbf26947df45d587b62dd20d2c55b03491246324849086e70d1c102837284e31d5c138877a814f099c05387f88ba7060c163428786ee2cfa109c9d105ea18ac143833d0426112c00a809a8b7f10c472b45bb91a221222cdcd311e162fd213ec3851939085e2708451042e15ac6538d790d3a19cc13e441f89d6107a107c5490c8e0bec27f820f1e210e563458f4682b30d9c1a0839502b21eaa238c4710c3a18ac318867317ea30722c7c55f0c921acc42287810e66))) (q (q (ReplayFast.packedGroup 6 0x87c315859b020e05541288309032a0ccc13285a1017613d439581c9002d02ee6c38d52803300641378045032e23ea00cc26f008a067c2b8814504de011400c857109e230ec1ae8105038a379c2b884f1017610d469141c587162fd4120867e833f09bc02281978ae2006410f814584a61c3a082c5950b2e139a07bc1e30d2a366a054c48b0d5202a4064c57109e223ec74a40a989622462047c08f04de011412980f6811f04143e180c9020a0c0c0a2808f0aa209bc022824f0151058e1a6852d02b9051608280c9011e122c137804507123ae430e85131ec90416064808f0916093207bc5711222196c28f8128815304a468084d90afa20043a580a8819307cc00cc26f008a15c400c40bb8ae213c415d409984de094c022408f975209bc3db804480fb11446cb405d80720114488812900ba063c0c4862080bb064c0c48571034e01944ed404592220114379805d06a616bc03e408386a616ba03ec02b15ae00e402e804500fa23c4245810714160dd42cf875701ae132404187c307021adc094837502861bcc1a98571132e023c6118c2504ae14b42a1874b151e08141a6815d0d5e023412e883b05960cf41dd84250c2e18ea047c4f50772150c7b28f7b0a26125a041c12906ea2e7477d80ba80fb00e4015848b020e011450580d70de613242b88284808b00ac02e8ad7007213241a9848b14160dd406b82b109f61704345807d06f6098417c83ad0ce209e44058045020a052414b8003045207946ad407d94160ac4296852b00fa020c18186ff0f860dd42cf875d109e0ac4296848b0556267a041c7c3133901f6158852717390176015855109162b5c01c805d011e020c06488db06d2244c03e85fa810715c432d8099010603dc15881130a56266207bc5b1024a2024393831c8133020c6ff80f6811f244402e802b09162b5c01c85710992020c094881d08c605a40cb81630de619ac04783750562167c296852705a23acc49b87a91051023e2668125100220243a587d90e4e023c414891d0c5e26a2047c91f193e2772041cef3025101760158ad70072017404780830192236c1b48ecd07361ea4759859110fd020e04785710cb6020c295852d0b6237fc4a783751dc62f42041c2b10105023e04c808f01930d6c46d408f811e0dd446d80c90f8623e2064c5510a4e13047ab819f0c35026604785710f86196c1ba859f1d661ffc3d482b10d9614ac5a782bd1509023e43f844901061f0c1724083824a202439389b913c1017602e802b091615c43e0870d0105017601c808f06ba00ac56b860f06ea0174130838704b60bec04c82fb070e0984245857111f613c40a280c9019a202c7b4820103ca0b54345874511f103260f580c8828b0bec24580d71ade202c7b481f7040101761ba848b020e096c0e283030de601740a28f390136233470c8d3c828b0dd42a8814502e63164759852d0f52215c15e885c80bb122c2b884c901ae35bc02e84f4838b122c083857111f613c46b780d7028b036c46640998a8a37dc33e829903ca0b5463b84ff17c6089c04c408f86ba00ac01c81450a9a282c04786f30d9e221c33d8675038a0e1c04c861716ce3074149854e838b122c2b886f3060613c447d81071ade036c599408f807200ac2458ad714160dd40a2835d04b61f0c47d83b101320bec0e282d3011e033434585f318b1071617d826106ba07940e281c705320a5c1088c368763122c3e188fb06ea09dc0948d350aa215ec62c880901b61c9c462863911290eb604683750aa2122c15880d709f62f4c2e082df0d1610a478f8f3e805700ac5d442db8a5a092215fc37500fa0eb2041c303049900ae01c8083057e282c0c2840b018600aa15fc2bf0106102c0158ad70c1e0b6c3798257077a242c4d3838110b20ec454886f515250ef6205802b16d6265c1d88a8e85b72b5c30785d10107183c04183bd030a0b6c485898285b70b6c1f9c185132d0ef6041860f057e2b5c1de8b8d04ae148c1f986f5058e2a421f9c6f3134e0e041a9825704b2322436b837500f616443ad878715260fcc59b45238de6269c1c0825906a61b5c2b782c706ea2cec03d85910eb629243c383f2877b0afc041860f15ae0ef421b8bbc877b2e34180893512160ef4291458189962dd2291cc5b04922e7420bc4cb00b62dd2041c60f057e020c0c28189125e3bec43444078aae164422385c481070afc041860e85ef105c3ab40bb8aae02ec4cb8ccf166502ee4ce8b3918f61d5c3a582570175020e56b8083125e3bec20382f712210f5e1eb891085ef1bcc17b830311e10bde47889970ade2e7417b8682880f1bcc4978efb0702243c4888be9080e184c2c887570e96265c2918f411739148e3418958810724bc77d80830b0216b425f852b125e10dc2c8899b0eae355c22885228b5b14ac1244581925e3bec03d85ad177624bc3298581086e3c6a329c4371aad16b62ab837502ea1d744278d130a5a02844cd4083925e3bec12b85ad125e15ac16080830a86114403d852b06ea155c0ba8d130eae12fc20b89968b5b24bc2b582c11775020e1ba8c5b0ca6020c46183ac8107316c03d834f040a1ac41ba855702860d4c0ba8d130eae1d6c3a586af0f0e097465587f3192e16b479882f901062c9a329cc5b06ea01ec0908d128ca301441c646378c92283a310cefb1251174629481568b5b) (ReplayFast.packedGroup 6 0xc6137805715ae0dd4052802b003219f46fb80df0c3e03842dc806d0062131c5478077057a136c3d4819b1d6631945e382df12da2c8443e87dd164501de00c80df091612cc58b87dd029e2f1a036c019014a16e40708df70c3e19f41ae805715ae0dd40a180b909fa14b44ba894d040a0af41a084db0f521e740cd8c82806309bc00c80a50b72038406f805715ae0dd422e802b0aa2043c689857b18b201dc3ff88011012036c759874b0e4e023c15e896900623cc4036819e811f006405285b901be023c4a140e1803202946fb867d0602106c63240a584de015c01c8a0b04de015c0158019014a131c260805b16d9029600c80a50176315462d40a584de015c01c80a5024200645b58928814b048402b8ad7003205745b580a50a4e0b4411c8946814b09bc02b802b0916048400c8b6b01c202920aec057024200645b58319037209bc0158ad706ea05741bd82610916038400c83010aa200e42bd87ff1d661cbc454415d891603840dc8c5901b625b2090c26f00ae00e40908a0a824f1484165412184de015c015808f020f13045ce40bb80ae02961248ad6811f015c16d8ad680af015c0834069906e21047598725032d015e00c80570b72023c06f8d9500ae006404782fd017201a42dc825106d6037c05d80a51a7a1eac41c815b097e26742e58c26814b015c13780190b720944034808f01be0bf405d8ecd0aae1174087852d024215ec25f8bbb014a06ba090cecd10021d2c09040bb929a02ec766836b0aae09bc00c80b908ba043c093857b097e309c3358a950d8202940ca8836824f02ec766836b0aae1ffc4008eb30e960e840ba82a71529023e034836b02c609bc00c80570b72117408781271d9a023c69e87a90f563acc3a5812116662f1c4c64121835e2eea047c06904de006402b85b9024e3b341b5816304a2155c22e810f01762a54090808f074205d425f80a5054e2532093c06906d6058c128801900ae16e41298557017215c435a854506ba19f41818df70e1a049c25f808f1a7a1ec438b857b01ef14b44cb408f8aae023c07b857a824f0e2c242848301ba170c288851d08a63b1c14f8bf50de20b241d9408f8ffe3acc047406982c6006402b85b904a6155c03480df1bfe049c2be857b16c612fc259897509ae01aa093c0570032094c2dc825100d2037c17e8a751bfe200441c8b631e6619ac43d8973084e2d12034c1630032015c2dc82530aae29d44ba852d00d2049c2bd8b63097e046625983d309ae2d1a034c01904a6015c0b18a750b72155c034857d0af612cc3ee806a80d31ffc759806912d22f1c4b8406990021d2c3ff8eb30aae11741378019021e0d340af815d00da01a408c819f82ea05cc01980811a89058e128826f0032015c2dc845d021e13841db81ed02c63b340cf8bbb014a265c0d7c52b06d6155c4a28195832a2f62052c01901721d2c38c87ab10863b542f282df0149067e766836b0aae117405d8121074205d454a894b14d228641538edd0bb1058e137801900ae16e412983b71bfe11442708557017211740878a7516c60d3c0b1883710823acc3928b1512e60dc40cbc173032b3acc24e41639e6621ec335904f1689049e3ff8eb3162a2f1c5a9412199662a5208cc371162903de296894c811f023c53540578032242c02b8a8e811f2f1c5454057811e282c02b899681e3155c29688470afa0dac1014057973a046409380f706ba1ad400c8121098216045de8ba902c62ccc13082fd070603c404c80571ab5058e296836b0682155c423857d040616ca093c127132d056e1a0876c828b094c4ba4127973a046429680f70aae04842608ba9043e2e343e2874b10021662090c34d0a5a1db207bca8f011e282c09080f718b6049c2ab857b0d1e2022093c25316c5048607b8c5b069e1db408cc25316b903de07b8107811e282a07bc99718b603dc5dd810704a600645ae836b128a2ef4422821910a60fe459940f781ee041e5ce84c1175103de00c873f04a62eec599855706e22d745ce85e71a7903c60e183b481c30abc4c740bb8a5614b44a740ad8532000c04c40a58cd6309a04cc26101e202940a58126811f0064022cbff07ca144c02883ef000d00661378045049e006203ec4d51a3100f63a585531efd00c64b4816314c90066226826f008a15c400c803104a6196a018c0190de6023c13780450ae20d7418185dd0a92041431580e10062026448887c11416087c32684f1183a041c6b780d501ae2caa018c6f306060f5a00cc26f008a006401e861d04a2182c01884bf10e239dc2a1807d08a20a546cd8743023100c600c803d04de0114128860b1bea094c30e8c49189609dc04785711bda13dc2a18451015a03dc34a8db91b360c2408c826111a600c411f828d090d02b649d8a0b111a044c515403d80323124625826f008a361c0478de104a6094405d84bf1aa602b467b86951a563aa44618e971b360dac10d8df9007a10d42188dfd02423754123824106ba152408282cf055102ee00c8de11bda0fd469584311ba902b622a80ac80e314b462f815a808f1dc40384019811e09bc0228571003202ec1c1826104a61c34387835d1bee19f420e821f041e18ac27f859b0cee209c2d085130396370c40581af053e3ecc02385f71eca182a05dc01904de01146c3808f0ae20264386870f07160d746fb867d083a)) (q (ReplayFast.packedGroup 6 0x2d7454780a50152006c01987f115ad00ce4ae82391295006e054801b0066265a035c251148900ce2bf85a880372a3c4cb80a9014a006c25f80b1017e00cc077806b01022eac26b806c81030e2c2a1857108a215ac3878b85095e192c36c83bb090211fc046866b188a2eea036cb710a5a155c0408baa80d712fc036806a81df085c02d80c980d62ea2040c66706fd00ce02d80331b0e02fc25f808116e22de422880c9163e03d4053809f809606aa040c0bf0a5a111c2f7406d89ae2eea019c05b00d5006e05280b1015203dc22e85570af6202439388010e960dac62c8c5d021e01b4019803109723a9c320801b0102027c031879881db13ac70940eb86ea01ec2238dde81cb3acc42280e1892a3802058c0b116b903261a1888f01e21ea2058c0a9132e02fc5ce836b016102fe0188b028163025c64c40a9808a282a052c04500d101b619f876c808b07cc022406b898e2dd2022c04501da2cca022c04519f22ea2022c045177a01ac052852d0f42213439188490aa202a453e806d14a902a601c814111a22b5a052cbbd014a00c45ff80cd04a62bac12f8e1505c60944516406b977a02940358be7028a01ac5f3803902062572052c06b17ce00c405287a110961e5c05886c503221a445ff80cd0e3a259a052c367008a00c4052819117262c2c0548a96814b01ac5f3899e80db192453b84450aa210f2022c669008a00e40768cf900da2b4c5d88b2d131e2a2c0a080c880db01ac0768cf9014a011401c8669017e1aa40368b330d7a15c434887a110921c1467180ee817f01ac3348045007203b4052806d0aa62cec1a5852b0d62097c1b7899f152e0504102877b0f4a200442186c30d82187c335841f08962dea036c34b15ba01b4556834b0f4214ac424884f10721c5c0de86c30cd6187c20f855108962b02036c551091614ac0368849109e20e438b86c30d82187c335841f0896255a052c0a5017e33e45d740bf808a029456d80390cd22f044ce8b3902820ddc359825f0f4221243bd8a94814b029407040b1817600e2052c03100d6011401c86690ae219540728119014a0ddc05f88f710de09646368849109a1e1c2328141016102fe38680bf01d502960228655024223dc1ab886f165e2a3420e8259148207440d680a482431c3405f8b568233011401c8669177a2ccc081c7a11092265c0a080ef91a22a3a075c6a90e1a1232072c06b008a195401c86690ae20e4438680e5017e21bc4c781911bf902fe35a8543028e02fa072cbbd01762cca070c04515ad02fe2b68ce501de138422884b515da356419085f10c2902ee19f80de80d707cc035866901c202ec05f8acd1dda2e045418657174502fe5d280bb80d6038401c8cf901d6039405f80bb017e01ac07580e50a4e038401c85530cd2130453b80a1109220e441a8b90817f03ac0358cf91dbe19a45c980e1017e00e2072c0e119f22b4c070803902061304072410381c219a456240eb9dda01aa05fc0bf1781039605f8ada81c30f945ff85070a2603ac07281e91c5e005a036c23b12a6256a035c1f301da265c0a08045007201ac03680e111ee2e940818b2514fe0324564410380da01ac5d286c51651038667c8039028203845a88ab314e22d241b98b1081c305040708b9b164a29fc18f8ac881c303840818a6719862a9a081c7a11d56223a070cf3d0aa63b7c30c40a985c221f2035c06d008a00e44cb8e0f0e9620043658749108a01ac05488f719a901ae67c80391c1e1d2c40086cb0f560d2429385530af6132c035831107320bb402c805b1461037e17084a2819316ec050409b8c8e267a036c1f3013601b44cb40bb9a362eba036c8f701520504129803901da01b45d28a81164e0dcc5ca406d8aa605045de837700da21bc36f884901632cac4688a8880db01b459940a983e6094c47b80ed159a2b742a98ad300da2ab2052c19d036a382204dc99700ef06445ae406d82061e82035c0ed007233e45b08ab7028201ac4248a7311a22c52035c42b19a900c6018852d0a4e14a403b80b1025221843e188e880d3062c768403180ee02c40948069110201dc058826f00ba01b401881f300d60e7c094879480d715c4036870d00ee24bc094806b0f8602a4482406b8ae201b43868077125e00c405283031c52184404d806a816301dc018806d04ee023e714808e814b1aa406480a516262a94054818f12f102960c8819308de21b2047c973031e236a035c55300d615dc5b0821316a501de03b826f008a00e203bc90b006201a4768806d84de01b40348a0a80db094c01c4069806206140c4818b00d201b4047889710ba237c13b87c3125e01dc46a408f9216023a036c26f00da023c0588f8c811f0fcc0184077920e12b2034c0690062062c0c4807716d6237203bc0691da600c2034c26f00d201b6129805c80d300c45b583f280af09bc129802a806300c413780570c1d00c6018806d1b2a01a2036c0a50b720062034c26f00ae00ac036807700622b5c052848b00d2023c12184bf023225d2047cb630fe22672034c26f00ae00ac03684c700622b5c1ba8019014a02e422e8551021e01a453d866b17fa055c53e406d803202942dc806c80ef09bc02b8019014a02e4015848b00720d4c1808077097e04fc02c804b1dea3c746c84069952a25341a88069037901de00c80a502ce01b60188d950175) (ReplayFast.packedGroup 6 0x180404785710cb62ea40158069019e2c0a034c06916ba1bcc2b8865b0056118c547808f175206dc59982e1016a265c0648159122103265ae80b5132e023c5d480690056146c50586f3036e2ccc17085710cb6118c54785490ad603e456b838b042e12bc5ce80c9117502d62b88eed0cb501a65ae85710cb60644145402b96ba023c5d4856b0ae2196c3798b8d089a146c7768069132e02d4581802b049e2e141c5864b151e12bc36c85470c8502d65ae86f30ae2196c2268eed132e0d0c0478ba90a3601a45058b8d036e2ccc1b382e1016a2b5c12788ed151d033e10f802a819318c431586d8816b062c1b483ae811f15c405a808f04a61802047c0b504a6032406786f30ae2196c581808f06060362047c08f003103665ce8107016a15c432d80c91606093c547835d019e265c379855103e6282c08c8167171a04142a4850505ea2ccc33a837101b62fd41ca8744819302d412980b503e6282c2b8865b0de6033c4cb818501922ccc1278a8f01b211c45c68b5d022601aa06cc6f30ae2196c1c58551020e059c5c68549173a322c33581d905ea18c427f879b095e2fd428883348193033c4cb8185069214b42b8865b016a0e2c3798b5d178e308406487570d161d2c7a384af049e057c325864d0a222a3c03782b718222e34318833517e903267208b9c816b03b4067899701b224440c7805d160623c405a83570de611342a482f50cd6071c3de874d0dde154426485c908c62a3c064809106922ccc1bd8259074e111c16f8281050609740ce812714763d9451a40ed81b201740678911132e2b5c581852d0b26046a064c18f0a5a032206cc0d9016a1bcc07686d706ae23c2076c0d9019e265c59980ed0072282c0c286c5177903b606c8ad7166602d406789970282095c54783731779036605a86f30702269c58180b50de603b436b835715ae03641af8a0b04ae2a3c12c8a45019e265c19182ff0702269c2a8819d02a21c6c6c58bbb0372033402581f082a3095c3798259148a0bfc4d3805b0c160f340ee40ed8de602d406c835f15ae1bcc1c089a7160609645228a0b036a2cca06cc6f301b206141af8a0a81d7067410286b106de097c17188e10d7e09fa06cc0cf132d02d605a80cf16ba265c296805d12222b5c0d68b028193132406c40b58f822d740e48b330ae206f450580cf132e14b456b83690386175c24586f319721d5c3ad87591d661d2c3c387210ffe3a9c04680eb173a151406480ed171a02d42d18a8f0c8a0d843cd8e251e110326064840716e903ae379838701d614b456b86b50aa213042278e0f033e15e45818b8d02a20bf4130835d0bba13fc0d9833c83932d74067899706862b5c0e18571037a282c5e38eb30f52103452283690bae1bcc0e48b9d060607d458141c9978e1d6439080db0a5a2b5c2608a210d4e10bc12a8575151d071e2608c8a8387033c0e186f90322062c76881f31335070e06781c30c51071662b8354838715c40dec6f306be18020dac2e3036906e61ba86b1028205cc1388f4e836b0dd42f541af861a06bc136410382062d920d7c091012a25ba0d6c3690fa1036606c82448357113c21d41678a5a0c4a0a8c645085e204c37540cf9dda054422688f1019e054677d85d6819f1bcc2eb838104ae059c12c89a70c7e2a3c34281511776033c58141a98cde11aa0cfc5290351066e0ae8039032f20344cb419592520ac44af41638c0e14b478087ce818303044ba415d806624420adc03311b9055e019844c829f0e144d241458c6e2702094cb9f012e2c12090c44716ed03ce7458dfd0ae63a4a057cda5157a0dbc58d403380b62dd400d824f006501b637180f2806702bc01981850a5a01b2019c033023707cc505403396ea006c127803280ef151424181bf08fd00ce00d8257177a01dc057852d00662b5a03bc077015d04660c28f2c815f006c12b899700363bcc78b8eed049e242c08c80af023604842e88ad9159611a4448412195862e3c5bf87551069046e56b85d115e902be4cb801b015e282a08ccb5d0232062c5054119803602bc4cb409985fa0262089c36b03cd040e2458aa481ef061c08d40f5800608a2077c185022503ae19381ee81cb062463d40bf821e006202ec26f00b900ae137802a80cb102c03240a9821e04a2052c34b0a0501165de80e51751006e02d8b75015201140c2852d0036094c036c0eb15ad011600d804502ce265a022ca8f173a105c052806d0062006c34280451df6096431f8151017e033e5c68b9d148a188c0ce866f1c7d02965dd806d9dda0116018804501522c0c2ab8997173a01bc0c2806c808b011400d8efb171902067108b9c808b00c40548b03132e155c0dc81850af620043a58e0f1739006e5ae8a8f01de006c29480ce803700c4022801b01de03d4052862301022f9c34289fd006215c4694863f0e1e3a7a052c0f5014903be07780810036011407a89f703160dac07b8a610cd62f2c5c840f78062011404080f513ee0dac0c58af7170203dc3b38b9081ef19bc5c840f59dda006a058cc41016103c61b489c481df006c5f38ba901de14a41a080a9020e1db2077c0a901022e2404080ef1a6a056a077c4c1170102c61b38f4a814f0d8c443862b056d020600d8467064a05940518e31010102960228a1081031efc1c6407181ce029a036c09700e100ce1bb845e8037)))) (q (q (q (ReplayFast.packedGroup 6 0x196293852b15f5011e013834106da15540158f56804f032400580cf017e2ba2005c027019e011c1778391003602a4033802b0ae2002c776870b00ca01e42aa865f0f621c5c03e848b01ca02ac2be84f90a5613444f8407d808e033c03c865f0f621c5c0158067003602a41c882ef001615c4776870b00ca009c500850d141901e601580670036033c054804707220bbc00585711dda1c2c0328027141d019618781651b720944059400b804e011c0678067005601942aa865f0f621c5c2db800b0f6e27ea005c02b008e01942aa80cf05de0cfc04e8645072202fc00d80a9021e019c2b88eed0e1601e41c4817908ce05946dc8087064a002c125810880f33bb401580cf00ca1554023865f0f621c5c2db802713fe03bc4fc4065804e006c03380650f6e283a032c01b17423bb400d80cf021e01f40138047067e0bbc1c8802b0a4e10cc5d98a150aa201e42ed83671679009e00d80cf0056011c177833f1a061ea44228557004e217c345809d0c8a019c2f080cd072202fc2b8870d07220282013c01b019e02a404d80670056155c023833f05de0dac6c38d030f621c5c2f080d301ee17d41c8810f00ca053411885710e1a044c0728f1903ae13e409080a716ce1b3c44385cf017a19ac23c847d039a009a04dc02b019e155c02382ef067e340c3d488450bc203341c880bf0036019c2b8870d0136027442f86450d1602860878a9d1b72134c182409b8036011c01580cf0aae0bbc19f8d030f621c5c2db8ba4808f03245ae40279ce634440138d4300c6007c02381c080f3033c264848b003602a40878067005615c46c38eed04fa1c2c02a84ee80cf2b5c067811900f200e4015809b00ce265a04dc0c9019e046403c80390056026c08d80a10182214208dc37700561ef43a4864918e5026e00d8655023200ac2b88eed0e16328a03cc11b1386046c015803300ba273c03c812501360ddc08d801b00560514636884918fa249a033c0670f7901e6015803300ba046c4e781250136155408d802b00f203244f040798c9201e2092c02b0066046c440409b8136046e56b802b086e046600d8bbc8227006c5d841078036267a080c02b0066006c48c40f180362d9204dca13003707cc078809b003600ac2b88033034e055a04dc1f3005600cc04d81010316064c4394101805600cc04d801b1392062445c40f1805603c400cc033003103c604d8b0281df14ac01582ef020d03ae015815a813700ac067809b01e2265c29680ef101a30cc50580eb1751026e776809a81d704041e440ab8bda3d9420480ab140103967b284090155026e00d80cf0136064c5ae409b83e600ac06780eb08660d2c04d801b0ae2044c072811906d60d9c4a089d6823300ac05482ef08660d2c295854b021e0e6462687ab0c3e20e436085530cd6075c25f84250a3204644fe80fd115d04662b580f70bc2033425b86a10d4a1a742f18b2881cb14ac01580a9003615c45a689e312822c5c072833b0eae12fc26888390dca2d0a089c02b019e03ac219834b01e20bbc2a981130a5600ac054810f024a30d450184bf16e6340c3d588390dca2e5a089c02b1e19041e786812481e3006c5ae40eb839e033c00d8b63067e00ac2b885570bea03dc0838bae8157137c0558d5281b30dac078409b8136033c07580d905de00ac087826f003615c44a083050e1e36e204dc0cf0226026c4c741138056065a06cc02b086602a400d8975169a20345aa833901b22d0a075c0cf003600ac2b880eb1b2a26744068c33175e0d9c083c941167104160158ef302ad03b6015803281d7006c5b140cf8056057200dc2530035026e01581631751006e015801b013600e456b803302ae3bb402e82c10ad622f44e6802b15fa259429682b08137026c145801a8137006c015809b0152063c40687bd17d60b043a4856b0c49026e00d802b01362fac0ab409b829a00ac0198329005600cc440801b0056055c160856b006614b404d88b28037006c087805d1606033c00d80a91df6265a067c01b1776033c054802b031e38845d480eb01b3111c6f940cf819e00ac00d80a91df6066a067c01b01b202a477d80ce81b3006c01580a91df60362075cb9d06722dd206cc80d1339033e295802b101a065200dc257003503260158efb02ad006e015801b1221026e01582be80af0b8402b408f8136263a034c3ab0351015e19f8d7a8057023c0158057160600ac12c8068816b1acc3588bc080d300ac3798069016a291422689111df6118c1788997151e03ac296818f0b4a2cca05ac02b00d20d5c064826f0de61b5c7768c9b04a60e9c5998a451416265c12b8ad706ca050c0c283490ea6036454740698056291405a80cf166601a4488892f1df6265c296818f0b4a2562034c0cf16660b8c03440c984de0b7c0648307148a03ae01580cf06ae1bcc22689111df6118c2a48997151e0bd41a487bd012206743358738819f1bcc47881b70169032652280cf0de60324776802b05fe02d447b825306ae09bc12b87531416265c547814306922ccc1b88ad701b3097c0ce8c2d04de08140bf88e103a6187c70d40cf8056032405a88f71416061414540c980560bfc16f8a4500d22cca05ac08f175101a612f802b11e20e04379825704a62a3c1af8ad7068e282c0a180eb00d2243c2b58645095e20f434582b880d3023c5d7402b8ae2) (ReplayFast.packedGroup 6 0x1ff45478541173a113c7dd84bf09da2dd40198b8d0272059205fcb6f1221029602e80a5132e15043fe8a0b151e2f440c38eb30f523bb45dd80bf0ace0304379858881930f2c5ba40c197a21d5c41c85f510f62c0c13b8b8c817f2eec0dd8bbc812b2c0c04a8986814b01740528a25132d02960528391132e2e7418787c3166607cc5818bbd00621ae2052c05d0f9a131459983c90fca265c56b85410ffa3bb45478bbb079e081429880a5160502f63e6805c815b012c028813502722062054caa502062d5a04cc58b0fce161202bc5690d1100fe13080ad105500ae2b08272804f03540c3805704661ea42808ec0803302641004003866e000c14b400b804e00fc00580a900320b9c01540bb803200fc0c18026817304cc09b40b5987a3b0a059c4311ba100f61ae82f50cea19ac4328b5d06ba27cc36880b512220c044f584ed0c4e0e9c1df837d007a27ec5ca80b3174100f601e8655170e33845b8886f075639e201ec03d177902d65ce86d113e602d40a08533012602e45de8181012614cc1bc822d175102e650089f5141e156420286b3080102d636889f3016a28044938a0f19760df41bd81450a1e275205ac6d1177a15840a186b3016a2e344cb852f080a05bc0468400816b1c7c4c640b3959605dc59940b18abe31a2055c55d01ae3332005c00b174d02a60058b30814f02e4050c67d0905027e1858291051e01fc6a4409d812e25d404dc1871251025e0c6818113c502065b18187031a24aa03ecb8b01d101e62718565105901c61a190670c5d01a61c58604808b156422784c30796128201fc00b132900866a4827b1b6a11d46d785c70042043c08a8d47005200fc1e1806102ca01a404880451b5a0fb41f08db1074a36aa034c1a30b5607fc6d84045801625f42c580451b5a001432c86f31242159c410897f1b5610bc63140478306156c1b686b3028214e437b809a808b14f47d3401b80ba006c5b4801b175207cc2b389971606282c5dd818300f1006e5d4804500362ef429f8ca10fca1fa40088046803701143f287e900360d0405a806900e205040408b0b17822b7459d8ba5040a0b8412f879f00f9020600d80450fd201c4034808100621c1c5e680bb16462ce44808b28810315a43f48d1516122b8457c82a50f422bdc4258cdf0e421e8c57940718682267c4b3899d12da1bdc06f4045803601144cb808114162c0c5de81830d8a1acc2ae836b028214fc03886f30b12162c5998511097e13a42768383173a2dd404b844f0a66383c2308c8b07961d243a68b8d0cd63acc3f084a90fb60bd40ec8bd502e6127c21c842d07520c8c31880cd0d16377425d8f8f05b901c604e81830d8a1acc1b58141166601c45ce85331c1e1d24759884509522f5421c896280e3361c2748cdd00e2144404f409d83060dac71e8b8c8103282c00d8997177a060c1638ad6808b006c4cb809d00621c1c5058183008a13a40408ba31c1e3b7431c408183060202022c1831bda060c1b58045128902760a080b5139e34545848b0b06d615740c1853901372514759884517aa38044298963093210e436640698e0e161a00dcba9003601760058bb480372c0c02e801b132e01a45dd8bbd0fca15a43f48cdd06be2ccc5ce86f310ed01f63c68a3280d32eec5de8069049e2a3a03cccdd173a19bc7108c8b0de61c52034ca0b15ae060c2b38cdd00f21bcc2c58931097e13b40d58b8100d22db203cc1830ace337404040698aba164420283cb088601ec21f406787d22dd2032c53d084101760058bb51606006c547836d0daa1c1c5dd8031132e2ea429c805d1416060c7108e1d173a13a43c5853b1bda144417b80e080bb1b543f4824f0d522ccc56b86550faa323a00dca8f1606002c5da801b00ba13a44078bbc80bb2ef40058361176a1fb41b0853f0dfa3c2417a862d0b3a032c79b87b480370174032800b176a13a45058997030608bc00d843680cb2ea42ad836d173a282c4cb81831c1e1d247598175049e1b9a02ec00b176a14fc00887e9049e32845d4804787a21b5432a86a916ea2ccc56b87d50f4d00f65c68b751666124456b4039867e02c2019c53100d100c65dd8b5d0dee2ef2015c00b1485009e0058a0880371bcc2c5401996b6002e015800b0032064c0ae40198056002c00c818f02b900664cb80c90036009c3db8b53005603ac0548ef300622ba400c80eb004e03c401586650d722d2c1878b1480370324078802701da017400c8ab7003600ac0ab86550ae21af438584670642059401c834b0a560ddc3248c6d109220e4361861f01e60a84412813102f9009e0768db7001500664cb80c90a29002e01580191606019c1298b5d0016009c296802b06da30cc0ae400b8016265a013c0270056055c01980470a5a0d2401e81010f7a02443a686ef01e20bbc6198315050219ac00d8f191aae03f45d8403d805600cc00d84c91231009e015803d0aaa009c296857b10021d2c3de815c804f019c129802b006615c4013806700361c345504027805600cc013403d808e14b40158101007a1ef2023c00b020d009e434800b819e02a405f800b004e011c26484d115fe0394579404780f23bb400580cf017e0194023852b16090196082800b019e02fc52e40278016033c05f8a5b0192033c05f800b1dda04140858065004e00ac3f180798016033c05f801b160d)) (q (ReplayFast.packedGroup 6 0x195400280bf0ffa000c12a802d008601b4729805f1cd901b608e81171ac201b46bf405f808600b41278655000a02fc12a825701022dd402f8e6907c6182c73a405f872639d41ec83ed104239c4255817b0175010e016824f0caa02fc3fe800304aa010c042805f16ea0fa41ed80871cc60e4c72b4087823a045c04384891ad20e4c6b140879b0a0e4c6c0405f817e010c1278655005a000c02a87fd0d12085412a80850112021c7b4817b00bd022608f811d1cc235041fa85be810f35746748d170246007c20880631ace01cc1ff872d02a635a2042ce5d023a045c6b28d8300db021c01284890d120312021c02d049e195400280bf0006095412b8043010a01b45ba88210c16388a042c30919f602ea021c02d049e195405f825501022dd41f383e907b602141c9882100863a3c82184ab1ad204446c240858c1639fa040c02d00db01543fe800304aa095c184806d018211ec18b809680db095c12a800306160d64184881100be34cc5e4405f84ae02fc01dc7fd013900b6002824f0caa371410a80099bba33cc693801f0822018c039872d0f7604ec6f883930165001e1fa8820800b095c004800701320024003882d000a126c01d80030ffa031c1ac812f1f22022414c82df019e093c12a802d0b0a163460f853f011a162c37980bf04ae0c246d1805f16c6020406c839d0f561d2c036876f133901fe6d38b60800f0024003803b025e0024045847b0aca033c369824f1786159c28380bf0ffa000c12a82571f760d8415a81bf0b86354c1e3815506162a6c04e8e1f1b6500ee00480cf017e1ff40018255049e095c01d800706162a6c042856503f6026c03f80208137027404d4085846a0c2c13a80290b0a00142c6809f078202142ca804f03a9028628482ac813700841788b02810b025c0ee403b80760d64004808b08f6095c0038085053a0a6c79582631aa50216014808480770024014800304aa095c00383090076034c042c5c71b4219f42c68fba8077126c29d80050a2202847dd400987f6036c06780bf0ffa000c12a825700523f7c3a180e50a76196423b800906120c2c069822b04463cac2128f110a42030402087068013182c23b802900c2010c7ef800906b220ac01d80b9017635dc04d8db11b560f8c042403b80fe00840558a2c804336b46d584311a390026305802900c2010c13a8a9b0012038403f8dad1b6236ac6ce80211ada0f8c01d876481c3182c07040e5800600a43a1825500c23f7c06780bf0ffa093c12b848f1f120f047018c1f0b7a05a405a84f30e0e368c184829d013e038605d81dc81bf0e1c5f88dc31989036e12a869881a70d6418d40cf8ad2095412b882f03e61a6404c40cd8122265a020c30900820c2a065c7cb029e05ea061c3871d91001e29e8257000d02fe0018910813f031c04f4097922201de03b80968177282c0c38b5c812f025c4b940b985e60bac58b40ad9ca2396c2088d0881371f1c6b6408f8d5202ac1848f6901360a3c6af8d49031a023a055c2f305d2289a04dc309052d01de488818d013501b65c18c951315017e02f806d169a278c4ba8b55030202aa036c9e306ea2ae202fc3fd068a0e5c3d5874b132e063464b404581722d72003c5b51f75000e025805100b60174001853f06c2001c2748cdd011616d4288847b00ee02dc3eb400780ba000c29f8b1d1066095c003801b00d9001e02e80030a7e02b4022805b1066014400380bb0272017a05dc00700ba000c29f80ad06c22da402d80510096095412782570132022c288851708f6194460a8c1b1d86039c14b838f01e9001e02e813d000e022c23d40ad815a3e9a036c25716b9017e1b08257041212f41e2841b195a2d7405c807c8007017c02e805b1066014412a82570006182c383858b09ca04f409c813509d202d41e080c108f602ec1ac806c81771a1405f80ba8183142c39440bf8036372205dce8d1d32019c73d40b58a7a24c441285131045022e2858730805f0f5458e401d803a231a005c1d503b9000e12b8b5d04ae01740018fbb026a04e409e8b1d04aa016c305800b0ace33740f9805f10660144127801b06b208241e2806d02961efc020802f10422dd405a8b8d0886193c0458e9a816b108c0d88e9b08e605c41cd87a91d661644562407d83622e32017c41b005e0a72036c0510096194460a80b48007095402d860b00ba002c2b381f31066014412b850b0a7a160c23d806d104201f40018b75004602e6505808b8306265a001c25700062d8a03ec01b16b901b6284806d01d21d7c28583d500fa1bc202fc05d04ae1bcc022800b0061011602e858b09d204d409c853f06c2162478482f50a22144c31982251e4619440458ec304d61a1a005c58b026a04e427280bf0ace1624284850b1e461944045832b04ce09ac3028981094d001e028804b182a02e409e85090a22161402e40038ca20acc028804b182a095402d8c1b1216095c35e800305fa04cc05c813d103214247dd865b0015000e0618b8d0a6a1944159814900a2012c60a825500b6306c485824f04ae0d6435e86b10006082414d82971a6e3af420d8f2b000e04d4045815508b61a02003c1b1028204fc20a800701ce02ec1c78b750ace337402f8183162a2d4c5a580db089e1584202905b008902fe2b3832d040e082c6f4860480672eec02e8391132e244405f8be71606) (ReplayFast.packedGroup 6 0x1ac43118535177a23944718405132e14ec03e8141010e2e740428779190212a45d4403580022a3a015c6f3006a0264015403f8a7e025201ec53f072200f4301402b80462e3402e826900022a3c505803f175210146408085005500d602e89f300ba1bcc2c584e909ca13b425f8023171a09a40008a8f14162ea45ce82050082113c01a8091166500d64f58083177601dc581402380ba09a412980010a7a00d477d8097163a026c3798bcd177a282c1bb86b302862a3c4cb8ba91c3e05dc03d8205069a2ccc304837b05fe0974011409b80ba00d45de809904d240dc134800101622a3a04cc9f300b9025e02e89f31df6017401a82690002025c3798099040a282c37984a51779026644f89b5152625340c08436812f017401a853d04d2000404ac865151e2ea45de803f941600fc48840918faa3322047cb1501aa2782044c567105901f63118535010e1c4c03e403f81ae08141aa88ab050d007600e812a80330d7435a853d007e006406e842105421b1c060406984a62d74000802d07062a3c047808900d22ef2044ca0d13320dac044408f80022a3c1b6802d1416265c044c1831c79021e1a6822080fb01bc31184188093016c3054037806e373c6f1807d1b8100de0248037010e36ea024cdcd010236fa014c029078214ec024402f8aca02843af802e810f0fac5ba408588862dd2040c3df16e901f61ee8b7480ef14bc0d4402b8ac200aa017c4e5005d006617e801880eb05340d7403f85fa00fa00dc391003501ce2a280a680e33cf4057406989260172031c36f0b1d00ae1bb8440804b15043e480250ec5007e000825a803b133c5ba400996ba00245dd8345030e0ba41b882c280132d740c3816b003a00ac5de8c710eba213c03186f30012007c3ea4063830e31c43ac872106062e740d2801f175100ae00e835d16ba061c174805d0fda009e56b800101f22a3a00ecb5d030e2c0c19f8063003a2ef4015802715ad00ae02e80690d1600aa00ecb0316ba061c17483f1003a2ea2031c05d0de61bf4039401f80ba14fc432805d0de61bf400f8bbc803b0354151810f02d601741378063060a2d7419f8187041a3f3400e8071132e1e0c62186f300e722245de4071821e3bb47b480051a910186635829704023c3c086401380a6013400b400f801e004c030406d831a2d7201dc03b14890196581806385de2d7202fc41310e901560668b02809f063400e4043815a34142078d0680830eac5ba40358ace1c04498402d8fca0172011c07b050e2bbc3c4868b0eba0712010cb03177619bc5ce401f8ac607e200ec10f029a0244678400b977a1f545994009977a214c50540059606024404a4003831a01c2000c05d04aa0004001801d04ae093c3fe80bf0c16159c3448b5d1416265c5ce8ad70c7a32e2001c2550002182c00e8257049e1ff405f800900fe051401a8a4510de0bcc0014001849e00240008e1e800717a41a18996800309545228021009e2da412b824f04aa000c3fe80bf000a002400f802d00fa0894115800101c6010400540218ace095c127825500061ff405f80050012007c322806d0042008c01dc2f316b90086036802d16d2095c127825500061ff405f80050012007c5a082f3004100b62b38257049e09543fe80bf000a002400f8645046e0a84040863501863002010cb8d0362089400080e3008241240104023805a1adc185830904c2368c1c3845710421bc416280230d46010407a84f3181608942e6402d9b5a36c41f48da8803b15a40bd81f304ae15a404c8f9704ae15a40f98099049e002403f825500061ff405f8005003e007442a860b1fae032c67d83090156108a00ec2570ad207cc127800900fe051c12a80030ffa02fc00f8689006a00ec02a802d1f6e1f2c112822b06560cc41c2801d08da023a01dc1f304ae15a41ff8098805b0014150807c803f02744cb818d03e601fa004c02d001202fc3fe800304ae07cc03b4009805a001412a824f00be0024021806d00ca007c336803a803f2da412a824f042a307c7c2808501a237bc2078cef003e01d43dd872d00e6018c69240659b8a370460f8f8480870f640218dc50c1a3702021c3d907b600ec60f87370746373a01dcdf107263742004c02d00be085401d80090bf20fa40328042810b06640404043849e307c5b4800504aa06640218a35171a0206002800304aa095c1508f7b044a08ac02081dc80cb0194036c255148901961278c1f16d200140218b69049e17f460f85670d121a042fc86b70ffa000c12a82570332015403281dd06160c241ac80d3070e3da406280df04161cea032c00504560a845c6403b805a017c5b48567000a000c12a824f04ae30c46e28c1f0bfa00ec34486811b8e066467580431a3e367c03281df03c236346d48223008101962d3800504aa08540d08d8d04560a8451c403b96d20014032824f183e07cc0218d1f00760a8469f84311b7501961f183a31b75017e0028dbd005a001412a824f1bba307c5b4806507b2017c7c28dd880cb093c60f825500ca1ddc6ec406580be0f7c1d18dca80bf093c60f821519da007c021816d0f761cb403980631a41010e20580d1036100ee55f807b13d100b6002802d0a2601945c680bf005a15a401d8043049e19546ee841119e500ee12b803a808700b42b4824f0caa00143fe800304ae025c6e2402d849e))) (q (q (ReplayFast.packedGroup 5 0x2c74009801b0016000400b8251132e2ef45058a8f0306011c3628bbb00322cca00bc0350026002c0008997177a2b5c50585d3151d004e02e8011122213a4276800700463bb43838e3101690046488800700220174044858b0142004c02e808b0a7a016c02882cc8027008c03987068023001c02d805d0a7a2c741978012800f244401c80070021004e00d80348023008c00f805d0116028402480170016008c1f7805b0096004c0088028802f0174028804b0db600b40458017064a3c8a003c9110072017409c87c909ca008c27484ed05ae002c3058007008a00aa01cc059122100de0058a0a805f2ccc0108039160500b605187c880530f44022803680270b5c05b80288023008c00f805d09ca022c02d805107de03a4017400b80ba004c32c800b0022244401e8b8d0a6e004c67d8023005a07cc0388141000200fc5b08a73156e2d2c58a834d00de0814049816100c61d2201fc18d051100d60118b5c802701743e6805d105e002c0088911171a00f40a680230002269401a80130bbe2c0c0328055009e339c0378a72806b008c01681fd003d004e011802d003e01742b481f7009a04b47db80608023008c0168059003d00360c682f30039002e0f9805d0ad220b400584e5122224c43798659017a00f401a834d005a008c038800d031a0e6c3d5874b0c5e2b2c6618ba0801b00b401f805d0ad2002c32a882d09ca00f40a6802300fe004a005c0bd00ba00b4020804316d21aa4005800d122200441e88ba90caa387c0648e82801b02f402e804316d21aa4005800d004601b401e404380ba15a4498802303e61c1a020c0bd007a00d41a6805d0ad224c4379853d0046015c650891116ba06341e4839b0f561d2c3178b9c807f00b4011801e807b07cc4cb805d0d92008c7768706802b02b402f8042802701742b4802303fa07dc029882f1f6e3ae419583850026005432c8f69052e01d41fb8d5c8027014c00980ff18d602a435483f71ccd00ae015803d1b8217546e7403d80ce35cc6dd402b9b9636f40408dd88047000402e803f00462a44368803c804700fc011805d04d20964020803d0132283402e8269007e09640118041007a2efc102802b094900f6011805d04d2000438189f3007a162a020c70100ed00fe0158023171a09a402e8035040a188c43d883f0efa021c38f8996805700ac02e86f30b16008c1348259000200d40208077177e27cc01ec03d09d200fa03bcb8d0da23d4447288e3148e19144cc85250a7601bc1a6807702c21d243a787810efa20f410e8b35033a020c58140778da22e7c47289990252024c5788910808309a401a820500561bcc0118b8d00ba) (ReplayFast.packedGroup 4 0x8c00d400580ba1374003810f0016008c04e80c7000a00640fe8d488033001c08780230616352200ac01100ba13742718007021e008c000801500322e3431f86bd003a1bcc0fe800f01f60c24034801e803b017400080190c7e14fc432401b80260c2a00ccb8d0032005402e84dd09c6001c005802303fa003c04e81b08033017427184dd05ad005602e84dd09c60b5c02e84e3002a36b46d480670baa36c41c98daa802b001c005802300022e3400a809d1dda18fa009c1db0025003e003810f00ba003c0124003947624ec00189aa802f29cc5a5897300760d3400e4013806a01ac01b8007030e0044013400386d6000a008c00700460044128803a8023001c01a800b0022002c5058013006a001c174800900022ccc5d48a8f15ae06dc1638bbc802700d400580070002004450586f3151e08e456b4011830e282a004c00b1416001c011800100ba00245ae8a8f1666061c0528bd106821d5c75985e90e961ea401d80650c5e3a041288b9d0de62b5c18180310ace08f435d40078016008c000805d000e14f4008891109d2004c2b38b690b121bcc00b8b5d14162a3c5ce8bbb02860dac019855d089e1ac42988183128a1b3440d84030c3e109200bc05d000e244429e8b1d1751004e02e8911000e14f458e8ba9122200d402e80070a7a)) (q (ReplayFast.packedGroup 2 0x1e400980070016008c04e801100050016008805d002a001413b84e309ba004c003800b00460274001c001002e000c7708997001a2e72002c05d09c61374002800f00ba001400a84dd000e043c01181650032159429e85890de60234776870700421a14005805303d63ebc16c8d7d005e023a00cc007021e) (ReplayFast.packedGroup 1 0x40048ba88003017432c8001000a01742b285fe8003008c5ae8003171a001c0058023013a00440008a8f132e1164505400380ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27138 : (runProg 6 (evenMask 217) (s27138,get4 s27138 0) p27138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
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
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h39 h56 h60 h68 h72 h80 h88 h103 h120 h124
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u72 (R u68 Z385 68) 72) 88)
  have u70 := (R u88 (R u72 (R u68 Z391 68) 72) 88)
  have u104 := (R u88 (R u72 (R u68 Z398 68) 72) 88)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4709 u56 56) u60 60) u120 120) u124 124)
  have u81 := (R (R (R (R Z4710 u56 56) u60 60) u120 120) u124 124)
  have u33 := (R (R (R (R Z4711 u56 56) u60 60) u120 120) u124 124)
  have u97 := (R (R (R (R Z4712 u56 56) u60 60) u120 120) u124 124)
  have good : Claims4 f s27138 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u68 Z1035 68),(R (R Z5299 u56 56) u120 120),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R Z1865 u104 104),(R Z6174 u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2652 u60 60),Z7492,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4934 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1330,(R (R Z5490 u56 56) u120 120),Z1330,Z1330⟩,⟨Z2184,Z6496,Z2184,Z2184⟩,⟨(R Z2993 u124 124),Z7789,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z557,Z5042,Z557,Z557⟩,⟨Z1451,Z5642,Z1451,Z1451⟩,⟨(R u45 Z2304 45),(R Z6953 u70 70),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3300⟩,⟨⟨Z778,Z5160,Z778,Z778⟩,⟨(R u93 Z1583 93),(R (R Z5799 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2461,Z7366,Z2461,Z2461⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1119 u24 24),Z5345,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6264 u104 104),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2743,Z7533,Z2743,Z2743⟩⟩,⟨⟨Z485,(R (R Z4963 u60 60) u124 124),Z485,Z485⟩,⟨Z1359,Z5519,Z1359,Z1359⟩,⟨Z2211,Z6548,Z2211,Z2211⟩,⟨Z3042,Z7851,Z3042,Z3042⟩⟩,⟨⟨Z581,Z5063,Z581,Z581⟩,⟨(R u93 Z1484 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),(R (R (R Z7074 u71 71) u80 80) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3333⟩,⟨⟨(R Z906 u17 17),Z5192,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u88 Z1637 88),(R (R Z5849 u56 56) u120 120),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7415 u80 80) u104 104),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3878,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u88 Z1178 88),Z5407,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u39 Z2001 39),(R Z6334 u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2785,Z7559,Z2785,Z2785⟩⟩,⟨⟨Z505,Z4989,Z505,Z505⟩,⟨Z1394,(R (R Z5547 u56 56) u120 120),Z1394,Z1394⟩,⟨Z2243,(R Z6612 u104 104),Z2243,Z2243⟩,Z3181⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5089,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),(R (R Z5713 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),(R Z7124 u71 71),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3427⟩,⟨⟨(R Z962 u17 17),(R (R Z5231 u56 56) u120 120),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1760 u97 97),(R (R Z5872 u60 60) u124 124),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2553 113),(R Z7447 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z191 68),Z4912,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨(R u93 Z1281 93),Z5441,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2150,(R Z6372 u104 104),Z2150,Z2150⟩,⟨(R u113 Z2921 113),Z7714,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z536,Z5014,Z536,Z536⟩,⟨Z1414,(R (R Z5595 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2272,Z6692,Z2272,Z2272⟩,Z3237⟩,⟨⟨Z696,Z5114,Z696,Z696⟩,⟨(R u93 Z1535 93),(R (R Z5749 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7253,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3471⟩,⟨⟨Z998,(R (R Z5264 u56 56) u120 120),Z998,Z998⟩,⟨Z1823,(R (R Z6109 u71 71) u80 80),Z1823,Z1823⟩,⟨(R u49 Z2591 49),(R (R Z7467 u80 80) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3764,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u93 Z1076 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),Z6196,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2678 u124 124),Z7497,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4941,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1342,(R (R Z5495 u56 56) u120 120),Z1342,Z1342⟩,⟨Z2188,Z6506,Z2188,Z2188⟩,⟨(R Z2998 u124 124),(R Z7810 u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z562,Z5046,Z562,Z562⟩,⟨(R Z1464 u124 124),(R (R Z5650 u60 60) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2314 109),(R Z6987 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3313 u124 124)⟩,⟨⟨Z784,(R (R Z5175 u60 60) u124 124),Z784,Z784⟩,⟨(R u93 Z1593 93),(R (R Z5804 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7398 u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3542⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3852,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u88 Z1132 88),Z5362,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R (R Z1976 u70 70) u104 104),Z6278,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2759,Z7537,Z2759,Z2759⟩⟩,⟨⟨Z491,Z4967,Z491,Z491⟩,⟨Z1369,Z5526,Z1369,Z1369⟩,⟨Z2223,Z6560,Z2223,Z2223⟩,(R Z3048 u124 124)⟩,⟨⟨(R Z590 u4 4),(R (R Z5070 u60 60) u124 124),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u93 Z1488 93),(R (R Z5690 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),(R (R Z7080 u71 71) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3372⟩,⟨⟨Z926,Z5201,Z926,Z926⟩,⟨Z1712,(R (R (R (R Z5857 u56 56) u60 60) u120 120) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2525 49),(R Z7434 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1187,(R (R Z5414 u56 56) u120 120),Z1187,Z1187⟩,⟨Z2041,(R Z6346 u80 80),Z2041,Z2041⟩,⟨(R u39 Z2807 39),Z7625,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z509,Z4993,Z509,Z509⟩,⟨Z1401,Z5566,Z1401,Z1401⟩,⟨Z2249,Z6630,Z2249,Z2249⟩,Z3202⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5096,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),Z5732,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2363 109),(R Z7191 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3451⟩,⟨⟨Z979,Z5236,Z979,Z979⟩,⟨Z1765,(R Z6046 u70 70),Z1765,Z1765⟩,⟨(R u113 Z2557 113),(R Z7451 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3649⟩⟩,⟨⟨⟨Z255,(R (R Z4918 u60 60) u124 124),Z255,Z255⟩,⟨(R u93 Z1293 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,Z6406,Z2156,Z2156⟩,⟨Z2942,Z7737,Z2942,Z2942⟩⟩,⟨⟨Z542,Z5022,Z542,Z542⟩,⟨Z1419,(R (R Z5604 u56 56) u120 120),Z1419,Z1419⟩,⟨Z2281,(R Z6913 u70 70),Z2281,Z2281⟩,Z3258⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z5127,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u29 Z1555 29),Z5756,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2412 109),Z7279,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3491⟩,⟨⟨(R u88 Z1020 88),Z5268,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1830,(R Z6115 u71 71),Z1830,Z1830⟩,⟨(R u113 Z2605 113),(R Z7471 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1088 93),(R (R Z5310 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1937,Z6208,Z1937,Z1937⟩,⟨(R u49 Z2682 49),Z7518,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z471,Z4952,Z471,Z471⟩,⟨Z1348,(R (R Z5504 u56 56) u120 120),Z1348,Z1348⟩,⟨Z2197,Z6520,Z2197,Z2197⟩,⟨Z3018,Z7825,Z3018,Z3018⟩⟩,⟨⟨Z566,(R (R (R (R Z5051 u56 56) u60 60) u120 120) u124 124),Z566,Z566⟩,⟨(R u29 Z1470 29),Z5656,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),(R Z7021 u70 70),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3317⟩,⟨⟨Z793,Z5181,Z793,Z793⟩,⟨Z1606,(R (R Z5814 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u49 Z2496 49),(R (R Z7403 u80 80) u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3566⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨Z1148,Z5376,Z1148,Z1148⟩,⟨(R u39 Z1984 39),(R Z6310 u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2777,(R Z7542 u104 104),Z2777,Z2777⟩⟩,⟨⟨Z497,(R (R Z4975 u56 56) u120 120),Z497,Z497⟩,⟨Z1376,Z5531,Z1376,Z1376⟩,⟨Z2235,Z6578,Z2235,Z2235⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z595,Z5075,Z595,Z595⟩,⟨(R u93 Z1492 93),(R (R Z5698 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2335 45),(R Z7085 u71 71),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3382⟩,⟨⟨(R Z933 u81 81),Z5208,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1733 u33 33),(R (R Z5861 u60 60) u124 124),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2529 49),(R Z7438 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z3886,(R u72 (R u68 Z178 68) 72),(R u72 (R u68 Z178 68) 72)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z5424,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u109 Z2110 109),Z6362,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2835 u120 120),Z7692,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z516,Z5001,Z516,Z516⟩,⟨Z1406,(R (R Z5573 u56 56) u120 120),Z1406,Z1406⟩,⟨Z2260,Z6644,Z2260,Z2260⟩,Z3208⟩,⟨⟨Z685,Z5102,Z685,Z685⟩,⟨(R u29 Z1510 29),Z5737,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2383 45),Z7206,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3456⟩,⟨⟨(R Z983 u81 81),Z5248,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6070 u70 70) u104 104),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2576 49),(R Z7457 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3680⟩⟩,⟨⟨⟨(R Z269 u8 8),Z4923,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1310,Z5457,Z1310,Z1310⟩,⟨Z2161,(R Z6418 u104 104),Z2161,Z2161⟩,⟨(R Z2970 u60 60),Z7750,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z546,(R (R Z5026 u60 60) u124 124),Z546,Z546⟩,⟨Z1427,Z5612,Z1427,Z1427⟩,⟨(R Z2291 u124 124),(R (R Z6941 u70 70) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3263⟩,⟨⟨Z745,Z5142,Z745,Z745⟩,⟨(R u29 Z1565 29),(R (R Z5775 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,(R Z7305 u80 80),Z2435,Z2435⟩,Z3501⟩,⟨⟨Z1024,Z5275,Z1024,Z1024⟩,⟨(R u68 Z1848 68),(R Z6134 u71 71),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2615 113),(R Z7475 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨Z35,Z3799,Z35,Z35⟩,⟨Z1105,(R (R Z5323 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1948,Z6242,Z1948,Z1948⟩,⟨(R u113 Z2719 113),Z7525,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z480,Z4957,Z480,Z480⟩,⟨Z1355,Z5508,Z1355,Z1355⟩,⟨Z2205,(R Z6540 u104 104),Z2205,Z2205⟩,⟨(R Z3023 u60 60),Z7841,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z572,(R (R Z5055 u60 60) u124 124),Z572,Z572⟩,⟨(R u29 Z1475 29),Z5661,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2322 109),(R Z7054 u71 71),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3323⟩,⟨⟨(R Z802 u8 8),(R (R Z5188 u56 56) u120 120),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1629,Z5841,Z1629,Z1629⟩,⟨(R u113 Z2508 113),(R Z7409 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1169 u24 24),(R (R Z5387 u60 60) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u39 Z1993 39),(R (R Z6320 u80 80) u104 104),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R Z2781 u120 120),Z7546,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z501,Z4980,Z501,Z501⟩,⟨Z1382,(R (R Z5539 u60 60) u124 124),Z1382,Z1382⟩,⟨Z2239,Z6588,Z2239,Z2239⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u68 Z606 68),Z5082,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u93 Z1497 93),(R (R Z5705 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2339 45),(R Z7089 u71 71),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3417⟩,⟨⟨Z953,Z5220,Z953,Z953⟩,⟨Z1749,(R (R Z5865 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u113 Z2549 113),(R Z7443 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),Z4907,(R u72 (R u68 Z184 68) 72),(R u72 (R u68 Z184 68) 72)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z5430,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u109 Z2122 109),Z6368,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2839 u103 103),(R Z7706 u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z522,Z5006,Z522,Z522⟩,⟨Z1410,(R (R Z5582 u56 56) u120 120),Z1410,Z1410⟩,⟨(R Z2267 u60 60),Z6660,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3232⟩,⟨⟨Z692,Z5106,Z692,Z692⟩,⟨(R u93 Z1531 93),(R (R Z5743 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7210,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3463⟩,⟨⟨(R Z988 u81 81),Z5257,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1818,(R Z6084 u70 70),Z1818,Z1818⟩,⟨(R u49 Z2586 49),(R (R Z7462 u80 80) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u39 Z315 39),Z4928,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1323,Z5463,Z1323,Z1323⟩,⟨Z2178,Z6426,Z2178,Z2178⟩,⟨Z2989,Z7764,Z2989,Z2989⟩⟩,⟨⟨Z551,(R (R Z5038 u56 56) u120 120),Z551,Z551⟩,⟨Z1440,(R (R Z5635 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u45 Z2297 45),(R Z6946 u70 70),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3274⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z5147,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u29 Z1569 29),(R (R Z5785 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2457,Z7314,Z2457,Z2457⟩,Z3527⟩,⟨⟨(R u68 Z1029 68),Z5292,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1858,(R Z6146 u71 71),Z1858,Z1858⟩,⟨Z2628,(R Z7482 u80 80),Z2628,Z2628⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1042,(R (R Z5300 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1871,Z6178,Z1871,Z1871⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z7493 u104 104),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z414 1),Z4937,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1333,(R (R Z5491 u60 60) u124 124),Z1333,Z1333⟩,⟨Z2185,Z6498,Z2185,Z2185⟩,⟨(R Z2994 u124 124),Z7792,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z559,(R (R Z5043 u56 56) u120 120),Z559,Z559⟩,⟨Z1460,(R (R (R (R Z5647 u56 56) u60 60) u120 120) u124 124),Z1460,Z1460⟩,⟨(R u45 Z2308 45),(R Z6955 u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3306⟩,⟨⟨Z780,(R (R Z5162 u60 60) u124 124),Z780,Z780⟩,⟨(R u93 Z1590 93),Z5800,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2473,(R Z7373 u104 104),Z2473,Z2473⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1122 88),(R (R Z5349 u60 60) u124 124),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R (R Z1973 u70 70) u104 104),Z6266,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2754,Z7534,Z2754,Z2754⟩⟩,⟨⟨Z486,Z4964,Z486,Z486⟩,⟨Z1360,Z5520,Z1360,Z1360⟩,⟨Z2212,Z6552,Z2212,Z2212⟩,Z3043⟩,⟨⟨Z584,Z5066,Z584,Z584⟩,⟨(R u93 Z1485 93),(R (R Z5677 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),(R (R Z7075 u71 71) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3335⟩,⟨⟨(R Z907 u17 17),Z5194,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u88 Z1643 88),(R (R Z5850 u60 60) u124 124),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2522,(R Z7417 u80 80),Z2522,Z2522⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3879,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u88 Z1179 88),(R (R Z5409 u60 60) u124 124),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u39 Z2031 39),(R Z6336 u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2786 u120 120),Z7562,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z506,Z4990,Z506,Z506⟩,⟨Z1395,(R (R Z5555 u56 56) u120 120),Z1395,Z1395⟩,⟨Z2244,(R Z6616 u104 104),Z2244,Z2244⟩,Z3182⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5090,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),(R (R Z5714 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2360 109),(R Z7157 u71 71),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3430⟩,⟨⟨Z967,(R (R Z5232 u60 60) u124 124),Z967,Z967⟩,⟨(R Z1761 u97 97),(R (R Z6032 u70 70) u71 71),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2554 113),(R Z7448 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4915,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),Z5442,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2151,Z6374,Z2151,Z2151⟩,⟨(R u113 Z2928 113),Z7719,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z537,Z5016,Z537,Z537⟩,⟨Z1415,Z5597,Z1415,Z1415⟩,⟨Z2273,Z6709,Z2273,Z2273⟩,Z3242⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z5117,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨(R u93 Z1536 93),(R (R Z5750 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2398 45),Z7261,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3472⟩,⟨⟨Z1004,(R (R Z5265 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1824,(R (R Z6110 u71 71) u80 80),Z1824,Z1824⟩,⟨(R u113 Z2602 113),(R Z7468 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),(R (R (R (R Z5307 u56 56) u60 60) u120 120) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,Z6198,Z1924,Z1924⟩,⟨(R (R Z2679 u120 120) u124 124),Z7513,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z455,Z4942,Z455,Z455⟩,⟨Z1345,(R (R Z5496 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2189,Z6508,Z2189,Z2189⟩,⟨Z2999,(R Z7814 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z563,(R (R Z5047 u56 56) u120 120),Z563,Z563⟩,⟨(R Z1465 u124 124),(R (R Z5651 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2315 109),(R Z6994 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3314 u120 120)⟩,⟨⟨Z787,Z5176,Z787,Z787⟩,⟨(R u93 Z1594 93),(R (R Z5808 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7400 u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1134 88),(R (R Z5369 u56 56) u120 120),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u39 Z1978 39),(R Z6294 u80 80),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2768,(R Z7539 u104 104),Z2768,Z2768⟩⟩,⟨⟨Z492,Z4969,Z492,Z492⟩,⟨Z1370,(R (R Z5528 u56 56) u120 120),Z1370,Z1370⟩,⟨Z2224,(R Z6570 u104 104),Z2224,Z2224⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z591 u4 4),Z5071,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u93 Z1489 93),(R (R Z5694 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),(R (R Z7081 u71 71) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3373⟩,⟨⟨(R Z930 u81 81),(R (R Z5204 u56 56) u120 120),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1723,(R (R Z5858 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u49 Z2526 49),(R Z7435 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z3883,(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨(R Z1200 u71 71),(R (R Z5416 u60 60) u124 124),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z6348 u80 80),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2828,Z7628,Z2828,Z2828⟩⟩,⟨⟨Z511,(R (R Z4998 u56 56) u120 120),Z511,Z511⟩,⟨Z1402,(R (R Z5568 u56 56) u120 120),Z1402,Z1402⟩,⟨Z2253,Z6632,Z2253,Z2253⟩,Z3205⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5098 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),(R (R Z5734 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2364 109),(R Z7195 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3452⟩,⟨⟨Z980,Z5241,Z980,Z980⟩,⟨(R u39 Z1770 39),(R Z6050 u70 70),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2558 113),(R (R Z7453 u80 80) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3672⟩⟩,⟨⟨⟨Z256,Z4919,Z256,Z256⟩,⟨(R u93 Z1299 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2157,Z6410,Z2157,Z2157⟩,⟨Z2946,(R Z7741 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z543,Z5023,Z543,Z543⟩,⟨Z1421,(R (R Z5605 u60 60) u124 124),Z1421,Z1421⟩,⟨Z2283,(R (R Z6936 u70 70) u80 80),Z2283,Z2283⟩,Z3259⟩,⟨⟨Z724,Z5132,Z724,Z724⟩,⟨(R u29 Z1556 29),Z5769,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2420 109),Z7285,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3495⟩,⟨⟨(R u88 (R u68 Z1021 68) 88),Z5271,(R u88 (R u68 Z1021 68) 88),(R u88 (R u68 Z1021 68) 88)⟩,⟨Z1832,(R Z6126 u71 71),Z1832,Z1832⟩,⟨(R u113 Z2612 113),(R Z7472 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1091 u81 81),(R (R Z5311 u60 60) u124 124),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1940,Z6210,Z1940,Z1940⟩,⟨(R u113 Z2708 113),Z7522,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z472,Z4953,Z472,Z472⟩,⟨Z1349,(R (R Z5505 u56 56) u120 120),Z1349,Z1349⟩,⟨Z2198,Z6534,Z2198,Z2198⟩,⟨(R Z3020 u60 60),Z7829,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z568,(R (R Z5052 u56 56) u120 120),Z568,Z568⟩,⟨(R u29 Z1472 29),Z5657,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2319 109),(R Z7029 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3318⟩,⟨⟨Z796,Z5182,Z796,Z796⟩,⟨Z1612,(R (R Z5815 u60 60) u124 124),Z1612,Z1612⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7404 u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3866,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1160,Z5377,Z1160,Z1160⟩,⟨(R u39 Z1986 39),(R Z6312 u80 80),(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨Z2778,(R Z7543 u104 104),Z2778,Z2778⟩⟩,⟨⟨Z498,(R (R Z4976 u60 60) u124 124),Z498,Z498⟩,⟨Z1377,Z5535,Z1377,Z1377⟩,⟨Z2236,Z6580,Z2236,Z2236⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u68 Z599 68),Z5077,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u93 Z1493 93),(R (R (R (R Z5702 u56 56) u60 60) u120 120) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),(R Z7086 u71 71),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3384⟩,⟨⟨Z936,Z5210,Z936,Z936⟩,⟨(R Z1734 u33 33),Z5862,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2530 49),(R Z7440 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u72 (R u68 Z179 68) 72),Z4904,(R u72 (R u68 Z179 68) 72),(R u72 (R u68 Z179 68) 72)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R (R Z5427 u56 56) u120 120),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u109 Z2115 109),Z6365,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7693,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z517,Z5002,Z517,Z517⟩,⟨Z1407,(R (R Z5574 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2264,Z6649,Z2264,Z2264⟩,Z3209⟩,⟨⟨Z686,Z5103,Z686,Z686⟩,⟨(R u93 Z1527 93),(R (R Z5739 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7207 u104 104),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3458⟩,⟨⟨(R Z984 u81 81),Z5252,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z6072 u70 70) u104 104),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2577 49),(R Z7459 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3684⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4924,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1316,(R (R Z5460 u56 56) u120 120),Z1316,Z1316⟩,⟨Z2162,(R Z6420 u104 104),Z2162,Z2162⟩,⟨Z2978,Z7753,Z2978,Z2978⟩⟩,⟨⟨Z547,Z5027,Z547,Z547⟩,⟨Z1430,(R (R Z5614 u60 60) u124 124),Z1430,Z1430⟩,⟨(R Z2292 u124 124),(R (R Z6942 u70 70) u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3264⟩,⟨⟨Z747,(R (R Z5144 u56 56) u120 120),Z747,Z747⟩,⟨(R u29 Z1566 29),(R (R Z5776 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2453,Z7310,Z2453,Z2453⟩,Z3503⟩,⟨⟨(R u68 Z1025 68),Z5280,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1852,(R Z6136 u71 71),Z1852,Z1852⟩,⟨(R u113 Z2616 113),(R Z7477 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3800,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,(R (R Z5324 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1956,Z6254,Z1956,Z1956⟩,⟨(R u113 Z2720 113),Z7527,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z481,Z4959,Z481,Z481⟩,⟨Z1356,Z5509,Z1356,Z1356⟩,⟨Z2207,Z6542,Z2207,Z2207⟩,⟨(R Z3024 u60 60),Z7844,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z575,Z5056,Z575,Z575⟩,⟨(R u29 Z1476 29),Z5662,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2323 109),(R (R Z7068 u71 71) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3324⟩,⟨⟨Z883,(R (R Z5189 u56 56) u120 120),Z883,Z883⟩,⟨(R Z1630 u24 24),Z5842,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2511 113),(R Z7410 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1170 u24 24),(R (R Z5399 u56 56) u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z1996 39),(R Z6322 u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2782 u120 120),Z7548,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z502,Z4981,Z502,Z502⟩,⟨Z1383,Z5540,Z1383,Z1383⟩,⟨Z2240,(R Z6604 u104 104),Z2240,Z2240⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z607,(R (R Z5084 u56 56) u120 120),Z607,Z607⟩,⟨(R u93 Z1498 93),(R (R Z5706 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2356 109),(R Z7091 u71 71),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3420⟩,⟨⟨Z954,Z5221,Z954,Z954⟩,⟨Z1755,(R (R (R (R Z5869 u56 56) u60 60) u120 120) u124 124),Z1755,Z1755⟩,⟨(R u113 Z2550 113),(R Z7444 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z4909,(R u72 (R u68 Z185 68) 72),(R u72 (R u68 Z185 68) 72)⟩,⟨(R (R u88 Z1249 88) u120 120),Z5432,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R u109 Z2128 109),(R Z6369 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2895 49),(R Z7707 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z531,(R (R Z5008 u56 56) u120 120),Z531,Z531⟩,⟨Z1411,(R (R Z5584 u60 60) u124 124),Z1411,Z1411⟩,⟨(R Z2268 u60 60),Z6664,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3233⟩,⟨⟨Z693,Z5109,Z693,Z693⟩,⟨(R u93 Z1532 93),(R (R Z5744 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2394 45),Z7211,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3464⟩,⟨⟨Z989,Z5259,Z989,Z989⟩,⟨Z1819,(R Z6088 u70 70),Z1819,Z1819⟩,⟨(R u49 Z2587 49),(R (R Z7463 u80 80) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u39 Z320 39),Z4931,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1327,(R (R Z5470 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2181,Z6436,Z2181,Z2181⟩,⟨Z2990,Z7767,Z2990,Z2990⟩⟩,⟨⟨Z554,(R (R Z5039 u60 60) u124 124),Z554,Z554⟩,⟨Z1441,Z5636,Z1441,Z1441⟩,⟨(R u45 Z2298 45),(R Z6950 u70 70),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3280⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z5148,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5787 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2458,Z7316,Z2458,Z2458⟩,Z3528⟩,⟨⟨(R u68 Z1031 68),(R (R Z5294 u56 56) u120 120),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u68 Z1859 68),(R Z6148 u71 71),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7484 u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u29 Z1044 29),Z5301,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6182,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7494,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z415 1),Z4939,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1336,Z5492,Z1336,Z1336⟩,⟨Z2186,(R Z6502 u104 104),Z2186,Z2186⟩,⟨(R Z2995 u124 124),(R Z7798 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z560,(R (R Z5044 u60 60) u124 124),Z560,Z560⟩,⟨(R Z1462 u124 124),(R (R Z5648 u56 56) u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2312 45),(R Z6982 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨Z781,Z5163,Z781,Z781⟩,⟨(R u93 Z1591 93),Z5802,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z7384,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3539⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3843,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u88 Z1125 88),Z5353,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R (R Z1974 u70 70) u104 104),Z6267,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R Z2755 u56 56),Z7535,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z488,Z4965,Z488,Z488⟩,⟨Z1362,Z5521,Z1362,Z1362⟩,⟨Z2218,Z6554,Z2218,Z2218⟩,Z3044⟩,⟨⟨(R Z587 u4 4),Z5067,(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R u93 Z1486 93),Z5687,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,(R (R Z7076 u71 71) u80 80),Z2329,Z2329⟩,Z3337⟩,⟨⟨(R Z908 u17 17),Z5197,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u88 Z1650 88),(R (R Z5851 u60 60) u124 124),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2523 49),(R Z7421 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1181 88),(R (R (R (R Z5412 u56 56) u60 60) u120 120) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u39 Z2032 39),(R Z6338 u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2787,Z7615,Z2787,Z2787⟩⟩,⟨⟨Z507,Z4991,Z507,Z507⟩,⟨Z1396,(R (R Z5556 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2246,(R Z6620 u104 104),Z2246,Z2246⟩,Z3183⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5091,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1504 29),(R (R Z5721 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),(R Z7165 u71 71),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3433⟩,⟨⟨Z970,Z5233,Z970,Z970⟩,⟨(R Z1762 u97 97),(R Z6036 u70 70),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2555 113),(R Z7449 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4916,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1287 93),Z5443,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2152,Z6378,Z2152,Z2152⟩,⟨(R u113 Z2933 113),Z7725,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z539,(R (R Z5017 u56 56) u120 120),Z539,Z539⟩,⟨Z1416,Z5601,Z1416,Z1416⟩,⟨Z2275,(R (R Z6887 u70 70) u71 71),Z2275,Z2275⟩,Z3254⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R (R Z5123 u56 56) u120 120),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z1553,(R (R Z5751 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u109 Z2409 109),(R Z7268 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3488⟩,⟨⟨(R u88 Z1016 88),Z5266,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1826,(R Z6113 u71 71),Z1826,Z1826⟩,⟨(R u113 Z2603 113),(R Z7469 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3767,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),(R (R Z5308 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1931,(R Z6202 u104 104),Z1931,Z1931⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7514 u104 104),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z459,(R (R Z4948 u56 56) u120 120),Z459,Z459⟩,⟨Z1346,Z5498,Z1346,Z1346⟩,⟨Z2191,Z6510,Z2191,Z2191⟩,⟨Z3011,(R Z7816 u104 104),Z3011,Z3011⟩⟩,⟨⟨Z564,(R (R Z5048 u60 60) u124 124),Z564,Z564⟩,⟨(R u29 Z1468 29),Z5652,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2316 109),(R (R Z7009 u70 70) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨Z789,(R (R Z5179 u56 56) u120 120),Z789,Z789⟩,⟨(R u93 Z1595 93),(R (R (R (R Z5811 u56 56) u60 60) u120 120) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7401 u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3856,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1139,(R (R Z5370 u60 60) u124 124),Z1139,Z1139⟩,⟨(R u39 Z1981 39),(R Z6295 u80 80),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2769,(R Z7540 u104 104),Z2769,Z2769⟩⟩,⟨⟨Z495,Z4970,Z495,Z495⟩,⟨Z1374,(R (R Z5529 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2225,(R Z6572 u104 104),Z2225,Z2225⟩,(R Z3050 u124 124)⟩,⟨⟨(R u68 Z593 68),Z5072,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u93 Z1490 93),(R (R Z5695 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),(R Z7082 u71 71),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3375⟩,⟨⟨(R Z931 u81 81),(R (R Z5205 u60 60) u124 124),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1729,(R (R Z5859 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u49 Z2527 49),(R (R Z7436 u80 80) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u72 (R u68 Z173 68) 72),Z3884,(R u72 (R u68 Z173 68) 72),(R u72 (R u68 Z173 68) 72)⟩,⟨(R u88 Z1229 88),Z5418,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2083,Z6350,Z2083,Z2083⟩,⟨Z2831,Z7629,Z2831,Z2831⟩⟩,⟨⟨Z512,(R (R Z4999 u60 60) u124 124),Z512,Z512⟩,⟨Z1403,(R (R Z5569 u60 60) u124 124),Z1403,Z1403⟩,⟨Z2255,Z6636,Z2255,Z2255⟩,Z3206⟩,⟨⟨Z671,(R (R Z5099 u60 60) u124 124),Z671,Z671⟩,⟨(R u29 Z1508 29),(R (R Z5735 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2365 109),(R Z7200 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3454⟩,⟨⟨Z981,(R (R Z5243 u56 56) u120 120),Z981,Z981⟩,⟨(R Z1789 u33 33),(R Z6064 u70 70),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2574,(R Z7454 u80 80),Z2574,Z2574⟩,Z3675⟩⟩,⟨⟨⟨Z264,Z4920,Z264,Z264⟩,⟨(R Z1304 u81 81),Z5452,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2158,Z6412,Z2158,Z2158⟩,⟨Z2952,(R Z7744 u104 104),Z2952,Z2952⟩⟩,⟨⟨Z544,Z5024,Z544,Z544⟩,⟨Z1424,Z5606,Z1424,Z1424⟩,⟨Z2286,(R (R (R Z6938 u70 70) u80 80) u104 104),Z2286,Z2286⟩,Z3260⟩,⟨⟨Z729,(R (R Z5135 u60 60) u124 124),Z729,Z729⟩,⟨(R u29 Z1557 29),(R (R Z5771 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2421 109),(R Z7296 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3498⟩,⟨⟨(R u88 Z1022 88),(R (R Z5273 u56 56) u120 120),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1835,(R Z6130 u71 71),Z1835,Z1835⟩,⟨(R u113 Z2613 113),(R Z7473 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3795,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,Z5312,Z1095,Z1095⟩,⟨Z1943,(R Z6234 u80 80),Z1943,Z1943⟩,⟨(R u113 Z2713 113),(R Z7523 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z475,Z4954,Z475,Z475⟩,⟨Z1353,(R (R Z5506 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2199,Z6536,Z2199,Z2199⟩,⟨(R Z3021 u60 60),Z7832,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z569,(R (R Z5053 u56 56) u120 120),Z569,Z569⟩,⟨(R u29 Z1473 29),(R (R Z5659 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),(R Z7039 u71 71),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3319⟩,⟨⟨(R Z798 u8 8),(R (R Z5184 u60 60) u124 124),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1627 u24 24),(R (R Z5839 u56 56) u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2506 113),(R Z7405 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1165,(R (R Z5378 u56 56) u120 120),Z1165,Z1165⟩,⟨(R u39 Z1987 39),(R Z6316 u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2779,(R Z7544 u104 104),Z2779,Z2779⟩⟩,⟨⟨Z499,Z4977,Z499,Z499⟩,⟨Z1380,Z5536,Z1380,Z1380⟩,⟨Z2237,Z6584,Z2237,Z2237⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u68 Z600 68),Z5078,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u93 Z1494 93),(R (R Z5703 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2337 45),(R (R Z7087 u71 71) u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3385⟩,⟨⟨Z941,(R (R Z5218 u56 56) u120 120),Z941,Z941⟩,⟨(R Z1735 u33 33),(R (R (R (R Z5863 u56 56) u60 60) u120 120) u124 124),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2531 49),(R Z7441 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u72 (R u68 Z180 68) 72),Z4905,(R u72 (R u68 Z180 68) 72),(R u72 (R u68 Z180 68) 72)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R (R Z5428 u60 60) u124 124),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u109 Z2116 109),Z6366,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7697 u104 104),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z518,Z5003,Z518,Z518⟩,⟨Z1408,Z5576,Z1408,Z1408⟩,⟨(R Z2265 u60 60),Z6656,(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3211⟩,⟨⟨Z688,Z5104,Z688,Z688⟩,⟨(R u93 Z1529 93),(R (R Z5740 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2385 45),Z7208,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3460⟩,⟨⟨(R Z985 u81 81),(R (R Z5254 u56 56) u120 120),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1815 u97 97),(R Z6078 u70 70),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2578 49),(R Z7460 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3688⟩⟩,⟨⟨⟨(R Z273 u8 8),Z4926,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1321,(R (R Z5461 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2176,Z6422,Z2176,Z2176⟩,⟨Z2979,Z7755,Z2979,Z2979⟩⟩,⟨⟨Z548,Z5028,Z548,Z548⟩,⟨(R Z1437 u60 60),(R (R Z5621 u56 56) u120 120),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2293 u124 124),(R (R Z6944 u70 70) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3267⟩,⟨⟨Z748,(R (R Z5145 u60 60) u124 124),Z748,Z748⟩,⟨(R u29 Z1567 29),(R (R (R (R Z5783 u56 56) u60 60) u120 120) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2454,Z7311,Z2454,Z2454⟩,Z3505⟩,⟨⟨(R u88 Z1026 88),(R (R Z5281 u56 56) u120 120),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u68 Z1853 68),(R (R Z6138 u71 71) u104 104),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u113 Z2617 113),(R Z7478 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3811,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1116 u24 24),(R (R Z5337 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1967,Z6256,Z1967,Z1967⟩,⟨Z2731,(R Z7531 u104 104),Z2731,Z2731⟩⟩,⟨⟨Z482,Z4960,Z482,Z482⟩,⟨Z1357,(R (R Z5517 u56 56) u120 120),Z1357,Z1357⟩,⟨Z2209,Z6544,Z2209,Z2209⟩,⟨Z3037,Z7846,Z3037,Z3037⟩⟩,⟨⟨Z577,Z5057,Z577,Z577⟩,⟨(R u29 Z1477 29),Z5666,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),(R (R Z7071 u71 71) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3325⟩,⟨⟨Z894,(R (R Z5190 u60 60) u124 124),Z894,Z894⟩,⟨(R Z1631 u24 24),(R (R (R (R Z5847 u56 56) u60 60) u120 120) u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2512 113),(R Z7412 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1172 u24 24),(R (R Z5404 u56 56) u120 120),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z1998 39),(R Z6326 u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2783 u120 120),Z7553,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z503,(R (R Z4987 u56 56) u120 120),Z503,Z503⟩,⟨Z1389,Z5541,Z1389,Z1389⟩,⟨Z2241,(R Z6606 u104 104),Z2241,Z2241⟩,Z3158⟩,⟨⟨(R u68 Z611 68),(R (R Z5085 u60 60) u124 124),(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u93 Z1499 93),Z5707,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2357 109),(R Z7092 u71 71),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3422⟩,⟨⟨(R Z959 u17 17),Z5226,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1756,(R (R (R (R Z5870 u56 56) u60 60) u120 120) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2551 113),(R (R Z7445 u80 80) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u72 (R u68 Z186 68) 72),Z4910,(R u72 (R u68 Z186 68) 72),(R u72 (R u68 Z186 68) 72)⟩,⟨Z1254,(R (R Z5439 u56 56) u120 120),Z1254,Z1254⟩,⟨Z2136,(R Z6370 u104 104),Z2136,Z2136⟩,⟨(R u49 Z2902 49),(R Z7708 u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z533,(R (R Z5009 u60 60) u124 124),Z533,Z533⟩,⟨Z1412,(R (R Z5585 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2269,Z6676,Z2269,Z2269⟩,Z3234⟩,⟨⟨Z694,(R (R Z5111 u56 56) u120 120),Z694,Z694⟩,⟨(R u93 Z1533 93),(R (R (R (R Z5747 u56 56) u60 60) u120 120) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2395 45),Z7244,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3465⟩,⟨⟨Z991,Z5261,Z991,Z991⟩,⟨Z1820,(R Z6092 u70 70),Z1820,Z1820⟩,⟨(R u49 Z2589 49),(R (R Z7464 u80 80) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3713⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4932,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1328,(R (R Z5478 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2182,Z6440,Z2182,Z2182⟩,⟨Z2991,(R Z7772 u104 104),Z2991,Z2991⟩⟩,⟨⟨Z555,Z5040,Z555,Z555⟩,⟨Z1442,(R (R Z5639 u56 56) u120 120),Z1442,Z1442⟩,⟨(R u45 Z2300 45),(R (R Z6951 u70 70) u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3293⟩,⟨⟨(R Z773 u80 80),Z5152,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1581 93),Z5797,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2459,Z7350,Z2459,Z2459⟩,Z3531⟩,⟨⟨(R u88 (R u68 Z1032 68) 88),(R (R Z5295 u60 60) u124 124),(R u88 (R u68 Z1032 68) 88),(R u88 (R u68 Z1032 68) 88)⟩,⟨(R u68 Z1860 68),(R Z6154 u71 71),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z7485 u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1070 93),Z5302,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),Z6194,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2677 u120 120),Z7495,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4940,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1337,Z5493,Z1337,Z1337⟩,⟨Z2187,(R Z6504 u104 104),Z2187,Z2187⟩,⟨(R Z2996 u124 124),(R Z7804 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z561,Z5045,Z561,Z561⟩,⟨(R Z1463 u124 124),(R (R Z5649 u56 56) u120 120),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2313 109),(R (R Z6984 u70 70) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨Z783,(R (R Z5174 u56 56) u120 120),Z783,Z783⟩,⟨(R u93 Z1592 93),(R (R Z5803 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2484 u80 80),Z7390,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3850,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1128,(R (R Z5360 u60 60) u124 124),Z1128,Z1128⟩,⟨(R Z1975 u70 70),Z6270,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R Z2757 u56 56),Z7536,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z489,Z4966,Z489,Z489⟩,⟨Z1368,Z5525,Z1368,Z1368⟩,⟨Z2222,Z6556,Z2222,Z2222⟩,(R Z3046 u124 124)⟩,⟨⟨Z588,(R (R Z5069 u56 56) u120 120),Z588,Z588⟩,⟨(R u93 Z1487 93),(R (R Z5689 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),(R (R Z7078 u71 71) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3339⟩,⟨⟨Z920,Z5198,Z920,Z920⟩,⟨(R Z1655 u80 80),(R (R Z5853 u56 56) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2524 49),(R Z7422 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1183 88),(R (R Z5413 u56 56) u120 120),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u39 Z2035 39),(R Z6342 u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u39 Z2801 39),Z7617,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z508,Z4992,Z508,Z508⟩,⟨Z1400,Z5557,Z1400,Z1400⟩,⟨Z2247,(R Z6624 u104 104),Z2247,Z2247⟩,Z3195⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5095,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z5722 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),(R Z7173 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3434⟩,⟨⟨Z971,Z5234,Z971,Z971⟩,⟨(R Z1763 u97 97),(R (R Z6042 u70 70) u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2556 113),(R Z7450 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3647⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R (R Z4917 u56 56) u120 120),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R u93 Z1292 93),Z5447,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2154,Z6394,Z2154,Z2154⟩,⟨(R u113 Z2934 113),Z7728,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z541,(R (R Z5018 u60 60) u124 124),Z541,Z541⟩,⟨Z1418,Z5602,Z1418,Z1418⟩,⟨Z2279,(R Z6906 u70 70),Z2279,Z2279⟩,Z3255⟩,⟨⟨(R Z720 u80 80),(R (R Z5124 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1554 29),Z5755,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2411 109),Z7274,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3489⟩,⟨⟨(R u68 Z1018 68),Z5267,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1829,(R Z6114 u71 71),Z1829,Z1829⟩,⟨(R u113 Z2604 113),(R Z7470 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1083 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1936,(R Z6204 u104 104),Z1936,Z1936⟩,⟨Z2681,Z7516,Z2681,Z2681⟩⟩,⟨⟨Z463,(R (R Z4949 u60 60) u124 124),Z463,Z463⟩,⟨Z1347,(R (R (R (R Z5503 u56 56) u60 60) u120 120) u124 124),Z1347,Z1347⟩,⟨Z2193,Z6518,Z2193,Z2193⟩,⟨Z3012,Z7819,Z3012,Z3012⟩⟩,⟨⟨Z565,Z5050,Z565,Z565⟩,⟨(R u29 Z1469 29),Z5654,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2317 109),(R Z7017 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z790,(R (R Z5180 u60 60) u124 124),Z790,Z790⟩,⟨Z1604,(R (R Z5812 u56 56) u120 120),Z1604,Z1604⟩,⟨(R u49 Z2492 49),(R Z7402 u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3857,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1146 u70 70),Z5373,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u39 Z1983 39),(R Z6298 u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2770,(R Z7541 u104 104),Z2770,Z2770⟩⟩,⟨⟨Z496,Z4972,Z496,Z496⟩,⟨Z1375,Z5530,Z1375,Z1375⟩,⟨Z2233,Z6574,Z2233,Z2233⟩,Z3051⟩,⟨⟨Z594,Z5073,Z594,Z594⟩,⟨(R u93 Z1491 93),Z5697,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),(R Z7084 u71 71),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3376⟩,⟨⟨(R Z932 u81 81),Z5207,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1730,(R (R Z5860 u60 60) u124 124),Z1730,Z1730⟩,⟨(R u49 Z2528 49),(R Z7437 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),Z3885,(R u72 (R u68 Z174 68) 72),(R u72 (R u68 Z174 68) 72)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z5419,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u45 Z2084 45),Z6358,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7689 u104 104),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z513,Z5000,Z513,Z513⟩,⟨Z1404,Z5571,Z1404,Z1404⟩,⟨Z2257,Z6640,Z2257,Z2257⟩,Z3207⟩,⟨⟨Z682,Z5100,Z682,Z682⟩,⟨(R u29 Z1509 29),Z5736,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,Z7202,Z2382,Z2382⟩,Z3455⟩,⟨⟨Z982,(R (R Z5244 u60 60) u124 124),Z982,Z982⟩,⟨Z1799,(R Z6068 u70 70),Z1799,Z1799⟩,⟨Z2575,(R Z7455 u80 80),Z2575,Z2575⟩,Z3677⟩⟩,⟨⟨⟨Z267,Z4921,Z267,Z267⟩,⟨Z1307,Z5453,Z1307,Z1307⟩,⟨Z2159,Z6414,Z2159,Z2159⟩,⟨Z2965,Z7749,Z2965,Z2965⟩⟩,⟨⟨Z545,(R (R Z5025 u56 56) u120 120),Z545,Z545⟩,⟨Z1425,Z5608,Z1425,Z1425⟩,⟨Z2290,(R (R Z6940 u70 70) u80 80),Z2290,Z2290⟩,Z3261⟩,⟨⟨Z730,Z5141,Z730,Z730⟩,⟨(R u29 Z1564 29),Z5774,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2424 109),(R Z7300 u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3500⟩,⟨⟨(R u68 Z1023 68),(R (R Z5274 u60 60) u124 124),(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1846,(R Z6132 u71 71),Z1846,Z1846⟩,⟨(R u113 Z2614 113),(R Z7474 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3797,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1101,Z5313,Z1101,Z1101⟩,⟨Z1945,Z6238,Z1945,Z1945⟩,⟨(R u113 Z2714 113),Z7524,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z478,Z4955,Z478,Z478⟩,⟨Z1354,(R (R Z5507 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2204,(R Z6538 u104 104),Z2204,Z2204⟩,⟨(R Z3022 u60 60),Z7835,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z571,(R (R Z5054 u60 60) u124 124),Z571,Z571⟩,⟨(R u29 Z1474 29),(R (R Z5660 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),(R Z7049 u71 71),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3320⟩,⟨⟨(R Z799 u8 8),(R (R (R (R Z5187 u56 56) u60 60) u120 120) u124 124),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1628 u24 24),(R (R Z5840 u60 60) u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2507 113),(R Z7407 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3873,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1167,(R (R Z5379 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u39 Z1989 39),(R (R Z6318 u80 80) u104 104),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2780,(R Z7545 u104 104),Z2780,Z2780⟩⟩,⟨⟨Z500,Z4978,Z500,Z500⟩,⟨Z1381,(R (R Z5538 u56 56) u120 120),Z1381,Z1381⟩,⟨Z2238,Z6586,Z2238,Z2238⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u68 Z605 68),Z5081,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u93 Z1495 93),(R (R Z5704 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),(R Z7088 u71 71),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3413⟩,⟨⟨Z944,(R (R Z5219 u60 60) u124 124),Z944,Z944⟩,⟨(R Z1736 u33 33),(R (R Z5864 u56 56) u120 120),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2532 49),(R Z7442 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4906,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z5429,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u109 Z2121 109),Z6367,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7701,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z519,Z5005,Z519,Z519⟩,⟨Z1409,(R (R (R (R Z5581 u56 56) u60 60) u120 120) u124 124),Z1409,Z1409⟩,⟨(R Z2266 u60 60),Z6658,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3216⟩,⟨⟨Z689,Z5105,Z689,Z689⟩,⟨(R u93 Z1530 93),Z5742,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2386 45),Z7209,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3462⟩,⟨⟨(R Z986 u81 81),(R (R Z5255 u60 60) u124 124),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6080 u70 70),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2579 49),(R (R Z7461 u80 80) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3691⟩⟩,⟨⟨⟨Z314,Z4927,Z314,Z314⟩,⟨Z1322,Z5462,Z1322,Z1322⟩,⟨Z2177,Z6424,Z2177,Z2177⟩,⟨Z2982,Z7761,Z2982,Z2982⟩⟩,⟨⟨Z550,Z5036,Z550,Z550⟩,⟨(R Z1438 u60 60),(R (R Z5622 u60 60) u124 124),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R Z2294 u124 124),(R (R Z6945 u70 70) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3268⟩,⟨⟨Z750,Z5146,Z750,Z750⟩,⟨(R u29 Z1568 29),(R (R Z5784 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2456,(R Z7312 u104 104),Z2456,Z2456⟩,Z3506⟩,⟨⟨(R u88 (R u68 Z1027 68) 88),(R (R Z5282 u60 60) u124 124),(R u88 (R u68 Z1027 68) 88),(R u88 (R u68 Z1027 68) 88)⟩,⟨(R u68 Z1854 68),(R (R Z6140 u71 71) u104 104),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2626,(R Z7481 u80 80),Z2626,Z2626⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3813,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1117 u24 24),Z5339,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1971 u104 104),Z6258,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2734,Z7532,Z2734,Z2734⟩⟩,⟨⟨Z483,(R (R Z4962 u56 56) u120 120),Z483,Z483⟩,⟨Z1358,(R (R Z5518 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2210,Z6546,Z2210,Z2210⟩,⟨Z3038,Z7847,Z3038,Z3038⟩⟩,⟨⟨Z578,Z5062,Z578,Z578⟩,⟨(R u29 Z1483 29),(R (R Z5668 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2325 109),(R (R Z7072 u71 71) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3328⟩,⟨⟨(R Z905 u17 17),(R (R Z5191 u60 60) u124 124),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R Z1632 u24 24),(R (R Z5848 u56 56) u120 120),(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨(R u113 Z2515 113),(R Z7413 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3877,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u88 Z1175 88),(R (R Z5405 u60 60) u124 124),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u39 Z1999 39),(R Z6328 u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z2784 u120 120),Z7558,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z504,(R (R Z4988 u60 60) u124 124),Z504,Z504⟩,⟨Z1392,Z5542,Z1392,Z1392⟩,⟨Z2242,(R Z6608 u104 104),Z2242,Z2242⟩,Z3169⟩,⟨⟨(R Z614 u80 80),Z5086,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1501 29),Z5712,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2358 109),(R Z7093 u71 71),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3424⟩,⟨⟨(R Z960 u17 17),Z5229,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R Z1759 u97 97),(R (R Z5871 u56 56) u120 120),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2552 113),(R Z7446 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4911,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u29 Z1255 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2145,(R Z6371 u104 104),Z2145,Z2145⟩,⟨(R u49 Z2907 49),(R Z7711 u104 104),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z534,Z5010,Z534,Z534⟩,⟨Z1413,Z5586,Z1413,Z1413⟩,⟨Z2270,Z6680,Z2270,Z2270⟩,Z3235⟩,⟨⟨Z695,(R (R Z5112 u60 60) u124 124),Z695,Z695⟩,⟨(R u93 Z1534 93),(R (R Z5748 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7246,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3470⟩,⟨⟨Z993,Z5262,Z993,Z993⟩,⟨Z1821,(R Z6106 u71 71),Z1821,Z1821⟩,⟨(R u49 Z2590 49),(R (R Z7466 u80 80) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3715⟩⟩,⟨⟨⟨Z406,(R (R Z4933 u56 56) u120 120),Z406,Z406⟩,⟨Z1329,Z5488,Z1329,Z1329⟩,⟨Z2183,Z6494,Z2183,Z2183⟩,⟨Z2992,Z7783,Z2992,Z2992⟩⟩,⟨⟨Z556,Z5041,Z556,Z556⟩,⟨Z1445,(R (R Z5640 u60 60) u124 124),Z1445,Z1445⟩,⟨(R u45 Z2302 45),(R Z6952 u70 70),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3294⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z5156,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z5798 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2460,Z7358,Z2460,Z2460⟩,Z3533⟩,⟨⟨(R u88 (R u68 Z1034 68) 88),Z5296,(R u88 (R u68 Z1034 68) 88),(R u88 (R u68 Z1034 68) 88)⟩,⟨(R u68 Z1864 68),(R Z6156 u71 71),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2651 u56 56),(R Z7486 u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27138 ok27138)
