import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s41564 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136905641238745) (lf 8707755012281399296048) (lf 57349)) (node (lf 26941055082509) (lf 105565196386356) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166964745) (lf 9372081028500401651824) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693605) (lf 5239505895649074839560) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033271307) (lf 3227907) (lf 5033271307) (lf 5033271307)) (node (lf 12953460911) (lf 109961766567966) (lf 12953460911) (lf 12953460911)) (node (lf 12322920488879004368910) (lf 1130484879860072462) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 15906726059) (lf 6051171644292049518604) (lf 15906726059) (lf 15906726059))) (node (node (lf 810733704834072708) (lf 3391803) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968418983) (lf 136353133035596) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441649815) (lf 1098963531296833558) (lf 119311441649815) (lf 119311441649815)) (node (lf 7584211025) (lf 8707601871202370748430) (lf 7584211025) (lf 7584211025))) (node (node (lf 15033958558) (lf 3416479) (lf 15033958558) (lf 15033958558)) (node (lf 12685058205) (lf 9298239976024551850036) (lf 12685058205) (lf 12685058205)) (node (lf 6510321749) (lf 1130531062167699512) (lf 6510321749) (lf 6510321749)) (node (lf 9298276040563618382004) (lf 8560181045397803286550) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 1409392645) (lf 2072701) (lf 9002902921859335503928) (lf 1409392645)) (node (lf 130303739076749) (lf 123158187999296) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638077641) (lf 792718755695558664) (lf 15638077641) (lf 15638077641)) (node (lf 7047274535) (lf 7969660047360073564168) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797121271134789636) (lf 3195157) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 16308953267) (lf 136350985551916) (lf 16308953267) (lf 16308953267)) (node (lf 131956429430984) (lf 936833944174329870) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507057873069) (lf 7674584201973245181964) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 118208171532423) (lf 3408207) (lf 118208171532423) (lf 118208171532423)) (node (lf 11511308769138242404404) (lf 139654083887216) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 53332287348821) (lf 1130533259848810532) (lf 53332287348821) (lf 53332287348821)) (node (lf 132507192107185) (lf 7969885230639977381902) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1324114369164197927) (lf 1671244) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 12953575607) (lf 9150666024534118629430) (lf 12953575607) (lf 12953575607)) (node (lf 16980353229) (lf 1071965573368102982) (lf 16980353229) (lf 16980353229)) (node (lf 140204444672243) (lf 8560036937906308562980) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 2617319431) (lf 140204310388927) (lf 8707908146763358076998) (lf 2617319431)) (node (lf 61027123585063) (lf 136353133035596) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535388921869) (lf 1098963530357309448) (lf 44535388921869) (lf 44535388921869)) (node (lf 15503777959) (lf 7969786148149640167432) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603750407) (lf 3490079) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702322573461) (lf 109963242962996) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564368595) (lf 792718756500865044) (lf 14564368595) (lf 14564368595)) (node (lf 8855504637150434525356) (lf 8560117989505461846028) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 33537050976269) (lf 3539291) (lf 33537050976269) (lf 33537050976269)) (node (lf 417835) (lf 9371756731943835041836) (lf 417835) (lf 417835)) (node (lf 136904298930391) (lf 1062940781927301158) (lf 136904298930391) (lf 136904298930391)) (node (lf 16443662547) (lf 7305649324896429572116) (lf 16443662547) (lf 16443662547))) (node (node (lf 11879637129) (lf 136349911810076) (lf 11879637129) (lf 11879637129)) (node (lf 12953559225) (lf 9298167925027583557696) (lf 12953559225) (lf 12953559225)) (node (lf 17114587351) (lf 1107999867945271376) (lf 17114587351) (lf 17114587351)) (node (lf 9372063017957968363702) (lf 7674737337554715590692) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 13355901063) (lf 8389599345) (lf 8707908156658962727000) (lf 13355901063)) (node (lf 8781442908838841073806) (lf 139654889193596) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15906611405) (lf 891797947766325260) (lf 15906611405) (lf 15906611405)) (node (lf 132506789388489) (lf 9076689871766028861448) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10134659219) (lf 3408175) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 138550679928886) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 738675561106538518) (lf 65426915254343) (lf 65426915254343)) (node (lf 140203907735727) (lf 8559955861018387841038) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 86441664369572064459407374) (lf 3162479) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056347) (lf 8855256906177794457646) (lf 2056347) (lf 2056347)) (node (lf 1827037) (lf 1044931880975925296) (lf 1827037) (lf 1827037)) (node (lf 139104933028083) (lf 8781587009179482718228) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1044936280432230564) (lf 116559775957036) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 125358554316932) (lf 9150666036628746534988) (lf 125358554316932) (lf 125358554316932)) (node (lf 942181) (lf 1130537662458789992) (lf 942181) (lf 942181)) (node (lf 8121131113) (lf 8781695104366632828964) (lf 8121131113) (lf 8121131113))))) (node (node (node (node (lf 1161938600137375748) (lf 1121531563521933528) (lf 8560226095687728234544) (lf 1161938600137375748)) (node (lf 59926403915789) (lf 131953475846196) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 134150821470324) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908965) (lf 6493884492663606050824) (lf 1908965) (lf 1908965))) (node (node (lf 13624254603) (lf 3178761) (lf 13624254603) (lf 13624254603)) (node (lf 16174686381) (lf 136350046027806) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 738668406630473742) (lf 7583965261) (lf 7583965261)) (node (lf 1941613) (lf 8707502790911056789516) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957683957892) (lf 3522875) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7010591510958326464662) (lf 131955623329876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 747687708499165220) (lf 135804116164759) (lf 135804116164759)) (node (lf 62129722695761) (lf 6789149494732342476814) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1315106070263595045) (lf 3473791) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 16980091037) (lf 9150449851752004452406) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 1130534360702631992) (lf 6241820749) (lf 6241820749)) (node (lf 2023543) (lf 8781587010278994346006) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000343173) (lf 8389369917) (lf 9076734934150581715000) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 139650862661696) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638012041) (lf 891797947497889800) (lf 15638012041) (lf 15638012041)) (node (lf 7986798663) (lf 6124994647185017716744) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552835717) (lf 3277079) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638579237) (lf 100067235512366) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430150867) (lf 1044920335231418382) (lf 14430150867) (lf 14430150867)) (node (lf 139104396091621) (lf 9002749775282748817420) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 963870386419851410) (lf 3424597) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 106115288719541) (lf 7379472334386467536924) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526963769431) (lf 792724804284579878) (lf 66526963769431) (lf 66526963769431)) (node (lf 132507057856721) (lf 8560226076996030562318) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11745419399) (lf 1966192) (lf 11745419399) (lf 11745419399)) (node (lf 12819292335) (lf 9372080996614564446262) (lf 12819292335) (lf 12819292335)) (node (lf 794719) (lf 1107994370387132486) (lf 794719) (lf 794719)) (node (lf 140204444672215) (lf 7674638258362913259556) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 4764852231) (lf 1148555359906676926) (lf 9003074066341757288518) (lf 4764852231)) (node (lf 97318524510375) (lf 138552693194836) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114947084) (lf 698136016963354636) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807751488355205487820872) (lf 9002803816279254106120) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 96217938911367) (lf 3227941) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025317) (lf 123157382692916) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832836821) (lf 1130512368053829652) (lf 14832836821) (lf 14832836821)) (node (lf 1957999) (lf 8707754992490189996044) (lf 1957999) (lf 1957999))) (node (node (lf 10478164998020038606860) (lf 3514795) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548459) (lf 8855337969871575646252) (lf 1548459) (lf 1548459)) (node (lf 136903762026697) (lf 1098969578946330662) (lf 136903762026697) (lf 136903762026697)) (node (lf 16309182643) (lf 8560081965106489327636) (lf 16309182643) (lf 16309182643))) (node (node (lf 15637733513) (lf 109961766567966) (lf 15637733513) (lf 15637733513)) (node (lf 15369609417) (lf 9372026958916594040896) (lf 15369609417) (lf 15369609417)) (node (lf 6510288977) (lf 1062968269717995608) (lf 6510288977) (lf 6510288977)) (node (lf 9372058511608756486326) (lf 8781541981979301953572) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 145136138895364) (lf 8389533761) (lf 8781713156148537688168) (lf 145136138895364)) (node (lf 1450033) (lf 100066027552796) (lf 1450033) (lf 1450033)) (node (lf 5436432455) (lf 972862741059141644) (lf 5436432455) (lf 5436432455)) (node (lf 15638241481) (lf 9002947931467330224136) (lf 15638241481) (lf 15638241481))) (node (node (lf 14161207443) (lf 3211569) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 116561118134336) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 1130500273559961622) (lf 52232641372183) (lf 52232641372183)) (node (lf 9372026984762366017710) (lf 6789077437138304417806) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12819095695) (lf 3195253) (lf 12819095695) (lf 12819095695)) (node (lf 8389140541) (lf 8855301942174068244526) (lf 8389140541) (lf 8389140541)) (node (lf 1810587) (lf 1071953478740197424) (lf 1810587) (lf 1810587)) (node (lf 139104664576181) (lf 9003074038853966594068) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1044936280432214152) (lf 138550008840236) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 127008023060679) (lf 9372081013107238862932) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892581) (lf 1130534364192292972) (lf 1892581) (lf 1892581)) (node (lf 66528306077753) (lf 7674737338654227218470) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 1138823) (lf 1121531562716496056) (lf 8707908134668730171440) (lf 1138823)) (node (lf 90673421238057828838834188) (lf 105565330604086) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012103) (lf 1130481580922486792) (lf 15638012103) (lf 15638012103)) (node (lf 15906676901) (lf 8707493781512778776584) (lf 15906676901) (lf 15906676901))) (node (node (lf 7453250302387237781643) (lf 3293449) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 98967589650476) (lf 1466419) (lf 1466419)) (node (lf 12396716473473078755400) (lf 747682759824424974) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 68726792233005) (lf 8559955859918876213260) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47830836371475) (lf 3506497) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651826838) (lf 131955757547606) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 1130512369127571492) (lf 135804116066455) (lf 135804116066455)) (node (lf 62129722499121) (lf 9002803819577788989454) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11611185285) (lf 1277980) (lf 11611185285) (lf 11611185285)) (node (lf 4362592303) (lf 9371846809433940754486) (lf 4362592303) (lf 4362592303)) (node (lf 8389369885) (lf 936857584546742342) (lf 8389369885) (lf 8389369885)) (node (lf 65428660084791) (lf 8707908120375079010326) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 11074117765) (lf 1139548161054703804) (lf 8560226107782356140102) (lf 11074117765)) (node (lf 26941189349415) (lf 123158724870216) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262142083443769480) (lf 972862740790706184) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577798375) (lf 7674584199774221926408) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828891447050372) (lf 3391773) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638464533) (lf 116559910174766) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 1071941932995690510) (lf 14430134419) (lf 14430134419)) (node (lf 139104396091565) (lf 8560036924712169029644) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1269787) (lf 3490135) (lf 1269787) (lf 1269787)) (node (lf 136902151184567) (lf 9150485867354883948574) (lf 136902151184567) (lf 136902151184567)) (node (lf 12691900407449987498068) (lf 891803996086911014) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1085498367919587536) (lf 9076734911060837531662) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15503515783) (lf 86871887822876) (lf 15503515783) (lf 15503515783)) (node (lf 17114325167) (lf 8855355995265201438784) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 1044949473161969744) (lf 8523604055) (lf 8523604055)) (node (lf 136905775308983) (lf 8781442902787499622436) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 9597689991) (lf 8523849825) (lf 8781623070961850581072) (lf 9597689991)) (node (lf 105015240155279) (lf 131956428636256) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912724082829) (lf 738675560435449868) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282196226605860044872) (lf 8707691939896383438856) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 95668115988618) (lf 3211559) (lf 95668115988618) (lf 95668115988618)) (node (lf 9002857885867424759972) (lf 139650057355316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564368533) (lf 1044920335634071572) (lf 14564368533) (lf 14564368533)) (node (lf 7449960495) (lf 9002983962463372509196) (lf 7449960495) (lf 7449960495))) (node (node (lf 14832345237) (lf 3211625) (lf 14832345237) (lf 14832345237)) (node (lf 1564843) (lf 9150666019036560490540) (lf 1564843) (lf 1564843)) (node (lf 1117012018962530504) (lf 828759098861748272) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 68727597867093) (lf 7674674278363839266836) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12416491657) (lf 138549069316126) (lf 12416491657) (lf 12416491657)) (node (lf 15369576581) (lf 8265105225299742343240) (lf 15369576581) (lf 15369576581)) (node (lf 15101321425) (lf 1130537661385048152) (lf 15101321425) (lf 15101321425)) (node (lf 66528440393817) (lf 8707800041680603316260) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 145140366778374) (lf 8120967233) (lf 9076897092324469669996) (lf 145140366778374)) (node (lf 62126769446957) (lf 131951865233436) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376005647) (lf 1062934733606715404) (lf 6376005647) (lf 6376005647)) (node (lf 16712016073) (lf 8707908112678497615880) (lf 16712016073) (lf 16712016073))) (node (node (lf 29139004465171) (lf 3408183) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407757334) (lf 138551351017536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215052822) (lf 936833944711200790) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144045712696983726) (lf 9076473702282449567758) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12953313437) (lf 3252619) (lf 12953313437) (lf 12953313437)) (node (lf 4094009373) (lf 9150666020136072118318) (lf 4094009373) (lf 4094009373)) (node (lf 1826971) (lf 1107982275759226928) (lf 1826971) (lf 1826971)) (node (lf 136905641205973) (lf 6789140491931134230550) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 15772000427) (lf 109962840309806) (lf 15772000427) (lf 15772000427)) (node (lf 126457260597382) (lf 9150666047623862812768) (lf 126457260597382) (lf 126457260597382)) (node (lf 1990887) (lf 1108015261108060268) (lf 1990887) (lf 1990887)) (node (lf 8120901689) (lf 8707908129171172032550) (lf 8120901689) (lf 8120901689))))) (node (node (node (node (lf 1089541) (lf 2072827) (lf 7674737348549831868472) (lf 1089541)) (node (lf 97318390243469) (lf 139650191573046) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906183) (lf 1130485978969063432) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892455) (lf 6051198663690790535176) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 3244301) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282405043) (lf 112161729380396) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353737) (lf 828747553117241358) (lf 132506252353737) (lf 132506252353737)) (node (lf 110016824868412175078228012) (lf 6125057699778824273932) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10256777031044682629126) (lf 3293511) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 66524279136309) (lf 136354475212896) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076770979996205891734) (lf 1130517866685792292) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7583965233) (lf 8560117990604973473806) (lf 7583965233) (lf 7583965233))) (node (node (lf 1026919682631049348) (lf 1474612) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8523341879) (lf 9298122883533751631926) (lf 8523341879) (lf 8523341879)) (node (lf 15101304989) (lf 1044943975603830854) (lf 15101304989) (lf 15101304989)) (node (lf 113039213253971786519461942) (lf 6789149506826970382372) (lf 113039213253971786519461942) (lf 113039213253971786519461942)))) (node (node (node (lf 1351813) (lf 2089087) (lf 9076734941847163109446) (lf 1351813)) (node (lf 61026184060943) (lf 139651399532616) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772262603) (lf 1062934733338279944) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 8707610875103090622472) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 3359007) (lf 1171471) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 138550143057966) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610133) (lf 1130538755930636302) (lf 64327403610133) (lf 64327403610133)) (node (lf 130307497500845) (lf 7969786150348663422988) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1302683) (lf 3342681) (lf 1302683) (lf 1302683)) (node (lf 16711622837) (lf 7527082324569524437036) (lf 16711622837) (lf 16711622837)) (node (lf 123709622509781) (lf 972868789379727398) (lf 123709622509781) (lf 123709622509781)) (node (lf 1085497268139327664) (lf 8781695092272004923406) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12416508069) (lf 109961632350236) (lf 12416508069) (lf 12416508069)) (node (lf 4362543153) (lf 9298113881832055013440) (lf 4362543153) (lf 4362543153)) (node (lf 8523603999) (lf 1071971070926241872) (lf 8523603999) (lf 8523603999)) (node (lf 140204310323415) (lf 7674674287159932289060) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 10134610055) (lf 8523817025) (lf 9076843033735778336848) (lf 10134610055)) (node (lf 131404458746023) (lf 138554572243056) (lf 131404458746023) (lf 131404458746023)) (node (lf 14832771277) (lf 792718755963994124) (lf 14832771277) (lf 14832771277)) (node (lf 136904835915977) (lf 8560181037701221892104) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1543675923) (lf 3326247) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 116560447045686) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443416725) (lf 1071941933398343700) (lf 16443416725) (lf 16443416725)) (node (lf 140203907735787) (lf 9076861010750892507148) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 8117414155484147122316) (lf 3342697) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466523) (lf 7084369475098456277038) (lf 1466523) (lf 1466523)) (node (lf 761931) (lf 936845489918836784) (lf 761931) (lf 761931)) (node (lf 68727329169461) (lf 8781541973183208931348) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15637881009) (lf 100067101294636) (lf 15637881009) (lf 15637881009)) (node (lf 125358554317000) (lf 9150666034429723279432) (lf 125358554317000) (lf 125358554317000)) (node (lf 15101272273) (lf 1130533264412213352) (lf 15101272273) (lf 15101272273)) (node (lf 8121147449) (lf 8560262117887677497380) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 109960357789828) (lf 3162371) (lf 109960357789828) (lf 109960357789828)) (node (lf 1369155863667154988) (lf 95668115193886) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 7449665551) (lf 1098963530625744908) (lf 7449665551) (lf 7449665551)) (node (lf 7315742795) (lf 8781713103371979554824) (lf 7315742795) (lf 7315742795))) (node (node (lf 10182981059645083369476) (lf 3211577) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107859607) (lf 136352864600136) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881991) (lf 1062934734277804054) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856946225) (lf 7305649321597894688782) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12886196380) (lf 3449251) (lf 12886196380) (lf 12886196380)) (node (lf 12953559213) (lf 8855301945472603127860) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 936849887965347896) (lf 2056395) (lf 2056395)) (node (lf 139104664461493) (lf 8560027923010472411158) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1417261) (lf 136351119769646) (lf 1417261) (lf 1417261)) (node (lf 48933703852103) (lf 9372063005305799114848) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315726437) (lf 1108016360619688046) (lf 7315726437) (lf 7315726437)) (node (lf 136905775554745) (lf 8707691961886615994416) (lf 136905775554745) (lf 136905775554745)))))) (node (node (node (node (node (lf 90117) (lf 136905641238713) (lf 8781541988576371720240) (lf 90117)) (node (lf 59926672416805) (lf 109963242962996) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259986953) (lf 9372081032898448162936) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564517) (lf 5534653800828964536328) (lf 7852564517) (lf 7852564517))) (node (node (lf 80396297311661228071944203) (lf 3293443) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 16174686383) (lf 112160789856286) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 698140415144149006) (lf 1712209) (lf 1712209)) (node (lf 16040943819) (lf 7305550241306580729868) (lf 16040943819) (lf 16040943819))) (node (node (lf 954848892909928580) (lf 3440955) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968418967) (lf 138552156323916) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415255) (lf 1130537656955863062) (lf 135804250415255) (lf 135804250415255)) (node (lf 7584210993) (lf 8781388847497343172622) (lf 7584210993) (lf 7584210993))) (node (node (lf 15033958556) (lf 3539325) (lf 15033958556) (lf 15033958556)) (node (lf 16980091061) (lf 9372026952319524274228) (lf 16980091061) (lf 16980091061)) (node (lf 6510321741) (lf 1062950677531951160) (lf 6510321741) (lf 6510321741)) (node (lf 9150688575524852891828) (lf 8707754997987748134934) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 2483134469) (lf 8389566573) (lf 9076689898154307928120) (lf 2483134469)) (node (lf 6936768500368374268044) (lf 131954281152576) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027399305) (lf 1130500272620437512) (lf 14027399305) (lf 14027399305)) (node (lf 7986864231) (lf 8559955857719852957704) (lf 7986864231) (lf 7986864231))) (node (node (lf 112710479093899) (lf 3277077) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308920467) (lf 138550008840236) (lf 16308920467) (lf 16308920467)) (node (lf 1080987069898653896) (lf 1130517865209397262) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 139104127639757) (lf 7969732107153134878732) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118209782210711) (lf 3457359) (lf 118209782210711) (lf 118209782210711)) (node (lf 1405189058262908980) (lf 138555109113976) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 48934106603593) (lf 1071946881670430756) (lf 48934106603593) (lf 48934106603593)) (node (lf 132507192074449) (lf 8560181040999756775438) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1324114368627269638) (lf 1736788) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12953575599) (lf 9372026953419035902006) (lf 12953575599) (lf 12953575599)) (node (lf 14832738461) (lf 1130534361642156102) (lf 14832738461) (lf 14832738461)) (node (lf 136905775538391) (lf 9002758795676143108132) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 4764803079) (lf 1148555360443678942) (lf 8781695123058330501190) (lf 4764803079)) (node (lf 61026049777679) (lf 138552156323916) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132727140365) (lf 1130537656016338952) (lf 51132727140365) (lf 51132727140365)) (node (lf 9076870068535266164902) (lf 8560081958509419560968) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3154370575) (lf 3522847) (lf 3154370575) (lf 3154370575)) (node (lf 103916265447589) (lf 112162266251316) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771155) (lf 1130500273425743892) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298240007368015970476) (lf 8707691942095406694412) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 51129237020685) (lf 3318163) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558540946620442) (lf 8855301941074556616748) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 136903762043081) (lf 1130533259983028262) (lf 136903762043081) (lf 136903762043081)) (node (lf 16443662515) (lf 7674584206371291693076) (lf 16443662515) (lf 16443662515))) (node (node (lf 15637815463) (lf 138548935098396) (lf 15637815463) (lf 15637815463)) (node (lf 12953526449) (lf 9371954901322555981888) (lf 12953526449) (lf 12953526449)) (node (lf 14967038111) (lf 1130538760359821392) (lf 14967038111) (lf 14967038111)) (node (lf 9372063017957968232630) (lf 7969885242734605287460) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 13356032135) (lf 8389599329) (lf 9076843038133824847960) (lf 13356032135)) (node (lf 8781505959783715651726) (lf 86871887822876) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14832738445) (lf 1130512367516958732) (lf 14832738445) (lf 14832738445)) (node (lf 16175145189) (lf 7969930263337716285448) (lf 16175145189) (lf 16175145189))) (node (node (lf 12013707411) (lf 3457327) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508519) (lf 139650191573046) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 747682760361295894) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203773485231) (lf 8781316789903305113614) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671546511) (lf 3285391) (lf 10671546511) (lf 10671546511)) (node (lf 9224227824150015983770) (lf 9150404811357684154414) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810643) (lf 1130531061630828592) (lf 1810643) (lf 1810643)) (node (lf 136905641320661) (lf 8560262109091584475156) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1044931881714614408) (lf 123156845821996) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1630279) (lf 9372062994310682837068) (lf 1630279) (lf 1630279)) (node (lf 876647) (lf 1108013062084804712) (lf 876647) (lf 876647)) (node (lf 8121131097) (lf 9003056033251550101540) (lf 8121131097) (lf 8121131097))))) (node (node (node (node (lf 1106053) (lf 1121531563521933496) (lf 8707800048277673082928) (lf 1106053)) (node (lf 90671650296583557193433100) (lf 136351522422836) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57730333745161) (lf 698134917183275016) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241445) (lf 7305541231908302716936) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 3211529) (lf 11476787339) (lf 11476787339)) (node (lf 132504104607917) (lf 138549069316126) (lf 132504104607917) (lf 132504104607917)) (node (lf 7583965257) (lf 738675560569667598) (lf 7583965257) (lf 7583965257)) (node (lf 68727060930637) (lf 9002650696090946486284) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 954862087519248516) (lf 3350935) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076653869361651925158) (lf 136353669906516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 792723704772952100) (lf 135804653068487) (lf 135804653068487)) (node (lf 62129722695729) (lf 7674593210272011567118) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1315106069726666756) (lf 3506559) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 9298023808193998979228) (lf 8855337975369133785142) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6241820701) (lf 1130537659237564472) (lf 6241820701) (lf 6241820701)) (node (lf 69827109511255) (lf 9076734915458884042774) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 11074084997) (lf 114852565098911132447113276) (lf 8707836081472738623544) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 112163608428616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668971721) (lf 1130512367248523272) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986798631) (lf 7305586267904576503816) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552966797) (lf 3293463) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339638579221) (lf 105564793733166) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309199059) (lf 1130531059349127182) (lf 16309199059) (lf 16309199059)) (node (lf 132507057823949) (lf 6494001588452941152268) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 963870385950048390) (lf 3539285) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416639157) (lf 7379481341585722294300) (lf 12416639157) (lf 12416639157)) (node (lf 66526426882121) (lf 1130500274633703462) (lf 66526426882121) (lf 66526426882121)) (node (lf 132507057856689) (lf 8707800029585975410702) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 15503581351) (lf 2031736) (lf 15503581351) (lf 15503581351)) (node (lf 12819292319) (lf 8265042170506912530496) (lf 12819292319) (lf 12819292319)) (node (lf 8523620447) (lf 1130538759688732742) (lf 8523620447) (lf 8523620447)) (node (lf 140204444672183) (lf 7969786163542802956324) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 2617434119) (lf 9408965512754617893054) (lf 9076861042636729712710) (lf 2617434119)) (node (lf 97318524510351) (lf 139652204838996) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249124504285601153036) (lf 698139315498287116) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13282196226605860044900) (lf 7305739390291907379208) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 783713206178758790) (lf 3260709) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025301) (lf 131953475846196) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007239381) (lf 936833944576983060) (lf 134705007239381) (lf 134705007239381)) (node (lf 8523751535) (lf 8707800028486463782924) (lf 8523751535) (lf 8523751535))) (node (node (lf 85837127663780156267462668) (lf 3162467) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548443) (lf 8265060173910305767468) (lf 1548443) (lf 1548443)) (node (lf 136904298930377) (lf 1130537658029604902) (lf 136904298930377) (lf 136904298930377)) (node (lf 9224480056519836713138) (lf 8781442893991406600212) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12416589989) (lf 112160789856286) (lf 12416589989) (lf 12416589989)) (node (lf 13758963845) (lf 9298276011418640646208) (lf 13758963845) (lf 13758963845)) (node (lf 12986944728738600517712) (lf 1130533263338471512) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2039929) (lf 9002902910864219226148) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1188989884648439812) (lf 8389402689) (lf 9003074085033454960744) (lf 1188989884648439812)) (node (lf 35737416622125) (lf 105563585773596) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376005703) (lf 1130522263121756172) (lf 6376005703) (lf 6376005703)) (node (lf 136905372803273) (lf 9076734907762302648328) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14161436819) (lf 3244337) (lf 14161436819) (lf 14161436819)) (node (lf 65424633159703) (lf 117660629778496) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 1130504671606538262) (lf 65426780905495) (lf 65426780905495)) (node (lf 1080995317913796782) (lf 7305586271203111387150) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14966579343) (lf 3277173) (lf 14966579343) (lf 14966579343)) (node (lf 4094074925) (lf 8855337970971087274030) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 1130534360165761072) (lf 1827027) (lf 1827027)) (node (lf 139104933028069) (lf 9076861015148939018260) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3154485291) (lf 139649520484396) (lf 3154485291) (lf 3154485291)) (node (lf 127008023044231) (lf 9150593984532266614870) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925349) (lf 1099008061853302892) (lf 1925349) (lf 1925349)) (node (lf 66528305946681) (lf 8707755006783841157158) (lf 66528305946681) (lf 66528305946681))))) (node (node (node (node (lf 1204359) (lf 1121530463204868280) (lf 8781695110963702595632) (lf 1204359)) (node (lf 97318390292621) (lf 109963377180726) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512009) (lf 698139315229851656) (lf 13490512009) (lf 13490512009)) (node (lf 2007269) (lf 9076428662987640897544) (lf 2007269) (lf 2007269))) (node (node (lf 1155085) (lf 3326217) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 100067101294636) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556937) (lf 1130494775464869902) (lf 123709085556937) (lf 123709085556937)) (node (lf 110016824881924623630630988) (lf 8781316788803793485836) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 47832446984211) (lf 3547567) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653868811560468630) (lf 136353804124246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 936838887815544859) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7584161873) (lf 7305739393590442262542) (lf 7584161873) (lf 7584161873))) (node (node (lf 15369347237) (lf 1294366) (lf 15369347237) (lf 15369347237)) (node (lf 4362592287) (lf 8265105215404137693238) (lf 4362592287) (lf 4362592287)) (node (lf 15101305045) (lf 1130517868967493702) (lf 15101305045) (lf 15101305045)) (node (lf 69826975031351) (lf 9076843001849941131286) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1155205) (lf 1139548161054572732) (lf 8707800060372300988486) (lf 1155205)) (node (lf 34637904994343) (lf 131954818023496) (lf 34637904994343) (lf 34637904994343)) (node (lf 1663051) (lf 1130522262853320712) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 8560027915313891016712) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828892453707914) (lf 3440925) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64325255864357) (lf 117659421818926) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309182611) (lf 1130534357884059662) (lf 16309182611) (lf 16309182611)) (node (lf 132507057627309) (lf 8707610877302113878028) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 237595) (lf 3178841) (lf 237595) (lf 237595)) (node (lf 16711622839) (lf 6641611587432091074604) (lf 16711622839) (lf 16711622839)) (node (lf 12691900403601495457864) (lf 1130512369261789222) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1085498367919587504) (lf 8560262105793049591822) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 127005875364007) (lf 94568469331996) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325151) (lf 9150503900445091135552) (lf 17114325151) (lf 17114325151)) (node (lf 6376054815) (lf 1130531063778312272) (lf 6376054815) (lf 6376054815)) (node (lf 140204310421719) (lf 9002803831672416895012) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 10134560903) (lf 8523849793) (lf 9076770976141740277840) (lf 10134560903)) (node (lf 131403519221903) (lf 136354475212896) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906480331) (lf 1130493675819008012) (lf 15906480331) (lf 15906480331)) (node (lf 13282196226605860028488) (lf 9076626821371245559816) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 95668115988614) (lf 3227943) (lf 95668115988614) (lf 95668115988614)) (node (lf 9002857885867424759956) (lf 105565330604086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771093) (lf 1130531059751780372) (lf 134704738771093) (lf 134704738771093)) (node (lf 69826438291503) (lf 8707908114877520871436) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12684861581) (lf 3228009) (lf 12684861581) (lf 12684861581)) (node (lf 1564827) (lf 9298239971626505338924) (lf 1564827) (lf 1564827)) (node (lf 1117015867454570696) (lf 1130504673351368752) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 68727597867061) (lf 7674737328758622568468) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15637880997) (lf 139648580960286) (lf 15637880997) (lf 15637880997)) (node (lf 15369674957) (lf 9150548940839411433544) (lf 15369674957) (lf 15369674957)) (node (lf 123709890961617) (lf 1108004265991782488) (lf 123709890961617) (lf 123709890961617)) (node (lf 66528440393785) (lf 8781587017975575740452) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 145140366778372) (lf 7584096321) (lf 145140366778372) (lf 145140366778372)) (node (lf 1369129474381430828) (lf 136349911810076) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7449747471) (lf 1130533258238197772) (lf 7449747471) (lf 7449747471)) (node (lf 9150666052579048063176) (lf 8781695088973470040072) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 46731190509587) (lf 3424567) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669491) (lf 139650862661696) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748167) (lf 1130522263792844822) (lf 119311441748167) (lf 119311441748167)) (node (lf 1974385) (lf 6125057700878335901710) (lf 1974385) (lf 1974385))) (node (node (lf 15100797085) (lf 3277175) (lf 15100797085) (lf 15100797085)) (node (lf 8389107757) (lf 9372026949020989390894) (lf 8389107757) (lf 8389107757)) (node (lf 1728715) (lf 1130538758212337712) (lf 1728715) (lf 1728715)) (node (lf 136905641205941) (lf 7305649325995941199894) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11745452171) (lf 112161863598126) (lf 11745452171) (lf 11745452171)) (node (lf 1035945575462789254) (lf 9298240000213807661152) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1990891) (lf 1108015258960576620) (lf 1990891) (lf 1990891)) (node (lf 66527500640313) (lf 9076861025044543668262) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 872488965) (lf 2089211) (lf 8560181064089500958776) (lf 872488965)) (node (lf 130304007577765) (lf 109964048269376) (lf 130304007577765) (lf 130304007577765)) (node (lf 119310502125705) (lf 738675560167014408) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449944167) (lf 6789068426640514777096) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887652997285959254020) (lf 3162383) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12148170899) (lf 116559775957036) (lf 12148170899) (lf 12148170899)) (node (lf 123159329734856) (lf 1130504671069667342) (lf 123159329734856) (lf 123159329734856)) (node (lf 110016824881924623227781164) (lf 6493992581253686394892) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10256777044238822162438) (lf 3342663) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 66524816023607) (lf 138553498501216) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798002144061472918) (lf 972867689868099620) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 111225344864161882050265136) (lf 8781478919489890746382) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1368103) (lf 1490998) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 9371909859828724056118) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 1130531063107223622) (lf 14832804045) (lf 14832804045)) (node (lf 113038991888536552793096246) (lf 7305658340891777351716) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 1105927) (lf 8523800687) (lf 8560262136579375169606) (lf 1105927)) (node (lf 25841409253391) (lf 116561923440716) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980235) (lf 1130533257969762312) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 6789194527430081380360) (lf 16040911015) (lf 16040911015))) (node (node (lf 25840603750411) (lf 3408159) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593337364) (lf 139649654702126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262711230546) (lf 1130485979774369812) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104127393965) (lf 8560081960708442816524) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1269907) (lf 3359067) (lf 1269907) (lf 1269907)) (node (lf 16711688377) (lf 7822230229749414133804) (lf 16711688377) (lf 16711688377)) (node (lf 119311441764553) (lf 1130522264866586662) (lf 119311441764553) (lf 119311441764553)) (node (lf 1990771) (lf 9076861011850404134926) (lf 1990771) (lf 1990771))) (node (node (lf 11208532105) (lf 112160655638556) (lf 11208532105) (lf 11208532105)) (node (lf 11806208975238779568176) (lf 9371900858127027437632) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101321431) (lf 1130534362313244752) (lf 15101321431) (lf 15101321431)) (node (lf 140204310323383) (lf 7969822192339821985828) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 11208351879) (lf 8523751521) (lf 8781713142954398154832) (lf 11208351879)) (node (lf 131403384938639) (lf 139654083887216) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906513101) (lf 1130500272888872972) (lf 15906513101) (lf 15906513101)) (node (lf 16712016103) (lf 8707754990291166740488) (lf 16712016103) (lf 16712016103))) (node (node (lf 3422724115) (lf 3375405) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 117659958689846) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 1130534358286712852) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192090799) (lf 6051198666989325418510) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302559) (lf 3506539) (lf 1302559) (lf 1302559)) (node (lf 2056371) (lf 7379517380278345973806) (lf 2056371) (lf 2056371)) (node (lf 778323) (lf 1130517867491098672) (lf 778323) (lf 778323)) (node (lf 112434676557187077582389332) (lf 7969930269934786052116) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 15637815433) (lf 105564659515436) (lf 15637815433) (lf 15637815433)) (node (lf 116561924391044) (lf 9298276015816687157320) (lf 116561924391044) (lf 116561924391044)) (node (lf 1013431976714764496) (lf 1071984265065775208) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 66528440295513) (lf 8707836070477622345764) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 11879702701) (lf 98966650126366) (lf 11879702701) (lf 11879702701)) (node (lf 12322920488879407054918) (lf 1130537656284774412) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 109412288176133265261412394) (lf 9003074032256896827400) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 99516339626131) (lf 3277113) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669479) (lf 116561923440716) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653084887) (lf 1130533258909286422) (lf 135804653084887) (lf 135804653084887)) (node (lf 7584211049) (lf 7674584203072756809742) (lf 7584211049) (lf 7584211049))) (node (node (lf 15033680028) (lf 3187075) (lf 15033680028) (lf 15033680028)) (node (lf 12953559197) (lf 9150449850652492824628) (lf 12953559197) (lf 12953559197)) (node (lf 1663131) (lf 1130517868027969592) (lf 1663131) (lf 1663131)) (node (lf 139104664330421) (lf 7305658333195195957270) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 26941055131685) (lf 138550143057966) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874311) (lf 9372081019704308629600) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 1130538762373087342) (lf 7852597349) (lf 7852597349)) (node (lf 136905775456473) (lf 7674737344151785357360) (lf 136905775456473) (lf 136905775456473)))))) (node (node (node (node (node (lf 155653) (lf 136905641107641) (lf 9002902917461288992816) (lf 155653)) (node (lf 59926672416781) (lf 112162266251316) (lf 59926672416781) (lf 59926672416781)) (node (lf 57730333810761) (lf 127553751703656) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906709733) (lf 6051162634893771505672) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 132504104607919) (lf 116558836432926) (lf 132504104607919) (lf 132504104607919)) (node (lf 5436448841) (lf 675618017685717006) (lf 5436448841) (lf 5436448841)) (node (lf 16040943787) (lf 7969633027961332547596) (lf 16040943787) (lf 16040943787))) (node (node (lf 954862087519248530) (lf 3473723) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015642742935) (lf 139651667968076) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164807) (lf 1107970730551590934) (lf 135804116164807) (lf 135804116164807)) (node (lf 62129856716849) (lf 9002749776382260445198) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1351717) (lf 3359103) (lf 1351717) (lf 1351717)) (node (lf 12684992669) (lf 9298276004821570879540) (lf 12684992669) (lf 12684992669)) (node (lf 8389402717) (lf 1130533261190987832) (lf 8389402717) (lf 8389402717)) (node (lf 9298262528114529304756) (lf 7969930271034297679894) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 2483200005) (lf 8389566557) (lf 8560226100085774745656) (lf 2483200005)) (node (lf 8707709976289488486564) (lf 136352327729216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638143177) (lf 828747552714588168) (lf 15638143177) (lf 15638143177)) (node (lf 7449927751) (lf 8707529810309797806088) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552835723) (lf 3326229) (lf 112711552835723) (lf 112711552835723)) (node (lf 1089971177462849682) (lf 139649520484396) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1728595) (lf 972862741193359374) (lf 1728595) (lf 1728595)) (node (lf 139104127639725) (lf 8560027917512914272268) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 819742003734659206) (lf 3244369) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1405189058732695606) (lf 139654620758136) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 66526426882133) (lf 1098968479434702884) (lf 66526426882133) (lf 66526426882133)) (node (lf 132507192074417) (lf 9076689875064563744782) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1324114369164140550) (lf 1753174) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 12953575583) (lf 9298276005921082507318) (lf 12953575583) (lf 12953575583)) (node (lf 16980353181) (lf 1098987171132375110) (lf 16980353181) (lf 16980353181)) (node (lf 136905775538359) (lf 6789194542823244169252) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 1543626759) (lf 1148555360443678910) (lf 9003056051943247773766) (lf 1543626759)) (node (lf 91276186993368266130636814) (lf 139651667968076) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928820162573) (lf 1107970729612066824) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 8707655911099364409352) (lf 1908841) (lf 1908841))) (node (node (lf 9961448981879698046982) (lf 3178789) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 103916265447573) (lf 116560312827956) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443416787) (lf 1130504671472320532) (lf 16443416787) (lf 16443416787)) (node (lf 9298226494919463764140) (lf 7969885229540465754124) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10478164980977407000588) (lf 3375457) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564861) (lf 9298023798844391161900) (lf 1564861) (lf 1564861)) (node (lf 123709622493385) (lf 1071947981182058534) (lf 123709622493385) (lf 123709622493385)) (node (lf 16577880275) (lf 8560027921910960783380) (lf 16577880275) (lf 16577880275))) (node (node (lf 12416508041) (lf 139648446742556) (lf 12416508041) (lf 12416508041)) (node (lf 869299194305118384) (lf 9150666030031676768320) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17114587295) (lf 1044953871208480856) (lf 17114587295) (lf 17114587295)) (node (lf 9150697582724241866934) (lf 8560181053094384680996) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 7305658333200028598407) (lf 8389599297) (lf 9003074076237361938520) (lf 7305658333200028598407)) (node (lf 8781505959783715618958) (lf 94568469331996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15906480269) (lf 936833944040112140) (lf 15906480269) (lf 15906480269)) (node (lf 136904835899593) (lf 8560226073697495678984) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14161191059) (lf 3506479) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508503) (lf 109964048269376) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 1130494776001740822) (lf 65426915254295) (lf 65426915254295)) (node (lf 140203773452463) (lf 6051207674188580175886) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12819095703) (lf 3457393) (lf 12819095703) (lf 12819095703)) (node (lf 4362575925) (lf 9297978763947629002798) (lf 4362575925) (lf 4362575925)) (node (lf 1810635) (lf 1062946279485440048) (lf 1810635) (lf 1810635)) (node (lf 136905641320629) (lf 8707836061681529323540) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1044936279761125512) (lf 131952938975276) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5839069255) (lf 9298276022413756923988) (lf 5839069255) (lf 5839069255)) (node (lf 942183) (lf 1130538761970434152) (lf 942183) (lf 942183)) (node (lf 8121131065) (lf 9076861023945032040484) (lf 8121131065) (lf 8121131065))))) (node (node (node (node (lf 1138821) (lf 1121531563521802424) (lf 8560262124484747264048) (lf 1138821)) (node (lf 90673421238059478307651620) (lf 138550545711156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027399367) (lf 1130480481410842632) (lf 14027399367) (lf 14027399367)) (node (lf 16443613413) (lf 7969624018563054534664) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 3227913) (lf 13624270987) (lf 13624270987)) (node (lf 16174817457) (lf 139648580960286) (lf 16174817457) (lf 16174817457)) (node (lf 7584096337) (lf 738668412469018638) (lf 7584096337) (lf 7584096337)) (node (lf 68727060930605) (lf 6051198665889813790732) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1237015) (lf 3375425) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 138552693194836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 1130500274499485732) (lf 122609976533143) (lf 122609976533143)) (node (lf 7584194641) (lf 9076545759876487626766) (lf 7584194641) (lf 7584194641))) (node (node (lf 1315106070263537668) (lf 3244417) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1564735) (lf 9150485880549023481910) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 1107986673805738040) (lf 8389369933) (lf 8389369933)) (node (lf 69827109511223) (lf 8560262110191096102934) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 1122437) (lf 139104664527037) (lf 9076861034940148318264) (lf 1122437)) (node (lf 8707709976289488437388) (lf 116561655005256) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311039013001) (lf 936833943771676680) (lf 119311039013001) (lf 119311039013001)) (node (lf 6912794663) (lf 8707538817509052563464) (lf 6912794663) (lf 6912794663))) (node (node (lf 774704907278172292) (lf 3326231) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 29140480991253) (lf 109962840309806) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916691) (lf 1062934733740933134) (lf 14295916691) (lf 14295916691)) (node (lf 132507057823917) (lf 7305658327697637818380) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 963870386419851398) (lf 3424599) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 136901614297269) (lf 7895981169550786134046) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526963769429) (lf 828753601303609382) (lf 66526963769429) (lf 66526963769429)) (node (lf 132507057660081) (lf 8781587005880947834894) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12282290311) (lf 2064508) (lf 12282290311) (lf 12282290311)) (node (lf 17114325175) (lf 8855337980866691924032) (lf 17114325175) (lf 17114325175)) (node (lf 6510338079) (lf 972891879123910736) (lf 6510338079) (lf 6510338079)) (node (lf 136905775440087) (lf 8560081973902582349860) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 4764917767) (lf 8523849849) (lf 8560262142076933308496) (lf 4764917767)) (node (lf 97318524477583) (lf 131955757547606) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432139) (lf 1130484879725854732) (lf 14027432139) (lf 14027432139)) (node (lf 13282160193960349040712) (lf 7674674271766769500168) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 86871016292486) (lf 3309861) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702322458773) (lf 136351522422836) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510599237781) (lf 1130517865612050452) (lf 121510599237781) (lf 121510599237781)) (node (lf 69826572574767) (lf 8560262104693537964044) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10537312397) (lf 3195235) (lf 10537312397) (lf 10537312397)) (node (lf 2056381) (lf 9298077842039919706156) (lf 2056381) (lf 2056381)) (node (lf 1008925627905638600) (lf 1107976778201088038) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2007157) (lf 9076590799171296296980) (lf 2007157) (lf 2007157))) (node (node (lf 11879620745) (lf 131951999451166) (lf 11879620745) (lf 11879620745)) (node (lf 15369674953) (lf 9372062987713613070400) (lf 15369674953) (lf 15369674953)) (node (lf 123710025179345) (lf 1071975468972752984) (lf 123710025179345) (lf 123710025179345)) (node (lf 8121147509) (lf 7969930278730879074340) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 1188989884648439812) (lf 8121098337) (lf 9076861061328427384936) (lf 1188989884648439812)) (node (lf 62125695688749) (lf 112160655638556) (lf 62125695688749) (lf 62125695688749)) (node (lf 7449747527) (lf 1044920335097200652) (lf 7449747527) (lf 7449747527)) (node (lf 16712081641) (lf 8560262102494514708488) (lf 16712081641) (lf 16712081641))) (node (node (lf 7748434236364146507923) (lf 3309873) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 131954281152576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 891797948437413910) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144046262788374702) (lf 7674521152677973508110) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 122606218043535) (lf 3342709) (lf 122606218043535) (lf 122606218043535)) (node (lf 4094074909) (lf 9150485876150976970798) (lf 4094074909) (lf 4094074909)) (node (lf 1827019) (lf 1098975076504469552) (lf 1827019) (lf 1827019)) (node (lf 139104933028053) (lf 6125057705276382412822) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 11745468587) (lf 100067235512366) (lf 11745468587) (lf 11745468587)) (node (lf 126458200129735) (lf 9371954913417183887446) (lf 126458200129735) (lf 126458200129735)) (node (lf 1990885) (lf 1130537662727225452) (lf 1990885) (lf 1990885)) (node (lf 8121032793) (lf 8707800042780114944038) (lf 8121032793) (lf 8121032793))))) (node (node (node (node (lf 1204363) (lf 1024123) (lf 8781713125362212110384) (lf 1204363)) (node (lf 130304007577771) (lf 112162400469046) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311039013063) (lf 1130484879457419272) (lf 119311039013063) (lf 119311039013063)) (node (lf 16443547813) (lf 8707502788712033533960) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957888523) (lf 3457291) (lf 24740957888523) (lf 24740957888523)) (node (lf 3691405331) (lf 105564659515436) (lf 3691405331) (lf 3691405331)) (node (lf 132505178579145) (lf 792718756098211854) (lf 132505178579145) (lf 132505178579145)) (node (lf 110016824881924623630630956) (lf 6124994649384040972300) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 47832447049751) (lf 3162439) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 138552827412566) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 936838892849070116) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7584161841) (lf 7674674275065304383502) (lf 7584161841) (lf 7584161841))) (node (node (lf 12148056197) (lf 1409068) (lf 12148056197) (lf 12148056197)) (node (lf 4228309039) (lf 8855401025763917086774) (lf 4228309039) (lf 4228309039)) (node (lf 15101305037) (lf 972886381565771846) (lf 15101305037) (lf 15101305037)) (node (lf 113039213253971786519593046) (lf 9076861016248450646038) (lf 113039213253971786519593046) (lf 113039213253971786519593046)))) (node (node (node (lf 11074183301) (lf 1139548160517701820) (lf 8781587036667273412678) (lf 11074183301)) (node (lf 26941189316623) (lf 136352864600136) (lf 26941189316623) (lf 26941189316623)) (node (lf 630859) (lf 1044920334828765192) (lf 630859) (lf 630859)) (node (lf 15638257831) (lf 8707601867903835865096) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046286980775231620) (lf 3473693) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64325255864341) (lf 131953073193006) (lf 64325255864341) (lf 64325255864341)) (node (lf 1089988771796639890) (lf 1098963530759962638) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 139104127590605) (lf 7305703363693911605260) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 253979) (lf 3277145) (lf 253979) (lf 253979)) (node (lf 12953526453) (lf 6715398563727063498796) (lf 12953526453) (lf 12953526453)) (node (lf 12691900407449987498056) (lf 936839992360697894) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1085498367919390896) (lf 8707836058382994440206) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1035927981531652230) (lf 98966515908636) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1581121) (lf 9371864829330008408128) (lf 1581121) (lf 1581121)) (node (lf 1040479) (lf 1062963871671484496) (lf 1040479) (lf 1040479)) (node (lf 140204310421687) (lf 9076590807967389319204) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 11208302727) (lf 8523817073) (lf 8707908152260916215888) (lf 11208302727)) (node (lf 131403384971431) (lf 139653010145376) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758980237) (lf 747682759690207244) (lf 13758980237) (lf 13758980237)) (node (lf 136905372803303) (lf 7674737322161552801800) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 783713206178758790) (lf 3260711) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002839869819446395028) (lf 109963377180726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443482325) (lf 1062934734143586324) (lf 16443482325) (lf 16443482325)) (node (lf 8523735087) (lf 9003056020057410568204) (lf 8523735087) (lf 8523735087))) (node (node (lf 14832345229) (lf 3260777) (lf 14832345229) (lf 14832345229)) (node (lf 2056383) (lf 9372026947921477763116) (lf 2056383) (lf 2056383)) (node (lf 1117015867454554312) (lf 891809493645049904) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 66528305913909) (lf 8560181044298291658772) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 15637717129) (lf 95669054717996) (lf 15637717129) (lf 15637717129)) (node (lf 14295867525) (lf 9150593976835685220424) (lf 14295867525) (lf 14295867525)) (node (lf 15101305049) (lf 1130538760896692312) (lf 15101305049) (lf 15101305049)) (node (lf 8121147497) (lf 9002947946860493013028) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 13490004103) (lf 14167666970339759226976) (lf 13490004103) (lf 13490004103)) (node (lf 1369155862660497452) (lf 139648446742556) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 5033746447) (lf 1071941932861472780) (lf 5033746447) (lf 5033746447)) (node (lf 1925227) (lf 9003056017858387312648) (lf 1925227) (lf 1925227))) (node (node (lf 46732801187861) (lf 3506487) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091735) (lf 117661166649416) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415315) (lf 1044920335768289302) (lf 135804250415315) (lf 135804250415315)) (node (lf 62129856946281) (lf 6493992582353198022670) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15101075615) (lf 3309943) (lf 15101075615) (lf 15101075615)) (node (lf 8389107741) (lf 9372062977818008420398) (lf 8389107741) (lf 8389107741)) (node (lf 2056403) (lf 891813891691561016) (lf 2056403) (lf 2056403)) (node (lf 136905641074869) (lf 7674584207470803320854) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 15772016811) (lf 117659421818926) (lf 15772016811) (lf 15772016811)) (node (lf 126458200121478) (lf 9372026976508780085344) (lf 126458200121478) (lf 126458200121478)) (node (lf 133056612319460) (lf 1130538762238869612) (lf 133056612319460) (lf 133056612319460)) (node (lf 136905775554793) (lf 7305739412282139934768) (lf 136905775554793) (lf 136905775554793))))) (node (node (node (node (lf 1409359877) (lf 2056435) (lf 8707755016679445807160) (lf 1409359877)) (node (lf 103915728511117) (lf 112163071557696) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595147913) (lf 747682759421771784) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986815079) (lf 7305577260705321746440) (lf 7986815079) (lf 7986815079))) (node (node (lf 9887797112474035109892) (lf 3244303) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16308936883) (lf 117659287601196) (lf 16308936883) (lf 16308936883)) (node (lf 131955422757064) (lf 891797947900542990) (lf 131955422757064) (lf 131955422757064)) (node (lf 139104396091627) (lf 6789140486433576091660) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10256777044239291965446) (lf 3457357) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 66524816023605) (lf 136355548954736) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076798001593970114710) (lf 1044925283906158628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507192107241) (lf 9076626824669780443150) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 30239724199943) (lf 1572928) (lf 30239724199943) (lf 30239724199943)) (node (lf 8523341871) (lf 9150593966940080570422) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 1062958374113345606) (lf 16980353237) (lf 16980353237)) (node (lf 113039213253971785714155574) (lf 7674593222366639472676) (lf 113039213253971785714155574) (lf 113039213253971785714155574)))) (node (node (node (lf 1006706695) (lf 115457101795695841518534718) (lf 8707836089169320017990) (lf 1006706695)) (node (lf 61026049810471) (lf 123158993305676) (lf 61026049810471) (lf 61026049810471)) (node (lf 128656552321162) (lf 1071941932593037320) (lf 128656552321162) (lf 128656552321162)) (node (lf 16577781959) (lf 7305703361494888349704) (lf 16577781959) (lf 16577781959))) (node (node (lf 2080497675) (lf 3440927) (lf 2080497675) (lf 2080497675)) (node (lf 101716973740197) (lf 100067638165556) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544200349672429731860) (lf 747682760227078164) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 9298240007368016167116) (lf 8707655913298387664908) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1269899) (lf 3391835) (lf 1269899) (lf 1269899)) (node (lf 1116998273120780468) (lf 8264952087519248678956) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136903762043093) (lf 1044926383417786406) (lf 136903762043093) (lf 136903762043093)) (node (lf 7986913395) (lf 6125057704176870785044) (lf 7986913395) (lf 7986913395))) (node (node (lf 15637733541) (lf 116558702215196) (lf 15637733541) (lf 15637733541)) (node (lf 12953575609) (lf 8855446067257749012544) (lf 12953575609) (lf 12953575609)) (node (lf 17114603743) (lf 1098992668690514000) (lf 17114603743) (lf 17114603743)) (node (lf 140204310192311) (lf 8560118002699601379364) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13355835527) (lf 8523751489) (lf 9003074071839315427408) (lf 13355835527)) (node (lf 7010555477762724118670) (lf 138555109113976) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432077) (lf 828747552983023628) (lf 14027432077) (lf 14027432077)) (node (lf 15638257865) (lf 8781541966586139164680) (lf 15638257865) (lf 15638257865))) (node (node (lf 5570207763) (lf 3391789) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796967) (lf 131953610063926) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 1130537656821645332) (lf 1761367) (lf 1761367)) (node (lf 140203907735783) (lf 6493920524759159963662) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10551960982613777399830) (lf 3195245) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1400987) (lf 7896026214343152943150) (lf 1400987) (lf 1400987)) (node (lf 680011) (lf 972874286937866288) (lf 680011) (lf 680011)) (node (lf 112434676557187077582389300) (lf 8560226080294565445652) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 15637880969) (lf 109962706092076) (lf 15637880969) (lf 15637880969)) (node (lf 125358017413252) (lf 9372062992111659581512) (lf 125358017413252) (lf 125358017413252)) (node (lf 843877) (lf 1130534363923857512) (lf 843877) (lf 843877)) (node (lf 66528440295481) (lf 8781623046772594769956) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1006739467) (lf 3195139) (lf 1006739467) (lf 1006739467)) (node (lf 106114751783085) (lf 100066161770526) (lf 106114751783085) (lf 106114751783085)) (node (lf 12322848423588385046542) (lf 1107970729880502284) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16040960235) (lf 9076861008551869251592) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626117) (lf 3309881) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669463) (lf 117661435084876) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881943) (lf 1071941933532561430) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129856913489) (lf 7969732108252646506510) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 123158188507292) (lf 3219847) (lf 123158188507292) (lf 123158188507292)) (node (lf 16980123837) (lf 9298023803242437673012) (lf 16980123837) (lf 16980123837)) (node (lf 9224371956932425629850) (lf 1130522266074546232) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9298276040563618513108) (lf 9002839852772854530070) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 24741897609229) (lf 139649654702126) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453641) (lf 9298276037806919712880) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258149) (lf 1108019659154571380) (lf 7047258149) (lf 7047258149)) (node (lf 136905775456441) (lf 7969885249331675054128) (lf 136905775456441) (lf 136905775456441)))))) (node (node (node (node (node (lf 90119) (lf 136904835801273) (lf 7969930285327948841008) (lf 90119)) (node (lf 33538124849165) (lf 116560312827956) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933703852041) (lf 129752774959212) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443580645) (lf 6124949611188743929864) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476770955) (lf 3482023) (lf 11476770955) (lf 11476770955)) (node (lf 12953460909) (lf 131951999451166) (lf 12953460909) (lf 12953460909)) (node (lf 6510223437) (lf 1130485979371716622) (lf 6510223437) (lf 6510223437)) (node (lf 9224444023324234301610) (lf 8559928838321111941132) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 954862087049461892) (lf 3506491) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135801968320663) (lf 117661971955796) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 1130538756467507222) (lf 118211661586583) (lf 118211661586583)) (node (lf 7584194665) (lf 9076536752677232869390) (lf 7584194665) (lf 7584194665))) (node (node (lf 1315079681447600132) (lf 3383707) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 16980091053) (lf 9372062981116543303732) (lf 16980091053) (lf 16980091053)) (node (lf 6510321693) (lf 1071957876786708536) (lf 6510321693) (lf 6510321693)) (node (lf 9298276040562678857908) (lf 8707800033984021921814) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 9463472261) (lf 8389566525) (lf 8781587028970692018232) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 138551351017536) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564270217) (lf 1130504670667014152) (lf 14564270217) (lf 14564270217)) (node (lf 7449927719) (lf 9076464691784659927048) (lf 7449927719) (lf 7449927719))) (node (node (lf 112710479093893) (lf 3162391) (lf 112710479093893) (lf 112710479093893)) (node (lf 1482805) (lf 98967723868206) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 1130522263255973902) (lf 5839167571) (lf 5839167571)) (node (lf 130307900154029) (lf 8707601870102859120652) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 963857191810515078) (lf 3391829) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1405189058732695604) (lf 139654889193596) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 53332287348809) (lf 1107975678689460260) (lf 53332287348809) (lf 53332287348809)) (node (lf 132507191877809) (lf 7969930266636251168782) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12282355879) (lf 1835104) (lf 12282355879) (lf 12282355879)) (node (lf 17114341567) (lf 9372062982216054931510) (lf 17114341567) (lf 17114341567)) (node (lf 6510338135) (lf 1130537660177088582) (lf 6510338135) (lf 6510338135)) (node (lf 140204444672231) (lf 7305703376888051138596) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 2617368583) (lf 1148555360443547838) (lf 9076843028238220197958) (lf 2617368583)) (node (lf 91277957943850287122169870) (lf 136353669906516) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249052440094493458444) (lf 1130538755527983112) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 66528037642341) (lf 8781442887394336833544) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 96217938911371) (lf 3195173) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973625493) (lf 117659824472116) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916693) (lf 891797948303196180) (lf 14295916693) (lf 14295916693)) (node (lf 9298240007367613317292) (lf 8560181039900245147660) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10478164998020038606868) (lf 3408225) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548467) (lf 7527172396562072010796) (lf 1548467) (lf 1548467)) (node (lf 136904298930389) (lf 1130534359494672422) (lf 136904298930389) (lf 136904298930389)) (node (lf 16577880243) (lf 7674638249566820237332) (lf 16577880243) (lf 16577880243))) (node (node (lf 15637880999) (lf 105563719991326) (lf 15637880999) (lf 15637880999)) (node (lf 14295867593) (lf 9298239982621621616704) (lf 14295867593) (lf 14295867593)) (node (lf 1843297) (lf 1130531064315183192) (lf 1843297) (lf 1843297)) (node (lf 9372063017957162926262) (lf 8707755005684329529380) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1122313) (lf 8389533793) (lf 9076861052532334362712) (lf 1122313)) (node (lf 8781505959233624260750) (lf 95667980976156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 1130517865075179532) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16712016101) (lf 8707800026287440527368) (lf 16712016101) (lf 16712016101))) (node (node (lf 12013723795) (lf 3178801) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 112163071557696) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 792718756635082774) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144046262788374758) (lf 6124994650483552600078) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 14966579351) (lf 3482023) (lf 14966579351) (lf 14966579351)) (node (lf 4362575917) (lf 9371765740242601426990) (lf 4362575917) (lf 4362575917)) (node (lf 2056413) (lf 1130533260654116912) (lf 2056413) (lf 2056413)) (node (lf 139104664576213) (lf 8707908119275567382548) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1044936280432230536) (lf 136350985551916) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12027736550504451858438) (lf 9372062998708729348180) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1594336947366314084) (lf 1071986464089030764) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 66528306077785) (lf 7305739406784581795878) (lf 66528306077785) (lf 66528306077785))))) (node (node (node (node (lf 1204357) (lf 9187586568371679461560) (lf 8707836077074692112432) (lf 1204357)) (node (lf 90673421238059478307651596) (lf 139650057355316) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564270279) (lf 698136016694919176) (lf 14564270279) (lf 14564270279)) (node (lf 1941733) (lf 8559919828922833928200) (lf 1941733) (lf 1941733))) (node (node (lf 13624500363) (lf 3260681) (lf 13624500363) (lf 13624500363)) (node (lf 1080969475564880044) (lf 95669054717996) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53331750395977) (lf 1130493675953225742) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722466349) (lf 6493920523659648335884) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 30238650327059) (lf 3408193) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076626847213796245654) (lf 139652204838996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068439) (lf 891802896575283236) (lf 135804653068439) (lf 135804653068439)) (node (lf 7584194609) (lf 8707655914397899292686) (lf 7584194609) (lf 7584194609))) (node (node (lf 12148121765) (lf 3342721) (lf 12148121765) (lf 12148121765)) (node (lf 4362592311) (lf 9298059833138968330294) (lf 4362592311) (lf 4362592311)) (node (lf 6241755165) (lf 1130538758749208632) (lf 6241755165) (lf 6241755165)) (node (lf 66528440148023) (lf 8707836062781040951318) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 10000375941) (lf 1139548161054703836) (lf 7969930297422576746566) (lf 10000375941)) (node (lf 1433647) (lf 117661166649416) (lf 1433647) (lf 1433647)) (node (lf 128107668906121) (lf 1130517864806744072) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 6493992579054663139336) (lf 16040927463) (lf 16040927463))) (node (node (lf 918820095354028164) (lf 3375389) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64324987412517) (lf 112161863598126) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309215443) (lf 1071934784021946382) (lf 16309215443) (lf 16309215443)) (node (lf 139104396091597) (lf 7969741114352389636108) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7896026205551422750854) (lf 3473751) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526455) (lf 9297978755151535980574) (lf 12953526455) (lf 12953526455)) (node (lf 103972048137830297584173128) (lf 1130504672680280102) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 132506789224625) (lf 9002947934765865107470) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 15503646887) (lf 2080894) (lf 15503646887) (lf 15503646887)) (node (lf 12819226783) (lf 9298059838636526469184) (lf 12819226783) (lf 12819226783)) (node (lf 778327) (lf 1130522267685158992) (lf 778327) (lf 778327)) (node (lf 136905775440055) (lf 8707655926492527198244) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 4765048839) (lf 8523849841) (lf 8707836094666878156880) (lf 4765048839)) (node (lf 131403519221927) (lf 136353804124246) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323595) (lf 698140415009931276) (lf 130306155323595) (lf 130306155323595)) (node (lf 13282196222757368004680) (lf 8560117987306438590472) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 95667109314694) (lf 3162407) (lf 95667109314694) (lf 95667109314694)) (node (lf 6936804533563976614036) (lf 138550545711156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443449557) (lf 1130522263658627092) (lf 16443449557) (lf 16443449557)) (node (lf 7584210991) (lf 8707836057283482812428) (lf 7584210991) (lf 7584210991))) (node (node (lf 12684861589) (lf 3178857) (lf 12684861589) (lf 12684861589)) (node (lf 1564851) (lf 9150593961442522431532) (lf 1564851) (lf 1564851)) (node (lf 1117015867454570708) (lf 1130538757541249062) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 68727329415221) (lf 7305739396888977145876) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 15637815461) (lf 136350046027806) (lf 15637815461) (lf 15637815461)) (node (lf 14295834757) (lf 9372081002112122585152) (lf 14295834757) (lf 14295834757)) (node (lf 15101321433) (lf 1130534362850115672) (lf 15101321433) (lf 15101321433)) (node (lf 66528440393833) (lf 8560226089090658467876) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1188989884648439812) (lf 8121098305) (lf 9076870070726705397868) (lf 1188989884648439812)) (node (lf 62126769446959) (lf 116558702215196) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436399631) (lf 1130531059214909452) (lf 5436399631) (lf 5436399631)) (node (lf 16175145161) (lf 8707836055084459556872) (lf 16175145161) (lf 16175145161))) (node (node (lf 1220629) (lf 3424565) (lf 1220629) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 136352327729216) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511405016791359471638) (lf 1130512368188047382) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1144046262788341934) (lf 7969669057857863204878) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 8191210140077751713934) (lf 3211639) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107765) (lf 9150548926545760272430) (lf 8389107765) (lf 8389107765)) (node (lf 2056415) (lf 1130537658700693552) (lf 2056415) (lf 2056415)) (node (lf 139104933028021) (lf 6493992586751244533782) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11611234443) (lf 105564793733166) (lf 11611234443) (lf 11611234443)) (node (lf 117661167575174) (lf 9298276023513268551766) (lf 117661167575174) (lf 117661167575174)) (node (lf 1925351) (lf 1108015258624950299) (lf 1925351) (lf 1925351)) (node (lf 8121032761) (lf 8707836071577133973542) (lf 8121032761) (lf 8121032761))))) (node (node (node (node (lf 80273610948740) (lf 1040507) (lf 9076861030542101807152) (lf 80273610948740)) (node (lf 95119232770189) (lf 136351656640566) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035271) (lf 698140414741495816) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876133) (lf 9076437670186895654920) (lf 1876133) (lf 1876133))) (node (node (lf 42334217674757) (lf 3195149) (lf 42334217674757) (lf 42334217674757)) (node (lf 7717969971) (lf 109962706092076) (lf 7717969971) (lf 7717969971)) (node (lf 132506252353741) (lf 1130500273023090702) (lf 132506252353741) (lf 132506252353741)) (node (lf 110016824881924623630434348) (lf 6493929530858903093260) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10256632915856606773254) (lf 3260743) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35737953558581) (lf 131956428636256) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571222) (lf 936838890701586468) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 62129454063665) (lf 7969822180245194080270) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 15369412773) (lf 1425454) (lf 15369412773) (lf 15369412773)) (node (lf 4228309023) (lf 9150548930943806783542) (lf 4228309023) (lf 4228309023)) (node (lf 16980386013) (lf 1130522267014070342) (lf 16980386013) (lf 16980386013)) (node (lf 113039213253971786519593014) (lf 6494001601647080685604) (lf 113039213253971786519593014) (lf 113039213253971786519593014)))) (node (node (node (lf 1220741) (lf 9335178535360133824700) (lf 9002947965552190685254) (lf 1220741)) (node (lf 61026184060967) (lf 138551887888456) (lf 61026184060967) (lf 61026184060967)) (node (lf 614411) (lf 1130531058946473992) (lf 614411) (lf 614411)) (node (lf 16577847527) (lf 7305658325498614562824) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828892453707908) (lf 3522845) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64324987297813) (lf 136351119769646) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 1107970730014720014) (lf 1744981) (lf 1744981)) (node (lf 139104127590573) (lf 7674638245168773726220) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1286299) (lf 3293529) (lf 1286299) (lf 1286299)) (node (lf 136902151184565) (lf 7895990184446622285868) (lf 136902151184565) (lf 136902151184565)) (node (lf 12691900407449987481672) (lf 1130517866820010022) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1085498367650955440) (lf 8781623034677966864398) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11879637157) (lf 105563585773596) (lf 11879637157) (lf 11879637157)) (node (lf 4362575921) (lf 9150539929242110165056) (lf 4362575921) (lf 4362575921)) (node (lf 778271) (lf 1130533262801600592) (lf 778271) (lf 778271)) (node (lf 135805995245751) (lf 7305739405685070168100) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 13355786375) (lf 8523817057) (lf 9003056057440805912656) (lf 13355786375)) (node (lf 131403384971407) (lf 136355548954736) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871693) (lf 1130494775330652172) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175145191) (lf 7969885227341442498568) (lf 16175145191) (lf 16175145191))) (node (node (lf 1204243) (lf 3309863) (lf 1204243) (lf 1204243)) (node (lf 9002857884217955877012) (lf 112162400469046) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832803989) (lf 1130533258775068692) (lf 14832803989) (lf 14832803989)) (node (lf 110621361578709332567834670) (lf 9003074034455920082956) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 121506572181645) (lf 3309929) (lf 121506572181645) (lf 121506572181645)) (node (lf 1466539) (lf 9298276000423524368428) (lf 1466539) (lf 1466539)) (node (lf 761939) (lf 1130512369932877872) (lf 761939) (lf 761939)) (node (lf 68727329300533) (lf 8707754996888236507156) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12416589961) (lf 98967589650476) (lf 12416589961) (lf 12416589961)) (node (lf 15369609349) (lf 9371954905720602493000) (lf 15369609349) (lf 15369609349)) (node (lf 15101305041) (lf 1062977065811017832) (lf 15101305041) (lf 15101305041)) (node (lf 8121147481) (lf 9076734923155465437220) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 13490004101) (lf 14167666970339759226944) (lf 13490004101) (lf 13490004101)) (node (lf 1369155863667154990) (lf 94568603549726) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 6375923727) (lf 1130534357749841932) (lf 6375923727) (lf 6375923727)) (node (lf 7449976939) (lf 9076842994153359736840) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182981046450943836164) (lf 3178809) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802505339063) (lf 131954818023496) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441748119) (lf 1130531059885998102) (lf 119311441748119) (lf 119311441748119)) (node (lf 7584211053) (lf 6789140487533087719438) (lf 7584211053) (lf 7584211053))) (node (node (lf 15101075613) (lf 3342711) (lf 15101075613) (lf 15101075613)) (node (lf 12953559221) (lf 7896026217641687826484) (lf 12953559221) (lf 12953559221)) (node (lf 1728667) (lf 1130512370469748792) (lf 1728667) (lf 1728667)) (node (lf 139104664461525) (lf 7969732112650693017622) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1053937981860438154) (lf 131953073193006) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1646665) (lf 9298276029010826690656) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 1130537662861443182) (lf 1876069) (lf 1876069)) (node (lf 136905775554777) (lf 7674674293757002055728) (lf 136905775554777) (lf 136905775554777))))) (node (node (node (node (lf 2483101701) (lf 2056427) (lf 8781541992974418231352) (lf 2483101701)) (node (lf 130304007577741) (lf 116561118134336) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564335817) (lf 1130494775062216712) (lf 14564335817) (lf 14564335817)) (node (lf 7047274567) (lf 7674512142180183867400) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887797121270128132100) (lf 3424531) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12282388627) (lf 131952938975276) (lf 12282388627) (lf 12282388627)) (node (lf 131956429430988) (lf 1130512367651176462) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507057873101) (lf 7305649320498383061004) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118208171532435) (lf 3359055) (lf 118208171532435) (lf 118208171532435)) (node (lf 1405158271937331252) (lf 138554572243056) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1777753) (lf 1062939682415673380) (lf 1777753) (lf 1777753)) (node (lf 132507192107217) (lf 7674737325460087685134) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1324087980348203014) (lf 1638472) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 8523341855) (lf 9371954895824997842998) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 1130533262130511942) (lf 14832803997) (lf 14832803997)) (node (lf 113039213249465437307715638) (lf 7969741127546529169444) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 1543577607) (lf 140204310388959) (lf 9076770970644182138950) (lf 1543577607)) (node (lf 34637770711055) (lf 131955086458956) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 1130534357481406472) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 7674638242969750470664) (lf 16577781927) (lf 16577781927))) (node (node (lf 3154239499) (lf 3473695) (lf 3154239499) (lf 3154239499)) (node (lf 101716973740181) (lf 105565196386356) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632852) (lf 1130494775867523092) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298240007368016167084) (lf 9002803818478277361676) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1286173) (lf 3490139) (lf 1286173) (lf 1286173)) (node (lf 516147) (lf 9297969755648862617644) (lf 516147) (lf 516147)) (node (lf 123709622509769) (lf 1130531060959739942) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577896691) (lf 6493992585651732906004) (lf 16577896691) (lf 16577896691))) (node (node (lf 12416589991) (lf 131951865233436) (lf 12416589991) (lf 12416589991)) (node (lf 12953575601) (lf 9150593972437638709312) (lf 12953575601) (lf 12953575601)) (node (lf 15101321375) (lf 1130537660848177232) (lf 15101321375) (lf 15101321375)) (node (lf 9372063017957968363734) (lf 8707691955289546227748) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 11208417415) (lf 8523620417) (lf 9076861048134287851600) (lf 11208417415)) (node (lf 8781505959783715651750) (lf 139654620758136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323533) (lf 1130504670935449612) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803301) (lf 9002902895471056437256) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 82814444134824463330082835) (lf 3457325) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 34638441930791) (lf 136351656640566) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106587207) (lf 1130538756333289492) (lf 48934106587207) (lf 48934106587207)) (node (lf 132507192058031) (lf 7674512145478718750734) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10551960982613777399822) (lf 3244397) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056363) (lf 8264961095818015064110) (lf 2056363) (lf 2056363)) (node (lf 104576584825608356753915930) (lf 1130522265537675312) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 112434528969722038816768052) (lf 8707800032884510294036) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 828759099600830600) (lf 112161729380396) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 125358554284164) (lf 9150539935839179931724) (lf 125358554284164) (lf 125358554284164)) (node (lf 876645) (lf 1099005862830047336) (lf 876645) (lf 876645)) (node (lf 66528440164409) (lf 8707908128071660404772) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 2885787659) (lf 3219847) (lf 2885787659) (lf 2885787659)) (node (lf 132503030849709) (lf 105563719991326) (lf 132503030849709) (lf 132503030849709)) (node (lf 12322920488879407054862) (lf 1130538755796418572) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 15906726091) (lf 5534662810227242549260) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136348821) (lf 3359035) (lf 117110136348821) (lf 117110136348821)) (node (lf 100617327796375) (lf 131955086458956) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415303) (lf 1130534358420930582) (lf 135804250415303) (lf 135804250415303)) (node (lf 62129856913457) (lf 8560027918612425900046) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 123158188507292) (lf 3391869) (lf 123158188507292) (lf 123158188507292)) (node (lf 12685058221) (lf 9371810779537410097204) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 1044936279022436408) (lf 1810525) (lf 1810525)) (node (lf 9298276040563618513076) (lf 7674737329858134196246) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 33538393350181) (lf 100067638165556) (lf 33538393350181) (lf 33538393350181)) (node (lf 57730333745223) (lf 9372063014101892137072) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852630117) (lf 1130538762775740532) (lf 7852630117) (lf 7852630117)) (node (lf 136905775325369) (lf 8560181059691454447664) (lf 136905775325369) (lf 136905775325369)))))))
set_option maxRecDepth 524288 in
private def p41564 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x464903891695eb138c57a52318c5213ac1f3522fa3fa010c916c95700de48ae4a18890862318f402b83f2861f0c3c1a78310a453011403e8008a44f1df414e86c6a44b08bc069522385c606948d98650a443211c378521f846a068c06288d3243b25c444e521b8a020fca90cc00f0016049290bc00b024d48560d19213a35601ba908c62100960692907c73f0ff21f12906c0d905c20694905c11b24132354903c96311510b6602e83f085ab0b641a382d4a40b13fc1f65203884248063048672825b159c2b083ad108d04a6096801302511e1e3d591588f03038408046c78f0e17b43c046c38d8e17ac36151ff869a0d1442448df92ce237a8fec61f0c9d47ee30b8198a3f3131c2be51f78cfa1ba28fac08501590bde17b82f306c547ce1d583af0369028e30b819901f603fc00b80a307c147c61d48308a3df1fbc7995123a2460c9a8f6c90b12b13fa630f86211fd147ae0118209031547a60708106a3cf03fc16951e5810a02c28f1c0e1010a005a8f0c73f0f051f0e3e185f10f8d477e31f81b4a2db0e8c8b651dd8b2616541f049098686244c48448f392f223ca8edc78f0f162b8a8ecc225045a07bc05751d7810a02ba8eac13d026e02ba8e9c4ab0e9547464be8968a39f021406642bf857e04028e6c1ef002d472e8d68070a3930b8c0d251c780f6033a8e2c04f07cd25ae465896312d5470e14c8362a3830d2c1ae8222a37f00dc08151bd8c7617d28d5c6ed1111283607484f70969281e1fe91aa8ea346f45068751140d46f63a98755149146ee03688c7918e25f444551b992a623ae4b888eaa36f19348dac1a323671bb44a751b192f6239a8d5d19d235601b28d7c06d235b24548d5c97b1111450e0099142a35310241fd8c2aa34f07b412e492992f224a28d2c427234700b41ef51a18bea20748cfc7450af946764678915034a1e3c1f3519b884a19ca8ccc03707bd465e4bd8914a32b014c03c519384ba1baa8c8c9a5133604544c95189903a46228c7c8991191463637581ed06c5462e10a8362a3131d042be5187856217f48c2c0250319460e19188cf12f623da8c0c77b106545fe0708102a2fb10d42c18446816f17141d98848816702cc00680b6a2f7206c2e087bd108d45e609a839b0186057a8bbc3a722eb206c3d08846a2e71ddc3b385f4906b206c1d385bd108e18dc1be8597106a45c633e9166a2df16f45fd516d83da09f4131516b903216743b6883697f7206c1d3884897eb13b444288bc97872fd45e18bbd109e2f025facbfb17ea214c5f94bfb90ba21a45fd51698b4220d28b3c819106620d439f860d0be90416082800f0215459601b83da90ff002443f887ca2c71a0c21e50cb80c2432a8b0c81b0f42211c2b5874aa1971444865515f8c120f628aec6ff0c3619428adc5fd031545661d68844a21f18e488751578e4e034a8aac4ff07e5454e1408180a2a3131426a857ca29f171c0bf514d896e0f7a8a5c61b0df619428a4c37b02f5451e3cd85e10c9d45160b18127228700540665141830216640bc513f85420d8a89ec59b08cd44ee31983f2a2730a6418551378bae127c2d1817ea26b103c1f9512b82c644ac0655133806e041a898c037225f1364083512d8a020fd2895c015024d44a64bd894ea24f07e414750ef826e43ba892c0e10255212e40d884aa2472554890c96311f5447e01c8016a23b12a42be511b887a00341ee5119882243ea88bc60f08c20f8288ac97d114125864bd8960a22732cc658857ca223441c4a8510f881a0fc2886c61700720f72885c1632213049400a80caa20f25f4463510589ba14ca881c16301a14406153833ca1ff140420a83eea1fb105c87dc63307e143e642e8aa4a1ef140420a83f2a1eb038c1b150f3806a0b3408350e382c6438a048c13d012143c64b18934a1df15f41a68158a1db190412f50eba1563252874c015025d433e1d183c49173433c45c50e788fa439644388bea1c7033400a8124a1c3206c42450df8cfa1b9a86ec81b036a18ec31f884aa1b719041f850d981ce049286bc7470be943560708124a1a729fc0b98a6aa1a307b413d8262a19f261c4a250cd9642219c59350cb8c7a0fd2864c17502ee298a863c64107e9431632081b4a1870a1c1e2471b8fde1c6a859d0b3151922664b88898923f261c48f48a392c6228a4afc97112bd430639f877ca17f25c44c650bd8b2e42ee1c190b9903220d2496c8b1128d221e443892291bb260446e4885910a24b2498c931129223d285bc281078942d657990b382e229d2858c28106f24262857c8ef12f222ca856c33b0ce22042422c81b108942ae09c813d019942a633e86bea14f07b412f50a58c6219ca851c1ed0d72064c11250a18be217cc373509f8bd217ac373509d8c6e1f024b2c88712c9426e189835704cd42660f68228a10b42145195097887615f284ac00d0199424e48788b1930222c2848c18f06fe088a847c73f0f01423631c908b80c20fc2844c1ed06fe0d8a843c1330b22051a842c27113b9420e06189c89297063c11546ef8c260f7a376c97b119d034e37685ef0ddd0346068801101a521ee43d894b0bcd2626123898911c7259c471508181c2005a83fc4a909b541f60ca81e492ff26044bf507b921a41e64c388b8a0ef262c460c949118126164c38984a0eb179c4a7897b129541ce343835d0af9) (ReplayFast.packedGroup 6 0xc6c0da81c3045e3ea413b86f323354ab695692bea58f1f141838f7489d33f3c88c84e8a58b08dc7d452c3838e3ee295dc9390a65466625c91991e851e7645888ba8f3318cc95d45e58f3a17943cc52bb88220fca95cc62b05d6069294dc633252710641f849238e761cf47ea88010c0e1e0a274cfd11f9e3f0402192930f8e01b444988911216250c48d88d712460b6c8e38f9d09d23ee417d82f91fae48c47ba44e980863f3c3e3806d1126242c48d929b1eea48c4448894311ae248c16d91c71f3a13a447e8fd71f9e0b6c956c1c3255a3ea233cc0370cf14ab63e587e507723f5418f86070e7e0a9c955c4cf0f054a6e02187c700da22444a188d712460b6c8e38f9d09d223b495c92bea38f18b40d2492389d21f2c02187c700da22444a188ed11ae224c485891b111625f443e89231eea48c47eb92bb1f3a18b495581a507ce068c7d48113045e08d400491c71df5248e3e5929b1f724b0c49192aca58722444a188ed11ae4ae42818f9d025218b495581a31f5208d4959529ba5364afe3ec8fd6a5371f2c31885030f8a1d6e39f87e51fa913a602187c700da22444a188ed1126242c48d888b12fa25a42748f9d257e3f5c9188f75038e3ee496192c510023f5439e88230eb61d7425b82a7056a3d0c0e180e11f52041c1dc870f005e4a6c13c52c5838e3ee402187c700da22444a188fd05b64af695e8324a58713a47ce8635038e3ee40da81c3045e3ea402187c700da22444a188ed25514b061dc8fa8a57f010c3e3806d1122250c47e88ed09d23e7495d82fb1f720b6c19287fb257b070c0d38fa915f22adc337826f163902f608b800902b601ec05e80d51df54aee31a81b50386071c1178fa925523ee295cc635038e0c1c7dc81b5256f070c1178fa925531c3c94fc3b904ed13a602187c700da22444a188d71126242c48d862d09d23f5c91881a51eea0b6c49147c7803200743e349239fae18b468c888b112622444be890b1286253448d88d707ce06940d184dd0f2208bc09485e70cea19dc7e9862f0de20ecc2e2884689d318b402187fb25523dd4038889109d2250c16d88d703491f1e7a184d10c1219e621283de89d318c43168d171a26222c4498891253e4aac4be890b12861bcc7d4894d12d2246c4c788d707ce4a840d281a309ba13a439d873f05ce0ba411a8231046e1f1c2f38fd5107219e423f89231046259c3ae8877120a0d941a152b585c24ac2954c62d0086140c95482fd025204ac06b80e11e860074036888b112225f44a1887d11ae00240d180bf2567058c77d52a98c5a010c95482db2563069492bd257119d4abe0708f42a5531fec0cd804300ce01c495581dea5273f3494987f11f724aa4956c1c71f394aa67e68fc12552472a955c6310c5a222c4498891253e25f448589430e4a253448d88d71fa64a8433b873b0bcd4aa631887cb008601c444988911216250c48d88d725421cfc953c7e31fa94a9611a81a2a54318b40d283e705b613743e252939fa24a4c95091caa54708bc06a529f8c5a222c449889112fa242c4a1894d1236235c1f381a309ba08bc94f87c4a3973f047e680431fae472c94b52a18ffa28d433781d914ae1c3c7d452939f823f44949929ca53f17cc39d86eb0bce19dc7e9529d9f3a019c0ef8fcd008618b403888931216246c1f384e31eea22444a188d70346069416d84dd252e3f5c318822f22063bec23c8fd30e4a1bac2f992670f894a4e0e39292a5370814750529587720c92949cfc100863f347dc80711126242c48d92971fae019c9498f7503864a547d45299829a00bc8bf52978c5213841f352958c6a0c1c0da924b146a19b43878a32a5273f040218fcd00e2224c485891b00ce138c91883e71fae18947e98fc11f9a138c7dc899f0ce2293c337924b01a61ef48ef5291854e0c8a7f4cfe91f3a3dd47dc82e1250a4842947c4eb0e7a1e6a946c0d9022d4a2e0eb8fa8a5131fb432752879232250c4ab87ed0c914a163839239a4722362941c2e10fd20ad48c19210a503002c309927f899e0f7a93ec88900dd49ee0a692798016004c93bc4d1020549d63f08fd4a4e70874109836290931f2c68c82fd0a06154c09487c30b9e059442492718c6e1f849078fd4a4df250c46b525f9232497c324526d8faa3f5a935c21f08ca02c2934cfd11c623f047e6840124ce38c47e08fcd08023f3c21887071465499e338899ea4cb17e432752638c6e1f24930c5f30de113f627e84f70af9497e4a18956a4bb465c4a7400380be3e740308fc10c5a016477d8003000208d490f81a302b62364485891b07ce1374270812924b70bf47eb5255846e068a925c1ab034e10c430486710cde070c71883f7082210947e08fcd24963f4c7e086250086495492cd1cb07cd495e4bd888900e149567e084dd09c63dd4929c47924a33bec927c1630251493615a80f8a49738c47e680431f52346468a825504b201c444988911216250c48d88fd2496138c2708f751fae492439f87471faa0d8c3f583b9064e0a9c15a8f43006e053c3c0524b87ce18a47eb92490e7e42847ea87b30fd6293a924c7c10dc617d228dc4132345146628c856b0a35491e03190daa48b12a428b52438e7e184c2fa52418c26133c8d2523f807e48f608d800500dd48ee1759210a473242c4ac864aa46f0f0c0bc5235803e006c750523387ce)) (q (ReplayFast.packedGroup 6 0x14d43ca83b910b609da92bc7cb2529494e229857c84b344147eb82591f9a1e643abd1ad000109660218635220a3f5c8ce8fd1017a1f2c2fb85e10bba34643e3880100da224c44892cb1216250c48d897711da0f9c918879709ba3dd416d81b50cda070c1178fa9077209dc3818fd30cfa096437385f5108e45841518756a20b02f43e585f70c621fec3fa8fcd1faa0004449890b1272494c8828fc0a4a702f43fe8fb9000222444a188d70bba17dc8ce8fd124ae3e7402081a505b64ad47ba81a31126242c48d8631255e0f9c7d484dd0e56494a92bc7fd1f720004448894311da23f431887cb259e06d433681c3045e3ea41dc82770e063f4c33e86e723931e842fa519d817a1f2c2f085dd0bfe3f5440087f510063f347eb8fb90002224c448890b1286246c4bb88d711da1e647e08411233a3e7402091c8a33b18d41f984dd0f360b6c95b90c48f33010c94b40bd8bba467405e87991fae495c7ce804100e222444a188d7034a068c17192bf1f714b1611782db03694a6e3a183628f3317748ce80bd24ae3e7402080711122250c46b81a3257e1e647dc8511256a3dd292bc1c31f524b0c8ce80bd25363f340008891128623b447e8633258a495c95e822f0fe206d416d8324a58b17dc05e86330eb502f62ee8fc1008602f431a862f0c623e747e98fd723961f1c03688911286235c8e381a305c608dc7dc924b83b23ea205ecfc1017a472c7eb8043233a1f1c03688911286235c9258f9d255e471c7d482e303b23ee2925cfd700861f1c03688931216071c7dc8891128623b44bb85dd233a17dc2f081c31f52466c38e92bd1fa608bc36a87d9036a0b6c3cb47578b8a04ba05ecfc1233a17dc05e87571f3a492c7dc804303b23ea400092af8bba22444a188d7034608bc11b8fd3253b1c743c8524b817a0c5494e4757a5863f347e0804300ce492a05ec043233a17dc2ee87c700da222c4498891111225f4485894312f621f448d898f11ae23f447688a707ce137405e8f9d03464abc8cd40bda5861f1c2fb81c31f5202f47ea919b0de61c7492b92bd1fa608bc36a87e5036a21dc16d8757064102f62fb873f0f8a0b6c0d383071eea02f406c8f4309a61e0c15383b9063d467688c85dd1f82010c96286350c623e747eb91cb0f8e1094036888912f6467457c52c580863f442ff8fd50bba4b147e680011126242c48d92971fae1cfc2ee88931122242c4a1891b11ae0f9c95084dd09c64b1c7ce52c580861f1c21284cf00da224c485891b07ce13742a8518b8c524b124a6c90b12ed179e4be894d0bcd20b635e86c1105a462a970c94312e94b7e7dc92dd9f9a1fc44d552db89b20b2c3c152c58086138c96283e6a5b325a43ae52d7810a033a96ac02f029a021c10980aca58b245448b897b12c62224454923c89d33f3c88c84e8a20b10441f99105233312dc8cc52bfa55e08bc31981d91f5208dc3c88fd2a5770104953c62b239101ce33e86c0800301c400080728eb7104433946d187720c9a274c4e91f9e3f0402192a71f3a18b4368875b239618c43fe8fb9256a3dd403888931122242c4a1891b11ae0f9c8e381a309ba0b6c92992af8e3a1cac9628fd2a4a708bc3c892531fa51e4633e86ea8eb7010c3e387fb100e01b47eb8fb911220b8c4a188d7238d1b467e0862d0eb6010c30292af1f721b4400c801d246a1f1c7a18fcd239611941f084b70f22496426e84e3224a3dd23c8c04305b60bf48e38f7511b2138c48592ba8da318b4021806d1116224c448897d1216250c4a6891b11ae0f9c8e381a3045e4afc7eb87910bce19d43688fd325a71c7431786eaa57f18b40d1822f257d4abe7e0862d00864ad47ba92af003a3d0c07080711126224448589431236235c968c3e7238e1374964c2db02554abe316804300da222c449889112fa242c4a1894d1236235c8e381a305c608bc96452a789d23f3c95392c30c6a1d6c7e080430c0a34649578fcd00e2224c448890b1286246c47e88ed252e3f5c3fa92cf036a070c3368671045e3ea41dc827304ee07e43818fd30cfa1b0435f85a110660df450d52cf85b60c941dc92cd83863ea2957c6350eb63f0402186051a321f1c3fd880100da3f5c7ea888b11262244314873d12fa242c4a18969123625dc476923107ce3dd426e92cb0f2e0b6c0da81c30cda08bc7d483b904e609dc0fc87031fa619f412c86e70d7e211c41085c50eba04bc15a92aea59720e441d8fd30e3a437a953cfcf25863f3c31a8fc1008613a43028067254e3f34925c071112622444858943123623b496581b50386492c1178fa9257a19ca965d2971fae18d41838f7509c60f9c3128fd30e3a19f40d386eaa54f3f3c31a84e91f82010c30287c700da22444a188ed254e0b6c0da81c3045e3ea495e919aa5830ee413952bd8de64a7a953cfc100861f1c0368891128623f43ad92bd15bd495e39592c08eb73f04302875b1f72071c7ce92570032007491a87c71e863f3423283e109b24a9a92bc62d0086495c0d1822f0f9601b44458893111225f4485897b129a246c8ce92c99fae4afe31892a10be61cec2f386d11fa64ab638e86eaa4af010c92b475b8f96010c3f88fcd0f8e01b444988911112242c4a1897b1236235c9568f9d0c5a46747eb86310eb64a82956c0430fe23f343e3806d1122250c47688fd0f96181431a92ad05b6) (q (ReplayFast.packedGroup 6 0x1a4304888b12fa21f4450807107be19e40198f431d42036491440bd9f523f3c7dc80bd0bc7178c7eb860913fd48f6268867893ff3f3c00183f70c6a072471887c70ce61bcc7dc80691122250c47e88ed077209dc96287d9064923fe4c388ff0685229616a8fd5056a1f4c56645e39f9e18d400183f70a060c1c3e285ed039219cc71887c700d218d418381b5045e22444a188ed257902f67e78fb91eea02f47eb85e30c53072471845e385ca13ac3148fcf0f8e18242f186791e86036408d80690d3322a44b1888e8bc70b9426780711faa229439e87d3121625dc3cd40bd9f523f3c0e48f751f9e18d47dc800307ee38c43e38609233601a44458891111225f44a1897b114223b4453807107be19e400680bd05b606d411792bc817b3dd47a180d91f723f3c31a811b022e13740ad931f1faa0b5415a89ff034e032a038c4b709a2133c7a18fd501b24932001cfcf017a00ec001806300c2015c7ce8f751c621a6403887cb100e1ff44018fcd1fae3f54175862b09ca1cf43cd897312ee258c485888f115a48f2038c69900ba3bec02b8e3100c63e7401d800b249601c47e682350c1200044458893112225f4485894312ba24e446b88ed254a178c2ee86271fa610441ee875b07be10fc379871d096e09dc7e8869310ca21ac29b4071a496106431980711122250c46b92a50c5648147eb469980c63e7402e8efb00ae38c40308f750076002c0088fb905c24a847d492dd25be178c2ee862b1fae1fd47ea92e1264e067c46888cf12fa25ec4ae888900de48d4935814d015a3f44304841107ba07e4411843f0d314c9e030805700c63e747188fb90076017477d92dd1eea4b7c3158fd705c24a847d486271fa61c9411780d30f5219c498dc63307d94b863388ac0a5bf0b8431981a5119e23544bd8963111222a491f84dd08220fb296ecf9d1f723dd417092a11f524ad43138fd30e4a1d6e319875aa54308d400087b1a356067a001c0bd1f9e1ec40ee8002a3170bac9704b4d90462d32556c4d12349000e7e780bd0f623f047188aad1f3a18b48c587cb100e1ff44018fcd1fae3f543cc84e10e7a24644a189750f360bac7ba8003249548ce25c8532a3173f3c8c580bc8007016477d803b254a233c4bd888900da1f1c0018fcca317462c02c8efb1f822ab47ce862d1c621ec401d92331f9a492c02c8efb0076000c90992a4a4673f043e3806f0c5a22444a188d7254a492a8c5caad1eea3f047ce862d1c621ec401d800b0026462c7e684e307ce24544bd888900de001400e923524663d0c0ad814d25e60402934c73f0f7d462e71887c7007601ac44988911216250c48d88d700763dd47e092311fae18c45568f9d0c5a1ec40ec81a325423ea411785f3046e3f4c375866f133d2ab60e387b19f8200ec7dc918b00a601547ba8f9d05c22ab49348fcd09c61ec44cd52699f3a3dd43fd92bf1fad2ab67dc92dd00aa0144029842f1f3a3ee47ba82e11df62b540ed8fa9046a4c14556518b9f723f0401d93271f9a462c7ce92eb1fae46647ba92df00b23bec3188fc10c5a38c401d80011122250c46b847903463f4c11782351f521c943c89268a5bf00ec7dc8e31264e3f347ce91991eea016477d800b00224ca400e92351e864a640a684d9015e3f541e387eb15f14666271931aa3173ee4993805f1eea4b7c3e58fc11f9a38c4304918b1fae1fd47ea867123314b7e99392dea65318b490a806f045e08d4121889311223ea47e9890b12861c94317891b11ae0f9c95391c709ba3f5c16d86eb0be61f12993c425133d4c9630293238cfa1c7436053218be61baa98fc6070e7e1e0c3be87c505320e0c167518b85ca462a8ccc4e3233214cc49a8963263b223c000531b8c5a4adc98cc2e1238d4c5e2148078a62b00b403c441d8c6610741f85313a54e1cf4933c79b129a236205ecfcf24ce02f2988cf431f723f54987c2d5261b0ad44cc530b9e864c060148078a5d7013c97547b18f622692560cf431f723f5416a82b515811ec63d88518817b3f3c05e8e3103ba4c0292dc4dd09c2496c0955309840a3f4295bd2b707cd45568e392a705b645547eb53078bd61baa982d1f107520d5c12e5303834609dc8d8d1b1119d4c067dc899f085e4b7297fc34904b94bf60138078a5f725ec45350e9a1d2032a97cc2e103494bde23283e0a3ef00cc8fb52f58bc21774275923105ca4b8648c92e10f354bce19a8178a5e3140c17e8128a5df0b2c2698782a5db092c1b152eba52e4adc95352e99a3202dc3e152e78f961fec4008fd71faa20ec39e8796a5cb053405752e389ba1f0a967c0d902354b363e68fd4a59705340bc52c78c664b1a266c5d5099a1552963c41924354b0e0b180cca57f0bac91891c7256f49bc48c52b1808601ba957c163239d4a4e020806ea4af1814019841123ef11941ee446388c611542be475b8c121d6a8e5c5050af9467603381dea2ab140c0955105845e033a274c5cf0aa50966318841922a902f67e784e90bc2177405e87cb233a3f448828fd704b23e7402092571f72201c8e5863300e2224c448890b128610444bb88d707e6068c26e822f0f2a20e441d8fd30e3a47da92bc04105c64ac212cd2c30c6a441405e82591f824a4c7e68001112622444858943127225dc47e88ed1fae4b3431a87cb0bc2177492b82db036a19c411783f309ba) (ReplayFast.packedGroup 6 0x236448589770c5620049738fd51fa64a5439e8fa90f2e1c9442e8adc8a0b13a4005889d1f9e01c4319800307ee346468a860907be0f742cd89230a0a142c3d1857d12bb10e42fa492380e23f3c00183f72635239e1fb83f0913b22743048fce913b3ee4718807109d201847ba83b71f3a0b840208fcf0c66000c1fb867303be1c947e98627034a233c46a897b12c62224454879f87da1374314c11b000a01a22ffc0410c561f4c98944e980e2000c1fb90fb1f9d0ede7e780710c66000c1fb80bd80c60fc2038cfcf076e38c403881dd1f7101c61db8e3100e213a47e64071817a0edc71880551f3a014c7ba82e11f8218b403887cb00763f3c3fd88011fae3f54275873d0f3625cc4b188d526310ede03880bd0076002c7e0800307ee3f3c2008fcd100e1fec4008609114a0f7c7dc8fd71faa3d0c16a853d056a03b45638f9d09d6017c7ba40719f9e01c471881dd1f8202f40388e3100a23bec7e792a1076d13a605e80551f3a014c7ba800b1f82000c1fb8fcf0c1218a41ef43b789d20edc7d445e3876a05e2274c0711c62076c7e743b79f7202f401d8fc100e238c40298f7500aa3e7498c88d91216263c0288efb1f9e0edc30386050cc63f547e884791fa6427c41c87e507721c3c4118876876f02f40388e3100763f040298f7500aa3e7498c88cf12f6239c0288efb046a000c1fb8fcf0ce611e47e9871d25523f42038c0bd1f82000c7e784011f9a22947a180710c6a18bc3188f9d1fa63f5c17a8f7500b211e477d40ed856a1f4c47d40719f82000c2008fcd017a002c7e7860907ee0f7c26083dd0b3622947a1803b1a32345433986f300e20edc0e38fa91f3a18b40768fd705ea3dd402c8efb046a4a94467897b11ce09d4274845508a64c2475040ed817a00ec0018fc108023f347e783f70c1219cc03883b71f52071c7ce800b07be13041ee859b25023f5431686f3087e1f1c68c8d1501da471c0d182db046e3f4c38e8fd10bfe208c2f18ea108aa15f427d923c8bc70814034869b11160c864be895c81db1f1c9254071817a002c7e78fc1000618241fb83df07ba166c2008fcd114a3d0c9408fd51a323ee416a82b500e21cac7e8882f10461f945c2407180063f042008fcd017a00ec8ce805f00b601c47ba40bd9f82000c7e780bd01da201c3cf40ed9f82178c7dc80bd0f963f047e787fb100203b4718832103b63ea2190cfcf10023f543fd8fd70f96000c1fb8321113a3e72190c3b9009e0b8c95388cf12f623dc19082b5261522760e48fce81db3f547eb8fb91f9e010c3e388a51e860ad40768fa911f622747ce48fb85c6460c953489d83863f3a076c3b9064e23ec4b1888f00d102f67e080031f9e02f4076879f9f9a10040ee8e3081db0edc076467592f6226a1dbc1d91f9d03b67e781dd1c623f3c00188a51e8603b431a8f9d0c623f5c7d482f51eea1864021862f1fa608dc0d188d312e2227430483f7076e00cc750867502b6058c77d807d018919d600183f71f5238c47e7860901da18d47ce862f1fa622947a186311fae0bd47ba83b7001e186402182370346236448589770bde17c468c8d152432049c16d84dd09ee19d419589230f064b343cd4675801a13241ea843d09d10ede68c8d1507ba0f7c2cd84c109d2114c7e886f90ce90bd602180d9076d03b67d48e3101da3f3c00183f70c12071c7ce862d0ce61bcc3e380430cea003c0198ea105ea3bec11a92a500fa4c0c468921f076a25f40ad8181112e049c0bc8539027e457c21f809c85eb003c0068f9d0c5a1bcc7d4816324324bc409382db05ea3f5c26e91c711b2233c485897b12ee239c06a822f04ea08147e8871d1fa6097c0fa883b0bea1cec3cf46758c5a010c68c8d1507ba0f7c2cd84c109d211542298ea11fa2081433a8efb046a4a94689d1b104e919d60b18675119e25ec473808d12430354450c22f04e913a627e84e90af919d631691c703460b6c117910881db3f3c0e38f9d0c5a1f1c021806901da224493792a4876f0bac275920b238d03b602180031f9e0fdc3048673038e3e743168f75114a3d0c06c86f30f8e345c689806911162244444897d128625ec4ae887d1142235c47688a70012471c0d1807b05b60bac17382e9046208dc7eb8fd30e3a3f4407680331d4202041028279076a0edc19e8343054e240407c8981096e24842a884dd023216dc23f40ed9fa234541ee83df087e13042678fd5104617fc34980170cea435c076523d907e1f0a05ecfc1017a178e00183f71f9a10042f14629896e18b402782e109c64c6490688d9119e23547a1890b12f6258c26c893911ee22a47ea811d0fd6056c29883250b8e0ed40c040bd9f823f3c31480bd03b638c205ecfc10c52000c1fb8fcf0c12229405e8efb247a19cc950c62f212949362678550a47b1c9484ac4791fa52296304923c817b3f0405e8f9d249a3dd47e780030c120fdc95086311fae058c45284cf212a0f7a452cf43114a3ee2950cfc1017a3e749268f751f9e000c304862907ee19cc1419102a49b3f3c7dc87c7009e4c64925c8cf12f64556444806892db23643af890b12d927fe0b181268cf3013c8aa462980060fdc05e919d0bc74c5471840bd9f9e178c7e680bd008618a22f1c0031f9e100431440bd9f9e070c7dc8fcf1f52178c7ba80bd1f9e18a4038cefb1f9e3ee400183f70f8e)))) (q (q (ReplayFast.packedGroup 6 0x3f4c1218efb00ba44d298fd30b24b14c4e37d864ca4b33ee497084fd1c62496401d80412625496627e88911286235c92c806125223f5c9539313881e3e74974c64107e54a4631e840f1a2d4966448894311ae13f40018f75131a3e7403186412269263631092f890ef1c1c7e844fd9f8213f426e88498006187c718804324b113f67e088771eea13f44248e3091370e0c1b144fda6263e749748fc1252221dc7ba84fd1fae38c402180030c3e346444988911216250c4ac88d7113619440d281a31faa1bcc16d822f0d9e20144c681291fa616fc06983b3108d4c4e7e09291261701c40df8fa8a5d313f49058fd6931b133c2a7487789fa3f5c7e092911c62010c0388fa9257e1d760df8f9c89fb3f049488e310086000c30f80711f521ffc27e82fd0f8620e4974863724e21f1490785f30e763f542fd91fd12a2253c4a9897d12f625c44b488cf131a4c247ce81a3045e1bac37987211fa2208c43b875d076a4402984c24f25cd4ba694892f10ffe0bf497452b388f24aca27ecfc1252201c47d48f75037e3e7427e92e1800238c227ed2911c62010c001861f11262244485894312b2235c90881a305b64b8431b9271241e13f48fe52e1a5221ffc3e1822f1a323f4c1218efb016e0342938d27100054b7e3678fd30c6e1e42948cfb925221374001861f1c62010c1f3891512f6222448c894312ae01bc00c801d246a3d0c26887ef25bd4a46001864503ca3ee471880711f524a44970890b1126212297bd23500d92126021806f003a48d44248f42a5c3017c001861f12b225dc97092e71fae1f748fe92650ca217847e892f7036a18ec37d8fd2a5ef1bcc16d81af0f2e1e443658fd2a5cf017c18391dea52338c49488000a5c309341279095a12a3bea96fc0030c3e47f493285f725ee3f42948ce311f723dd4001864503ca010c44988911216250c48d895911fa48c47eb863f25be47f42fb85fb1faa1fdc39f84cf0f8a1e0c16d9290a5bf000c3f78fb8a5bb18840d288d91216451e4ac8977228d4b364858893115a48fa038ce31259a01c296dc90b11260002966c00308160004001840b1126242c4ac92c5258e17740ab8652a58f000c0ab8650a58b1fb400152bd807e28bc34c92cea55317ec3f391fca263193c2fd8fd5059644c2950c4e307cd01c60388fcca4df01841f9523d80c20fba90fc00300c64a047ce92831fa9482e3ea8002a3db103c1f851cb8c424a928c1c7ef000544b638a8650958f17ec3f091fc913717ec3e791fc9093134494c453b8e7e184c96d44fd8bf63f520abc715000501c6718800304d219140f181e900e21f2c3ff880506663f5c7ea87150c3a17ec325894f12ae25ec4a189151122055c7e080630c8244d42a183f082af000c30e840300860f9c91884dd1eea017c09580e123063d0a038c269000619140f180711eea017c0ab84cd8c8244b20abc269000619140f480711eea078c02f8e311a3234547e0861f0806010c266884909ba14ec1f3891512f622248c18f4301c200dc8bf801700da48d40ab808909f9212602182f900be346468a812b0252005400780e101ce056c7a19183111205940b1897b1df6226c23c8fd30c7606d41178255018a0d8c03e83c11d420cf40a990890159133602180030806187c17c805f109213741f3891512f622248c18f4301c2010c68c8d15099a13f45638019246a46760448016a307010c0018403145f00740364849800628bc51a8a130f1e21247eb508b80c6431a7e7c82317f92b1e001861f08062b1c26e8629a35e0f9a038c071081e01c41fb8e31007e09a4001864503d2078c7e0861f0c5248c41f38fd709ba18fc17d87c5241e1f0c2f687451faa17ec7e780030c3e18a41f384dd1a32345426880370a9e0f842de91dd0afa115422992351fa201bc38583b7912647b432640719c6209a4001864503d2078c03882db21160eda86bd1ed1125422e01f80030c3e100c314923107ce3f5c26e863f241e3f542fd8ac71f9f3d0c00e87e1245d2b1e26885508c53000c201875689d317e4385864c80e301c41dbd2471f8101c601f800308062b5417d8fd70eae48c2001c07100060fdc7e7863321160edc7e784e910063f543fe8fd70e7a2b1c31588071f9a1f2c02584e505d61e6c4b9896311aa0692274cfcf00e218cc00183f709d2141471844e99f9e01c4319800307ee422c3148ac700820edc7e780710c66000c1fb8d191a2a0bac7eb86090eb607643798fa909d2002c02e83df07ba3bec2cd823521ae0fb4884c50b2395435e22a84531d4248d47e88069040a1f1e4488275128623b23cfc061258d18a67e783b703b23ea47e780710c66000c1fb879f1fae1f1c7e686292117422c7ba4629958e010431581a511aa258c45488cf12f6222427286288f8f2b1c020879f1fae18ac0d288cf12f622247e787c700d11e7e00183f71f9e01c43198ac70082345c7ba84e900ba3bec11a819f119e23544bd8963111222a43cf4d1780c214441f9479f80062b1c0208fcf00e218cc1fb879e958f3f3c038863300060fdc491c0bd1f392276025920c876f01c47e7863300060fdc1db850580ae0fc21dbc3b71f3a3ee4038800307ee3f3c7188041113a13a400580611eea0b842828fd7061e18ac4918fcd09ca17fc9068fd51e8618244c7c4d907bd248e3e58041254e233c4bd88f7064a) (q (ReplayFast.packedGroup 6 0x3dd406c84fd09ba13fc7eb861d05ca046c45488ad1156258c485894312aa25dc47e85e50f360c942f0885d0c9513f600283f7000638c42018fc11f723d0c2058fcd1eea487c32283f30c82079215fc981124d042e00187e90fba3f547eb928109fe18f41f940059c6221247ce8041000621247ce8621057e001408584dd09fa3f340388fa91c624b143ca8f43131e3dd4283850d212a25544ab8963128624d444883c325ee4a640a684b70306171c297498f8f2a3d0c71884fd1f9a00144248f9d258a000c31080711f52263c327865124ca17dc2fd86f31fa23f5489a923500de22444a188d724763f5c29dc7f90a75263e71888a792ae21f64a1889100011e5671884fd1f9a042c15f88491f3a4b14001862109ba28bc449890b127225644bb85350c9e19442f0887d1eea14443ca8fd690fb01c47d48e3109fa3f3408582bf10923e7496280030c4228bc449890b12b2193c2fb86510de613749328fd1226a3a84448894311ae068c117888912f6229c445897d10fa007406c8009023248a403d815b1df601740654849a616001215fc0050216137427e8fcd1c62000c3228fc10862187c02183e7123224544a1897b12ae22249548a2f1faa3d0c15f91fd0bee00dc4c742bf945e3d0c00187cb0fb614ec7eb40058216137427e8fcd00e23ea471880031f721fcc15f80050076010401f803d1f3a3dd477d86410a2209347eb81b505b64b6c8a340059f720afc27e8fcd1c62000c3f9810b09ba212400285070a2214347eb861d212a25544ab8963128624d4448853300de12dc94c9234a12b00dc0018d191a2a193c93285f70bf63f447ea84d921270f8488b9252800b3ee415f80030c8a00143dec06303c90016085800309fa3f347dc87f3057e38c47ba92711fae18f442480711f52001492c85dd0c3618843298fd31f3a1bcc12781b50f7a1ba433e8876800b0afc0018e3109fa3f347ba92711fae18f43f9810b09ba01c47d4894f12aa255c4bd89631286229c46789351122263429a806f247e3e742e38005246a0b6c0da8119029a0a040ad817e90933ee415f84fd1f9a38c400187f3021613747a18a2f1126242c49c895912ee14d442485111fae187432786510bc21e5642d87949093042c26e84fd1f9a38c47dc80030fe63d0c5178893121624e429a85c7111225ec45388911286235c15f80711f523dd4938898d257a03647eb8f9d05b60464031815b22a6477a15fc4fd1f9a38c400187f3021613743228fc10862187c02183e7123224544a1897b12ae2224327926500de17dc7e891f72469042e0388fa91c62000c424931f02160afc7eb861d2126038484a8061037e44947ce82db0082069446c890b12b244c284ad09300060afc7eb861d02164c7c42484fd1f9a38c43228fc10862010c94b84e112322f4c4a1833312ae449432792a9001617dc4c78fd4a12721240388fa91c6206fc7ce8041021638c427e8fcd057e3f5c7a190931f820184001931f145e224c485895907ea18e484a51358006087c23291350d81424e0219297235a28ba15fc10b263e21240388fa91c62346468a82fd21263d0c070912502520044005803b00c2017c0b28fc11f3a453497b814d057e4b5693980aca127212408582fd263e01c47d48e310006424c7e0863d241e06fc7ea8f9d0bf61884020864f21ae28ba849c01d0006010c9178a2f0bf645347ea92e11f39042e98f84fd1f9a38c40018f75007e4ca47ce810b1fae139417592dc8217000c7ba932b0c7a21249948f9d00e23ea498f86211c6213f47e6803f261228bc7a1806f003248d492c894f12f6233c90882db12aa258c49a8d191a2a042a162d0930775042e1e1814d25aa05e40c185c70a6e12dc081810b01c60ce416287c307660d8a995c4fd1f9a000c3228fc108622bd2984c0030c42224c448890b1286256446b864f247617ec7eb93091fa94ca69858848a63f13f49628fcca613000c9708f9d0c42224c448890b1286246c46b921105b6483c31e92a11f814b8631f82fb241d4b7e8c4857d259b03a425a48498006191442481e4a4e313949384849a1162122936c0e50af947e626b91f8a4b3000c32792650bf63f447ea9243226b19f484ad14b1fa5212627e8fcd1c623ee400186451f8210c44248f75226a3f5c84a81e4a29b000c30f88931122242c4a1895911ae499432881a31fa21bcc11792dea26b010c001861f0fe64a5c2708919122a250c4bd8957111224cc327806f0a6617dc00c914ca12b3f040388fa925ce4c24126909490933f0427e8fcd09c6212227ec0711f5238c400184fd226a137427f85011fae3dd49388fb924da4964948c2eb0eb949b6001913509fa13fc93652718fba0b9492cd2cd228f18748a3513580e23ea47189259226a01043ae5135a4b213f47188003226a3dd4970927125223f5c30e931f145e3d0a993c24303454c7e0308003224a0b6c17c8f9d034a236448589590c9e103c2fd84d11faa20142a8529189fa44d49488f74a4e3000c93687cb226a3dd492c8d1925e20bf43e19271016d4b8627e91351eea0184001889311224c7c48589431f3a256446b8621034a0b6c095800f25223f5c905864f081e17dc2fd927f1fa94936402924ca26b4b8492c84fd0006224c448890b1286256446b931f1f3a188491d81a324223f5c16d863d241e3f542fd864f24e2) (ReplayFast.packedGroup 6 0x58c065410b80e2000c2fd810a82af000c28781570fda3f320abc1570a1e1f2c00191831f72482c7eb82cb24e9245648588d88597134c165873f020a423c97783890b4a17a42f591668a1f26ac0018fc10a1e3f341ff80710c3e253448a8f7509c60f9c48c894312ae4b1c9454915929a000c7e0850f1f9a0ffc03881570052187c02980e124b60f9c48a897b126614cc25b8339020d25364b480031f82143c7e683ff0c3e3ee44a68f7509c64adc4c6494d9f723f042878fcd00060ffc4b492eb1fae01c40ab861f00a60384467897b11ee24cc4a792a924ca19447ea8fd109b244cc153894d064e13744398534919f233c48a92d092d3143c0018fc11f9a0ffc5608f9d0c3e25a47ba84e307ce2c4c48c8519128618fc4ab925892d3143c7e08fcd00e23e740ab896901c225bc48c894312ae000c1ff861f22592b060388f9d038a01c47e0850f1f9a055c7dc8ac11eea25a4001861f07fe138c1f389191286255c8ae91fd1fa64bd431d92591fad2b060388fcd1f8203844b789191286255c4b4800307fe187c8fe92a924ca45742fb8fd51fa23f4c26c867d22661d948de496f80e2015400183ff0c3e0f9c94b84dd1fae19e6183812a8a1f01c40ab8fc109a24694307896f0a1e3f4403880030c8a075c560450f80e2055c7e0867907ee000c26891a50c1e25bc68c8d151fa2143c7f44d199fa201c4001864503822b067d4870b0e722c724b7c0710cf20fdc00184d1234a183c68a8f751fa249047ea850f0c3e2b047ce8d191f721ffc7eb882309d60bac39e88ad0f36035c4b7913312fa0a9c96c4d198006187c33c83f709a201c48d2860f15823e7468a8f751fa2143c942898c9a2b00a48ca4ac180e200a4556c05500f1263e21d84668cf326ac4c78f9d0cf23ee468c8ac11ee919e628780710006187c327894f12f6233c4c68f7500a6038433c498f80e20154213930092d307047d4450f80e217dc55641578006055c3f6850e91570944976450f8a1e26aa454d15d046e46d2287c15711563e742878f431f8222a44b48f749153000c1ff861f09c60f9c48a891712f6258c49988a90a664b3c25c82eb1faa1fe47eb49699f82055c4558f9d0a1e01c4945807100a6000c1ff861f225a253c4bd88cf122a068c1f3822f046a496c4b48efa82af3f344c78156915b1cf427582eb1159055e00180711f9a3f0468a92411faa17ec1fb850f11563e7430f81d71f52449477d823503462364485895902ae192a892c071224700b484ac05100f134567e6898f1a293a8600680ce931f000c4c792749c6308dc37f91b69a2b143c7e688ab1f3a34547e04d198006187c3ff88051fae3f5439e84eb231648c268ac07115823dd495f8fd70ffe109c57c4ac180e2075c7d480030c3e263c7ea85fb23fa253c4bd88cf122a06940d183e705b608d426e9250931f49040384969802a033a455c50f10ef0714038475d876a0c9a287cfc10eba3f347dc8f430006187c4558f9d0a1e3dd4271920c8a1f3f3403880030c3e0ffc7dc87f311563e7401692eb1fae346468a887712f624cc4a7864f255249942fb8fd51fa2253426e850f0a1214cc25b9092929b01c43de8efb08f23f4c49ac637124f19f492148fd8c6e19f42fa487780e2014c001861f119e24540d281a307ce0b6c11784dd22563bec1218fd3262218dc93192430db219f443b89a89157000c7dc87f307fe187c03888fd1eea138c1f389191286255c45548fd9f7223f47eb863f00e2000c3f983ff0c3e4b9c18381c11f524b1c4a8894f12fa25ec4b4891507ce13740948157124e4acc7e9492780063ee43f98f4312463f5416a85fb056a12e45658ac50ebe1b6c39d85f5079a2b02491c73f24861b8c3e448fd80061fcc1ff92971232250c4ab80030c3e01c4455c0030382194438a8fa88ebb22ac3ae48ad82361e6c4a688ac91573d0c7dc8071000649047ea82b5005a0fdc4558f9d250646547ba48ab80063ee40388fc124823f543f485fb0c3e07047d487150772448c32548918fba4a9c424d1b30c9d1ef602991448ebb01c492084271581042e9208fd480e338c4001800507ee100c2058fc11f9a01c401d8041007e3e747ba8641243501c67188003000a102c7e684031f820fdc0388fa902161ef4268803707be17a43098fd507da137427f85011fae3dd430e92910f9e1cf43cd897312c62354908875c8f7b042c7188003000a102c7e684031f820fdc0388fa90f7a140403081bf07e63e7430c863d0c723f5c7e9884911b2242c4ac924d1faa17ec3e786fb0c95212603083f30c723f4c30c81a503460b6c12192508f7b38c47a1801d0216000c002840b1f9a100c7e083f700e23ea47ba80d90f7a137427f8fd72522046c454896311aa48449238f9c8f7b000c718800508163f342018fc107ee14bc7eb87bd00c63e74925923a8f7b000c718800508063f043cac3f707dd14be31e9204821738c4001800508163f342018fc107ee042c268803707be17a42978f750bcb1404937452f9c62000c002840b1f9a042c26883f7006e0f7c3098fd50bd2100c7e08fb90a5e137427f8fd705ca17fc491452f9c62000c002840b1f9a042c26883f7006e0f7c2f484031f8219143de83f2821700141fb8e310006100c7e0840b1f9a042c27ec5012479042e7dc8e311e8600141fb800308063f042058fcd0216))) (q (ReplayFast.packedGroup 6 0x194c0788489013944b6209814ea253193432985fb0fe63c149208efc9fc717ec3f4864e9fb31fbc3294fbd89a20f7a7ddc5fb1f471c4c326414f829e267a7b9c46f1ee53e6638986529eef3eac2728fb4829f000c0a78f771de6015497481c922693dde43b814f1dca000c7bb8f9922fa229476d8ef90c5a077477b83e511393e6689a8eff00ae0c441f9862124823c1c7818f0505d61f3c37e85fb247248420a7c14f1ef3015498a4f45805a3cf630483dc829f053c7bb80031e8a07740ed8f991f2e1c6492088a51f460b5479e87e5056a2b2c3368acc9e8b000c5c6814f03ba3d147b6c46f1f6d3d160018877171a053c0ed81dd1e8a0114170846f1ed93dc63f289aa9edb3e9c11a8719077244a27a2cf731ee23db47b780490c5a08d438c912a829f2e340018f451eee21dc7bc814f03ae011489892411f7608d47cf81a30dda253c245846f1f8a17ec7d0c7e10c953e7e310862d1f893d167cd83fb1f41053e0018b8d1eee4904016887700f2053c7cf8fbd1f7649ec16a930d1e893eee7f183fb1f95053e7de8f7905c2011403e8fbb029e266a7ddcfbd05aa3d1406c8021133221fc15a88d112823f2a0a7c01309a249e4083814f05320b427cfcea507f63a7a7bbc0031f3e3ddc8968efd22fa0fe477c4f9f80aa4ba40e48fd89eef000c7bb8b8d03ba3f627bbc00310ee3ee47ec81db23363ddc7dd91c707f246d47cf51c79f3646d6170823513364c144cb4fb9805a3ee28d9c7f30ca546b692e8652a3373eac1fc8fa68ad715ac2ed51998c621fd4934518b929e194e32985dd0ca1460e06c802100fa21fa7e4c47308de3f225e9c4d90ddd2e3602b83ee96632cc45e98115171941ce3ee9072a303172429b517d80ae44ea8bdc5c502dd45e62de85da9f773edc1fc8fba9eef3ddc1fc8f72a2d310ec04851539a1e34442be4f799ef20fec7b9509b8752426a8a6c08908aa458a8a3c0472395451631081a287e718e41f94fbd9f7a0fec7db51359dfe0fec77c51319f4e0fec7d6512d9dfa101477f4fe18e2e1c147f0512b87724c0a894c2772362067a892c60f07b9442e33387fb100243fe3a585f4a1a711bc2368f029fb3434c7e183fb1fb143de7d387171f89438e16d81289e8b3d141fd8f40a1a710141fc8fc4a18b02ec43f482d8c1a20b2503c62b140d428e31b9248924718dc49150738c42488a718c0412429261e201922e9303188471848a98c4222a24bec62122592246310889092f7010447d4979809e46624b9c059221525c602c90e292cf207c839467980be19e24b1c3ff2551256e01e91ca8bff0b8c2ff40ed808203b24a4c0412549250e02792be9283013c98c493f9032460241ac83522dd24f6243917c927718248cd4913a192434a0a3c133028d057e09a815e905720544154149826605220a5c13302950516099814482c304d40b0415d826a057241ec8171079242e13d90a29187244c46148b7922622da481c9491205224e48588929107250c4414937928624da48cc9431231020e4b38082923b259c48e40df92f2037a477c97911dd24064c08900910326044404905930e2412492c96312e5241e4b88924912f25f444b487992f621e233dc95b0cf5157e4a0855e920b24ec2af4903927e157a480c93d0abd0d0e4838342913f240c1a14895920a0d0a440c9010685037e44f80de8107225404140099102002243cc8790011220e44180089fd317cc35f4fd78c720fb27eac04f238d1e6620087989fa720748e94fd18c0247aa7e6c5bd23fd3f0640c91689f5316dc8bc4f9d80c243fa7bac06121ed1d2e40e874a9087206c42148479036211a0acc13702b11a1e40f8686906720644194831903220c2417c819105d05be09c816e906f206441b4d178c7a345a77dc3ad22f502de40d80b69583018c862494d8092013c779415788ba0f72038c35706a20c2a001c94d1f82055c0278f9d00923bec038800300a62b048718d158246069c0684ac180e225347e0815700923bec3de800292b312a42894781854e1e024a6c0710006345443bc0532629212617e920e845b188442481a4800701c400180551eea08b40268fc10c820fc47ba822d009a34547e0422d90ee01c4001805502ae2b0432088e6844f089c1a4822c90ef21dc001cf751f3a3f54025815700e2104c00148d98abe0d0c4a6893e8217012c96792092421000e038804b02ae015c00182eb1fae18f41f840038096055c0858fcd1fd201c402b80030c42075c9088fa911b2242c4ac897707e2000c31e86391fae3f4c3ed86ff0f361784325410b80e2012c0ab80030c4225bc7eb82eb224a3ea490888d9121625643ea80710216000c32586ff1fa23f4a892c1d700e1423e26e83ee9fab01c47ba8f9d00962b041fb802d1fa93fa67f480709fab3e74038804b02ae3ee602b807895832b047e68f7502ae01c40018fb90fe63f547ce862105c2484446c890b1272256432785f70826146c25b85331fd3137427283111fad3f560ab864100e2015c1f881571a2b104c0384ac180e2055c001810b12de3f5c30e8ac11fa23f4c68a8f9d1c624a2a7e8c41b1e87015c68cc63907e1345620d805721b52b06001807102ae25bc7eb861d0836042c02b8fb91122436c7ce496f883613fc18848cf8c3e233c89491fc92d3183c8fb494d9292241a33cc0e10cf1143e15381068597) (q (ReplayFast.packedGroup 6 0x1e4211801720be3edc15382b3020e13648384fb78312080476c80851f6d42fe2fe83ff0c3e014c0e0901700f207147f9804f0846417c38b846f217e1932869cf0320963c0483381d520da434c0e8902ca1a7434c0dd8ff2a1a700ac3f983ff00a601e4027861f00a6070480b842320be1c5c2378653217f3cec4a791971df213741f34f03805a3c0c7804fdd8dfe3dca7e5c14d02f53f2622e905e9f8b417c7e1c60902ad3ede2378f3a9f3f138c1fc83e69f3300ac03c4f019e023e5483384132096146414b4f01a0ce3c047ca8b8d052e412a780cfb90a31002644c800883830704780441d80ae1072783c18d1fc93bfe8ad8fe48383075c8168eff03823dac0ed81cd20da3f9431091870bfa3c1a77fceff039a3f9277fc1c11ed60fdc7cc81d7205a490483882b51dfe3cec02380250c06063446286ed1f36076c8364f9ba62a26340298f949f330fdc77f8f3b008e07047b5906703b641b41ff86212096015c0eb81cd205a3f948c388c50dda068c1218f739a3241ba56dd04b00ae43ea0e0c1c12096015c56d906708364c020e0ceff1e76012456d9067005207047f98f732602075c02981db039a40b47ca906d1fca25042fe88d1220e3e641fd905f17a6134483883db056611740c680231db13e66170919a9ee72b6c213906695b700a477f8f3b15b63e5402980e11e06412c024807907ee076c0e081d7039a41b47f9902d1fca1fcc2fe88ce9e07014c7814adb80522b6c82580571e052b6e0e081d70a3e04341f1851909c63fcc816830f05c22b6a7b6c89d1f293d0621f849c9dff07347f281db20da17f47a081d7205a07047f9805122460fdc213841320ce412c3f98eff009e08b44a782e11dca3e5400a88ce9197228c4654f418c423c02783d10712a21fbc3274f05802a041a781c41300f13c060e08ff29dff075c0e6902d1fca1fcc2fe864e91e3094c96b42ad9116222488386ed031a062c0d181a506d60ab40f58395110223c41764efd808228ba77cc6ed1dca3f5400a92c89def18b402786ed232e3b947ea83e700f6044c43c4ee58c5a013c76dc6ed220a068a527ca4f14a634462908a469247096c33cc63b0369143e153810482cf0134950414f8ec217d203bc167029e44b477c80771dca0a5c287407782ce44b403b814f039207142878ef71dfe3be428f87f31a2219e478384e11022293a33ccef70cf20c1c9738edb12464c3c7824d11a1a6000a0b3c0770392059a646c3a10789254e46f889482cf059c237800292031c5c37e8fb091c30a641674167829e059c28f88e082cf01dc0e28c8d00ee01540a783f70006059c688863b07ea3f1487b89010ca6254c4aa88eb2242015431d83f51f4e3edc77e822f253d3bf631d83f51f4e3edc0da82db25293bce0fa85f49a23431c7e44c8f89ca1e6a646c1c100ed322626c83e0929b1a14043c08703ed245e0bc914102b1059e7e1805702cd24067e287f31f6d238621384131f8522a62ca85da90eb0eb41b1483f8b8e05ea414d0f1122d19ee94b84e10cf5209e85087c8904b165c417467b922e43c429a45e78c720fd222ac04b1319059e23983f50c723f7203bc14f0852053c001807702cd0a5e27189a480ef01dc0a78003052e11543f6850e88ab000c0a78077052e104c00187ed08de109c7e1429783c20fdc20984551de63bd477c86210e2e253432988a912a2253c4a986ed232e42fc7ea81a3045e08c4119846908d60a5c287c4271df90a5e16d83e71e063224646929709be3c1c31b9263241e20e478285fb0b9221d44118827104a240c1a1867b052e179a22acf9b08aa11bc7d34455a28e1c5c376918a80ef053c001807702cf3bfc23784131f8901fe088887e80ef01dc0eb814f07ee01fc7798ef7009618844c682e111ae24648cd83f70bf63c1492084131dfa4a8477c407f80ee053c001807f02cd0206172808082cf104c7cd408189ca2b6a03fc1d707ee104c2138f6d008a2634376894f08de143c7e14077829e000c0b38ee51de63bfc2098ef9129a01fc74081d71dee104c77c8621191e322c03a807707ee109c77e87f325d63c1c41f812b0252344400a80e701d2253c37681a3045e1154869407f83ae3bdc2098ef90c423224646826900ea0fdc2138efd0fe64bac783883f0256035c0708edb0042266c16f82dd1a2225444a7895310fe1bb48cb90bf010201fc0d183e7045e11b4869846b09be498c123883911c2220448087130b9220a443a4d118c421c4c894483f85b608b486985fb0bf218dc78289271e01059e0a7800302ce104c7b9450f8fe63e620b3d12d0a1e053c00181671e811156931914d076620fc8be857c82cf075c0018f6d00063e6c21380031f3e3f2c03a83f700061fcc22a82db02ce04aa22ac0472261059e3f9807707ee000c00a813b01ce03a493591b505b604a42378d1102ca059c93980ad0162055422a9152a36b011c11685f908de3f1a8cdc7ef045945f60aa92d4a2630694376894f1f31143e0eb814f000644b47b683f71e8201d403b84270a1e3f2e2378fc29e8311bc7e2450f8a1e11bc74f450f8fe63e6c0238f9f08de3d04070812b05b608b40d285fb11aa3f2c89084d90a1e0c8a7cdc46f1f353d0603e804708de3d04010913105b604ac06b8883226b255c7cc513180423e7c023807d034a234446a86ed112e21fc890894f0646) (ReplayFast.packedGroup 6 0x1bb497d925109ba047c08c8f94a18f070473e803f00823e547f9811f218d494602e80cf07ea08bc3209250a4d3070473e803d0e5e41b483788890dda06dc7f9925d8486451292dd259038239f400e8f6b003e3f948e9904b0c2e495482f906f08e63cec042805d223e038c06791cf075e1cbc83686fd0032186c6fa8df10c9a19442fd87cb20e2136416686c703320e1c10b8362a4b307044538e7ca3db47b48335255881a486a929c2c70201474e01991d2a4a345147f951d3a0de474c23c8f3aa4931364833896320e1474e04281c11cfa010c837872f20da186c928905f08ba492497290671ed628bc444919723a6059c7f98f9500b64b0a928c46d20dd492620f85d908ba126a911c0592585228e304842124351cbe397901720de070473e88a32096010c9118adb08023b64833801b114a3dac917888b1112441c37692091fe606f47f28201030e0ac4906522f838239f476c9229803601a2911d06f1146412c31281c11cfa010c39790170c12488c7f9823708da068c82f88d7084248ac90d806d00363b62911d06f1146412c0e08e7d00861cbc0de922308da417a911c6090842486c76c9017038239f47f2801f00da222c88382012316061c30181c720e240b41588f6b243f00dc5e9521b8066055a906c1c72059482e0e08e7d080e229483348a39146017488c52098c4e4952451c8a31e7547de08d84dd07e9466e0e08e7d003e074c7f248a3838239f4397901720de466c76c88a30032007c00e8fe51ed6182c452906723ee222400083f7080e055c82f51f7838239f437691f708f23fcc825920580c64462451c8a320dd47de3138948a3970acc8fb519b838239f4837801b114711cc23c88a32336417a8dac1c100d239f2451c1c11cfa1cbc80b803d20de11e482590fb00c601a47f988890c4e1bb44a4472fa0de070473e91b511463b6400d81d9038640b47f9862723961cbc79d82432496068a8ffd22b00d13db603090fa8e5f0fdc0e08e7d0e5e412c02e913b1f8a137482f840720ce22943cf8f6d1ed51cbe1fb81c11cfa0ff4200905f20ce1cbc8c251cba0de070c7f9862703b240b40e08e7d11463b6400d91b522623cec93e86ed03463e6c8e54fc58c663f12898c627003644c28fbc603031947ae4019070a3a71bb48cb81a302ce472e11791c7a2063e528dcc4390d0d46d60e08e7d0082070c7f9519b882e412a7e1c0591dc9232e46580f8914741bc0e18ff30c4e070473e8041039e3f940ec902d11463f0c0d18f9b045e090c7ca8f3b00b24b5a7e1c1c11cfa007c46b922b00de0fdc0198fc295b700cc56d51858bb21282451d06f038239f482f81cf03b2070c7f2902d1fe6007c313918507ee0ff4203904b20ce00cc30488a507be1e7c7b584b71f2a03641588f9b01f2228c46a5185a0de070c7f98627038239f402081cf1fca007c0ec902d22fa3cec042918500de22243768f9b1f2a0b2e02c82caa24f449c0c35185838239f41178e30a2fb189c020913184864852882d1ab03453f1620b82d89e031e7c8334ef788220f7256dc1c11cfa0fdc1fe8fc4861f171c0c141c19e022b6c0e0904b00ae106c97e41c1861e40b40e0861f1ded0706187902d03823bde0ee906c83832b6c0138f01061e40b40e0901722fa3bdc008805500a23fcc79d914711a21bb4883894f1db6417c21681d11fca11741ed80b109a207e47b5802522b53bde56d802700f2109c7804adb861e40b478081c1202e3b6456d8f9503a207740e28fe520da3fcc10080230c42012c8ad88c50dda4a9479d8051220a0fdc20d8ef720954416187902d038a3fcc0e0901715b63e5402581dd20da18840e88fe51db2008c100915b118a1bb49528f3b00a2068c1178ea19d4201e276dc71707f6193256dced9061e40b478081c1202e07440ee81c51fca41b47f985fd040218848c588c51192441c37688eb12a2451c79d8adb20be1c5c326827507ee0fec11b904b20de14047eb4adb9e0210b476d8f9d20950c3e7808adb085e0c3c43b8f94861f04340e09017220a3b6456d831503aa07247f282271fe60c3c10082e113b144167808adb085e0c5401381c91fe607548ca8f95061e0b8492088a520e23dac16a82b515793dce2ec855295b72b6c3f7906c95b73c048828ff31ee641b421791310c5a2b6a898d1312309462e0118201031544c6780918b1fca180c898518b9ee6075483651859ee641b48828ff323163e547cd88d1220e46140ea8fe4a30b3dcc8368f01248222948388f6b056a46128c5cf7320da070480b91051fe63c043cf904b009e462c79d92a511a2441c7b9906d1e02490445290711ed6075415a91851fc9462e7b9906d1e021e7c825842f220a3fcc76dc04f00a6070480b8079001a006401580271fca3b64100818b1db623127cdc04b25f13dce0e09017220a3fcc78086211f36412c02b841b1fba45f4325894f0dda3dcc0258f950a022e328becf010bf644c692090709ee718840d182371ee53e6e8828ff30c42070480b8f01009e490421390710bf63e6c896c6ed129e44a638a864aa20b3c042138f78a1a709d48dc8652a17f158428b4fb78bd20fc2781d10712a21932780c02d20ce3c04781904b21a63edc85f906ca1ef013c3169254a17f014c98b4fb79fca014c0e090170c3e0ffc2fe802d217e40b43f9864f12a2441c8c38f6b01c2))))) (q (q (q (ReplayFast.packedGroup 6 0xbb449884ec8233132439381c11cfa00f46fa8df10c7210547ba83ed0dd63e5426e868301b2046427c815b078644da959c1c11cfa007401e84c907ee1024201905f209618e47ba83ed1f2a137406c806911124bec08c815b078617640c052af817a3fcc0e08e7d003a3cec01e924b228d4a563919202a41b070473e801d1e7600f403480bd1fe6070473e81d31fca1324317801d1e7600f44458889111a441c37688eb120e076480b8235254a03dc0cf85dd0c5a41c416d918b031a412c30388031db20a9c94a9067241a0fdc20386730e46417a94ac4c90c5e106433986f304ee49d61da833ca41b1d6c92a80330de6417c77b843f118f172424840bda4ea41b405e920c81ef180c15b8069118e063205ed27520da03dc79d80bd202e132431d92af252a3f92957d275037a41b294ac609252a0ac41598f6b20e2136401b83df2553104421084c5898a412a950c3630e871d0c1525295838239f400f803d00d2222c88391cb20e2181c4479121030e080476c88a320be4a2c33987cb0da14a2e208846f20954a169158650a4eb02f480b80f70e2a26a258bc487162d49c601983da9fbb3f7438b840d20bd3ef62078fbc89ab1c5432940f7838239f479d80bd202e00f4379927501ee412c20192691fca06e481684d520ce49c492d44d5838239f401e92691fca00e430b928509aa0f7a942c1c11cfa133c26890711ed647b62fd87e9003a261a26ac41f098b11bc82f40f7899218ec03191ed25164a1476c8033099218ec03188e70de6070473e8df51be2496c445922b220e255c32987f30fce40b483881b90c263f941f0801f22b612dc26a84c509b207e47b580f701ae036400b8f95011215f4948c50d07e903de88a887f01ee01ec09f80b4a5174a1476c864508ba1ce2942c4c90c76018c47386f3202e070473e801b00da222c915910712ae49f43298fe5037240b43f991eca4fb17f48c5527b8c2e00e41f052798112458a93ac6f3038239f401e906d0cde198c0de81c71fca40b400f83b9236a222c446888f220e23ac89091cb04f241c41008ed900662f4c1ef8f6b099e0ac483387f1064d49c63f9922b12ae194a934c61f0806007c92cc5fd0f29431e34281f6817b02f40e1906c817b132431d8f3b038239f4863925907ee100c05e904aa4b3070473e803d036e3f9400f806ea18f431c0db8fe4a18f222c88384c9049e18ec0e08e7d003e17f40c682a7037e40b48e5918720e23dac837904b00c6239c0df902d2456255c86386f31fb1431e264824f038239f431d85fd003e222c883818d054e06fc81691cb20e2461c7b5906f20962b0403184c907ea3bec069506fa456255c26481c11cfa100c30f91fd0c9a1f2c3f986f320ce1bac26986478be617ac3c144c98c8e132492c472f8bfa186c37f8f032315191e83784c90e5e41b43238fe50bfa186c9894651803600f40364647a0de1cbc83686fb0c8e419c934922b12ae1324837872f20da186c32692710bee17ec82f803920e211b4267904b081e0f7a323c6471f2a070473e906f0ca23fcc02084c9218e3b648988f3b24d22224376872f20da451411791028ca349d4934922b12ae1324837872f20da186c32887f3037240b293ac72f20da41bc37f81b7202d49a6264925b8382000473e508f803601b2323c4c9038239f48638ed9003600fc03792691fca070473e803f0992431c76c906f0e5e41b430d922b12ae191c82f86fd08da3e74328904b0bee17ec8388039211e40b43f99251a0ce103c93f508fa4d23f940e08e7d20de00fc44486ed211d191e91589571112465c37692691fca070473e803f099241bc397906d0c36496c83381672096494432386510fe640b4847c1cb0372405c9048ff28c8f1034397906d20de1bfc80b922b12ae223c87884c90c36185c01c83df0c8e193c3f981cb2059191e25b84c90e5e41b4323908f0a65496e915895724d23f9493886f324b549c6264906f0e5e41b430d864d0bee17ec838841f24df133c935c03907bd496e2ec925aa4d3070473e84c9218e3b64837872f20da186c2fe911b2625496e20f84a0a23700fc00d922c9f3b006c30d86fd0f2b0edc03644c98e5e41b43ca8f951f3a3f942fe84c89f3b070473e87951f2a00fc8638ed907ee1cbc836840920be100c825840b20ce006c6fa8df1221a113422c84f900d20fbc44486ed24a11e56397906d038239f4204905f0806412c2058f9d20cd13268638ed9038239f400d803f00d2070473e872f20da102c83384032096102482f83f7218e3b6400d8df51be2222c44491070dda06349288795099213e422683f10bd217bc88d44c988b213241ec91650c263dac15b9070a4a31cbc836906f00c601749284795838239f4397906d08061e5482552519fe6497479d44f989f213cc2be51d3889a15f2863c72f20da070473e90c707ee1024201840b20be412c833803308ba495488683db0bee17a43098fe5096e13447ba9071003e3dac7ca82b701b2232e465818ca18f070473e91d30e5e41b48638fe50bfa496c837861b038239f4037922b12ae4c4a8e9c03b007e00f47ca92af1e75431e92d81c11cfa431c79d803d00de431c79d91d3209641bc397906d0c3648ac9348957202e1bfc32685f724aa11cc82f50c78062496c8e9904b0e5e41b40e08e7d010a017400b80d7239e056c863806f1112) (q (ReplayFast.packedGroup 6 0x39f479d803d111248ac376895701be41b4310840b12b603740d2901708ee046481640df911e43c404e8ed9017e00dc79d84c90c5e1824451905f241611bc825841117a60f7c83884b707da13743f1853281bb48ac4ab80bd1fe6070473e862108164a2204ec0bf006e02f47f98f3b038239f406e906d0c42037c5e990710bf60274833840b0fce194486b864e813b037483680bf006e037c5e990710bf602f47f98621038239f479d807d003600f426484d107be0f6c2f485eb0c2e10fc7f2809d1116234403681a312921024117901720be1c9c375409d838239f400d8897220e02740c6813f0a1d037e79d80df20ce107c20784c481bf02f47f981c11cfa037483686211e760fdc32888890dda00f40d2922b12ae046406f902c882f17c49904119817a3fcc31080bf006e0b843f98f950c9e03842fe85fb1fca41c4166912e81bf02f47f981c11cfa3cec06e906d0c42194444486ed1292405c915895708ee4a2206ecf3b255202fc4529067038239f406e904b080202f47f9862d0c123cec03e801b006e03bc01e8def1be60f7421f86511116222444b887f0dda465c04f809d03463f540b383e706e208ec11f829509be037c44f40dd8c1202fc45284c90c5e00dc20883df098e03742b690fb07da018428b40dd817e182401b841107be135c77b84c90c5e024c6fa8df108ce47e439183ed0b76128205fcf6b038239f405f902d017a3fcc00e8f3b007a03741da841720be01a444486ed08864a9480b8441023241b2220c1c11cfa007401e80692456255c220888f2242222c88384c90c5e073c7f282b1031a0c9c2fb87cb251619ca221cf3b038239f401e80bd1fe63dac00e80bf205a105c82f806908e23e543168621209641b43cf9067080e110a238c88925f61bb444582e101b2067c862928c888704648368f3b082e417c237904b0822267a08cc1c11cfa3dac00e80bf205a3cec01e841720be01a444791211116441c08c80dd076a461c2378fe52096185c01c91fb054e0c9c3f487f324a241c220bca03202e3dac498811901ba0ed40e08e7d017e40b400e8f3b007a01a44479121082e3f9430b803923f60a9c0e7832720da1fa43f9907120ce107c93f4417911e4484445910709920ac48c3832720da1f2c3179202823307e406e83b51ed6070473e80bd1fe6007479d803d00d222344758119202e08d41394119850e03767b581c11cfa02fc81680bd1fe6007479d803d0232177420b905f00d2222c444922b220e1bb44ab92a50346069480b822f047608fc16e8441051e07e406e84ed1fc9110626481c11cfa1bcc392906d08123f6206ec1c11cfa3dac00e8f3b007a01a444588971bde37cc0fc82191db201f404f809b10fe1104221814101ba2424238855e882f04642ee8f6b038239f405f902d017a3fcc00e8f3b007a24c45019017082e01bc718888b1112223c1178897220e1bb4878828f034a07e42768fe50432063c76c807d013e026c43f843f01e203cc8868a011412107c18d906710e614da276c2b1030d105e50190171ed624c408c81c11cfa02fc816801d1e7613b48368eff111622240e791070dda3f9420b82b1045e449a276c3f70bee070473e85fd0bf6102c7f2907124de419a08ccf6b038239f400e8f3b007a01a405e8ff309da41b4310811920be280c80b8f6b1262070473e80bf205a007479d803d09921b246f78df3111622249158897220e1bb44ab9187228a26340d28fe5045e08ec11f8f9505ba0a3c0fc82191db201f404d8141112a2594780904b0806261c38d864c9e03132431c80611eea239c83387f30c9d13b608c905f1406405c7b58931038239f405f902d003a3cec77f888b1112441c37684ed045e105a77fc1c11cfa00f48da4417817a3fcc0e08e7d1e7600f420b81a294073dac0e08e7d017e40b405e8ff3003a3cec01e8235255e01a483688890dda4a9420bc19f0c5a0b848258f95082e3db2498c4c90e4e1c8c80b92af20d904667b581c11cfa02fc81680bd1fe6007479d803d099201a4446922b11d6255c08c86f31262405c392906d0c42102432649318de602f47f98f3b046a4a7a08cc1c11cfa3dac00e80bd1fe602fc8168f3b007a01a444486ed023241b44989017046a4a940cf862d05c2412c7ca879f20ce101c2088a1b03be0c5c842818f140524c608c906d038239f47b5801d017a3fcc05f902d1e7600f403488890dda222c88384ed045e068c0cf82e11f2a24c431684071e02412a498c0bf205a02f47f981c11cfa3dac00e8f3b007a01a444486ed1116441c08c906d09da08bc0cf846f2096104450d81cf062e3c1a276c28f039e07e40c58fe48233070473e8f6b003a02f47f980bf205a3cec01e80692456255c44486ed1116441c3109187255e10248a281a51fca405c327822f051e0c6418d818f140102fe0e08e7d1ed602f47f9920d20da18849579017017e419c2058efd2456255c27681c11cfa3dac00e920d20da4abc80b80bd1fe602fc833840b1dfa222c8838f3b007a22243769145045e132439383c3051e072c0fc8efe817f147c906906d255e405c05e8ff30c42070473e8315003a3cec01e92b300da222491586ed25f6255c8a281a5045e08fc05f904b023213b682f8fa308ef17f40e58fe481b7185c93540bf803a00f40368889232e222c1f38477017e21fc06c80dd01b6) (ReplayFast.packedGroup 6 0x27408e8477209606f47f9862d17a6045c1038e31111208bc376919711cd25e601a84c9013a047423b904b00f606f47f9862d03a640b43058bd3022e070473e8df51be222941ef90670802081c4bc8e3111123e5411786ed232e01640708fd507ce447c16d84dd011a238c0b691f897a7132404e811d08ee412c03d81c11cfa006400f801d0036466c7f28f6b1db240b40de88a5010a2b6c7f9906712f23e5402c9080940747e41ef411d823a0fdc92d411d80f61044825809d038239f444486ed023a007c00e801b23363f947b58ed9205a06f40428ff312823e5402c889b81c2447a08ec07b0822412c44486ed131a465c210905f084a419c1fb8117013a226c81681c71fe618b47ea8f9f0239263608b809d099208bc12d8ff312cb18b40d1489b80f6263444491970dda1044825866f07ee045c264862f013a1bac06985f30d0a226c7f281bd12ca3fca44dc1c100f610948338315111e448444591070ce219a404e84c91bea37c40c291cb03be41c426982db075a226c26c8f6b05621fc4191489b8f061df414c889a931b22248cb86ed00f6104482583f7022e027426481c304a607647f9902d12cb18b4473c9411faa04761f3811d1f29227e8dd918a888308bc08ec2db023313744844117899201ec04e81c11cfa010c825807f882211da03dc09d0992070473e807b007600fc02080431f2a3fcc825863b04b62b0468a83f480f704747f2906d013a132403d904b08ee045c03f9017039640b43f9840f20cd01fe03d904b0992027423b840f20da01ec825807f1ed6046482f8717022e1f2c08e8fe5099218e404e805d11ce070473e801d040e223c878888d11d6222437683f509ba419c22087f3007241c481681b905923fcc8fd8621034a07e416d927504f10466264809d081a11da08bc07b209641b42648639013a017447381c11cfa01fc7b5801d040e48ac4ab8653022e3f7480b4117823a3f9403d904b20da132431c809d00ba239c0e08e7d00fe3dac00e820711121bb412981cb036e40b47f9898d238d01fe0e08e7d00f6412c03f81171db2006c83684c90c72027402e88e708ee103482f806d245644d208bd06d099218e404e805d11ce070473e88f1202e3f74088c8a70ca501fe83687cb00fe1fbc816407f80f6412c03f922b099218e404e805d11ce496a03fd06d023a3f940dc8ff30c42072c80b82c7006a235c47681a505b60cf41da871523f607e413c407b838239f403d8019003a006c7b58ed900fe41b40e08e7d01bf100c453407f823a3f9430b81c11cfa41b4201861f00fe0b1c06f84d1249101fe08e8fe50c2e41b48168fe3023101ee0e08e7d20da100c30f811d1fca027426482071116222491586ed232e4bec4ab83e7113e059c8338111228a3fcc02d825b0372134c81682db1fc641c404e807b02b6045a03dc0d514f201ec03f4111838239f48368403040e22248cb861f113e059c83386ed07ce13749158957013a1324117811105b6044c2698ff3128221e4816807b01a204747f281cb202e132404e84d31fe608bc8368df51be205a45018965031e0af41618a09a18e0d8a501c1c11cfa100c4be49658f960cf40ba854f0fc224c6267907089a7016c4914111823a3f940e08e7d20da100c1038889232e187c44f816720ce1bb41f3922b12ae4bec445809d1faa3fcc02d81b9205a3f8c8388111022f4a3408b8f6b01ae134c8794111845e056c08880d500f621fa44fd06d0c3e070473e8403040e22248cb83e709ba1bb404e8f95113e3fcc7ea914505b608bc484c16311c70164874489f813a132412d91030139081e0e0806f1cf90476836809d0172132436481c11cfa37bc6f98185003e047482580430806081c02d8ff303c609a403783958bfa007c4458889220e1bb48ad818d228a0dac0f58394840f070473e906d023a412c2018043113e3b6446d88e31fe6143c10348e3838239f4021840311b6405c04e84c90c76096c0df902d0002070473e85fd003e222c883818d2396461c153907120de3daa46dc01f237649f244fc1c1030a027444f84c8823b061404e84c90382017408e8ed9113f021447881e30e37096c067411da0da132431c809d00ba239c0e08e7d003e061408e826924fa07a40f188cd124648ac17c806d007e3e5208ec4c90c72027402e88e7038239f408e850f90fa233208ec4c9013a405c31c805d11ce070473e82071fe64c7404e84c900ba248c16d82530c720fd426e81c11cfa345406892071f2a056c01f811c840f41b40e08e7d003e456c0fe820703f217f40c684c9013a405c129818501721b246f78df3033618840f283950dda253c32686f307860a3a1cac621008245140d28293072a135e12388e31129131e1d985c5108d13162de884688ef017468c44418fce48ca097c163025d037630b841f243502fe58e8b23109e2c9205ec0c5021e21fa04ec0bf017a3fcc0e08e7d1e7600f46f78df3013a3b6406e9067114a134483684411fca007c221806d07ee10247e49164888717f400f8621007a222c44491070dda456c0c6895b228a0694149836b047608fc47f88db041d110605f803701ba419c268809d1db23cec30b927b1f7a117426240dd813a3b6405f844120da228c82f920b01b911060e08e7d0816037606e925a823341c416684d901bf06641f080ab0209037605e8ff30382))) (q (ReplayFast.packedGroup 6 0x1e5234ac623220244bc8da867721e61be43008fd11192257c475869504f243cc1a5835d045215c41a990e110a627aa311d1eb06960d741149101225e46d487985690ae215ec2bb896700323144605860103162314376862318aa010490446238cee1be462886010032062c8838951118a4bec9068c6d0c6a071c0da8c5d18a20d2c1ac80370c12312c16785f505621cec599887b0c461b4c63e87b51681483630d864d07ee100c2058c6118d200dc26692e91582312c62784dd05b6482e01f92cea3d700b488051c7847209d28ddc0cb191546d66918c7500323f44466922b005a30f42bd85710ad215dc09e81390106035488951b1846e189c02082752362068a879d1b521e631c28dac201040a347a8cdd19b047208d46a2519b8af615c42b48577192208dc8895137827a04e406a513581aa3252897c13b027a447a893d0ab04b9440609d813d002d43ce1018c50a1d3255c873d22b027a04e404180cd189143168558c48927f16741c1893ea10b02640a4505f8d3e1aac2fa42df890e160c04c814905be417a840c3890b4a3f9485c8761209541de40f90718d0615f2837c11f0242005a836c2cd0ab9419e0f98262a0bf160c68a504b8d521a742fa502d8ed21de42fa50178be217a43c1492f910e24ba053c613243e0f7c053815880e71c7c039459f8b3e1db47f24ff38cfe10f27f2c38910653f7693c857c9be716946f94fa386ce09ac7d1455d8c2a066225ec55d09793f661d88fc98f5209962e0884684c309941a882609f4707ac1074f958dc23daa7bdc5bd1ed70ec48704f3b8b2e42e24c4c6d5131220f2783c75905753c061be90b882c316e41cf879302c13bfe2e08bfa9db3039471bc74509690ae60fd82b882c3045441e907702c1091e71b82469cfb1eac4234e3791822392715c6150c2220da714c1eb04da083a6fac6910b1a20aa6f9c389217137be33681e89a2b10d42244bd58ede20ca350c7b50f761ab435085f497a7165c1c385bd075a42e442390e10d4a24aa44ac38711292bde1f1851295b715b42334a038c1e0f7a4c6c57308cd25e61c389318b2e20ca479c8f3117922562cb8894925718dc8b34903916e24aa473c851109a2f5223fc43508fd225635890b8904f439423f471b8c6e209a314c63d07d913262db811507ca439c0b044379206262a18fc4c30af90abe157821085d3052c16fc91d1169081e31e850483ff10f42be41fd923a11220e0c037224905b60d3825c823b04740b6804f009a38a20b6c11d1c6e012c715411d807e01040218f7a822f0104200862d0c5102764cb80c31325020e01e806880f7132404e807b023a11dc82580830c5a3fcc0e181c7202e05b418f408392f2239c1038bd30992027408e84772096045c03d80b9038239f46f78df303fa3e5416f9017113e0c7c0e38ff300de222c44491070dda465c0c58fd507ce07fc0fd82e905ce044c44a887f086e020a18fc09d038239f408b88e717a625e41038f9505be405c44f8ed9010a061426481df00b61c6a16fc4c9013a047423b904b00f6070c0ec89311fe640b444486ed128107f64bc820717a6132404e811d08ee412c08b807b01721b246f78df300b224c44458889220e1bb40c5818d02da0dac80b81c303b223c47f9902d1db23f540d182a903fa0b7c26b416d8992027408e8477209624c444486ed131a0c7c7b5805912f2239c1038bd3022e01ec0e08e7d1bea37c444f8ed9010a03540b6802f0c1245345014979863e3dac103811d0c06487c838493191ce496a18fc20717a6132404e811d08ee412c08b807b038239f46f78df311ce0c7c81681c71fe618b44bc8931055a01ba498c931063e40b4103811d099201ec31785f70c0647ac33949799262132404e811d08ee412c03d831f205a071c7f9862d11ce2f4c08b862f038239f403788890dda465c4c681670dd6419c2f588070ce524c64bc84c9013a047423b904b00f60c7c81681c71fe618b40ec901711ce081c5e981170172070473e8def1be61bcc391905f00da4c0c4458889111a11a411882330dda23ac7ea8279040207fc49880d905ce21fc041889492632b6c83384c9013a047423b904b00f60c7c81681c71fe618b4473811717a6070473e806d1112465c1f384dd0cda081c6f78df3055a180c498855095b7027403d831f205a076480b820712f2070473e84c90de6239c08b8bd300da2234475827904023b640428889232e071c7f9811d08ee412c31681671f863e524bcc4c9013a047423b904b00f60c7c81681c71fe618b40ec901711ce081c5e98117038239f41da89790cda01b44458889220e1bb47ea81a305b609ac880818692f3132404e811d08ee412c03d831f205a071c7f9862d03b2405c4738bd3022e070473e806f11121bb40d1826f15ed0c7e4738207030a2f4c264809d023a11dc825811700f6070473e82b100de222c444888f220e1bb489084ed031a26340fc85f7063e0ed44bc83b9051e405a4bcc07b09921c941dc9016863f0c54317831f064e0b6c3e584d30ce61c940ef48e78992027408e8477209601ec0e08e7d08020ff4833905f0e464612103c4c9013a047423b904b022e01ec31781c11cfa3f940e981cf205a405c4bc8f6b040e2b6c20083fd20ce417c391922f2406223c3e58801224241c41dc82b5064d081e03d8fe503a640b40e08e7d0992) (q (ReplayFast.packedGroup 6 0x457c36180f18eda136a03fcd5d1ab2101c6ac8d5d0ae215a42e485db1461001e880807f1aca316407880391a1608240168c2100323f4446488cd113248ac39d8d610a1e35642228409013e001c036450f9ac2342c7e888cd245630844f5895f1aaa100c287495f9eea257a4f5cd61184227ac2018d550c82078a4f5cd0b0a1e308239dc0391a16359462c8fd1119a48ac46286ed006e33040168c2100320d2c1ae822902722ce44f5873b1aaa18d43188d291ae23f5417a82db2432339a59cc42518b23594685820919820d2c1ae82290af615a41ac84671ab2457c22284cf1ada0b5c15b8b388e7710943048d0b1aca3f44466922b118a08243008cc1069615a41ac89eb1aaa1cec39183b7106e35b416b82b710462cfa39dcd650af615c42b4857712ce35a42fa86770c4a1cea4f5c79f12bf1c4467340f1805a30846ae895f07ee100420580f092bf00b461080391a16143e2878fd081e3358487d8d5480ff44041a5835d045201fc0784623968236d21e7c4151a3103c66388019007200b401b90f31a3e30e466a80f1079e188c6e4871119f2257c6eb800100d2100c0208d9d099a35024afc0190e2233e43cf8b531b391c4601f80688c4700040418401080e102c6568d9d1b6a3f146eb43cf98e2222c444888d220e1bb4475818b030e49f427685dd0bee180c1538dd71b0637ac40186231b920f3c6ce875b038e1bcc6a0827500824a9411791371959188e1a584cf07b23f0436343cf88022a5a078c02d187200e468f803719aa00641e883cf0136222c4449107232e062c0c3927d09da180c1538dd71b0637ac20884251b3a200c6e487990f061cfc6f8409b87ee000203fd101005a026c1a5835d04524404311807f0e22081461880f113d634646148b4d12be180401b8fd1220e25445a18c350e16187c1ff864c968710fc2b4857722be2d0c26d4b4d80fe440438882050032257c7e888c911322d2c8558c0e969701f404f49eba20201fc388809b01e20fdc4af86010842103461a8c290e16187c7818fd081e330c4102834b06ba08a42bd85710ad2119c61684450bb617245a5409b86960d74114910100fe1c44102857b0ad200b404d846713d630b204dc34b06ba08a4880862300fe00b438882050032257c0c280371fa2107c68c8c2901e242ac607807d013503c609e8049009a303c9618c168137304c1a58359118a232443c8899013603cc0788a9b1522133c16b4b41826e04e459dc5d902f51c460168c0a876f181c400867280ff440400c807f0e2231b42fc912f076e439c466471180fe2cec630813b027a43f488f807f18ca1c448808019026e04e48798c510c020edc46488eb0bc609e259dc07f0c46440400c834b06ba08a42b490ab18921e54636862f16760ff42008c6518d200e4391893b21e6200441b8b4118f12cee00c879518da010c036888b1112441c3768b3b037a315431692a49677314430083b7a1e6062c628407f8c46440400c807f16762d341db8795198f42ac654479580861c2c2fc84030c3e1e521dbc04300320edc01c8d1d1fa22d568ff88cc876f1c2c2fc84030c3e0edc3284b4d8032443c1028d990e162d3444588e904ea08bc89b808319392d362bd813b0ae215a42bb813d220e3f4488f9152967701fc1029101003245ac2228db100721c2c001927d11922334475922b04ea08bc89b8083194121ee1fb840908ee366203fc6232202006443d8601231623349158b3b16a618048c588cd2456232444c8205003201fc1fb8069000e00f404f8445169901fe300918b119a48ac4648899040a227c3288007013e1114650807f1b212cee43d8623220243f43918b550c02462c466922b0c5e006459d8b53808601a25a0c70f10462d4a59dc34b040a0d741148353167624ec40383c5168235d259dcda5030a0d2c2b483590aee365401b82d7198e136c15b84b916752d56300918b119a48ac4648899040a00645aa91b5813e001c034516b840a0d2c1ae82290af615a423389de9e833d046c884071b293d061fe84011b592d56300801906960d74114844516aa0fdc2108411113e010c6c84b55888a10fc300918b119a48ac102915f099e2d0c6d68001010610045a6cca108ee36425a1c43f22be18bc1a5857106a61c8c90188030fea45ac1e288470e1e2d4c5a1885316a92d0638783b9168521ee3119101027604f45a0911f040a019c1a5835d045215a42bb81df10f620dc6928b4d087e3d043388807006e136c8af4b4d969a1c8c3878a9e969b15ec2b48467169921ee102880310f646c631792949e8318bc222929500052d0631181bd1682338609e813904b603525a0c623040a440400c8c8b10f601f43918b411116225c04f84211e812d0600c808290f70d2c1ae82290af615a45a0473b8e7621ea4afc039005a306a311c35d06a6188c369d0ab04c51a5617c92188c47440489790f3236a1be48f586951836188c8d88d088c4744bc8f586950c46306c1a5835d045244048da86f921e6006409e81390da606d44af8ce1111a23ac8e391ba99c343cc00c857b0ae215a42bb808300d2322c02191531f8a2d06233800313d7111454c495f80321be460d86d303d2347417c8ce1007e01a430d85f90df215ec2b885690aee223491588eb12ae471c3268c8b07ee100c16c91528da7186432086351a1e347402185f90806) (ReplayFast.packedGroup 6 0x2d2c21f85f507b21b143b3874a924704f409d83cf223e13541fb807f0812100c63292350006364493e8477119a3284915808289ab04ec09e911f09aa0f3c1fb807f1246302c61e8c1b185a1bfc30d82010bfa49f41fd84051192441c6148c3111d6254413a864b046e307497484ff0faa3112491c40b0812100c6d68c65246a36e40018d910dfe080493e88c9119a23ac9158275046e34d4266871119e113561e783f700fe001c89789230816100c5a48c6918a2318400f860f08b607041ec84d51896133c6248c79007a03da5a4ca330c8a2e12519c01b0af615c42b4857722a636846ca82010bfa49f4307845b07b21bfc30d88c9119a441c26788eb245625446d282750e22192c3e7822f046e33b46d492e71a61248e89783cf07ee01fc0038c0b187a306c37f861b040217f493e88c9220e23ac4a891c70c96303c26a8c2907fe30c4307845b07b2133c3f08c4089ab0d741a9813d0272035487682d8882b222c03443cf827604f488f83ce87eb1bb44ad40738c1e01ca1e7c07f0e2a0fd403f8b4909aa191400383cf003628cc491841519c2346a20ac415170b436c0f14a338c3e010c89a806d1a3648ac4ab864d0bee17ec692841f08b61cbe26783d8879f31a48b583cf1ee90fd603f8b4909aa0fd46348c650e2e462a1fac13d0276447c03f8b4909aa43a449183f524fa1cbc67088cd23fe48ac38b8b851b710fd603f80030e2e135468d8b4921d2248c1fa840f146543a602188db21d10fd603f8b4909aa1bcc88891bb07ea44bc491913521d3000c873c46f2156322a491c6450af615c42b4857722a6236c3978041007a00fc6d08d31193a33b449182f903d10fd65a4807f09aa46ec09d813d07ea43a4670c8db0e5e010401e8dcd1a72338465243f580fe13545a49111237619141fa8736812b025443c43f58de604ec09e8639170a48ac4ab8653223e1f541fa90e6970b006c328806d008200fc5c28ce319c2320a8ffc20124fa236c464803d007e23ac13a822f170a44dc64151bb8de631a48c5d18b225e31442fe801f237648ac4ab864d0c3618742078c7521ce13fc1f951bb80da00fc5c28c4ea31704ec09e911f22d5444626a807f000e1c7c5a09110a2d731446309135808649a2888c13b027a31a46e6872f21d3447c68d4f75a156105403f835d06960d4c1ac826313e2466c32081b525d23dd427f830d03720cbc1118a1b04d627724c0c04f13010fd627f83f4969313546188c0b00fe001c1ae813b069604f488f8223183608042fe927d0e5e441c61e89510cfa43a45a486f30c9a187430f86210fc21fbc6228c29183a310461284ff25c12d26307813b027a1b0422d8c2d0e2e2d24887c3cb002d135603f813b027a1354605911f183649f43979107187a25443f690e9827a04ec88f8c1b0bfa194c8fe87171852443c61644d58fda01fc003835d02760d2c09e911f04461354628801f21d204f409d911f18a217f4329915d23fa1c5c63a8c61221e319226ad11124fa441c26a5111827a04ec88f860f000248ac4ab865322ba1c5c691800300e7116c03950eba2222d4a873cc7d1a4e236c3978041007a37e46a68ce1196d3306660863b0c6e3532660cdf90c7e3512609c04307cd2e1e166810889ab254426a4b398cfa46f203fc07f069604dc1a9813912bf0f140bc407f92be01fc6b0813b02722ce409282db05f20bf46948d712202330460987db045a01045c34b39967244026a8cd591707183c5a14b3992be01fc6b08007167234a45c18cc188162e1e0168c2097071884609928912ae48ac016800118412ce60e28b391aaa19046b08ce7184200fc2058c13003215c41a98039006e342c6608a2f111648ac8838957031a0adc6b68b531ae21fe439f82fb24861f0433e90e096a718743ed864e967300646738d610c3e0ffc0b3804d1236224c016806b1841257e03f8d612202304c5a980191aba001c1ae834b0ad22e0c1fb802d184210242018d591aaa00e422d82231a160f642678b39031a2334915895f0bde20cc3624b85827604e4280812697074404016807f1ac244046098b53003235746108b8300da2e145c38d50982717f401c8d0a970f222c8838b871ae21ffc6098019007200dc6858cc1031a0a9c15b91e11ad9304e88380190072342c59c818c970f48ac4ab861d0faa193a5c2c88b220e00e401b8d0b230e33025c1c043008200fc6aa8d29099a339a5a9c60f000d2d36307841f1687116c1ee4b3989a2133c66082b71ad901fe09d813d00fe005a380c3b710651a663b688328a1f17bc362407f8032001c302835d069615c41a98359007200b401b82231a163084660807f084a143c39d8d590d3234a459c870121c219b40e38d51059e0f141588b43099e1b1c357915e96870d2c2b48d6d10661f945bd8b8510a62e1a380cd691982342c1a5857106a60d641db86731ada0b5c3fd82b721c235c4380883b17052ce630283590aee27ae38e867d221619ca34cc6991aaa11bc875473b884a0d2c2b4872908b60edc41986c28d3301043cf913b04b2339c26e8d7101b21c4417586990235143e1ae8353027a04e431786350c6635a412f8d5508f244d203fc02d184200646ae850f00fe18d431986311a5235546b884e1022d143e30283cb084210446ac8d5508da4c8c6b4407f805a308401b85690aee01fc394845b2406)))) (q (q (ReplayFast.packedGroup 6 0x2d3c61281d30ffa0ccc1118c4505d62cd25a7c235182e0b840cf88d311d64b0259bcb2d109230a4610800900c6307411a8061182e0d4c05c835d04ba302c1ac82011836074c612830905c227b2596c009109230a46108063183a08d41a980b906ba0974605803b026e04e461a8621228e234c475892318722cb42f1c5e326052cb637986ff187a18e43c84923840a1c2c13a4849909230c45a0892290932124491c46f185921260048849183a017c60b84e30a3e15c42bb83e30a2a302c610835d069604e459b822f047230f44918229187208140618b2c924718ec4914b379092307459b81a900112cde004805f182e138c28f85710aee0f8c28a89f490930f8c05c8009033601941a9835d04ba308411a862d00764a9446b86ed08de11e448c894f185a30f459b83e7252e13746228637169e30d44b18c41109230943f7897c969f18dc39184210f222dac3878c38966f147c1f18c0b18420d741a585710aee0ffc1f28c350e4618bc06992030f2208a461c8205166e1ea42894b3b826e04e459e8b43167631a25a1c4e3022d2cf609d8137003a31449298c4a91d304e4464c1a3114308bc06847c7a10627c239dc60f005a108c5a146d398ca080400144cd882611da1e7c57b0ae215a42bb8c610402454a0c3cca9046a34f2078c67d25a500268f5800881ab11bc64540a1945626e404c89dc80ff0d741a9873a80130d741a9813d027203c400481871b2213346dc807f04be035423c8ca080ff03c40c38c2d001236440218a9700fe31941e780a1027604f43e380030402071c3698d7919962d5427647c780fe03c41e78009037a0282266c0070cfa01fc1e780f10012028438e862f0dd60d741a99127000e01fc1e780f1001202841ae834b099a06f411144cd8e3a19f43029325099a1afa0c3c18711d22a5c244848500fe03c421f83cf00120284003857b06ba04ec1a585710ad215dc09e911f04464c9445087c722a6368410088c910fa23b23e3c57b0ae215a42bb813d0272010c236846f1a46444c10080d500da08bc3e348a19142318254bc13b027a447c6284921a2ce1af2474c187087e01fc1e780f100120284003835d02760d2c09e8c29223e088c9928920830f04ec09e818711d2447c60d48e9830e002461488e9124311b461e48e986960d740c2822300fe001c1e780f100120284302813b027a19f438e862f264a1afc266910f0d2b0d2c2b486731a4a077a0c3c00700fe0f3c0788009014218142bd835d02760d2c2b885690aee04f40c383f707fa3d04630911f0446454c10086951192368433e871d0c5e1c0435f48c9827a04e438291c704ea4a8c64e4695803623a44768897245646d20c3c009030e1a5463048a188da31d234ac46f2189061e0c3869506960d740c2822313be04ec09e801706960d740c282230796277234ac0090af615c42b48577225e439c8a9418780fe08040048187225e439a266c62f02760d2c2b4813d237a005c1e589db0ce5061e100813b027a447c68740a1827604f463680a10402447c68e40a198da30d46d88d990142010c1fe801b00da222c44b8b4b198d028602183fd003604ec09e8139223e3474100806d111a23ac2378489124232a2004c0f1079e01fc003835d02760d2c09e88c9002e006486d8c6d186a36c40048ddb0e0a183c88f80370446347466882010142061c2668dc50002222c446910711d613b413a8d7f045e2b0416d82f905f633d46f184e5257913362078a96830f10fc09e813b002e00dc668911f1a3a0d2c1ac83f7080e123c97483d91b8a133c29c8ddf05ae0adc59e40a198da04f409d911f1a3a080400b803719a236c400c8695080e37142668cf5007e1c4407b888b1bbe225c88384cf0142061c07a8a9a8d2b31b409e813b223e34741008017006e334400c8139114233d4000888b220e13b434a8d7e914319045a7871105b622340da88eb11412d3e01f80d900d6222497d91f68013001c33e83cf21b631b409e813b1192005c32080f100fe0d741a585690c1e447c8de82231a3a080400486c522ce36c42b8856906b215dc6f1874b22e61d841ec840f1b8a176c2e487d7169d002601b8cd1186a31b400c8137087e0f2c1ea8477195227844d9803d00fa2d2c0798008a1d31d843a550db9192071c07890fb08320d2c1a983c50ad215c42ed8137027205f27bac06d235648225c2c041249648224edc7611065232688c89da8da700dc00b40f18da603c409d813d081a447c5c246d3879e03c4464835d06a636643698f74a0db04ec09b803524a53dd61e780f11192376c09e813908f20354654472f883e1cba4edc13b027a447c0f144d59a8a34c423c8c9081e30d7409e813b069603c426a82228e77097c89b40f181e2001a0e0c1c10e76276c1368a228e7709ac13789e4838327544fb827113dd03c639486050ad215dc22d842103820f6436086c30bde1cec07892029b5b463c04f4d25900620ca464c007119201ca380c34b0ad21c02628c01f0036314268dc03520d9338681688329693010c8d7879892471c7c3c848c986960d74111813b027a13560c88016879f001c1ae813b069604f426a83cf223e088c03943cf800e135433e83cf07ee01fc1ae813b06960d642bb813d0c1e447c11189231816306c6168201004649f41fd8405119230a461888990c7211dc1f98c0f09fe) (q (ReplayFast.packedGroup 6 0x4c40368443092307646eb425984b236720fdcc3903f6032c656803d0226347c00f80f918e200cc1fb83fd0812101c6ce8dd71b9218247de83df19aa133c07b8dea83f704f407c8c71006604dc1ae81130696089405a843f1a3e35940658cad007a007c603813106a601b44458889111a441c37688eb120e09646ce8719092221246a0825d228e4a9411a8dd70bba067c13b8275082206341498367071e07ec59588ff0b0e22bc0a44849827604f4031801684b30964065c0cb1092359409c887904a6034243ccd9d08da379a065c0f918e221246b28395027a04e402e827b0195212608980f918e20d741a5826907e708941cac137027a00cc0564113827604f488f83951b3a044c12cc46f1959044e0288c39022635041ca8d9d0c5a00ec12c81390002222437688c8872b018402e8057187200ec6568cf904b2044c6a080f918e200c41ca8dd70c424ad46c181cb1aca08d44ad871711a6235c475922b04ea01b40fc801d23f60b1c66a439599f232b46a0835d06a60d6420881cf03a6359412e8d83061208d41708b5a84b3044c6a0912f0076096461c83fd0812101c8828d9d1bae372467c805d114a32b466a801d03a61c442388d8284b344bc02b8d9d07f607546eb4113a25e016c03190ed195903e60498879195a044c07c83f31a81044e12c84830af615a4049846707ee443207cc259149a30e443c8cad0906024c07c8dd70226073c00341138082066c02e805903a6212207cca4d1872006c020806d1112465c376888b222a066c12c8879195a120c2bd85690126119c09d834b027a04e43228621034a447c886927b00ba016425b8d9d086233e442483e720da133c2a48115022633546f5883715162a243a980f884b3293461c801b10f2301c0988d1f04b2375c20485fd11c635040208f9d00da236c1ca48e390f232b404983f3827a04e402d8007049a032a12cc879195a024c12c8d410386016c004425984b20d74049834b0456238a12cc609149a30e4241857b0ad2024c233857106b215dc1fb83fd080e0fcc1ee915f1b3a37244b3800b0c66096426790fe91c7293461c8041003621e465684830af615a40498467026e01b444486ed232e028409c8411084a36746e4862d1faa3e7c1f381a305b633e426e822f11c5293643c8a53195921e643c8c3908de367402b91ea90f3024c43c8a4d0012018c876c46f1b39293643c803d21da379c0db81c31a3e29346eb50eda1da360c43c801b012604ec09b83f3036e070c3288d1f1bae222c2fe9107031a472c8c382a71bd6335401b84d9021143b60df8879812611cc6f383f30ca246ac43c43f3890615ec2b4846707ee0ff420484071b3a375c6e486091dee457c005800707e61c9429e875a90f301f401e8d4110f233e400d865111162224062846f046a36746b290ed2422375c43f80d919aa120c2bd85690126119c30480371ded43b600d82e11b0607646eb81cb1a3e1c4c87648799a8200f48828651111211bc6ce910f0dda069416d8878a21f18843158dd71be2104468b510587fa10242038d9d1bae1e7c6e44879827604e42378d9d00c2049233ad1050ca101ae1fb806a818b19d4376819f018a043c43c50ed8812188492c50e78b72057a43dc3fd10f5436e2fc864c94a701448554a21a1b62884529885914a9436e86d8a2910e2297a86dc85f218b215c5124fd19ab236e49048d349aff368467e8d4516863732692c57106a64382689cd5919a311b46aa4cc79ac2100c6aa4c0b92762d562398b3588de3682526c4090bfa3e7249dc57b0ae215a42bb8ca1222611b464e4923827604dc93b48e9826e04e40bc48c5826e04e40bd48499a8233e46ce8d831b6a18b41fe92b48d2b00244248c0f00b6307402c8c17124623140e98c2505c2302c6108695187208141a5835d04520d641a9830913b123160048849181e016c34a803b1872302c02e8c29183a18b460d8fd1118a1bb44744695984224ec34a870318791a5633e89230c5e24ec3798605001221246078059182e016c60e805d18520d741a58569149a074c11186bf0d2a0fdc4a191671889293633e862f0c0a016c61092ad03be29340fc8059182e0174614805b183a30944a088d311d608bc9604a4d8cfa002c1a585690d7e33840cc493b924600244248c0f00ba30a402d8c1d0c5a016460b8c0b184200ec2b8835306b215dc52682011836074c612830905c22cd438e893b186214542718b94966b30746108c3d046e44aa526c923001221246078059182e016c60e805d1852308401d85710aee2cb461e871d127630c428a84e3149924ee49189eb07ee10ac49d4b2d846e344c90449eb8c0a0d642bb862f13d524ee6168923001221246078059182e016c60e805d1852250c2368c45187a18c43fd871d1275248e0048849181e302c491822f1659248e607805b184230d40f38c0f00b6307401d805d185218b40d188d311d6248c61c88d1220e49f460d8611001604dc09c8b35169f07e459bd2f303312cd6607805b183a00ec02e8c290c5a068c46988eb0e2a09d2596c13901a121266108009109230a40318c1d046a0d4c05c835d04ba302c1a58b2d045230e410289d4965b2cb459a871d0e5230f42398c2c966b21246148b2d08222cdc5968605109230a43198c210012018c60e823500c2305c1a980b906ba097401d834b0ce6) (ReplayFast.packedGroup 6 0x966201823f83f60ff46d8423b87ee36646308409081636440398a3283f7100c2008b4d1b89076e64584791a4506b66aa8c9508f235a2087c00900ce018c08781e2828710345c141418c4e48240d182431929043e003810f0227103407b410f80ce002403181e700ba018401d81130282043c65484091941043e087840919e2319469a801b00fa07ea087cc6d19ea34f40c3801b00fa043a0a0c05d00c2018c01d814118da33d46548d3d030e128a0a0c00b0076018c030805d02fe050c0a08c911962312400d8b8482830504239888907ea35120bfcca119e2319469a8141003601f411a84908287001c33e86110c7217d402e806100c600ec38b81431922320c6248621003601b4444922b0dda255c91d864d196e055e2fd873f1969050e38b80630076002c0a0888b1112223444b86ed11d6451c62a801b00fa001c308800b026e04e45a781370ae215a409c809f04f210fc1da910d02fe103c2ed414180da194459e4113801201740318061000e34a464a8d6118b2339c6ac8621003610248be86511ad22224915867d0c721bb44ab923b1ae2490c7dd8d6c81ef116c88640f39a6a08d465040cb88be4752062c0d3108e02e631b86ea804308bc30d4007819636d40d680cb1b6a001c2118c39083e372405c8cd50042347c09e813b223e006c2068d9d008610846eb861f07ee301c0988137027201bc44588890dda465c60981670b5e137c67c805900be32b46a0807d08ea3f540d1887f052a08fc11d80c31362050c0a088d88173008468f8039019636d400384231872006c2068d9d0086107c6e484211bae0fdc09d813700de48ac4ab89631bd613645c34021819636d400384231872006c0108cd5006e032c6da8007084630e400d802119aa10846eb85fd081a367420f8dc907ee04dc05c8deb12c6254488d910719f21e040c640b98042335409d813709b2040a010c0cb1b6a001c2118c390842375c2fe840d1b3a010c30f841f1b920fdc6038131145e261c44487e70fe61f6c8cb8deb1b0637c4609816709ba0ab49708d40800f032c6da8007001603cc0108cad00ba014402c8d9d187233e420184011bae37244518609114a4a0463883df19aa37ac062801b096e036468f8603056e232a010c0f71a8203cc003803b0016032c6da835d06960d4c1ac80b9004233e402980611872367420184011bae37244518609114a4a046388cd51bd6006c0628d1f04560b5c08982b703b2359412e823521e62cca062c8a511460d741a58359039e074c11482d323f50086003800b019636d406280211872007c00d8d1f18e2185c0ab4021800e015c6ce80c5021a002c0658db50ae215dc0ed8c71004233544918258818b043400380cb1b6a15c42bb80c500ae2d046ce82599b92145414b40c5819636d40ed8c7100fa043405c80f71a8203cc003803b0ae215dc61c806504b211c444480c5045e090c6f386390e4e034c1f684a10bb2372428b840b0f52480c6eb4471800e00ec0344259819636d40ed8c7100fa03dc6a08007007635940fdc235021d06b60ed8c70821f03148aa40f781e6001c01d80cb1b6a018c02a8d9d1872100c2008dd71b92228c452928118e233546f5801b037a03dc68f40f3800e07ec02f8cf900b632b40798c390076032c6da813903b631c400d865100fa272444581ad10fe043c50941fb81e630e400380cb1b6a35040fd8cad00ba01640ed8d9d19f231c400d8b4308e107ee6a080f3187204e4003803b019636d412c8cf900c2367431681db03f631c230dc6ed0345096612c8d408947006c328807d09230314444425981e630e4003803b019636d409c81db18e2006c328807d1112420c06240f3800e032c6da85710aee015c0298b411b3a33e46e4851515e9028609c8137246d020e11a82e10f62020a003c13d0276005c12c8c71027a04ec88f8d1f000e375c09b802d006e30e466a80a107aa42ac65680f3081611c66e480cb0c4503ce01e807d004619444dc8a2d111603cc43f40a1827a04ec88f80071bae00b461c835d04b20d2c1158c71026e11c46ce8403014111c601b8cd5005a30e41ae8259069604f409d911f0456347c63880071bae04dc1ac8d191bce186c050840b1b9211c43098deb05ae0adc4da89d701322812238c13d0276447c68f80071bae00dc66a85fd04b231c401180cb1b6a1cbc6f582b7031a441c4a885d909461bcc7d044438c261cba12cc0cb1b6a076e019845d23a903e61ae834b026e04f405780b300620892003c0cb1b6a228c0658db501f230e487e8d9d008604e463880070386350431690ab195a076c0fdd0830ce9076e0ed80f91871076e0278007027604f454b84011b9222940ec911f0c12044e68f834b06b2360c16780691116222488386ed23964a9c6f58df10fee1cfc95540f986ba0d2c09b813d03aa076c0048225004e02b2065c0cb195a43b407c8c710066044c02b9100822703e46388033019632b40898d1f180e04c461c801f007a07ec12c88491a8212446c1847100da45f444588890886379c88386ed1bae1c948e592a70eb637ac3fa8df088e312446c180f918e200cc12c88491a8230e40658cad007a044c68f801f0812101c8828dd71b9233e43048fbd19aa11c4034449183f630e443c8409092121e607c8c71006609644248d41187207ec0658cad007a044c68f801f180e))) (q (ReplayFast.packedGroup 6 0x475204ac019003e342c23282210169008600590aa800b001c004800b0076043c002805b00b2008404a80c502ae31546988ce31a8a006c30f846d00da34d4444919702ce04c20abc009000a016c0108007021e02540628059007618840fd801b003a31646308c4f02ae31d46258981256a17ec62e853b18f107ee00480590076002c003806d11121bb48a281fb046e35546738b431a262d346ae41fb801200ec310806d11121bb40d282db232e0d4c02d80590ae2368467e8d7f12860f9c95a8df909ba361c3ff90e10f850316004803b1ac231b469e8ddb00363dd204ac009001608ec04a823f1b31025620182788043043c004800b000e0254010823b03f609e46cc4021800a0314003867d0012016402d810f007600841188c611a6233b400d806d11121bb48a2923b045e02e46d44231801200ec087800500b60164003867d018a0254010800b0c3e08c46278c55256a2cec62e42318272006c03688890dda465c1188ce311424512118c61f000e19f491881670462451411780b9169a374a118c00702632d3469c40219b3231b469e8cf5003618b44a1806d1bc6222401080b8812b0314003867d0012001402c805b021e04c404a82311b3234f467a89430172378a118c10f000a04c400480590076002c11888d724562464036801b003a31846278c4b1246187c0b38c688463043c00280c502620254003867d0012016402d8791017208c46988ced247636a2118c009000a016402d803b0016055c118801b00da22248cb82330e2e34d467889431b8108ce67392311ae10256004805900b600ec11780951b3234c46c8825922890256004803b012a31b469e801b0c5a485204ac0090076019c09b823304b245146948c5519c6236c38b801b1a1226fc03681e71112223483688eb197a09d406c809484b3002401d81370272234c46b88eb245601b400d8c5902f21c5c1da82768467319469a801b24264512098c87b1b62100c6c840c5800e19f4004800500b2016c087803b00161bcc38f823305ce031409886e104b217b4004800500b6019c0f18009000a016c0058067000e0fd48868a3903ce1abc3598a3703320ce44268a3487eb0024002805b021e002c0338007026e04e421881e707ea49ec3598b3687eb151446242e78012001402d8067000e17d430881e28467001c38f86f30c6e08c46cc8c611a6233b46c88da900361024909923a8463001c0ab801b046208fc69e8cf51286378a118c619080644d403688892456465c4ab86530c9a1f2c2fd823119c633c45038d048463186491881671a4e35346e98dfd256a133c6c682c9202d055e6368c4f18aa31f420189428263001c38f86f30012001402c805b021e00ec00580c50262006c6368c4f18aa100c30f92b5167a3172098c0090076043c002805b00b21bcc003871f018a17c433e800b02620d2c09b856902720fd46b08c05047e34f467a8db100da18b44a1846908d622246f186ed232e459c0d18fd507ce08c411982e7022a139c0ab43f58be2001c38f86f30cfa002402c805b007604c409b857106a604e4201861f00da222491586ed232e255c37883e70c9a0ab442385af0bf61cfc6048d6d1a9234046de91452422139c234823104660b9c08a815794c62a2c2c8837511b103166cc8c611a6233b46c8801b081201b4444922b0dda255c91d86531b521f8439f8da4800b043c00280c502ae3662156c67d069615a40d6d1670ae20d4c4234157993a3554630800704f2194444486ed228e34c49158957001200ec00581570cfa18ec0d68d551b221c5c32981b90fde35d214bd083035227c213cc40904f236420abcc61193a001c6d08b551b2209e4898815709a909e61fb80f682af1bfc00386512456255c3298b4d037236543f98d74818b001c002810f001200ec00582790806187c062805f052e006c03688892456465c4ab83f51906059c6528157169a24ea0abc03b00be320c9188cb7192a187c00386110d9219f415691bd02ae3b6a1fac00900be001c2378479055a33c467e867d0c7606b2156c61f0076066c0038611069615a4918816719820fd41568dcd1ba619f438f845b12410fd60cd8cc1000e36e46e0867d24862b1c6de42ad80162d3400342978c3e100c0038c49189e0004444919702ce11bc6348b4d18c9031630f8403001200ec005800706ba0d4c12e80c5003631646248c5512b611e423788d718ea319448c867d0e3e2d341f380b918d2138463e40c580ce0024032861f080600ec09c806d11121bb48cb83e709ba031414b8c90818b100c30f8009007601b4444919707ce1374376835306ba09740338065027203146948297a1c63f52062c46f000e15c41a9914709aa34d433e871f018909e6004803b0016001c6b08c6d1952006c11f806d11121bb413c8cf500be34f4316894884f332a4004810f00ce0434032800708f2376c31d867d08de36c40d6c71f01ab06a43754005821e002401d800706ba0d4c628823b00da222c88380d5000a06a412e40d59b3235541e7915b1a1d0016004806703c606c401d8007021e08ec13c800503b644d40d688db0dfe31d2002c067000e19f437586f30e3e44d406a800484f3002403381e30362017c01d8c51000e043c11d806d1112465c6b08d1d18da32a467a889f08f248c43018ddb1bc6249c6ef423ba38200240058cc70476) (q (ReplayFast.packedGroup 6 0xd4c02a835d00a209742b8857b00a6001c2b483590aee04e40a08ca11922320c1fd846d1286444c65b867d0c6e1bc430792410bea32d48b087b30f6a1f845984141810601a45a080f306a601541ae805104ba014c01d81390f8e001c1fd8d3519e2183c8d28969228e134463288d12306332a079c0511aaa35642378c9480d32d040348d99000a30d40418db101e6043e97e80088107109c04140f380a211bc65440d58016009c0044083800a001c087869480ff03cc6ac4069884a001c3028005069615c41a9835900d201fc31a81bd0ce61c041db81c9038e1fec1688c211882306c6128847078a0acc1dc8b7916fe213c5be407f800e09dc034800506ba0d4c12f807f01060354028919b021205040bfc35d069627540ea8222828307544fb89f109162d0436940d5800a02f600389690d29020e0bf800680ff30846aa8d69012a01fc04140959aaa35a4028808388f23252034c00702fe001c0058069026e04f405686b3015d01a6002869506a60d2c09b813903ba257a002c00706ba04ec1a9813d000a09640418069028206b405e80950e52005c02d826301a902560038083000a050404a834b06a606f40e383c503b606a40fd91c10381076e1fb817e835b0fdc13b417f92d200220a0c007000a020c1fb8277000e09640418069000a05041738f408283001c12c808300d202f41ae835304be2d0406ac13901a2302c49d84791b2102f66d083fd080236e45a68dcc80d3020c1fb809504b20014003835d06a618cc424817f001200ec030805d04ba03548cd83f507da06b405e80691b72101c6e6406986a60d7412e800900760d640a088d7245601a418489ed03b611cc67882e11af1076e64182e1193101a6004803b03a6314403440bda33615c40d6835306b213fc425831313fa27b411d88d111a648740ed857b0ae215a42bb8c75222633f400d80bc83b704dc09c86270d96178a0d6cd35192211cc6a2417f81060fdc084c969000d020e003800504b20b9c211808281ab18cc94e40838212025412c8007000a18140048083035a3bdc12c80950212002404181ad0076001c002860518c2006c03688890dda035402d8d312412368433e871d0c5e076a06ac0d51815020e01d8d9118ca2124030805d003634d4678817f1942020c6bc41ad8012025412c8007000a18141ae8353047e06b4319884900ba09744f8919b0cfa1c7437485f504661d6a0d6c0090076042404a8005000e318413b801b00da222437681ac847f10fc004803b021202540028411084a31846ca801b00da22344838719118d06b601d8da1241234c402d8c0a8213025412c8005027604dc0d6801b003a108c6288c4b114a074c6348c5d0002223c890823f02120a9c1668c790fd61b4211fc005084606b400d801d189622946348c5103a63174000888f21e2001c12c82e718ca12dc26c8c790fd646020edc6e7055a1af20d6c259000e06b406581db035a0f8c04a823f04f224ec60584791b7109e609c827380b6473a11fc35d06a604e412f80d107c624ec605823f1a69076e0d68007000a181433e871d03b6119435e41db800e06b412c8137027a02bc35d80ac835b001c00281db0cfa1c7431781ad0012001c00281db01aa016c302862f0cfa1c74021806d111a23ac44486ed012a0d741a586bf03f2088c375822f04e625940e983b91a590356317867d0e3a0d741a980d5232502f603e80bc81ab18bc38e867d01aa00220edc297008601b444486ed00120254002846904f2017c21585dd0c4a31d444f81bd03b510ae021806d1112465c2bd85710ad215dc1f3846b222633f423784e31b7210ac6e6446b88da11e46508c830856138c6524469808601b444491970dda002402d805908d20f9c235846d241234d4671842b09c634e2235c00900b601641f184251afd11a6312862d1a890a5e021806d11121bb40048095000a001c13b83f5052e016c02c8fd108da465c37680430272351467e862d1faa0f9c08a8a80852f0f8c004813904f20a5c49d427987c613548cd896484ef181433e871d0c5e17d433986e7046715c41a99174812b0964002800704ee355413c83f51ab211a404a84711ad211d4004846b046511d6003846912d111c61fa8d5904ee3342235c6311ab218141a5857106a615a433e871d13d617d43398d5d22ce176c3fe87a10b920f145e140958036025462c4469800a10942344233808601b4444846f232e325402c823288d30fd46ac800704b209dc6aa8279000a18141a585710ad235742118c59003611b45a48d691ae219f438e862f0bea490c6b691670bb61f8c35e83c70dce1ecc3d08a4e8847001c12c80c487eb001c12c800505cf10845c1427987ee0ff46a8427784b2001c13c82771aba101c0a18d5884ef09e41fb827700ba01846738259109234a40208005000e27ac6b4814111ae48ac92b8c5900361c4213cc27700ba32541a9825910920d7412e8d2900820014319800705ce3164898827885cf09dc1a9825910920d7402e825d1a5201040028633000e025403788890dda050413cd29d1ad109de002800724ae002212cc00b006600220d6c34b0ad206b4373423f8082066c03688890dda482459a8fd0847748240d1862b1bf108c64cc80f5132107ee1fb896882af00c400b41318272473a04ac137027a0252002c005000e043e01980c588ca) (ReplayFast.packedGroup 6 0x17cc2f787c4970719545c1427384c609cc12f46bf8c221afa612c1ab04c12f063c9883c8fd720743f5402f805e00c416a49b187062f52388c71113622f022cdc59b2239022e04590c6984316946f9892b0cfa02da60ec5a11f821a8c49547818f0201e24adc4b10af91dee3bd895a98370eb473e4c17859e18541694c0f80c204aa605c1eb1779194607f895b05aa0a7432849898b6a2622604c98b107901560f081e900aa06d2603c3c5074a05ea602c965041d2fde29e907e97eb00cc8fa4bf38b8605ba5f8c7ab06192f4633588129787170c091816e977f18f43e04bbd8d9e091a5cec28d170d2e4e3368738930722dc4c14b87874e0f12425c62f10952e0e31f880a96ff1e3c5bec4a7052f16cc14b4b7983da09ec112492b898e24ac05b4adb86fe0a1c19a83c5031e0cd4143837f069e0d441d28ada96ab0e8c13e83c4969f1dbc1fa817a96930dd48434b419e120b947734b3d8caa20423b2c4af0f461d944754b3b8b823daa59bcb9d0f162e4a3c0c0530f01260e4c1882a966b39244118e44909718c44254b3386ae088a598c4b50af91c9639280b696570a643d5830a95eb014c0954adb859e3f2c8484a9787ee193a529c1e903c201548ef467980aa19e2527c02905a9284e3d584c68e231c44509496b92d61d7a490c5c50766248234dc383140d1a5e35882788bbf1a6c2ef8696949b216442e8bf094671eac0968832945b1dbc1fa495f8ee6257a493c6b11be5248649389210e01284e5fb886f17e5281e3578fc093ff19c440949f58ee6204a4f8c66d0e6527ae2b08ada93ab0d3c16749c9903e07c41b145a38156168a4dcc403204911f61f2847c936b0a4447f49078192241a4d8cbbd10c22efa4b3cfa312cb237c45a495f832e0b520fdc0b70db207ea471c15501563f7207ec77d05a503ee07d80fd002d23661d682990cd6238c3c387ab11b21b648de830a92b70e048f3493b8cfa0892493d2e721ba016c0ed49238bd24c1a490c4d321ba017c0b74907818e005a47ec45b086123ae14e874a91c70a743b2916091b70a6c00b48d98ee6202a1cdd089053a17d2123cfa90736091a2d1c5a302b1232e37087368daf1eec36b48c9887210ec0fb48c78ad215ec1ca846691433bcc1b1489f879217d2446c66f0e6521ee0c781e290f319ac39b47eb853a0d8a3e3c5ed0bd21f12394c37f0e511ec683d83ba8f5f00cc1f047a5802a04aa3c0c05103b51d6e04581f68e5f131c05c80b68e53089415ec2bd06c51c46432886917e11c062e283b310951ba637285f48daf1ed42fa46d3870a02ac11446d18dc646e233ac1150b660572328c1970be918963d287af0be9188e0f682248c371b6c36f85f489930e5c26445598c42436a25ec55909790b7e1b882de8bc7100495845dd88022d222e4c61f1db5028e01b80a2814f184c05340bd8bf602f229dc01d0e2113b62058efc89cf009427644df80b227fa26ac04124b9128e02392a489230dc41a14279870609e213bc37504ed11d6027896488e318e4948446b86e637d2234c0371f7910ae0269230835b18440d640e38582038a084c6130211108e1be8f3a87eb16947f243cf88523d12031c06325d10ede01c91fa871b0e9c5fd88fd108d0d0e2c79084858b163c1629084867f069c8f842f18f4a1ebc82f42ef8b7a0eb442342e78b2a125c2ed40a787b2168c05342dd8dc202da156cc6b18d215f214bcbf502b905b61d4816c84f31dbc41842778b22052212cc05b23bd091635d8fc0847f171c0c0423b87621b84422415f8b6e211c421838d0d92209c0af42338f4e47220fdc3b30b8a02dc42386dd2391076e1d9917a83930e3c13581eb07760d0c16e8244835b00c41108198830f114c230857c82ff0bc419f82ee82af05a41d880d0828319dc36b4131803e17f44c340e381c61d0a087c0412289042601b8c8881e704ec09e815681ab13fc3e140cb8cfa031631c86e6817b18743e7864e816b0a340bc409580160fc2041c1cb05a501fe3f3864e80eb116c35e40698f6617d2002c007000a01d434a806900fe495c614407f80ea00140418c2d00fe11bc607406980ea001404180690d2a001c04a843112d102560028075010630b461a8c210e2e01fc6078695000e04dc09e80951092307411a914711a6119447580b503f209d204ac0330d29020e0028075000e1a5401980ca80ff001403a8695000e01fc00580cb000a01d403f805d185201a46188059182e138c02d8c1d0c5a15c42bb8515007615a461683f908da3e7c4a18c3d12362464622891512ae18dc7ea894105b6309490785db188217244b187e317a230d43388bea80ff001403a81310d2901d606a800700ea0314004407580ea01a4003835d0ae20d4c2bb81090012015c02a805100a6097428a8083132e02546b08d5519ce357403f8af4812b01a4084800906a601541ae805104ba265c0418057000e061c4cf807f8e7601fc1fd84051b29020e084800900ae15c42bb806900a614540038277012a0754041409580ae0252041c00900ae01441a9805506ba09748cd817f13e227d41f283ce80d3020c03480570836043a034c0690107001404180bc80d3020c0878b4101aa01a4041800706960d6402a805101e605046988d91193a451c11a871711a623ac13a860f248246944b481f9079e13440cc81d105a5050604180691682)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d0c75a8c5918b60ffc75c802d0b9a174c03c83db002213048b1857c803f126424b8723003e1c9c0338dd689f3174c27c49dd8c262d2200fc49701661c8c38f872709321bcc9238a1b003e176476287ed0816044200fc499092e1c9c38f872301661bcc50d861f0806277475e85f90c9a255c9158ddf003e443474d49dd8932125c393871f0e4602cc50d84030de644d44ee8a2b1bc606e475387950d22007451b8e8d0b2e487c4174de380ce44340f44a1ba48e3b4c75d8ec71bc6379c0dc8ec1077227745158a1b0d22108c51b4de79d763a9410189dc9bc710042ec8ecc9bbf176475c46db892e02cc391871f0e4e12642df8e110bb2175c36d4ddb8c42192c4a786ed094611d470084771c151b6e7078e0d0db6375e88681e28db71fb46068139248e18ec705861f07fe49944a7919702ce380c0b18e0100920f9c94b84dd1c264b9c18382dd0db61f243d2843d233d374e19b8b9e8d1b1a3452c8691147d1a36347868d14853736317863b03c53726310864e981718848db4c098b720e747d486d5118230225eac0c318152d2e1c1859717a9234e1d388468a17142c314489989462d2c44c88d29b8318b48e24d8386ee360c1e24db995fe2a7c04c8a708207004c081492d925a172a6bcc37d1061322e2cc81589693164c29c907e8f3b2d243ce815c946b2f0c26386a3191526fe1be8a06937b161c2c089bd1af228d44df8db91382347443989b69b7b0ec44224db98b0e28d443689be946b161c6bc8581137a28d43578bc3138215fc7808871136d34a635191b8977b030c4134b2b81862ef20a3c36d028d29361968b2a91b30cb446c45e390be293200fc01f0bc532d61c38d288da307d436842a3854632d2238c06108e136d61ae80050d120d2c11448e5803e000a0e4c8e50391233e02788ce9b63016477c4da98cb6442a456c04f11590b161b882c4996304ec6584da585a2487c1674da1868a0c326bac6091ae9367630983e09b23133c1694d8d8022002c0564d878c8217d23d7c4650f5d360e1a7834505a102c600a800f016135fe2d288368a9315242184d798b0a161c4e14a358b0e160c4dd448f946a215c2474d7580660f7a247ca45091e28e2017c02f23c935c634480049abb080c1008eca98d7365c6358c331b9635246e34d559aaa287251acd5d146935b630483de9ad32c342908b1496630e841d18ac085370a6c1ad829d1661236e1c088db01f60b4a6b2c7e9130d35762478a408a1f17a428744cb8b0a160c521431f89960c7a688d02f209a100c7314b078c1e0f623d7c60f0f5d14a61a7834505ad0b0e68885290a5a2c1a15ec2c3057921d640d829910e934466888b129aab27cc13589de9aa317c42f4877c9a9b3ae41048faa9a93006c3ca40fd85a61cfc60b80fc9a8b26ac18d899a8f4b00443d249838ec6260a5e1c59d17850d0e04c868f06850ae609980f505722faa176c13905da05ba6a0c60d0d8134f62ce917310650aee3aa82ba9a7313ac7b74c6186f6318269ac5a522cd1dfe30a877e865f0cbc78c87ed1e2d0cbe3f891ee82db0cbc19a82a480e30ccc0d3807102d934c630881989a5b196c40842ed85da0d8a504cf0b1e5e4a0c794429f802a0a7c504495f8672257a610c38918410c0e66882a885db0c0c1764965801a2592066c00d00160332694c6b70ed620c2693cfab0fda3eb2176c0e705531d1c152420b872e0bb20a5c1330552082c0a545a3870a168a2d8c3990b61348e1be8ca18742328268fc293057534761be86989a2712bc2be4d0f8f4612bc2894d0998924bf2682c63d234134063db851c99fb00ac8ca4cf983d60dac440482b8d661b4a1b7c36f105533d62f4861100a933c62f8926099db00347824ce78a8642b20c8c1b9044502a60c880a893b70e1c4ed47b1862e1ec2671c38706c50aee1b682bb17d53356046843c925724ac85c4cd1802a004c0674c958f523252495c6a51255332e0c986b9044d02a60548222998f0e9c63a4bed86da2fac8578bec99831d2425882a4997b0a841854cb784f6069c1d490a6996b12cc3a54cb1903a0a8c1b14cad802a003c0574ca9802a02ba5e0c37918f116c62d88bc0994b22c45f54245870e0912650c33107891a662ce8698857703d415d4c9d832202a41134c99850e0de46324c958a7a4912648c6af105d322e1198c6d8b4231b2644c495190719bc39c434183c20d040f347c18e7e1f0263ec37d18f30e8c1408c7586760f12638c37d106531b635a8c698ed620ba0a7c5a11f8220cc35186b5029d31961d08c61865e0f1262ec6330be92f0e3b6882e92cb002c067495387562f0a105c2b10556254c10542a986d60aa21a1ce2912ca0d0a62ac73f202e1f02477c253051d095e1b1808b84ae022a15cc8af116623fc47782b8855322bc45a88ff11be0aa21a0c02b0ab90aa61a082a9041531462a48812989f0a843b18fd2989709240384bf98942000a5f6c0f51e0d1dc63b8881297d70db42c580f5028d19d61cb867491e7004c08042ed822a16cc17688f302b92e7e14290ce857742bc15d49838ee217d22c8c59106ea260c13b4b3797d62cdc5cf4beb97d62fe43c78bec97d71e343c98bea841b0d9c106408381060b5a374c6e30dd1083e1b3820e8207002c0814c498022002c0584c45874642da620c5b9073e057261ec39f21cd30e61f48430985b) (ReplayFast.packedGroup 6 0xba437692a712e632e20a1c049037607340e882e911e6465c0a18d3307ce1374266819d103e0d7c1aa881b0c6e1b6c37844cd83121ef4649419d837634cc17491971a9e4a5c69d842719f9050e0dd81d11a5e073417488f3028625548788a1b1a9e1f7427c85e90826146c25b923d09ba14042998d3a8093067450d819d037607340e882e911e61bb440f881b0092013c59f84cd130208dc3248da29303068416d8972899b0d7c1aa84cc809306ec0ce81cd06be0d5402484cd9302097a024cd330092440c649419d837607340e882e911e61bb40ce84cd167e34cc0248c92967f451c0278c9e899b0d6c1aa84cc965335dc0278d2e833b06744f6c35b06aa06ec0e884cd861625c20cec4cd037607340e882e911e60d7c1aa825d132e067459444cd86b60d540dd81d10616073417488f30dda207c1af881b099a09744f68b29228e08dc51b8cb29653207c40d8c93047228dc6a344cd86b60d540dd81d1061607341af8973099a097a51bc6390de128ae3ee87db1af923ce376835506b634ac6a9862111e60c2c6b982e3254e3f540d080471aae325c40d8413099a2e4436a8d6a91e71bb48cb88f31aae286e31e84f891e7354c22a8ce9103611d47ea8dc1045e0b6c26e92631ad611e43de8c9685d307440e681bb03aa253c1748d631a56354c3108fe31ade23cc6b98a1b2482357a50dc6211fc635bc40f87f30ca649949218d670c6e1cec6b586fd1ab523ce3108fe31ade1f7432992651ace13e4920873b1abe356c97586958dfa355c31c8d6a85d3253c0e881cd03760754015835506b6050c6c08d3f05d2366c02786950f124bac4a192a70616371c67b88d71232370426e812902c632ac2378db3085a465234ac1d5037607340e8894f02860ba46cd8de50d2a23cc4c0c63709f123ce69f862d009e068c46b89191b8236041af835506b6097c6ee847908da32ac6d980d102c60c2467b84e305c2371c2168b5a8db71ef412e469583aa37940dd8d3f103e206c11782371bba192631b86f089f3207c40e86170be90ba60ea81bb03a2073417444e9845e1bc2223c23715510ba669f8d81103e0d7c2bc881d06c215bc1aa856706b6185c2098d050bea3794185863905c6097c6ee823716b5050e015881f0af220741b0856f0ace0ba430b8d050bea186431c844709d23f8c0a187f30fba37549208dfe8287194c8ae87171bd2050c6dd44479b1e13e405e8d7d2482362a174c02b088e0ba2300c61f0c4234ca223c02b103e207430b85f50c3218dc2238d2f1a9e13a43ee8d430ca61cec38b8d36888f111c27c84e90fe6194c38b860125d6367c39d8d928c0301ec39d8dc289f3363c5a987db0bf2194c38b8442888f111c02784f91afa363c92080bd1b1513e62748fe309f20db46ea871720e513e6213924107ba37b46ff845b20e61c5c6df44479aee365c7f192411b4d0ba61af835504be0ba46bb8d331b46189c8ae8fe30fe6369c9208d9685d3187c1748d8909d23f8c6f48df70e7649046dd8dcf0e2e46ca174c61f22ba1bfc32685f70bf217ec3e586ff05d2013c23682372412235c48c8dc109ba110c3f9836d084e49041ee8b6b1b7e125c2a944439b0a1cec6bd436d9b961cec6d742e99a5e352c3f992411a750ace0c48c9f1926260465941898dda451c6a384791a65019e06d849324f5007e24c84970e4e1c7c39180b3003e019c7078f431d8e0ba4743836d01663b4c75d8ea5040618040c48ec1077200b41ee83db0c26164c76a882f10460acc5a28d83167d06260168189038a3ac20c4cebb0c5a128c46891070312062c15380251d2223cc98a436d892e126488642e98e46019c24b80b30932007c8918e0e80cf007c24b80b30e3e1c9c24c86f300ce0ba434a836d0886380423b8446888738442fc8443088f382c1ff85d91c19110e60686391a32491c1f680111c0e458c11a8ddb09f21fb4706436d803e125c059871f05d238442fc806709321bcc1b68e0b08ee491c70084471c0d0db600f849701661c7c1748e110bf2019c379861f06da380422380491c0e110c2ec8e0d0fda19244a7919707ce059c94b84dd1c06384c183812888870ba400f86da86db007c24b80b30e3e0ba470885f90de6110c50d8e0704b60db250dc04f1815110e00f82e9045e0db636d80d085d31264891836d09323d0c24b80b3003e019c38f86f305d2110c01683dd0c26286c2fb8ed71d923acc3f0861f2472451a50dc5f91e8628ac7568621228e1bb44a7864b0fda286a515c61f07fe286e01683dd0c2617647578ed1228e1f8491c44439d063a241ff8e85221a00b422183db0ba63a044178e8b0a8e080c41187e116ad0ba624b80b30932120c3798a1b0bfa28ac31084470c9a3a244a88203220e0ba2515c5fd1d663ab4101861f1e060ba250dc4970932286c8868ea694371bcc2fc8a1b1d5a3a0c223c047088d286e2fc84990de6187c50d8e81005619344a791970bb2465474281671cfd286e30f85f909321bcc02484471d3200ac2ec8a1b250e3aba50dc5d9232a3abc0b38e94888f08d4605436d89323de2174cb47165206240c584350b1e0db401282e9088d17361018ea280cf1c7c393849709321bcc7048ebd0bf2019c7bc8eaa80cf019c6ef8f431d6a18842e687ed0c92253c8cb81671d2e465400788ce8b9b014c74b85d91d721fb492f816680cf)) (q (ReplayFast.packedGroup 6 0x1f0a0e6c403000106ee0248057039e06ec31b8de5188e341c6d5840308aa21f446b41bb8092047402b81cf06b60d54184881b0c8606ec1708c1919ee33bc20183250f86229c0e6432599de100c2f48619103a15bc40c857509ba1eb428a83e71232255c7f18d030483133c3be41bb8c32073c024856f0aea069446a88d7240e48ac48c81bb09ba14541928cef18562274664923f07ee0902192c3e707ee0c8c2018cf7113a036c2688cd286470fdc0248c19113a3054120c4d101b506ee30c81a50dda253c46a912111a20c840e7881b0f861f2c12081bb04f608f2174c5f90dea192a120c7cb0bd201246cd8da306460a9c8a58c2b07ee46a42058d931b2e00e41db8b4d07ba1fdc0fc8d9f087e369c37a88230bbd06ee40d87c30f9618640d286ed129e235489081cf04d201240dd8289047b0c8c15383b6839b1f2c60c8cf719fe100c8a541bb90361f0c40c81cd03760fdc3e5881b15c61b546ee865310ba0c920e6c81b0f861f2c40c81cd047a30fc6ee8403064a2e3c4298b90847b206c3e187cb1032090c11e824113122ea45d188690649073640d881903772d845b2884f16cd015e1ad8355061201241af856f1032206c2ba81e70c16015c27c86190cb6195c317863304be14740dd8d8f1a9e35cc6838dfb05c208dc5b18b65109a2d9a0ddc35506b60c240dd81cd040f0d7c1aa825f1036355c6998da305c608dc10341cd86be0d5412f881b039a33946a382e509d6081c5cd86cd1729073640d82e3039a33fc103823719d1081e5b18b5d0f162d9a0e6c2e3103613ac5cb8b9b172a22743ef86cb19b622946e741bb86be0d5412f835b0612354c6978ceb1aee362417584eb11e5067617181439032206c3ec8b89174a214c5d340819a5e33ac6bb89431b1d015e40f881d0c6217d2024c1bb039a074402483f70102050c02b8207033a0d6c1aa830907ee00ac1af881d0ade206c2ba86010a2a1f0c3e4861707ba1f2c31b825f05d20db46ab8d3319de368c6cb82e10dfe08dc2028b6116ba364c24b852716bd0db61ff83fb1a76357c6e7836d0bce1bfc2fc923885d335f41ff8d76833b0fdc015834d06b625bc30b84f901b6490426882d3033206746bb8d33130233ba0cec96f09a24904300835b06aa0c241fb835f069a206c1fd819d09461f2c3e184dd115a110c6bd868905d122b63f48d4b19ba227468144a38c6e18041ad83550612206c25187c309ba22b46958d531986227467448ad8c0244b41a6835b05a625042f38cbf1a960ad456644a3869a0d6c16986370c020d5418487ad078a128c4a786ed115a354c4a0cd2f1b122ca490448ad8bce34ac65f8d4b056a0ee455f45e7809e2504674920919fd128e25185e70c95128e40d87c303ab1f2c89440578286020402483f703a207340dd81d500ae128c2b785750a3a036c92084b709a222b46c78d4f1a0e27b666f92831bfd22b61a6835b05a618041aa83090e9e34bc6758d77198a362c06c87cf11591d3e300874f19ca34cc65f8d4b05ca13ac15a8b768e9f1f74171874f1a0632ec67785fb056a1cf44b68fd48e9f1f7422a88d5124a1d3c27589819b4e4a0c664474f85c6206444e8b9916ee1e6c3a78cdc894715bc2ba851d0c020d6c1aa830907ee128c6cb80db1aee34cc6778dab0a360b84272889d172e332426c880e91e708dc5ae46498c2e11a22f3c6fb1ad514ce38a84e88a371f6c3f98d8e89d32d445b8826b1789128e1ff83fb1a76357c6be8dd506da013c3ee92a70bf21c2c91c42e9a43608a20cec5f90bf636fc39d8dec8103012404081d5039a358c0e88d81077207540dd8d3f03a2360467b82e106aa0d7c0e6802b00920fdc1ad8309212a09746b18cab046a0d341e28b5880af012402b83f71f31062640f881b146d050e024808187ee33f2024c1d5009202040a18d9a810301240ea82e90dda07446c081bb1a7e07346b1808119ee465c40d804f0c5a11d47ea8dc12412128c11782db033a13749318ddc828701240ea82e90dda07446c081bb1a7e07346b1808119ee207440d8143195608d402384a3033e4a9c30c82db0a6637920a1c1d5037607340e880491ac60ba43768d811a7e020467b90cb13d9020640f881b00963e6c17092090c32067c2748ddc80930ba48cb86ed03a207340dd881f06aa206c1ad88f300920c240408621228e06240a1881d0ade206c2ba8ceb190e014428d8d07143633bc28a804f0f92482431b8cfe8a3733cc2b785750f120b8c9758517034233bc11b85e719fd06268a38621031233ac643851b1a0e0b8c7ea81a119de08dc20d847719fd146e40d896f19de013c23a8dc1241208bc26e926319fd0626310881f1036050e0258f9b2476068c9048d891b1e08bc324408183760d6c1aa81d100920c240e682e911e6465c015881d1036339404086011a66059c026842b1a760f9c6a784dd0f9218dc0c48d47192611b40288d37085a01e2040c049037633940e88d2f06b60d54184802b0ade15d427c863d1a9e050c69d85170101050e02b841b00f10126024861909f101260dd81cd03a20ba447986ed103a206c0248143228e068c0d2822f05b6067428d86db8c7a14ce28887c88a37465c3769209034a0b6c0d1822f228e15e440e856f0ace206c2ba851b0f9218dc4b991128a3713741f38973193d067616d81d1033a13364b98c9a833b) (q (ReplayFast.packedGroup 6 0x30fa116c04f009213e430c8c3307fe1fcc9758c470c6e30fc0e684790ca630444a781438dda465c7ea81a308820f9a08ec61700921914040881f0af20d842b783550ace0d6c08e8c1f185634141858c470fba0b8c27c8639187e15bc30b8567103e15e41b08d05188e206c41d8ba710162044267840f01b5047627c80490c8a079c0408819028608b408e8d331b3e010410d81bb0a1e1cb42328d9318c610243f7801b048348b4329411d845a0204024864503ce050c30b881f0af20d842b785671a0a047412081bb02260a3440885db10362882120cd4300f6372c020840b20e504762b786170ace207c2bc83611a0a0d341ad8649081e036c2678083076e086c6a1811d00f508b604080490c8a079c0a180570612018412084f90ade185c2b3881f0af20d8468285f90c320c843ee822d0c9634ec4ab840b10f90c8627c86191baa102c28d88a724c90c262fc8081009219140f3814309f2186402b8d33008208b46d5830912a2253c4ab83210dda48ac0d282db0646365c2058000864713e431b8da30cee206c28187c30fee369c4118693087e443493d841f0a910c2627c86190bf208b46d586371b46156417483f708161fa406d8d9705cb133c6d3422d8fba48e495d414389f21bcc0dd81431a66367c02085f90dea368c31b8dab11220fdc20580db06da13442678cc901da369a0a1c4f90c2e207c2bc83610ade159c6828639028637ec37a807a828713e431c81431bd2351c2fc804111220fdc20580db06da19242678cdb01da37da0a1c6170dea1bf42218db72576495420688d718e6036c915801b018a372c32484cf023b335c0768dec818b102c949408180ae01241aa835b184e34bc02084f9045a35dc04086330c720c2c6c781e71b02362408e84f90c7236243198d810c32010406281428483140420783ee847b20643e587cf1456362c2678d50828713e431c8d890c66360430c824107ee102420580db1af635f408984cf1b0a050c6c5422d89f20124613881b07c608b46c081cf0cb6195c318865d0c5e354c6c780db1b12250446b89190f3235f42678d8b0e0620ec3e68bfe845b13e430c8049184e34bc02080570c8a100c0f3822d047a35ec120894f12ae1bb491581a308de08bc64d805925ae423c62f424189f2186440c864d0ca617ec3e58d8b1aa2133c3f68d7c847b100c40f8819047a15646c2821b0e5a1afa11ec4030082206c4a786ed232e068c1f3822f09ba455c6c484791b62326a116c6f303761c1c6c2411d8de61bd40dd8d84818b253c37681a309aa08bc2664081903e15e440e83610ade159c40d8d170a2218f468283f70f921efc2fb866705b61f2c1168d8080af015c08e8d2f19d602046c78049184e073c6c080c5114e13e431b8d890ade159c40f857906c2185c6828d770072012461381cf1b020314310881d103209046c5823d031e086c3bf8d850f964992120c6210bf6258c236864d1afa35ec37a8b4d1b0908f61db856f0ace207c2bc83610c2e34146bb834d10320d6c68d8cc5003a2d0c6be87f7099e03f2062c403143635da040c049023a309c697804119d6015c0e78d81069a0d6c91d88d70dda48ac4a78081018a0fdc20584031afa35dc32483b71b22036a062c0bd1b16346c5178cc48103015c0e7811d1b0234bc675923b0dda253c3108049184e0a2410d8d8501020fdc205840301b635f46bb84cf018a362c6c481438f9e0ba2040c5f91a5e33ac91d86ed129e1e2431080810c9a031437a8d88823b015c08e83230286073c69f92bb11ae48ac40e88190c2e08f41db82a712f61f2c3e987df1bc209046e3423d839e34fc0208219245231ba0a1c057023a0d6c1aa8309028608f40dd845519ca350c17286f515b9115611e87dd0c3a0c8c95d88d70dda48ac4a782e9037600041fb8409081636dc8c28dca847b1f7430e83230de60a2411e86530c96102420185e10bf2110c17192bb11aa249441d8796888734dc69981131a8508f63ee894f12aa1bb489092bb19ca0b9411e4143823a187402b83230f12073c1ad8355061211542218289051a149c6728d47007e0b9439387211a6e350c20481430bf2193440589571a3648ac5178cbe8a4f1f74251c3b7054e25ea221c4550376128c2fc8cfb0886350a251c7dd0c3a192c4a786ed09464aec2938d468947128c0208890894733941728adc88ab1f7430e86f3037611546a18ce51a8e17e4293864f129e465c21584a28a4f100c251c0c51a65115637981bb0fba187402092a70dda253c2218cff19f6499420180c519dd06ee40f88190375110e02092a711ae48ac00087dd12f60a9c1fb840b08060db422180c501b619242678cdb250637da062c81f10360312221c7890ade15d428e80db096e1344267874e86db365c6e783258c7213e2191c1cf009230dc60f8c190c4213e419281cd187e18e4615894309d60c8c1ff8c32864b48ec376894f11aa249402582e30fba188402490730c960fdc2f085fb0f36310c27280db099e30ca0e6c81f10321bcc37a8c3b0377086c35f411d80ae073c024811d0376286c62341bb8376286c6a741bb89f218f46f28d0708aa235c915800107ee102c06d8dd509a2133c4f6411d89f2012408e8057039e0d6c1aa8309103618640dd8d3f183e33946998d4f08060734444922b232e255c1f381671fc6137469d8d4b0fee) (ReplayFast.packedGroup 6 0xff46e38db3033b03745a68228822f0ce40e98049186e072c0208d6309f20edc02b81f91b36250c6f28637022e377208ec45d23ad020601783330672074c0248c370396020208bc7031659028e69f80411ac60d7c1aa825f1bba482423c88d7195648ac02c908f25ae31ba040cd3f06be0d5427c83b700ae366c040863704be377423c89731955020669f80571b3613e401c804106be0d346f28643010231bc114801b0bba371c5a68db307fa423c23788891956465c6e0808389ba493a040c0571b3613e430c80390082358c110808101ba371c3cc891b122a25240d18cab045e25ca040c041103636cc1fe846f19560164042801701c2334c00e806d11121bb439c92250345015e0fc84f90082358c31c8ddd00ae31bc1108dd90df22cb202bc4f90c7237740fc80411ac60d7c1a6809304522cb408987051b6500be024835506b6015c040802f023a07340f38d3f01461f2c041830b1bca045c6cd8039043206ec0ce8cd28433379495d88d724560864637801b0436036c40884cf1015086e1fb92928377038468d880f0a02303a0cec0ed12f63784153855c822f0734017811d00ae020402481e71a7e028c04183e3103613e43218117033a09ec069419d9bca1f2c25141179bca1f2c14484a28107207c2bc83610ade159c30b84f91a0a18dc6cd8ddd010637640dd872d08da36ca041c56f0c2e159c40f857906c234146cd834d10320d6c08b83f70802036c6e384cf09a237846698083056a208c567411789f218dc6ee856f0c2e159c40f857906c234146cd87ad0c4a010423c8cab022e11e4655812f80b20384097411799a628bc6d88888814713e408e802f039a34fc02481e700ae067431e86371b36377405184791956058c8a184de814713742818dc7022e11e400c801b003a32ac6378cd300b2086405191f4833b00bc0e68d3f0092079c040835506b60c2c6f282e304360a340ce421b8fb2206440d8ba1174e213c5d241cd823a02041aa835b039e13e432d86570c621974317830b039a0d341aa881b078a086c1168b9110aa2e2a116c81906362eb44308bae8437206440d8bdb17ba213c5ec420795f22b5418d8ae4839b0d6c1aa830b0c1601bc2b7857501b607346998dab040e137428985ff05c907361ad835506160d3420083c5039a229426782d304361f640ce8d2b197e352c1dc82b516f5086e6b98cdf1bfe0ee415a87e516f507366ea819d1a7504760178081009230dc0e784f9183e308c1af835510360d6c32b86310c5e0c2c623825f187e0b8c11b8b610d962d9a037c81f103a3172017c0490c8a079c040811d039a08b4120802f0fe61fa46e8402f8102012432281e7023a0734116824100de100c017821b00360b342fc85fb1bda0c8494942cd8036261a120c06f09b20b3210dc0490c8a079c10d84f9103217e42fd8c7b1bda0864232850e84370204024864503ce04740e6822d00de00bc20188a71b9100be27c8d3b0436006c62b8219076e346c6a58963129e465c3cc8d4f0c6e351c23c846d192634dc22e802e843709044c3821b0bf6346c6a5406f8806010c0378d3b197e1fcc00e8a2f04820c8691581bb12ae1bcc329406f8806010c27c861910360c843e587f30fba333c6ea801d00de222437691971faa0f9c16d92e28643100c02184f90c32206c1918443130e01bc71885f9245608bc4ab86530de61b3c06983208887100c00e8ccf199a4bac66f863708da336a191c40309f2186401c8323003a1104667821908ba4bac8f28cdf190218dc23c8cda8647100c021881b130e01bc71885f92456255c32986cf045e1bcc8ab8321837637a2166c40300860f8c27c86190c2e00e43228049103a20641f080db0efa1e1421884950f960a9c0c782cd08ba116c220824100de38c4447822f22421d7414742419a8617e44c3422d823a0734201804309f2185c024864503ce020402b881d103208b419086371a9e1f741918d4b099e036c3c2841f059a34dc1208cbe864713e431b8d4f0fba186430b80390af2159c40d85fb1fc61cf44a891d106460f8406d841f1a6e11bc649825300b24b5c069872108cd0c8e25b84d10ebe0ad465f432187c613e430b86450c86351c1908d4b0bf611b469b80dd18ae006c6b24321903a2064191422d839a047427c8617009219140f3808100ae207440c822d0c6e140c1908323899e1fdc3be432189f218641a6835b0642020c1db821b04320c8c2208403008601bc718922b12ae3f8c36785591bd9110600d801d18990c8e6fb91ed19b50c8620184f90c32038426880db083e0c846dd8dbf08f217ec3f48ca300b2233a190c4030642253c7f1846d1bed0c863768fd508de0b6c236812b00b232ca116c11d039a100c02183e309f21864024864503ce020402b881b0c8608b41848dff1fc6253c376919703460f9c11784dd22ae370c2378db119710c2630b881d1032133c06d877d0f0a107c3e582cd1b86337c120c713003a0902116c4030086206c3ee90730de6034c13d84a2839b047430b80490c8a079c0408057103a206460f804f045a073426780db0efa0fdc20f87f7185e311c3899072839b013c27c8049069a0d6c62185fb0fd20c2406d84b709a2305404182b5076e0a2410d8c3b039a311c953873d12d9073640c8637187e07344118b808613013c1fb841f112230bc623846d0c6e)))) (q (q (ReplayFast.packedGroup 6 0x37b2087cdb7035a319a040c057005e072c8fe86530bf61c5c6e8819f039a36fa02cc81d10320b243bf80590f9625f203fc0010dda253c46b922b00ae188401781cb103a2064087807f01020b243bf80590f9606746d7836d08124572040c4f90c2e207c2bc83610ade159c04085fb028635bc6d38dd108121c5c68286530fb637fa0cec40b12f901fe241881d103201fc2fc814305921dfc02c87cb0e2a194c1fb840b01ee372a03fc621103a206403f82c90efe075402c407f8c4201fc08b819d081a355a03fc11301ee369c6cb83f700fd067608b83f7081a028c6cf41178c2e0d7c1a685670aea036c90d84db0452068a087c0010dda253c46b922b00ae188401781d30396021401c861709f2043c04081cd083e06745a68339066a086c0dd870b0c96086408b86371b4e1f3c6d542198e160d7c1aa881b04be1ccc110823716e621645b441bb903e0d7c2bc83610ade0d542b38ded1b3e045c682825f1bd21ccc03d86ff046e1f3c5b8410f808217e42fd81431b4e37b4204908f081e25a463d40818102102432687170d29020640f857906c215bc2b38d5b1b2636fc68286391b8636ec3e786ff0c9500060208057005e074c0e5800107ee102420584030102021410c8195032e0ce40c78335008206ec0a1810e8377356c8a392090375043e3108041034a0b6c087822f103a206c5a680dd043648241108117213a369c6d58d9f18c61f3c10289e68443207c2bc83610ade159c6fb8da30e66341429987cf1bf5086e310881f0af20d842b785671aae35bc6b38d05022e35cc6b5873d0f9e0ba433b9074843308640e68d5a8433451c90481bb039b06741db41bb9b76364c23b8ca2833b00e41af834d0339050e2fc85fb1bda36fc0898da6810b207440c82c9100a1dfa040cd5f24120db2000c057005e074c0e5881f0af220741b0856f0ace206430b84f90002229c04086391a0a35ac6b980bd1ade0b243bf87cb2295020645384f9021e08bc3108041034a207440c8d57158e35bc164877f00b21fe40a1864280b3185c40e881905921e1426c84cf198613b46af40018082015c310802f03a6482404080591b761c5c00082c9058e37dc66d85fb003a193486b92928003010490486170c42069416d881f0af20d842b78567103602146fd8d051b460004444922b232e255c6e0865309ba1f2c3e14085808248248a38cb309f2207440c87892476190c67f805d010a31dc847922b12ae02f43298df701c31f2c3bf4085808206b40428de9223e1564070895719b648ac517419f8c2e207c40c82c9031e37b463d84650d89016602b802f0c4201040d2808109f218dc02c810f045e00040a1c621103a206440d88892456465c4ab8dc101a61bcc329864d0f961e3c2fd812f1bfd016627c86370c72451c40e8819193e36ac6c9923b0e2e33bc02c922b12ae02f43298da70f9604be164877e80b30164020908f00da318c00e808511363322040c0412412015c8a384f9021e08bc3108081129e255c915908f028618e431b812f193e36ac631923b010a0b2c677412f89f2015c310914700824824040894f12ae48ac84781430c6e18e48cb81a505b6043c117802f03a6072c024835f069a206c6e080d30e3e04bc0cf841f01ba31fc114878f0f260edc19c8bdc833f451c6ea8c6b194e48ec0428fc319e504be6e084dd0c42059c27687991a0e337c0978cb88287465c30b8cb318ee037492a80851b9e368c772816700b233fa040c041241213e430b803900ae00bc0e981cb0092207c2bc881d06c215bc2b388190146020431b8d051bd2368c5a6845b1b9e1b144b1887b1bee1fe43bf40818146010490484f90c2e207c40c81430c72020403d871f00e9050e27c8643022637a2051c70b0ab1020627c810f045e206c32180d30de61f543294057805e074c0e580491ac630dc69f808100ae050c05184f90c3218e431b8d9b1bca250c67b81bb11ae25240cf8caa837701049158919211e1e6463780dd1b8d067e020819f1bca18ac0d282db12e1067e40f881d103618dc84e86f105b608bc0cf40a38286015c01781d3009230dc0e58d3f0082358c6ee920911ae48ac8478c6f1232189c30b80dd24aa371c6cd8167014633da0a1c057005e074c0248c371a7e01040e58d631b66050c6ee92090e0a235c596922b03f201b400e8cd303470b1c1db4143805e072c0e98db300ae34fc40f881d1036068c0a186390bea1b9c3088738828713e40e98d9b0c5a012461b80410c6e37944a18cf7007206ec9498143111106ee02c801b003a31bc8f18cd28347207c1af83551036097465586f108de18e46cd4117903e0d7c1aa881b0c7211dc12e86f080af0fdc01781d3009230dc69f81cb1ac60d7c1a6861709f2036c8868619087e045c02b8d9b08020ff46e38db309a2486c07b8c6f08823764114820511320edc655832b12e1015e06d802f03a634fc0248c370396159c2ba8057076e0b2416384fd09b5045e27c8617010200bc0e98d3f0396358c40f835f0af20d842b783550ace0d6c67b81171b36341431c83131bca097c6ee82eb088d045e1fb80db0072074c0248c370396358c1af881d069a206c20083fd1b8e36cc06e8b4d09a208a46698441076e0bd41958b851bca42746ee4081805e074c69f8049186e072c1af834d0672020467b811700720edc02b8d9b0802) (q (ReplayFast.packedGroup 6 0x1cda17ac2090402402a172c35f05c90ba61d28c74833b0ddc0ce42e580020892166c37106850b2e1be83c4821f09f4087424186ee0902164c397058f04545be42b38ff6131a156c3b5061d095e1d98fc8848f22e42e54241866e0f1211ecfa9086a030c2438826846f27541e2422d8d5e37ca110c3870d6220c210dcbeb120612fa10cc2a504ad082e13581d583d607360618246839716740ddc6b11e01068e358862283430e9c7e4419f871205620cec3291919063e2d089b083130a641d68bf082cf0a4c18c878f0415050e335873882830eb4526412f884605e208cc5bb0a25045e2cb9178822716ec28a4111a0023e9c1048eb4821f0e8c8d340e18b2e16ec2ed40df84023b3a06ec5c10af903562d08832817b0a3463a40a386f20a1c663408586ee374a040c5bd05cd01fe31b87210f2101d633e868104c501b62f485ef0d81016601686ee80af165c63840498fc21c1c7e74041988e30cc2708c2a80771f7c4bd402fa35230bc2018d928003000402083f7248e01040178001037a01246158d9b0812102c6c9803b1b2d0106020802f000206e40db81bd103e207430b84f9237a015c31f8da31aee366c6ab8dab0dfe1f740884057903e20746c34041805e00040248c2b0c8213e2017c001037206dc0de8049103e20742b7857507c600bc61b8c271846187c020805718661fcc02c894f232e059c60c861709f246f40d581af0c7e30fc289806c80b347f432985f700b101b623c89091821015e0008049005e207c40e8617237a30fc01d846d185d00ee00081b9036e0d341ad841f0075010600081bd009200bc61b83e3037206dc1a6835b07ee46a41ff8c2f186600ee02080da805f00040dc81b7037a0d341ad802f00760fdc20083fd01b6371c6d98041899e134416981cc80771d5c0178001037a13e431f8de5103e207430b91bd1bba06bc0d58619182611e421584dd1956242467b402f808600040db881f103a187c201861709f246f431f802f01be3f8c01d87f30fba37541848dfe8077207c40c92650ca61bcc01d804122ba36ec03a8de88083207c40c8d6700ea356a01dc7170dfa35aa017c00109f218fc40f881d0c2e46f401c8403037206dc6a98d891b1e1bfc11e8653129e465c3cc846d1afa35ec06e8b4d18be35246c240018092000460f802f039634ac02b81d3103e0d7c2bc8361069a15bc1aa85670c2e13e40208d331a0a18e46a7825f1a8e1bfc01d8d370226495411483b705920ce419a8d4b0e661f3c274403b8ade185c2b3881f0af20d846828d4f081201fc69d8085081e19246a58cbf017a00744ab922b0a7601b4672803b010101fe20484f90c72351c2b786170ace207c2bc83611a0a353c3ed88a722b9010627c80490002307c01781cb1a56015c20180411a7601fc69b871708da351c31b8d4f0fb646b43cc407f800200bc02b81cb1a56012460f80411a76100c1f184f90c320d7c1aa807f0036007462b8cbf08ba04246a585fb12c6253c8cb8c130f32059c26e8d4f19ca18dc17e825f12120aca03fc001005e015c0e58d2b0092307c0208d3b0806010c27c81d3103a20642ee806d0f2a353c9158d430c6e255c22d8d4712c6143c8ae8d4b10f60382020c617008234dc20f921b01ee315c6a48d42808302146a585fb0806010c27c803908da17246a3894f12ae18dc8cb922b1a9e10ac0368ce5003a32fc16384d123d1000602b802f03960124000807f0672028c615804123520ffc61781cd18650106000804900ae01044a786ed005e072c61180a31856013c9048c3f08ea08bc0878637188e48ec60c8621228e304406a82db232e04646e0410f903e206c37840a3864a012402b8621000200bc0e58c230082253c37680d505b6207440d8c3f2412012c60c80a30db6311a051c001009230fc01781cb184601044a7823700ae1bfc1af835504be258431081d3103620ec0a08b731876044c39b40818a020fba03fc04900ae1884000802f0396308c020894f0dda035416d80a3232e01fc0408c33025e30ac08783f7080a30bc07b8116821f13e416d8143188e308c1af83550c72097c61f810f046e0fa45b64143903a206c5df412f9036013c1ff92971b824b8c623408180ae0124000802f0c42072c6118041129e1bb48a38c1101aa0b6c0408c47247625c460c410f98460d7c1aa881b04be30fc11b8b750f262dba06ac1a11faa08bc11b8c2b031230fa051c041129e1bb4024802f0396000461180570f9601fc62187cf0fce311c619808181020b6c17e92111831020640e881b01aa427461590f7187d0106024802f0002015c02087cb00fe1f84621407f903a20640974059903e206437987170e1630bc03a8c3a808300040248617005e072c61180570c42207c40c804124ca194c61d86f30e2e1af422d8c2e80830004024802f0396308c02b862107ee010432585f90bf630ec62180f7010a30bc2028c3280831c5c3858c2f01ee30ea000c05700fe100c00086ed129e235c915802f039601640208ac71add010601781cb00ae000446b922b0dda253c03f840300b224646e084dd0082423c051808112c631ec0cf81428103015c01781cb0af215bc2b385750102063c0878dcb035a0ab20c7c7cb09f20f8c02b802f03a6206c195818f033e1f0c2fd87cf0c86172403d80731b85043e0e6810f0b9217ec63d8143835a) (ReplayFast.packedGroup 6 0x46f40f24b61898e07ec3fb86a910492d763fc864296b708cc4accae320ed087e10f819e81cf039c12e46e18d62088465a876112b115b6370856d1f2a158411d87a70f4222848258c68914308cc6de40e396ba0ec41c48137103228b45ad83f51be61d843b5806d0dd222843c380e3054a2d7e058819e96b70e241fa8c6d029e1d845ad4b5d996a17844ed8b5b8dd21e9c6de4b598f421ba235bc7452599177e35b85de96af17b47f447b18f623ea25aac66d10152d4e40e913e96a307b413d86d2969b1b5c2634ae395c60f7a5a4d1410fa712643e94b478a962f42563c379158d2d161458b8696870a2464141438932050a59fc59509261f4e2a5917884ff09fc3e944ed8fd613b2216c42d0f012cb61458240965316940dd4b178d1223ca57cc7a7085511fe2db86cf01863ea4872847e95cb16ac413c487086a3ea406186d5104d2b8e00784b481cf039c02f812a8cef07b413d8676958f0a2c6504a4d8b820d141a590e120ee1f7a51bc5c10952167440c882f21721ddc1a2834b0fbe41c48704a338c260f62330c6610e7128be2ce9173105d28ae4c1880b0cbe313c2fa4527936209e41c1876f0ac61584354869d0bce08cc1a7874b0a4e210a50dc7ad0f4617d218cc06d0f210aee1498319057527b636c856c93ab170c837816e8c170e2426c814f210219f4305460780d21f7c31183b10c721baa053c3890c0e029c4ea819e8c0f00dc90f8a030c0d27563d78606939737cc1fa869d22e61bd636e86f4936b1b7426c47db8b3a1f6a274c3890b4a13a40cf803702120f843078606931300b4501410b85d6042a4c3c1e50786078a425c84b0ce524be497848093030fb41f785e900160f724bec3db07b2002c7db497b8066322a4bac599026e16ec1fa8df30c1a1a74034842b0dba412c816918908ae10f4676819e92e70f645838613105d25c61d885fe92db165c2ed489b9136176a3aac755043525ae4df8a07071205e238bc5950e2d0a5e3c78397022a0a5a133c377238501c60d38333075201c46258266857b0e0c3b78a32842f085c15e4969920e05ba4b3c8711645258e5128863144d2586226926d2265256613f861b13e1255635185f486370c6c18c8abe92a32b3418b8aee80bb017489d42f59aba0bd24a4c597128642e441783450706184c8f084c49287116c58347d5874e0df42d087d492830cdc68e8104925724dc4ba42b7856e24aa3e8c73d0fa2323a495c96b0319246e306867f0be9012e02592b892334a6c419491198420602484c6d503a9240e1c1878291e702644b38490831701f40c548e38b761504173470b8b261c2a46dc54b05cd233e1bf88749173064c5bc48ad86fa053a182c7370cfa1ce2015c1e70056078217fc30505fe0d8a453c411243d227626e920a8ee3199c3b8489b8b7e05e2303c3891afd18163038605105d1c2e2a2870a91230f741ef887d88b21134260857c90f7003c005812a90f3217c41bc85115e10bd617a8eb68a1f2074287467b872e19ea407c26d17a91e562c9879489f314e427c464986f22d5226fc00f0c910db61d0836c83130cb40c4445788ae137a172c34d05c91fbe0008d0c85730dc415c414b86e2052a0e4c91103910d6609b88e2853f04ec14f429b86b20a6a3f6c60519e90af600082bc8fd30e8463047e1870e24aa3efc5c100d2211a3eec5c10fb70df41d387d48fb30a843a547d58bba2fea3e9c1ed10551f3640c8ce28f930ec41b1418b804636b40c541a3870e068a3dfc7ff0fee0b523ccc26b077519ee08a867a8f2f168464847958b7614e42ed477f8ffe131a0cfc5a5033d058636a80c302c11d7e26084628ebb1d7410482051f651d7675482031d7d1d5e7df8ff904023b0a3a7c49910f11cb61498bec8e3f164c2a385da8e2f124c2ed470b8932176a382c3f500ae05e237fc5c11929068e13f81a28dfb16f47ca456d8d3a1bf487085610ada42e41a486868dfb0d141a890b90aca1a1a37cc6d722b11bd63dc86228db70c5c68f447f891211fa346c68d13be279434589e8891b12344d446bf8b8e123458b8afe8d7b098c59c825c8d77121c4e54695920e098a349c011001602ba33dc52516fd14ae1f2852b207d19de35d86d28cbb07d4694464f8c0e43022eec5dd108d192e3c482968c93005400988da80d31ee4034462d8b7a234a311c5c11085182e2d28df307ea17846a04601870620ca2ffc5bd0b2e211c2ee90e08b172ef47d4421b8b1603d410d45e79066158411988468bc30e1c4ed8cb52172177e35285f48bbb18dc8b890b88b931eac177456f80ba0fba2acc67d0c7217d22a4c03d245114ce2a5866b1011149e36e904a8a3719b439b450f86b620641a68001059e1e1227cc5bb12b113b63e288750f7d13a601987af07c2184c41b44df8cfe022421e423786ee08da26dc3f10bde10f226cc5c10f52210a26ac4d12265133601683da88ab000422a8d0d18b608246b344bf8086100433d44a399f2243a017c02f1b6630dc1fe8d9a88ab000425184551a41128e101820118e511561028c52888f392c72783fb1c9903ce07980088887003c90b444188822ed44388be28883215c42f8bb2885716f442143e3875a43821b6c32922710b2e1d382ca86c30e8c13e90a686870a346324325851a0cec6f743238cd62042190c37d18e90c2e4da836286130e9c42242fd851a))) (q (ReplayFast.packedGroup 6 0xb041bc8b2d0d2e0cdc1a883a5180e20ac4d7885113f627445728a428153171c054817b020204fc59482c1037726b442889ae8153171c462813f02020de40b881bb0d720b045b682450d6209cc110864707d2123c24d80a887d31bc441b41bb827e04041458379074a0f140b885c31942260c0dd866b0cbe1ff44038655140106ee09f837902020a2c65083c5062a0b042e3849f048a06ec358822113aa158c39c8733100a144c1f4849a893f0b0424f867f90a226b224fca611432292c507872d138907be0f789fc877b030c4fc42c1827e068435c81010b822fec60886ad0516206c2e38adb0cc6064c39c8227090609940bd85a916520d645bd84a50b9625144a39079057e0a1c16088630ea212ec52442c19f5227e2143c9cf10c62742132c28b0b822fec60886ad0326089c3318adb1df60de45c38171177a2e0460786a6843f09141df8df30582087a0f7cfa913a5040609f83790b8e0a1c132896519a2034409c85c3074a05c41e28adb16ea0ef408080d3093e12a40f78b6e893f171c5b78b9b0cfe091424f86bf1ec21c0c7a3467f9826296a132c5c704ca05ec2e3813f04ca0ef41438379180e2b6c09c85c3074a260c33f84a916d607be12281ee8cff034c2e3810517362dac122849f0d7e3d1c7b08edf0e0608e44fb43bd95b60de41438c650b820e9c42390e102f623144c18b8e84cb171c09f8adb06f20a1c632817104ca27341228b6a84cb04dc1bc881b0b820e9c42390e10f722724258826483df0de41438c65103216742be8f01106619fc0f783bc8153155408280a8939b273460c8c1510b62b9451f49cd939a216c4e94c1993ee216c4fe4c1594b6274c23f8a4486c311fc4c9426586b22e52054cb9b1eb502961bc827d03da02a448583a322da043c052863b037232c449d85f48323192419a837904fa31941d182a904ca0642111c33504fa07b41bc8747055232b45bb82230372428c1b04c0d981a216c609c8571639304636c87de981f1acc64449c9908e2e3c87046a7850e0de41d289830b8604e463288470f661ee449082a9171e1a9c4e48c9d0fbe1e043318193130d3036590886d16492f8e33185f48e530b941bc872907891f7e1d387de977b0e9c36c817b177a1f7a49dc1f112752ef64908bbc9703009c5f14273a17220c42ce901683230e8c13e81ed06f20a94850836104e606420d4c27d03da0de45c040a5821e06a405240f98d1203e206ec81b01b92f7e2c1858117bd2e563c88b94981712bc0c34bf1811a3fca5cacb950dd51f6625787d88a2b4b9c28a4a099e2a282476f47d98f6e1f625f6c1e31b9a06d25f1c1d123b12f6e90c869317b52ef60c981e2974b11741134b81a1622e041124b7586f20cec1438c0693ab1e8c5de4983802a003c66889d483df07bc21e473385ca1ccc3788b750bd6260a500c3790272170c1d28a01174a145a5eecd0f0be92f6e6548124977b1eb43fc8bbc97b310c45eac02d1b392ef62ef8830974b3db428945778aee15d2529c13b21e9285e34992fc9423014475049ff867634b2308c737060a1bc22a1c5430676339c4ff867114a6185450d42238452184411145758aea33041b14a0b950e219c5454a01895e33044e485f49307286c15489c8827f171c5ea813f14423bec4b386b10442249c51b874d174a260c51289b71422287c15d8a00930721c45238a1713821b6c505496792c622364358966906f0a24446413f97aa2f6411f830f177a260c41b813f2169260e5ea898317b3249c187498390be21ac5de8b268a7b260c29e4bd597aa288e52b8a2310da289252bc87110e6295a5eaca59048a2f545118a1d10b628a412b8fd9138e11fc4f74bd5848a21cc42f8a3f14b6170412b8fd90f5227344fb86bf02bf10d4061815e94b329645e8ca2310ce289a52cc87310d629625d6cbad10e221cc4358bfc977f216c5794bbd8b8e2ed612b8180975b2eb4436886717952eb65e28863178d2ea65d4885710b62f125d4cbc910da2f325d3c5c11f292e9611089ed0dea40b25d1c7730cbe204a5d0c2891725188e2438a448a7b14f43d488090cd6188a37fc6330a31188e29e84a90b821ea437f8623211a144a380c4ff0e012e0601891d692b71d445c08a468c8704ec4ad40a58c86029400b4b9b8462268a5ccc0db140608aa5cbcfa913dd2e560f882288f93206c0f687c8972335144ce4b8f8f66206c5c782a5139201a25c7c5e90bda17ac152918c96eb2e3c5ba9220971f17c42f992208e031c0423b81da97131a0c66a431b97120c6c5694b8b817243825c4c31b15be0c7455e4b858ac642fa5c0ca5d0eb2282a343c6870be92dfe4e389cf12a321944e846b996fe268a18dc31b12a11a9e35c86a70be9190e321801696ff14b44d54b7b8b0a16045244b7783da09ec1114665895e1cfc28e46598cb219942fa4969875e25a25bac2a51391190e8e6916887d7491c23b90a6805300a40cf41b187d606c4321474b895e1d2a0ffc015096207fa5b9c00d020e067a5b8ca8d10a22a2a5b7cb6f14ba21b452c4b6f90ce218c52b4b6d96da297c4318a6096db214442b8a5c96d74334428885b163d2da61438335180d2d9e0d581e2877b0ef419a92a084771b5c11d4b658026002c083482d84661b7418440e38b4a038a160c5a5026e0df440c8f0107ea18343528215105a2464160878296c7) (q (ReplayFast.packedGroup 6 0x23c0548ae7027e217c7ec8b04827f11042e08f9502fa04fa054c0a9011e2bfc0cc81a110b62c120ccc08f0afe02a60138ba7050a0e8c0478b0510a2215c58183211601023e24380270b020ebc04785e3015206c412b8c21033106c60d88873177d06c6590885f15d906660d88a57033102a604780270b02170c05483af0bc605c415c81a10582056c1cc885b0d1e0b7c85943999b721c4435d42c1953e216c55242b9981a150c3ed86e31162251c15c886d0d1e0b7c53942b9963a29c458485a90a5a0b020c8c28313e1023e0138ba7135e023c42f899c811f02a40138ba70b020ebc142817101660644047837d078a0c541428995135e26444d1881710ae02644d58d23010a25044cd899917360e6414982b91d1d1c4645a891d1279023e40c85c3027216740478f010d3a07fa370ca8710da2a222f1cb6b1f922dba2c0c0270b8e16042e083b10dc23f6459d88470bc62dba380c60f0c2635e2371c6bb10da1afa370c027174e16064d7802710be216c2c08b6b181a31f457645818b8e060401385c7074616041f446bf9542124453946bb953e1244538467f895e43a22f1c6e30dca0a2c0bd45ad93a6217c4e34581a29202f2265c33518890aee14186df18490a1e42f89b6847b16946f9806d039506c62e38ba90bc621c44398bfe83530edc0f14101956a21b455b4027932e009c2c08583020206a40d88d1d15f506c601381010b06290442b81b08353132c013c101004e06a42e083a7108e1ee45fd8efb0342290450a886d10c628fc52186d9093e1f6c1458a0514760aec4dd41a98202009c2e08bfb0d920e9c42387b9034202a40d487dd0fb6169411e81a10b821f6c35c87dd0b4a16a424385cb128e22c42488990847b3bec05489e713b227844d9886d0576279424f89d6835306a411e828702e216b416f8691135916b64e188631381009e01389ae8aff2bfc4368b008a872a844368a9e86e7124404c8c04855f0dcc34888150922026445788b50b2223fc46f82ae864b121c496423d8b5a08f20d4caa110c62a8a013c9a1004e216c4d44027820206a433f80a90afe37cc1fa8a2d21021a7435480290caa0a3419d87e90682150c0138679064915fe33f810102e215fa33fc101035219fc1be883f074a02f22bfc5ab1072209c5b841a9820206a40b8885715ca273a047c37d1032170c1d28139095224fc2ce90b9106615f434e843d011a023c4a992a08353215c2e380a913ce27042488133115e22c445b8985123e251c2bf89cf0b8616ac40b8435090e157c2e584a50a3e06a22bfc15b02f506c62bf84cb0fba2912013d0810f5a195419281b1004e01e228ac5150a251ac61ce8a788d4f29bc58482cd153515b6280870081c715b407146958bde20b2133c3a104cd193e5d687108bbf02a44d2457588263ee229ec7f50c9d07261b381c886b30ebc34a42c18b0e172a145c3891a6905f6438887317c10406080885f05160b040be8b0509b21b240548d5513e607544ef417d86b21aec0be449f93da0e0c0e5902d0ac620c4354904b00d223aa1acc10102fa0b0412b885f0c450b06145810110e22902145c48702f909ce16084d8820304040be41cb870633820bec273051621ac55c828b10be09cc55d828b10e609cc0e585c706b205f455a4359851621c41398ab685172aac139c1cb04e6217c4358359164e0d6443588710b822a2c581828b16450d66439887106b211ee42f89ae86b30d6423d8fc9068a1a643d485c1093e26d429390810a7a057c57d453d9f52057c45d8a6d194a2b0a24fc7a90b82057c57f447b86b217045808b1d13da3ea40af88bb0f721ecc03488b1209628dc6f981a3161629cc5f58acc86b3171c544817d150d09ce0e58272858326d436c853c84e72b9c53f827310f22bc457988630b822bbc145c7a902bd09ce53f8ae704e62b94579427394fe453c1fa8df30c1a09cc23f8aec84e717044f6806902bd05f64da908102f909968628af283972674435885f03962c9c0e5825712cd072e4ce885f039626ba111ca8f0922299a0e5cc21061d06a61ce86d5107a11ec3c48af683470e0c3bc8830833329ac12b8aef10da3bec26380b715da2b4c3dc87b30db2412c5178ae905762afc1c1902d106104fe5d8886d1765043e48881828203121c50e40318eca1dcc2fa4029833200d4018819e804f009c01440a98202091409f80a9021e2e9c5e08b6c821f04fc0548101178209145b74101839602a40808ba7027e171c139813f015209f41bc83a3078a04045d381cb021e05c40d486b116d9043e08781b903462db20e5c0a902021b840c8cba70375040609f80a904fa0de40808efb19423032080c13f015204042e388c517820de40e5914303221f2460641cb827e02a42e18171181a09f41bc83a3078a211c11187c8820304fc05485c7118a2f0413e8379074607b48b6810f0c76040439487eb0bbe2dba080c10f22da18ec5e0827d06f20e8c1e281ed0aea06e45bb893b0dce206c2e088470f920d6411140f9800a03e46da40a984ca04fc08080a9039612a42e382c116da0a2c40d85c117f630440bd86ad03260d6411342e993fa030c4e942c1815204fc0d08101039606ea132c5c7027e040405482c1039609945b642c185160de4174427382f62ca45b640a9815209cc160848f935e0fa642b89aa84e704fc080828b0b8e) (ReplayFast.packedGroup 6 0x265c4ce8073012e214c4d74097932a025c296807304d607ac1c889ad132226bc2cb858f11e60b1440b8689029642e41c18998812f05cc4ca826b00e626bc484899280e726844cb899d012e01cc4ca869111e62642039c09702e601cc4ca40bb82be13243d489a480e721944d585c91326266c0398fa8812f26744cb8097016e1b7436c81730a5a007c4ca80bb135a2d8408b40bb817626b42cb81ca817709ac1c889911356266418e82c4812f025c0bc80bb210226b205dc6dd15f1025e4ca8179132603042418499012e26944d689cb12e9025e05d88bf20f2221c48682b9012e16cc1038435018611f2060c99301821e544ba89ac8183269405d9079121a0ae406089ad042224fc18d40c1934a02ec83c890d057222ec15f88c10b3216f42ed851f01822c8c58687e50b12129c25d40c1826a08441c481290bfe055c0619191133632140e440bb8cea266c04bc211135901ce40a813500e61a4413581eb06d20e4445d88c111ba25fc44081c9041e08342358295018202ec04b8603110623340c6416d847220f20b3cc111dfd04c6222836e81330df41a1407387220c5c14984a3057101b64d3844100da26a44d08073013205d41b0899681f3059c4d2409980ae108c306837d0b2e20641d1827d03da192407c87cd123205d435e914302d901ce4d4842300ae183436086810cfa20d41be881900e62d2c68e813102ee041404c8a99155e2c145368ac315f609b40f586cd073a205c099837117d603d47a588af19b20efc1854099969634740828835016614b404c8a8f154a29945488a9b0d9a03d47494099813209b416681eb16564322098cc7d00e720d40398b0510aa2c02039c83502ee07f442a89ae80db110409889a9133a12240398a99155e07345a58ac310ba2c142e48ad7062e0ae4486890f20f222c40368a6d17d62bec34c8bc306323f32036c5c915ae05cc6f98a8300da182c33a8afc839b1784039c4890a862d2c0e68a8f152209bc1c883650446299487c85c915260c5c1dd890f11622fac35386991786151c7e68073022d088e0b9847e839b12243478271039a0f84147852d01663af40bc806d0f2202da04cc68f14ce026411143e1839a122434a82cd10ba29d20e6c5430912165c40c813702e6167c1fa8df30ec201b448d81cd0b7a182c2be84b501ca2d7a0e6c2710d2a1b3c0f581cd07c1150e2a1886f154111fe23f8a768a8712242bf85e710de150a2bfc2710912160461085e710de07ac5958a88891326744d0857f132a14b434784891322163c24888b5123a34522bfc38912e221744d7438784e226520fecaa10d7e29cc3478099916a163c04c8435091207f2098c9a9070e110432c8b4b12f21db4098874d15f62b9c5578ac304de1a94536857f02e62a0c5a58ac306ca0e445e987b115ad1a9636d8ad70b9215fa32cc13115ce17864378b00870f26a4220838712e204c4573857f90ba2c122bbc3dd001a002c26d44e98ade0982098c57f088204c41c384e90b010f8653f885d151908564ce89ab10b226ba0d9c6cf0d962aea098c441070e165c85c86a5106618342bf88190d762d2c34c89db02f204e42df81b3026208541ec83e10a9600340078965113610f4206857d096a286c4a9851902ca15da098c5e30f961834220859707b22f5493d854b0cb2226c0698695081a1b3c80190131c8e04c47d841b382f204e42cb89db0bc20e1c34c8b4b21721a94419860d103207b41d787cd04f60ebc0f685bf02721af40638163087a15f407582a5096a18940d985410a3218e485346c394d62ba407a8abe84c318e492382608d7715fc2c046959556217455d45818b022bbc42a8af28b0321744378b248aff11041c385810afe13a634c84e88d1721bc4d545e3932e09bc4ce4581870e165c419874d0fc225c45e9857f16961a642c085e308fe29fc5318a850db629f22bfc5970fc20e1c4b885e70afe11fc544457f90de15fa2f3caab10de2ada2f1c47f14f516065558a6715522a9c36d8ab08aff11fc53f4441934e26841cc84410d8626b44d481770afe265c4c882cd132915fe34581770a5a02cc2bf82811d7915fe38c87151d963b4c210849c8a870b34539452d932202644ca4441935226b442788610881121e0ba8992888326bc05189aa873326b44ce886913510dfe3d4842a86cf05cc4c942cb84762bcc5908869164d08ee11d884f10ba2bc211dcaed10a62c7a108cdf30d52249c2d289ed071204dc40d83ad043e08ec10842b78cbe17d20fbc4c703ee1f1211ec603056d087e4f681cb0bd20d9a0ccc23d0332087c165436d86521eac650878718961a1414c41a38f6a1b5c82581a286cf1b7437c432da0f60ae61b383910f3108862e3810e83ef02dc36c82dd098e0ecc09c881b0e7e1d1c110836303ee1d6c15c429f86f22d1207dc0fb02b1084637c86dd053e34f48258b53129a2dcc0fb408f8f561e1c46c832d0db21b74515854d011d06163b78279065a1aa434e862516a905161b883771b060b4c0c280ef028a22d446f8210864323044c585b085bf1dd4628423b93da08ec35490b88583022c0fb82b98f4a076a14cc0b90dd618ec1b6423d85320cac3bd419987ea1de46f9813706ee21d40ce8681047a1c8437c417d9be61694638860d0d2a420209fc37f0ede09e465a86a50bcd02a631b84ec811f19b44084027804e))))) (q (q (q (ReplayFast.packedGroup 6 0x6ea047c12d027e01fc080812d031e171c0a08b4f141613740478129074e090419b817b030a1dd407f82d5039e0b7c0db848d01a202742508a091dd9061626e81850a4209e20c2c1c920f225142d389ad0b0a12342e54141828206146068b6d127e26fc1bb82970686137416185a703920664123429787d2188a0ccc4dd0586155c2c18bdf052e2b5a0c2ca8910ae2a320a0c13f0b8e05ec5b7893f028206140cc41418dc2137416185c70a9e04a48c8814084f335a44338b0883330ca40cc41c98cea266a0a0c0d101863bba047c3771036023c0a04185874e206c1bb85a104723c040c281c90611099e33881e8831f063c4d2423f8d561ce20c7c12d031e009c4df813f0375063e11f8b6b004e08fc0c78c0c847f009c2e087d503422dba0c4d1b90be904fe1bb813e82b72b0428a40318eca1ea44da84d90db200c42fa865f10110526378862f0e7105060c48c1b02820db42b882fe82032a9c03f85c7020204b41bb8a7902922ad45a78ab910a22aec05ec3a701790526433885b15722aec4d88d1d03420af42b08ab1053e2acc55488d3094e0e5c08a864a825b01fc11f408f9df6023a080c07f020229e455b886310ae2ae455d893f025a056c5588aa90cf62aca09fc335173901fe03f8996821f1d24152407f80fe266205cc1e1005634c203fc149021e04fc133802700fe0ddc1d98139016e131c31b84ed0d0a0b041a180b884cf17143ea807f04cb26ac43189ac83631254330418585321a14133413f8b8e0ddc0b88b6880ff171446980b70766090403f8279027e05464d48867135904fe1d983770179043e0a481b1027e05442e3810f0c9d05460fb8962827f05240d88151027e2f420a8c5c71426060c490838103f61dcc32f85eb0bd2284c12b85c50672257c0cb86511746137c168815103ca153457a829b079233540ed4149829206141d2837702e229d442b885b14e602f45384185836205245358af310f228b413241498b0e04cc2d482ad004e06ec49f89a1134a26bc4d1843510ae216c36a8149135626a40c2899a855b06ec1c185a1140e26c4606429f95621484559413f87060ecc3b7813f106202dc60e831883ef149c0fb41b1853e06c4156885f10e23084592429f8362223214ac325092106c6439886b076a0a545658ab5163e0e0c3b781b104f20fd41d98c1d027e1a245388aff11e62a7a14ac3b50b8e217c4d68295021e2b4214ac527145a1a5c0c7827915762a9453a8b1716090a4e3dd87b520be09c2148c7910bd242a2138d13d07a62572137c721016d09b67328d1107fe3952135c03707b9098631b85f4847315a42b885dd1a4907de0968383016e056c36e81f684471a0c8de421f8d5e27b45038a2f068a1b7442286310e61086e2ce882f0e6a1ddc3b3861a841f09841f8420da02e0d14103c9eb2486211a0fec47721f61cda0d3c1a70be907363eb8fb483970ec463681cb029e0d1c0e686e90cba17d20e6c76122c1072e2f786e51141072635186b50dad00a61c485a51c5600a20d1c32d1f51056e37a849e825b27b410f812d0f76068a0a4c817094e10dc2d841458a322e142ac90b8826b21fc20a4131894e14943aa40c1873e1ac205dc79315bd02664278855164501b68708847082e18dc05c87c509ea41da00fc06d134e007c04c80bb06f231e444a86fd02b626ba05dc9a102ea225405d8ac70182264c4d6858d0b7204d440b8997013a266c61e843518121b5445f88c30abe1e243c98887094a269424085bb0a822bda060c0a3135d02ee44a817702b6121c44a89ad132226ac4d780bb066a0a7a05dc3750b1a265c4d7899922de1d4c21a85b71f521b2445d858b116225fc09881488133007c4d3806d013226844ca817702da264424888b5123a14b42c789ad0d2210d422540999342265400f89a7013205dc296815b02ea264c21186890176163c24888af116a22dc83c8985123a30f4620810d073e16e409a8817135610d42af8449094a1214239899f107a1e243c589a50b7614fc28b40bb82ee264204cc01f134e01b406089a1013205dc05d848702da265c1cf88170a5a265409a81eb135a26442c683750d2209dc2c882af115e1d344cc833b051a23fc148814482db108c02b87612096195434e86a916960cec1468341237a18fc28d85d913fd02664d080bb02ee121c4ca815b0132108c344899703d60e7c2dc89ab1322266c24883710f1a22bc1b99079130a05b461e40998132056e4d6884d135502ee2438177017614b44c889ad04ee22bc83c8fa9132d02ee41a89ae803f269c036801f0176056c4ce41a78752069c19986251979056e0ad80c083570c8433a40bb934202ec4ce41918eb2086a05dc9a700da007c05d815b912a052a05dc191017619b414489af13260d9c2e481fb12421ab40c9815f044e285c0f140bb932e06440ad89af0b7a172404e899b01762d244cf40bb886a121405d4191912a26b443289aa80e71b5c177401f934e01b403989a1003e26720afc4991905007e00f86fd135e052e42989ac803f26542cb814b02be14b40c88991133e163c248801f116a1a2448e8435090a11220c8c54b0932226a00fc2831726007c0c8415f969605cc6f990810d5200a436f8655050606ac15d874f03c60336066909482af1da4825414b818221644d540c18dfa26ba04bc4e907d901ce4d3806d1342) (q (ReplayFast.packedGroup 6 0xbe402f8c390c8218fc0c783210b86144c2b185c30bb605c2190c12501d2144c2dd8170852f07cc17c82a5038a0a5a152c5c100be24840ad80e902490a5e0f985c1038e0ec414b84310a22211a14bc1c7133e0fdc136d247031d08ce03484c683e7422c0e3826d038a10c40b8829703e609b40e381c5086208cc51c85bf02ea2174427896d175d08ce0e381c5086209b4152817083e707140f9823313510a9615291788467071c17c805f037206fc39b88cb17d907ce0e381c5086209b4190815103e60cec119432185f204a42df831d8bb60a962ca801e83e707cc0a8429785f204a2136c1c7038a063a110c3af05760882131c263109a21540a8423386820a920a8c9a9052e054400f422385d63ba207fc3890d3208b45b280fe8147028c1b141f391ce08ca048c1f320ce024412e909f2142088a0c7c26d063a063c1908e5686d324047d64367852a213413143658cd6126431c863717b214ca1b0c627264d0d5e40481d9101909260f281e904924b9a17dc335059d09660f181e905f609621a5c65717c504fe09f907c86871ad44aa434190a608ca196cbef0f2a2f92194c32915e22184577432990de21a45914325950e29fc4378a8886430c741fd8e6c863b09b40c7840507f239620c7c409080e063a136c26d1a22102c2009030863341dc303431788362e32187ce211c46389c70c85fd21d6456a185c3fd13710c265788abf0eb22ba2161c4e109c63e4a160c52f1fae10aa0f8c5bd06a207b40f88b8b09890a061f686290c7210aa0d4c4a90962041a0bdc5970c01053e21186a300ae18341be814f0a82286c4ff405b8502265a028c68d08460b04143868f0585008609e813b0502008400b805b00a20c246da83a306ba097c0028689069604dc2b48139011e31e4780817b03521a340af830b0cc60f72185c0050d12057c6eb41a99b6a001434488c7236206a2184c3a30502008409d8137027a005c6c680050d120d741a582250d260f140028689026e04e40bd81d3060626a438787071ac10c0e24b873885ff124c00f40f3801203cc1ae834b000a1a241f942f5937e007a16fc6090c1e1ce2168c0690db202da166c34716650b1621491a2804f009c25f42c3804e2942160c02714790afe0138530857b009c29a42b9804e14da152c02717550a7e0138ac8852f009c58d4295804e2c62143c02713c5099601389a684c7009c52a4233804e2f5a0b8c0271461051e218854524f504ce0b881470265088630d8ef304c5084640e881f0be9007e013801e83df009c59f801e839307240f3c3b1098907265ac8f7a83770a243598c9c830309a43ab8203040a3a720bec45d24e105c60b8817d10d2214c5ff417d978a213c5e6417197fa300c42e8bca828f2194430884d179104ce099885510b22f1a099cbcf10de3002098c85310ca2f9a061c027166d01fe1c389a880570e4c0c0402780fe2664013802b1352216c4d74027804e00ac09840278186009c14b833b0056123a07ccd8d25f9009e01580c301f205f4098802b091e347401389af1346269440b85ab0a42129c0b889a3054e26f44c88b9b02660a7c0a3417d8186171c0a8c22d137e060a098c47b133903e601580f9132e264c4d08ae5135d03e601580c30b8e08b44df86af144216b45e180f902622fac457907903de217c5cb4131850e271207cca1f10be292a071c69f05e22cf451540c3805606ea05ec0c313f500ae07c802b0441028e18182ec805702f405180bd005631f407c402b81c602f450983a700560a9c07c837d016e131c2e2813910361cbc34282ed19a2072207cc02b02a1038e05e80a301f2219c05e883f0262038c4d6413181f2264c4ca880f132d03e601589a8817b26ac015886d135100ae15c80f9017a0b74509892103f6197c2e29177016e1b642638637051a0cec3f6805503ce00ac152842d046503e605e8265057226fc2e287db02e203e42ef89ab134604c44c840f98b8a1f6c4ca86b90b52268414a8990817b0ae42e380bd01f205f40bd40f984220ae405e89bf1336264c01380f91355084605e85c7042205ea05ec2650b8e02f40bd42339022204c30a8232817b0ae41bd80bc857308844ce886b135908fe4f780c3138d0516331823e821f3f241a7810f068a1ea426c8145170a1dac41942958b0e0a5215bc3471b41058653a8a6314d2058453342afa0be0a92156c00b03690a9639a87390db20ada14fc8af1166241449484bc8323129c0c8429b8dba1cda14ccab904162a8a09ac07d026906c635581b082db22540b6429786fa2e7a11cc34b0471043e3d1867e81d703ac087427988b225820ffc13b03fd08f620f8890804b009411e424785ea000a10cc9bf0e020f6206fc0df1a9a08142e640df9fb6037c80741f59f16414c27190388393105c10c4199806627aa0c0c38f165d03fe624819e80ff171c07f8181054e023c03f40dd89ea037207fc0ff054e01fc0cc81f5145a05c40e441f58b8e0a040c1419981fe0a9c03f83af0482066451681c990f2296416e8b2710d62bca0ccc0ff054e01fc1d78241061d06560c38738831f0ff481d41858ac626320a0c80105a904fe0ca8a4e81ff0a9c03f80ff05ba123a05dd1db01762c92096c1f504c504067c284eb205d03fe153807f011e288a073c35701cd023e1bb84ca80ff063c080807f0b8e04b40a0808f169e) (ReplayFast.packedGroup 6 0x60c0f7899e830704b42e08541030216642ed83f70939060612b81a102f105fe0968fc906a63f641bf85c10f5209cc2c984f90952248c18c416b84ca1ea40b581ef0a820ce490f880c82db05b40bf8ef105c23c720bfc2e3044505b65a08f0c82d73f241a98345069e15042e0801f0b2a2cfc2ed833900020b3a0a8d0b9120620ba09dc15d0a7e14e41ec412b85863e342759062824307b41bc83a306c5019e2ca822700ce119a08fcf81207613948234111827616542be85bf22850426283850d030d03fe31785970c0a173c2a286730e3a20bc51784c320ed03a61de89ce81cf405c1f840018002443406d844d0b3503266f980fe818f183c8d240bb87ca267a00bc465002d025e355809720bd005e00b899f092a0a0c64140978422344a02fc11100be3a7c1018ec880bf08041028fc6805f302c82f4017802e06240ba833d0d3605d437e80c2802f005c0c481751721005e00b802f0192063a00bc0bb050600bc1fb816302d6099437e81750b2a05cc02f85db01862064357869b105e086c00b8c55012e1542061c0c314c2297442c8a268187030c52f88531449030e42688651451017e06483f703f9005e06380c907ee0ebc09c803308c62fd400b83eb096212b4259805f0c122b8a05dc6f3092e0b740a84097830a147202fc4470616042480c402f823e0fdc0178175050a0b744d2809701861f0c1fb85530a560a52017cb91023e0fdc1418097134a0ebc09c82650dfa16fc24b87c3017605bc073887b00be04ac03c80e9024205b419e8181005e09741a4817e805f071c017819480bf047c1d782650b7e05bc14180e7134a1bf405d87c3092e0fdc04b805300be048412e833d069205b40c0817f8306101c0bf418388de39820c0c3e5207105fe1fb83fd0812411c81f81d3249a229416b416d9e4a3cc41fe8e1682a30d9c0a84121823e0fdc1d782650dfa16fc24b87c3017605bc8148e53247a0ff4811411f8506060c1d78bf302420fdc0c4817517224c5424b859505760ebc5f9812107ee083c08f85c3027205fc3318221042212bc2be843b002e06ec0b6846307aa036c0c381811329063e1fb93148307060c19e817503130b74131829483070cd413286fd042905fe24b818f005e13dc0ca416d9fee38ec1fe8ff482bb10c40c7899e82ab1cf4012408d827215f4046816e825f13c42ad84ee825b06845da410f8f02079207dc38101f5042620483fd203503fe85d810481cb21544d440e18d660c0a065c4970d662e82057c3d907be066417340918ac615aa044c597104a42e43b083490d0d00a601480758d5e007a014cdf30052007c4df80750e62125c0c140758caa197c0148797140e1d841a48188805320843798151015e1c84354809100ea022444a80cb01c21d8459c816d0b2e176c2df8b4b02f200a40f140e18b2e176c2df8704819701d42cb80890bb616fc065838906fa05e2065c0cb015e1abc03a85970112176c2df8895169634240b6817901fe4c0464540cb815e1abc03a85970112176c2df87050eda1d841b2904a815f165c2118df300ea022444d409180ea165c04485db0b7e195438e9081025d0226044871d10022092044c0890f2e007a044c5470a9601d45a5876b0ec2201404485970e4222541db92410dde0f6401984670d062d8a044c0750ec21dac402889516960c1439c91bd017101d641086f302a2125c00f40619be635e4412818280633e5440d87a909b200c403a87230db21c9c1529219101207fc8ca812503c601842ae819317b901d63d484d90a32145c39186d90e4e491c28284af101217d430a81e280a316648bc8173026e17242de881b16960fd42cf8df30ec21274227845f0afa067c0728b65096a0494087403d81b6369200ac1c5052e07cc0e382f900be0d040da81bf03720574218850d0a0e00541ad88190ace0d342bc835f103e084430783c9079a0f4430982e5007a435409282d7016243bc22a8b9b13c227a44eb875919b900f608f83590e721b9a00cc4b90049005613281c7038a057421881f30a1a22a40e381c502ba10c40f9801905f2017c092914321aa436490c826502fe14341a081b9037e06d401e801502f22cc419a833b07820d8c2ed879516ee09542cb91171b3a2e6c39b895b00a23da200ac0150b32322c3218345025900f65ed81550162054c321845716f1006613282f9038e07140ae843102fe07cc283850d068206fc02f81b5052e47cc0b9826d003200cc05991d7015e4344044857d0b26445c8ee815f213d00660f9815d038a071c218850d0a0e0be40bf826504da017c1a081b502e647cc28883f7037206fc14b80910c1e058c0ba80750032032c86886c08033183c03a85f5045e1bcc07086c503f20b341cd874b067a04243b187cb1b3a2e6c00c830f007a09d486988ed1d224a14770403d9dba3d2479f8f4d007a187492c409183e605740e281c70862143428382f902fe0994136805f068206d48f981bf052e0244006816302ea04b42be859702be0b2a048c2f900be0d040df81f3038e06d408f91f3052e41bc4838739012109b61e5859508c6061c4c7906e82ff04e490c8848825b10f4341812c82bb07140e3826d02b905c61ee89dd07b50576923817102ba07cc2e1831c82bb0be402f81f303360434190878915aa0c540bf88f511822a041cb85b702b90d060e281f3038e))) (q (ReplayFast.packedGroup 6 0x10c0248e2f008a3eac0ef801d1e7e00540268274802b01240218267002a007c2498294802b10440228fab002a3dbc14a8fa709c60784589401d8092010c0ef8e2f002a3dbc01f80451f56007400f804d04ce19a414a806b0926223c8788223047a12e47d9404d809238bc0228fab0fde342c10781f900063e9c22c844d2212018a021c0491c5e00547b7803f008a3eac0218fa7009a3cfc00e80d9009e06641078fad0006228c7e28e9b026a3bd2027c0431f4e10440248e2f009a3cfc00e80431f4e00547b7803f008a3eac7d6840d0006013c7bb806b111e48ac87889570446086c25c870903263ecc49a8fae809f0124717804d1e7e007400a8f6f007e01147d58239052e24e2026c0431f4e012471780451f5601347d68199081a012402680031f5a01147178fab0332013c024809b1c5d01360218fa7008a3eac0248e2f002a3dbc3f78d0b009a083c13a80030c12229c01b844d1f6648141ef8f97096e47e42858fb51eee1cf431582eb057e24ac3cd404d808610447d34043809238bc00a8f6f007e01147d581f909c6009c00f82391f6a24cc8cb82210c3e3eb43fe8295162616ec38b4015802a3eb40248e2f008a3eac02180491c5e00547d684111f4e108400180451f56009c04d8fb51112223c37690f1033611bc11c80831de9010e0fc8f6d1f4d005600f801512ae01340214015802a012471780451f56066400f83c70c8a1fbc6858a97043617ec2fc8fb31f5e23f422d810908a6118400192df08e2064a00ac0491c5e01147d581990c8a187c3108fa71f2e103400a81e8809b012471780451f5606641e3801d0036013479f4043926e48ac0248e2f008a3eac0cc80771f2e08e403584dd2116010c7d34077809238bc02280c51f55013e9158254809b4a6474d404983ba104c7d384291f5a187c03b80451f5601347b780491f4a1fcc11c8933232e0962024c04d1ede07742098fa7085201dc14c8045002a3e5c0278048809b07742098fa7085201dc026804884b301dc14c800303ba0884237846d009e3bd47d88f9704b6440a12ac95704b101de0ee807708263e9a03bc29909ba01dc02282551f550a660ee82ff04c907760228fab1f723e9c0f98fad033e000c1e781dd050b125c13241dd808a3eac7dc8fa703ba067c5fc41dd808a3eac7dc8fa703e63eb41e7817f033e000c22687ef1a16095c0ee89a484af16ec2cd41dd805a077426e804504ae3eaa12cc7130435095627187bd1edd066e16d8307033508f639f87f50472088c26e84b72332045c3be41e18122044a024c0451f563eb4693861f047220a411040458092107c022419b9faa3e5a022c0451f5a000c38980490006066c77a846f03c1066e024819b03c3103c7d3419b850a3a6c0cd8f97047a38bc0f0804904ca151400180451f5a187c02187af1f5e17e412a846d129e09647d8428583363e5c11e8e2f03c2000c02480451f5a006c2078fa70c3e010c236806b1f62222412cc25b09a6465c12c82f9044234e47da419b847a01140cd81e2847b109c02441e18092109c02281e88093012402281e3008a3eb40248e2f03fa491c7d3404983c23e9402481c51f2d012602488771edd01261428299008a3eb4920873b1f663ebc11e8555099a174c24b8048847b49047d98299047a13743f78d0b0a720a947da84fb10fa126a152c0451f5a0a7e31082eb0f9e1cf414f4285847a13740228fad0c4207847d287cb0ffe20147da8fb30e7a21dc142429f8f3625dc48a804a847b00b411e81dc809320bc024423d808a3eb418b8fa724823ecc310829903c23e9411e8fd511aa249414f8fb50ffe3dca14fc7cf251d08f6016829903c23e943f78d0b05b60bac7da87ff0f8e1f0c2a985bd04790a660f08fa5008a3eb400181a11f4e49040e2896f1f663e5c7da87cf0e7a0c5c0228fad0c42137428082859ede012c175926683c30c54022802d155a07820eed1951edd01160228e2f085e0774142817f005a14e484a8076850b17640eec1dd008a38bc9208fb3114a3cfc7d282d5056a0a7a0eec04503ba38ba022c265050a01147d3842503690a5e449806a834b002c1ef405d8bb20992022c79f1ede106420e8281038e3e5c0d28fb50096235490382eb0c5638bc0228ef5114a017444e8f3e850b17640014281a48e077a0d2c4190a5d01163cf8f6f008a069446b922b03ba38bc29d88a51e7d09d60cc80f11f5909ce73a9057036a4112043c8c9010e119a136c8131022098439b42638e9e152c5a381430cfa0c8c130c73f04c102a605490e084bb091c06f819f00bd095e2718f7706223e9a12ac3f70c9908e61fb82bc84470fdc15c422187ee0f9a10dc3f70ca50856245899e841f101c4cf41ff8a46267a0fec403133d07e6200899e83e70ffc4cf41b587fa267a0d0c3fb133d067e1fc899e8333102c4cf41958812267a095c405133d047e095811e83273f841b4418f86ee0bea0c4c0310501060e02383608303142435b417f8c120b120bdc17b04c905ae1a98238825b2d2c13240f18c1209aa028c381015607c44a540318f5206840b5812d0a820dfc7ec8fc904ae1b241a881810062020459f817f082e248c028878510120d5c07886d30382060a05ec0bd13a1060e068809d1e223c3c184882305322a2a018c183025a17042a081810b32176c12b85c9136a1f4c0184183825a) (q (ReplayFast.packedGroup 6 0x29fc192883900562a2400f896b12a1001613281751326008400f89bf135a007c1328021010a020441c828d02ea024c35980e1084a0012049c01f04ca0084042817713221bf44cb8fa9117622c413b8093117a2214040851f0c5a1e2406c89a5051a05d424b80a50aa202ec1499191025d029600f8595092e016c040851f0c5a1e248b786dd0db21bf41d385bd137e05d40bb83b503621c2c02485f52342043c46483770fd5021600f8021137e26b44d7884d04ca05d44c98021014a26ac1328177010a02fc4d7839f003e00842da828d01de0e841988ca1068e02bc186810d01c502be24b82f10606050c32f87fb015d03be04280bf135e0e7c13285b502ea05dc8c880e393222e6c3ce4085817e26bc1cf802104ca26942da828d02ea05dc1bb8241010a0cdc0ce834f232205843ce80ef182e08dc13180da817f007c0108265135e0a3424b851b0042099400f8497051a26942a386c90356266c19880e31725029600f89bf1359008613280211351016e6b888c6804302944d5802b00b60082052c85510c226bc41a89ac813326bc04c80bf109a2c7a036c01f048a26bc01ac9a90043213c4d64005803e26bc0158005004232640bc402185de1ed43dd8efb075a16f440d81370b460e140558021092e07c4467822b14a600d40838051889a47e2010c5950bb609c42a84005935e007c2de8595000a00840bc85a3070a02ac068809d00a2176c01b84d101b62e64113828903e1014600f80ab070a26bc122802b092e176402881f1067a08a411581cf06520cbc58e4021935e0e9c1bc90c3078626bc8b7862d0c6e0de4002801f0042125c22e8b94804300ac4d7862d06f245bc1d385bd003e165440d85db0042089449d822706ba01b4070834b010f1d142314021935e18b400f85950b7a176c978802b193a0e9c0e981d103720384068806d0a5e01948804005935e007c40d83b10dfa079c0f68b5102f2192413e8379216208944d480210bb2001409082170552450c0524005800a1c3c3868d58804342c43248f7b0dca1b440f385bd0b2a176c2288379014a22e401091a0805726bc0438265005605dc080801f0dfa072c1cc402b82f204040e4802b0a8e0cec3b8402b8062007c4d28b3f005607fc4d1402b876a00c400f89a50202079c3c481c90cce072c2e4802b021e0cdc4fa402b8bb204040f38789003e1bf40e585bd0b92165401891790e3e147c084802b076a2694047810f823a043c4898a851516064453d410f872e0454087411d94d22b6457081911579043e5be89a2805700ac5758ad314fe0b24574402b90d200aa084cadd150e2c441648b0880572b84545802b162a0b1c5864101806226942e48129003e2cfc068809d0312464405d8eea81b318b43d385bd22ee125c14682ae810f26bc04382648197178c4d44087803e021c065801f010e05d41228398810f007c0808287010e072c08480d8810f0404143801f1546021c54f817510d22a52084c3b3098a02dc2ca85c5027200c40e58029146a1cbc6688e3720ed04060808265003e16542e2813910360424226857d135a0ecc26287a1167e00c451a8c6d15c50426132801f0b2a171438f8101076613143d08031016e2cfc09c8b5b003e31b44d6410184ca007c1d984c5016e2cfc2ca85c51036208404381010392199c084917902e61c7c0ba877f07ae185c3c0810f03b645fc3df838b04920bb2087c8ef03d104261328109006202dc00f8b3f02023f5c0e48821010e0ecc26285950b8a04e440d845d0c260f4c1eb844d0c2e1e042be85d9030205d40ed807f11de03d459a41098202183c0e441018b9205cc00f8821010e0ecc26287a7016e16542e2813910361bac491829102ea1a1483b807f051e028c01880b7003e2cfc7eb83b3098a1e844d28ae30eea02ec8028823200103d606f81f900bd021e1d984c50f4e1e8405b8b3f0b9216542e2881b0dfa125c0ba82e703f61b6482f81731242021c3bf82b30fee028c09f8197021d028e09c838b014503662df81390b4200a405b84c7146a1cbc0ed818120ed03061a292fe80b7007c122812d0052108c4568d1d06fa05d441a833b029e31e432d80d3013a034402d80b90c7e20442ec80c103663ce43898f2c818300a44d4405b81a605dc134805b01822c8454f8909150d030613480d1013a1b3c79c87131e5a007c24981051dc6266406c80c10bb22a7454d81ff1e6d036658780f514e903060f5836b102e03043668caf1dc6135c1558f1a818b11b42378f1a8137125400f407f80fe2672041c1f5020213942708f7e80ef02ac00f406b80d601dc794819f1e4501de09581f31e3d01ae7938f2103423cca027c0db1ada0ab40ef404d82ae05ea024c0730db20f8a022c0330239010e3ca8264804f138413284f91349007600e8e3f03f23fea00ec19f041e38f200ac0451f56012471780150f9600740cc820f03f23eb40018fa711463f148d88e9b1dea3ec42a487f111123e9437681c703063e5a00ec015008a3eac0e6801f003a3eb431880150f9601143f7860908420f1c1328595004e3ecc39f92430a7a1e0c21c811706860e0c23391990f8216ec321832b11c205348df4027802a01143f18faa803b005402286451a4d0056024804303d2012471780451f5600547da80271f4e10440228fab009238bc00a8fb5004e3e9c0218280802b) (ReplayFast.packedGroup 6 0x7c001803f004a018c9238ff1000e01bc27e852f1f2201ec175804b11a223548839207012a137412c84f304aa482c23180db1ece3b4c7ef8469003617dc2f4818d07e20a9c5b2409580de14bc03d92471fe213f47c8804b11ae48ac0d284d10a763d9a037d2471fe208340039061041e415422680bf00f601bc91e89a509ca3e42037c62b000e137412c857d0a0e3e44175804b11aa481c492920b0fa23d9c90f906a80c7007c001803f000e4c6c87d800b1ada095c2268042807f3764304806e804b000c73886090c66009404a83dc804b08343048c3b000e4c6c87d825900160f7c12a8257089a0892001c007000630ec0318e6f0256399c0128e7b243e389401f820d089a02fc923807b1c7202a426e82590afa141c0858e2c807f184c51983dd001a002c4c084db04c900960318e6f0256399c61d8007004a01ec28580bf0c7a18a401f83f1001605c205fc20d089a04d2012c0631cde04ac7338c3b000e1cf4012820d089a491c71c80a909ba09642be8507053e38b2054c9a5247a1394716402580c639bc3f38c3b000e443471a897d096e0094712898104b200fa031c06304aa25f4031825501b638d42fe85011c5a13fc03d84f30482096426e8c3b000e118c7089247004638e402588d1220e0634153829f1cf64a04073406380ba399c2b78e151fae11cc73c403f821e4592001c1950332000c827803f00c63fbc91e8629130215bc7c7807b08ba3cd402580bf1d9d00fe0cc81950006413c6e5800704b200fc11d84a90afa11340548576807f25f49238fef02fa3b3c12c84dd1b96001c106844d0afa4424283807b1f1e0bac02588d511ae481c915920b0a923d9479a803703f60b62001c19500ba038426e825509fe140406d807b1f0e000c4729247007e17f47f682eb0096234446a9107240e0634905811b054e3d7c06b84d481c301740318fed034a0924267905d0ade13f42978fd71e563e1c03d905b04860bac3e78ab701c22b7a0d2c3ef07da17a40d241098212387a14cc20500ba229414c8241100235b406d844305aa055c5cd41f583ea39840ca9038839b1d8403041ab83fa068470f413181860ccc0d58853151604c458a41ab94fe2bac0d58ad2826306ac570401d803a0732092c2a30fb20492049c13101260a92166c043263506c60d882cc85bb0b8c16e82e084b7134c12d827501a50b960f390a085c70b8c16e901085c70b74381906885c31c5437d901485bb1bdc3878707202507a60f181e90666134a0d8c2dd03f206c216ece3d03e6390a16dc81922a220ba16bc1610265079e14881e7082d06260c489ee859b403472081fd1ff90b26163804313010b1e8af83d9099a0f6c2f4809502b9064611b81c90321011e02388fa858b096411242c384b2142429e82d524f604f488f4215842a26a209ec20d027a425a160c117024326a44348120857f09641068224857b48040d786fe8577410c0fc8e7284cb09648a84193832609920a1c14304c90ae685e826483c30784132404980920992157c8db04c9044e089826484af095c132411182220992033c06704c90ab6471826481ff03fc13242ab92620992039c07304c904ee09d826481230244132417182e20992044c08904c90a96196826485370b0413242998e3e099214bc30304c9053e0a7826483df07bc132429592da09920e4c1c904c9051e0a3826483cf079c132415f82be0992149cb3f04c90a462158264850f25241324281a2f2099213fc70b04c909f6262826484ef1bf413240818102099213ac5c904c909c6316826484db13e41324117822e099202bc05704c909ae173826484cf0bbc13242638846099212cc5bb04c9095629c82648493151c13242418a82099211ec53f04c908ee2c982648473152c13242378b7a0992115c5bf04c905d60ba82648453124c13242258bb60992111c5d704c908862ea8264843f1744132421b8b32099210bc59704c908362ca8264840b173c13240e384ca1bcc071823b10ba15042a3812d15d61b0c98d810501763d620ffc02b02c106461d881908233046413241fb8bd20f7a0fac1a103fa39aa0f8c265098a030a0f6cdc71b3613846f241dd84ca22944bd8d6c80db09941c2813703ba007c13f806d103616f43e48b5101d6061a0f5c6c70252256c8c88f7c83bb077433b801e83bb007c0ee827f04ca172403641dd826e07b41d4838516a605dc00f8cb704fe242c37481328293052439a41cf8cae0a6a00ec01d1c8206d47fe41cd9c7e401c0cc801d263640220d9c43d063d06c60cc8ffe82ef05dc13241af8c1242920cdc85d1351040e0819300832f089c4ca4161832218241d890a502c2210a0c9c66d0506125c182826c83231824425418990ca27ea0c1c2051c0905ee82f81af017105ce508878110f6076a0b0c62f124619ca0abc17304c90536226803723f235b20a1c595131d050638789a8827f08247044135a21218a2090c9a914ba21bc513410f84d647e4054c5e9015200441f841099c46068470e4101820239ba083c807028104060da903c81df1a6c10f8a070f2e1abc4f6820c81c7217442a8aee81c318a47eb923d2135036681e84b91ead02fe8d58548815f02bc05f81f303fa39ba05fce5b033240f2057ce7120c207e482040a98bd60f4c21e40a58152211a049c85917d102168d091891015008641c802b000a)))) (q (q (ReplayFast.packedGroup 6 0x1b240984083804a09ac1158029041a0a04336819301a201ac05e82e910a608fa02ec215005a00948ca81e1004a269404180c70c6e0172063c025134a007c1068281005a017484f90df008f011c1ef405d804a017481a905109c63e2202ec9a90d9600aa023cbc3073100961248239004a201c02e80d3018e1ffc120802b01b2011c41d89a50f2600ac41c8241000a034c01480250492147c19c83330262055c08e40d5845605ba063c1d7018e1ce2069c241000a0216038899c80fb001401d406f8052052a012c01f00de009402e824900fa46942f485eb0c1e0b7c141873100c61bc203ec06f004a0884102805d01c208e412480db048200ac41c81e5010a1cc403e8738810b01bc0128221040a038411c82410492280c011860f006e02142f88b8315c6143c0c340858d3e021482f407d849e18ec3788cf10bd62562037c24900fa4694636824100dd01f6120807d025a01ba03ec2390492090403e8105014e01ba03ec23901ae0904124807d00de029c0bc407d80ba08e406c802500fa092406b81570d8601c60cd802a804b081411c824901b6035c120880102fe35b4006800b01ce055c336802501a60ebc0b780d5005601c44d440d584b603b2069c0cf02de0d1406a806e804b19b40738163048208e41248d6d10f60acc0ab86090ff6088410280e101ae00ac4d4865b004a034c038c6cb01c500961248071034e009483b40e7847209246b68033114a035c0738573087236a41a3891681db094c0ef40e780ba08e41248d6d0066088423388a50c12081406b824102f2029c2d190ef15c619b45ab40e181ae23a206cc241049208e40d240d78482001205fc2210af902ee7108e2303e63872054c259047a089204fc9ad10ca267203ec10900fa3d540da8f5c80fb04240d581951ea5018e41c802a808f07d482c8e77036a411a01fc9ad10a6267201ec28d052d008e2298b06803308dc0524007867a1edc1a54003807e018c00180190046001c6b68033036a00dc7ab80db22be083402384670872061401e84dd013e1544221807d100e1fec7c181dd056e464204fc15700fb2e6c083855080c700640018023000e35b401b8f5f2066457c1068033008e119c21c8185017600f66b6803722be083430489a50482018c5cd82b900fa00f2023c03f0032000c023903303f2413a023c03f0006083c0804007803200fc00381b503f2011c8274007807e000c00c9033041e040426782550492000c8248019004600fc819820f0202367c00382050096027c8008f7103b2407204fc26900be074c80e8005013d017e113805f1329027e3f283b915dd012e0198f3d0ebe35b201fc0031cb60064733819f0202008c01f8033008e35b201fc0031cb60064733819f020200fc023c255004d00fe00f820d003200fc2338439030a000c0118e5b1cce067c08088a51c4a1824023804b00c62e6c15c807d866a01ee0bc82330185018e30481dd02ee37cc52680c28097000c00c80db1c6a00fc0118e5b1cce067c08088a51c4a39441588999007b036c30482b905aa4304913818f007a0d140f84047803200fc0018e5b1cce067c2a88100807f000c00c80231cb6399c0cf8101114a389412088070ff6269414c807b09d638b2011c0190006008c72d8e67034239c2011c023032a06d48204023a0aa07f481940198006006402e80ae8037267413189ac803300640038223043e007c142801b02c2098c04c401b8c120a14226920105ae17c416d81508033017400d87f500c2182431882110ffa001c10f803f003240ac8328f65056a007c015803b050a00144d48001109e0b545674019800e182402e801b0c62084410f803f0032000c3fa80610ffa07e47ab901d20920ad406c80230077007c14283988047087c111800500022fdc16a8ac4803700640018023043e007c1118dcb207a001c21f8285089a15f400d826d004f02ec4d2401b804e3d944518ecf003601ec3e580db1ada3f6c006803b134a00c428c92231e6a01f4025902b05621524023888b1fde225c04f81c301e9012e401806106760b2a01dcd6d001e003406d8fdb11463b3c81e807b09ba13ac25a8f8f0e82488c832880d1e6a076430180f50315009e6e5804a8047009c011921f03a62032011c01903f2000c013807b004606f47f5910d089a074c7ab8d9f000e4074076803b2091012e003804a804f000c00c81f91f8e01ec0118d9f000e19b40138f3d089a012c25b87cb1eae018c0aa904880c7367c003803b843e4542013c3d50939008e45181f90c120f6406d8d6d089a3f1c01b8f5700464124401901d056200ec7f581c301ea019c4ca40239eae1f2c06c81548033000c72d805d015e39bc03180230f96200c3fe8e7b00f6009c39e80db1ada38d401b80191c49008e001805d003e0a1421f8063015e228c7088e6f1cb648040d786190c6a07640e9807b004e38e47228e3509c235b41008023134a003444c82bd24463852013c02700f5018e001805d015e018c73c821f003e0a144d486cb012b07fc4d74063800601740578723093a001c61d800300ba02bc10f803f1c4a088c8d8872311461134031859b05b601be002839880c739447088003015e396c06d8e3505621f2c4d4802b107221740698327045e23e447b91070dda139c23a82011c72070c722404b843e00fe0a680f0804b28340c082e48007) (q (ReplayFast.packedGroup 6 0xd1422d844d06660ce419d806b0ff201841c58ccb00ce00fc0e4825703721c6c12f4041804a020422d844d008a20243098089048a01040334089876e0e2c5b381e9011103061a48339067600a4062824d04f6094c1c591b918da07340308b5d0be901f601280d9011a0204226809b115601f204dc02501d604443a182a9101101f6012804500d606c403e8b7700fd01f607b9099076d014e02880df019a0314014805103ae0cec19c81c501be0744060873b16f205e4070802d00f2014c01281370436056410f921f0136202403e808081c3117468440df875e035e891887701a901460358029018a009406f80d9011a020422d80af01ae087c07383c3051e05e419c80510b45035e01280c5005201ac06f81750102116c05780e701ae0a3a06fc06b018a07440eb833b093a01ac012873b007e117406f81c101c22a7a073c141036103868068707201d00fe22d8ba4805303840158005005226a442e899c805300a401f40e18aea009407080c500d2009407082be816315e42bd857308c602c4019919c81c30cec0358084807f00fc01540c9804a0242062c66d0676021205cc14f003d02762d7892f025d022e04e90190116409a04ec0c5013a407a053c02d0f01026616884c680a3014413c404184da2694020823b02ba01ac06c821f0132038c226849c81330574136806b1012026400281328133057413689a500d609c426380b90939019640c894312e6018422680e280030574111826d0232250c257800110220194030861302a10196000815d102201ac01d827101310006000826d02ba250c001806b13521c3c0d883c3007500060ae826d1286000c06c821f0002088c03582630192029c4b982b900ca091405d80e117363d8a05dc15d1286000c07380bb03f22e6c7aa40bb82ba250c001817d00d638cc70780bb04121b0c87c89a881cf057403580e08173057410f844d041a036426e80b91012038c020c1ed0082066404640e3a312184c2be915115c502e626e815d08b6000c070811f02f204a46f980b881c31c1c4d4408d9b8e30cc0fe8d9680fb0834046881900f9036607080d903e607f461840e19b8a30d40fc8d9881b336540cc8c2881af091401d40d38b0226a2068c0c304ee2d340b940158006091c0da8015040604fa00ac183002902a611480a880370ed44d5886110aa006c4d689af0d6a0e3205fc175033a486205cc267026502d635780c28153083405440ad80d60bf2055c6290a5e0b12052c02504d5028e0128280814318cc11b801907663db416c816e813706a4089408d889a15f40288ed880430234010409184d6007a043c06b044a09ac11d82c6810301ac24e4073804a12bc255855080d70a1400f406985920572032c21700d642e202ac22d01850066040807300de026c034806500aa0cf400c8237010d01de355801e80cb45040544055803201543908291046e0f8c1448069010201cc13f806f185a05e4032827700ed01961fa90170515015633780810032015406980b880ab09dc11b809b00aa08f477d809102b50156337809b039e1cdc034808100e6006411b827f04ee01bc84580a100aa19e40d6814701de0192050c66f0102006413386a10f6a05ec00f409d88e63c4a045c46d08f23c52034c0190c1e08dc13f84c70116060400c80b70db204e440d804900d221ec849408b803202dc36e86d90766131c09c808100e608dc13f8277103605bc4b2808b0bea1d14849408b816e1c7413783b3098e055c09c8277046e206c35486ad0716022c1b180a305e60c0405c40878c1e0122040c06f010207dc039809e810301cc00c823704ee01bc00f86ab0d661abc0248077972226545bf899d0346265a039c01f000a08f404040198cde0062010c139046e206c21e80be8033007c04d8739051a006403780ef013d006604d87390e6208dc13f881b0032008405a8d8d0166131c47883cb03b602b40c0813c8043026c39c828d04ee006439883950042035c11e82690dba1b64364823704fe01bc10d8df302ae0344965815300ee227c2f680730252019414e80fd059e06dc043816d1335021e0748995031207545bf4077846e206c93c80b10afa38dc25a826723121d241698065863607aa00cc07701361ce4146817901361ce4109821d01ae08f439886dd0db208dc40d806f0272131c1d9927300321d1c17685f511e20f24349402181361cc436e86d9046e206c03280210272055c2638b430166021c44f402181361ce40108df30169008604d87310e7209dc068806501ae08f44d2828d0d9208dc037801f013a00840bc80a102a602ac4a680d9067a04a4052884101ce038c778811501c1039e5778aa104162ada071c78f01c32b4c4328ae081b3206c17b826680cb026c39c80d7051a1cc436c827700de06fc0eb80d902ae034400f8157043608f40a1840f079201cc19e812900ca03ea06cc09b0e720a3403780d9013f027c4d540d981361ce414687310dba1b6403081792486131a06bc081003d01be0f789af01ae05dc037899c81af007c15682af000a08ac0bc40d38d66007a063c25d032d02f61068466810709cc04181fd034239a2041ce5f032a40da035c34504f9013602682b880bb009401691950aea01740f0800480bb007c2ba8025041a0a04016805d04d60ab4014822b00564254336806b013a0a0c16f87370106) (ReplayFast.packedGroup 6 0x3fd4411823513f50056006801711d2004400a4023801a005c47480110046005600a801e80470104035800d008601540bc803b1f2a01240b94013801a005c02a817911d200440b4801f002a035c0094015810a1abc03440138082005c47486570cc60844010806b001a010c013805502f20044031803b098e012405b86d904c21c7400189ad1046012c02f8b9103a64082006c0410cae198c1088021002e088402a817911d20044003805109ba0264009800d02c60054011904b17e2344a011c04100c6021c03080691712462200ac04100c61abc3cb8665010d003632b80070cc601540bc801700a2026426e8013009a00840318953067a0c6c040871d010e17cc257801f001a0052010c041002e01540bc80070042195c3cf80a105b205bc1a2802300a213740098a07003d008e010806b05990086020801700aa05e400880650c7211dc2f281db02de0ebc0444011851a004402a81788027018c0358093006a2eda008c041051a004c474801700a2008401183ed05360fbc7eb80450bde004401f834506aa00b435781b3055500b6146803a80470104009828d002e0a0c031805d00462844053802d232a05bc1a282ab0185008e146802f04de008a017c013002e008402e806b0106000c030809e80430104009828d002e014411088e90cc6195c39587250422007c260857d087228bc01d40138082055c14480130166363407c826b00d6010c14688e9050635d405887af006600fa00bc0410121004e00f828d000e004c12a801580c601ac5238a1f10ca216452480ef1495004e020826a801f018c35787970d3600fc80b86f0801b010404c86f1002e048c6804007802612dc6b6800b21f6010400984b722be001c028826a800f010400384b70026457c6b68d75001a0d2c01e88e9037605fc06d86570cc60844035802f001e07644ca801500bd003e25b801322be01546b68d75001a0d2c003803d02f2048c010869b0cae198c1088165006e002c0078063058607c2010c4b70026457c0038d6d1aea00341a5803d00c60cf418d8020807b0104005800f00c605d402b826b011a049c28186c70249001e0208013096e457c6ba800d069635b40dd817f01b6195c331821100c601ac003828d00ae09ac02d805100e600bc3ef851d0006022c921808f132a256c3ae4007896e004c8af8d75000e003603584390d3e02f2003c4b70026457c003869b00aa05e46b6800b001a018c01e80cf03b6030a01ec2770075001e0208013069601540bc88e9096e35d406d915f0cae198c108806300d600f40ec81c7067a0eac1508313000e1d140288187018d00f6020805502f212dc0098d6d00c6008418d83ab054205bc19f8964804312dc0098d6d006e05fc02a806b04623d3c70d81b51ea1004e0208055096e018c010810301b6133402c8575005a46541ef8a0300f242542f485eb007a004c0bc80a712d2035437883ab0a520cf418d80808077018c061402380c602d400f402180aa12dc0318021015a00fc0bc8b07016e02d2010c055096e00ec01186830042019c31d828d05061bc40bc8049124100ee01d84b700de019c141804680df0104028822101b6280c3908b07001603cc6e68096808f00ec02a84b700ce0a34474803302f100ee020806b008d00ce020806b04420144037803b0de217ac83b83d907be00cc0c2403b8bd200ec1ef8033017901be11080dd098d008602084b701b6078c390828300aa261c0bc806b0ae615942bc8683229a0894028806f01360ecc26386dd0a06008403583b30006018c10380ef0106027e41189ac813712dc06d898703c60a0c341872100c61bc467885e9010e030a037c63900de1bc2046c28d017d022e0358148811301ac3084087842e0542042c02501fd0206035808a80ff01ac0a2401780c6005a029c02500a501f613b819080e3018c038405780ae0862037c23d0ad901b6035830480d301ac39a406780d61ce2032c06b0e6d012602080191df60124043805107a6007a031c0410191015e020806b052a133c02b405d899e014202ac041003e08b40528177013d00d65dd884d177100ae0208025000a007c05c802b04d600d2020c259000a0174020822b046e007c02a817880bb010411b80d28083087c0128561010a01bc336800100ba0102029c001102501460128550808f09ac0344045a47a15bc06a4041902202ac0ae403f80d61cc201dc5e90c5e18e409d40298152007a000c025018a00a4000805d02b90006062800103ae0cec01d806b13521cec16e403b80c601ac84f806b005a1cec02340018002009401480c5007e0202000c06b0076000401480c5004a032c01589a9036220e43659157057607cc0cc8e5c807701ac24e803b004a00a4062803f88b602bc0128029018a01ac1e180e68077009401480c50002020422d803b025a37cc12281cb00c22f0c90f83b70175000602980510052031401f8041008a009404680d90446087c0bc83af01aa020422d844d0afa00ec5e1806503020002022c0250052031402983c3010201ac22d80e7015d01060bb808108b637cc01d403f80520314029805100d600fc0bb8339066612740368041004a01ac126807f03610106012808d01b2113404d806d076e078c128824b06c60e2401d403f804a00a40628053008a023406c805106760ce4199808108b601f406080410692))) (q (ReplayFast.packedGroup 4 0x60078001006200340038287022d001e001800f000200c40034001800600141da800102fe262402c8061002100060d28041000a0ed4006800f002a000440d820d02ba036422d844d01c60184004c0030025000698d8001002e000c020881b041a18246b68d7500fa2b8c00581c1051e00248e9801c802f000c0f34001800606bc333863104ea00040e4828f009d00560018245000a0ed409080710009004e00283b50023014c090400f935e0014001819a801b000c01280050d1626a2003c005076a0482002c007133a26bc0028003008226a4138802b0f66006a003c99d005626ac0728003803e0034001815f000e1abc0028003003200ea006c0030032018c1468283003e030c020800304fe19bc00c80630f2e1a6c323800e800f00a4001c0030022007c03f801302ce01ac021800d000e018c4d78b0d109a2c2a009c0050005003617a80038006004403380750022000c03380770082018c0618f9500aa05e40248921002201ac0e7881b0006019c036801711d217d403d80d100e6078c0c380392249000e0208021002e088428f805502f223a4008806300d6198c32b8211001a010c01389a50026008c00a801f00763e542638049016e24840ed86d90f1209848d086c90e3a04342198003013a2e4401681d30ebe017a016d0211fce) (q (ReplayFast.packedGroup 1 0x28c00683b50002001c0904009800a0ed44748041001a1134000800f000e206c8a880090082000c00788390129001e020820d02d6045c22d844d05b5) (ReplayFast.packedGroup 0 0x7c0018005076a0034007800104520a4c160400180060014106800f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41564 : (runProg 6 (evenMask 217) (s41564,get4 s41564 0) p41564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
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
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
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
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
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
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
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
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h64 h72 h76 h80 h84 h98 h103
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z3973 u8 8) u12 12) u72 72) u76 76)
  have u81 := (R (R (R (R Z3974 u8 8) u12 12) u72 72) u76 76)
  have u33 := (R (R (R (R Z3975 u8 8) u12 12) u72 72) u76 76)
  have u97 := (R (R (R (R Z3976 u8 8) u12 12) u72 72) u76 76)
  have u39 := (R (R (R (R (R Z4743 u8 8) u12 12) u72 72) u76 76) u103 103)
  have good : Claims4 f s41564 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3092,Z7655,(R u1 Z3 1)⟩,⟨Z1107,(R (R Z4827 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1827,Z5871,Z1827,Z1827⟩,⟨(R u49 Z2529 49),Z6713,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3321,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u84 Z1232 84),(R (R Z4927 u12 12) u76 76),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u39 Z2003 39),Z6104,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u113 Z2714 113),Z6887,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3591,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1401,(R (R Z5026 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2224,Z6282,Z2224,Z2224⟩,⟨(R u64 Z2848 64),Z7090,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z3875,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1532 93),Z5648,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2330 45),Z6512,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2995,Z7364,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3158,Z7702,(R u1 Z40 1)⟩,⟨Z1140,(R (R Z4854 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u98 Z1856 98),Z5982,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u49 Z2579 49),Z6757,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3413,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u93 Z1293 93),(R (R Z4963 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6138,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2764,Z6951,Z2764,Z2764⟩⟩,⟨⟨Z556,Z3682,Z556,Z556⟩,⟨(R Z1435 u20 20),(R (R Z5053 u12 12) u76 76),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨Z2243,Z6384,Z2243,Z2243⟩,⟨Z2870,Z7138,Z2870,Z2870⟩⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R (R (R (R Z4742 u8 8) u12 12) u72 72) u76 76),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u93 Z1580 93),Z5702,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2363 109),Z6586,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3026,Z7495,Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3255,Z7782,(R u1 Z91 1)⟩,⟨Z1166,(R (R Z4873 u8 8) u72 72),Z1166,Z1166⟩,⟨Z1928,Z6018,Z1928,Z1928⟩,⟨(R u113 Z2617 113),Z6822,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z317,Z3465,Z317,Z317⟩,⟨Z1343,(R (R Z4981 u12 12) u76 76),Z1343,Z1343⟩,⟨(R u98 Z2164 98),Z6186,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2783,Z6986,Z2783,Z2783⟩⟩,⟨⟨Z688,Z3741,Z688,Z688⟩,⟨(R u29 Z1477 29),Z5442,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2274,Z6430,Z2274,Z2274⟩,⟨(R u113 Z2927 113),Z7206,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z1021 84),(R (R Z4765 u8 8) u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u80 Z1644 80),Z5745,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2420 109),Z6622,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3047,Z7531,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u64 Z3275 64),Z7818,(R u65 Z129 65)⟩,⟨Z1197,(R (R Z4903 u8 8) u72 72),Z1197,Z1197⟩,⟨(R u98 Z1967 98),Z6066,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2666,Z6854,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z434 65),Z3538,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1368,(R (R Z5000 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2197,Z6238,Z2197,Z2197⟩,⟨Z2822,Z7047,Z2822,Z2822⟩⟩,⟨⟨Z750,Z3818,Z750,Z750⟩,⟨(R u93 Z1498 93),Z5528,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2313 109),Z6470,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2973,Z7268,Z2973,Z2973⟩⟩,⟨⟨(R u84 Z1037 84),(R (R Z4806 u8 8) u72 72),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5811,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u49 Z2492 49),Z6664,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 Z3063 64),Z7553,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z3099 u128 128),Z7661,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1114,(R (R Z4834 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1837,Z5943,Z1837,Z1837⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6719,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3351,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1240 84),(R (R Z4934 u12 12) u76 76),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u39 Z2033 39),Z6113,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2734,Z6896,Z2734,Z2734⟩⟩,⟨⟨Z510,Z3596,Z510,Z510⟩,⟨Z1407,(R (R Z5038 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2231,Z6350,Z2231,Z2231⟩,⟨Z2852,Z7096,Z2852,Z2852⟩⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z3884,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u93 Z1536 93),Z5660,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2334 45),Z6520,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2999,Z7373,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 Z3174 64),Z7710,(R u65 Z63 65)⟩,⟨Z1145,(R (R Z4858 u8 8) u72 72),Z1145,Z1145⟩,⟨(R u98 Z1860 98),Z5994,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u49 Z2589 49),Z6766,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z292,Z3427,Z292,Z292⟩,⟨Z1309,(R (R Z4967 u12 12) u76 76),Z1309,Z1309⟩,⟨(R u109 Z2110 109),Z6146,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2771,Z6956,Z2771,Z2771⟩⟩,⟨⟨(R Z561 u76 76),Z3710,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1440,Z5092,Z1440,Z1440⟩,⟨Z2248,Z6402,Z2248,Z2248⟩,⟨Z2878,Z7146,Z2878,Z2878⟩⟩,⟨⟨(R u84 Z968 84),(R (R (R (R Z4747 u8 8) u12 12) u72 72) u76 76),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1590 93),Z5707,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6594,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3031,Z7504,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3261 u128 128),Z7788,(R u1 Z101 1)⟩,⟨Z1175,(R (R Z4887 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1948,Z6030,Z1948,Z1948⟩,⟨Z2649,Z6826,Z2649,Z2649⟩⟩,⟨⟨Z343,Z3491,Z343,Z343⟩,⟨Z1348,(R (R Z4986 u12 12) u76 76),Z1348,Z1348⟩,⟨(R u98 Z2173 98),Z6200,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨Z2787,Z7004,Z2787,Z2787⟩⟩,⟨⟨(R Z695 u16 16),Z3763,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1486 93),Z5469,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2282,Z6438,Z2282,Z2282⟩,⟨(R u113 Z2939 113),Z7232,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z4774 u8 8) u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u98 Z1750 98),Z5749,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u64 Z2452 64),Z6634,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3051,Z7535,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R u64 Z3279 64),Z7833,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1201,(R (R Z4909 u12 12) u76 76),Z1201,Z1201⟩,⟨(R u39 Z1978 39),Z6074,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u84 Z2670 84),Z6860,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z447 65),Z3546,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1377,(R (R Z5005 u12 12) u76 76),Z1377,Z1377⟩,⟨Z2207,Z6248,Z2207,Z2207⟩,⟨Z2835,Z7057,Z2835,Z2835⟩⟩,⟨⟨(R u80 Z758 80),Z3843,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1504 29),Z5538,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2317 109),Z6478,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2979,Z7284,Z2979,Z2979⟩⟩,⟨⟨(R u84 Z1041 84),(R (R Z4811 u8 8) u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1799,Z5852,Z1799,Z1799⟩,⟨(R u113 Z2506 113),Z6676,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3067,Z7597,Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3103 u128 128),Z7673,(R u65 Z24 65)⟩,⟨Z1120,(R (R Z4838 u8 8) u72 72),Z1120,Z1120⟩,⟨(R u98 Z1847 98),Z5960,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2555 113),Z6726,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z244,Z3357,Z244,Z244⟩,⟨Z1254,(R (R Z4953 u12 12) u76 76),Z1254,Z1254⟩,⟨(R Z2056 u8 8),Z6118,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2754,Z6911,Z2754,Z2754⟩⟩,⟨⟨Z525,Z3618,Z525,Z525⟩,⟨Z1411,(R (R Z5043 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2235,Z6368,Z2235,Z2235⟩,⟨Z2856,Z7115,Z2856,Z2856⟩⟩,⟨⟨(R u84 Z921 84),(R (R (R (R Z4733 u8 8) u12 12) u72 72) u76 76),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1555 29),Z5671,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2339 45),Z6570,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3015,Z7383,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3206 u128 128),Z7770,(R u65 Z67 65)⟩,⟨Z1149,(R (R Z4863 u8 8) u72 72),Z1149,Z1149⟩,⟨Z1869,Z6002,Z1869,Z1869⟩,⟨(R u113 Z2603 113),Z6798,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3452,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1321,(R (R Z4972 u12 12) u76 76),Z1321,Z1321⟩,⟨(R u109 Z2122 109),Z6154,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2775,Z6965,Z2775,Z2775⟩⟩,⟨⟨Z618,Z3722,Z618,Z618⟩,⟨Z1446,Z5274,Z1446,Z1446⟩,⟨(R Z2265 u12 12),Z6414,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R Z2887 u128 128),Z7150,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z4751 u8 8) u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1594 93),Z5721,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2394 45),Z6606,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3035,Z7508,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 Z3267 64),Z7799,(R u65 Z115 65)⟩,⟨Z1182,(R (R Z4894 u8 8) u72 72),Z1182,Z1182⟩,⟨Z1954,Z6046,Z1954,Z1954⟩,⟨(R Z2653 u20 20),Z6834,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3500,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1355,(R (R Z4990 u12 12) u76 76),Z1355,Z1355⟩,⟨(R u98 Z2177 98),Z6210,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u39 Z2803 39),Z7019,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u80 Z710 80),Z3794,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1490 93),Z5503,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2292 u76 76),Z6450,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2958,Z7240,Z2958,Z2958⟩⟩,⟨⟨(R u84 Z1029 84),(R (R Z4782 u8 8) u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u98 Z1754 98),Z5774,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u80 Z2470 80),Z6644,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3055,Z7541,Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R u64 Z3283 64),Z7846,(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1216,(R (R Z4917 u12 12) u76 76),Z1216,Z1216⟩,⟨(R u39 Z1986 39),Z6082,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u84 Z2674 84),Z6869,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z465,Z3574,Z465,Z465⟩,⟨Z1385,(R (R Z5010 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2214,Z6262,Z2214,Z2214⟩,⟨(R Z2839 u103 103),Z7066,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 Z806 80),Z3854,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1508 29),Z5581,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2321 109),Z6486,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2986,Z7309,Z2986,Z2986⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4816 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5863,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2512 113),Z6682,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 Z3071 64),Z7618,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u109 (R u93 Z3141 93) 109),Z7697,Z35⟩,⟨Z1133,(R (R Z4848 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1852,Z5968,Z1852,Z1852⟩,⟨Z2575,Z6750,Z2575,Z2575⟩⟩,⟨⟨Z267,Z3375,Z267,Z267⟩,⟨(R u93 Z1281 93),(R (R Z4957 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2073,Z6126,Z2073,Z2073⟩,⟨Z2759,Z6946,Z2759,Z2759⟩⟩,⟨⟨(R Z534 u12 12),Z3649,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1417,(R (R Z5048 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2239,Z6372,Z2239,Z2239⟩,⟨(R u64 Z2860 64),Z7122,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z934 u81 81),(R (R (R (R Z4738 u8 8) u12 12) u72 72) u76 76),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1566 29),Z5696,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2359 109),Z6578,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3022,Z7490,Z3022,Z3022⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3211,Z7774,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1158,(R (R Z4867 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u109 Z1905 109),Z6010,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2613 113),Z6813,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,Z3460,Z300,Z300⟩,⟨Z1328,(R (R Z4977 u12 12) u76 76),Z1328,Z1328⟩,⟨Z2152,Z6164,Z2152,Z2152⟩,⟨Z2779,Z6975,Z2779,Z2779⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3732,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u84 Z1454 84),Z5434,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2269,Z6422,Z2269,Z2269⟩,⟨(R Z2892 u128 128),Z7159,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4758 u8 8) u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u64 Z1624 64),Z5736,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u45 Z2398 45),Z6614,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3042,Z7514,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u64 Z3271 64),Z7806,(R u65 Z125 65)⟩,⟨Z1192,(R (R Z4899 u8 8) u72 72),Z1192,Z1192⟩,⟨(R u98 Z1961 98),Z6054,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2662,Z6850,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z408 1),Z3506,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1359,(R (R Z4995 u12 12) u76 76),Z1359,Z1359⟩,⟨(R u98 Z2182 98),Z6218,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2815,Z7029,Z2815,Z2815⟩⟩,⟨⟨Z722,Z3800,Z722,Z722⟩,⟨(R u93 Z1494 93),Z5521,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2299 45),Z6462,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2965,Z7261,Z2965,Z2965⟩⟩,⟨⟨(R u84 Z1033 84),(R (R Z4801 u8 8) u72 72),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5783,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u80 Z2479 80),Z6656,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u64 Z3059 64),Z7546,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3317,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z4923 u12 12) u76 76),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u39 Z1996 39),Z6090,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u49 Z2687 49),Z6874,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z483 u12 12),Z3582,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1394,(R (R Z5018 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2220,Z6274,Z2220,Z2220⟩,⟨Z2844,Z7086,Z2844,Z2844⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z3861,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1528 93),Z5604,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2325 109),Z6502,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2990,Z7314,Z2990,Z2990⟩⟩,⟨⟨Z1095,(R (R Z4823 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1823,Z5867,Z1823,Z1823⟩,⟨(R u49 Z2523 49),Z6694,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3082,Z7638,Z3082,Z3082⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3093,Z7656,(R u1 Z4 1)⟩,⟨Z1108,(R (R Z4828 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1828,Z5872,Z1828,Z1828⟩,⟨(R u49 Z2531 49),Z6715,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z218,Z3325,Z218,Z218⟩,⟨(R u84 Z1234 84),(R (R Z4928 u12 12) u76 76),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2030,Z6106,Z2030,Z2030⟩,⟨(R u113 Z2719 113),Z6892,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3593,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1402,(R (R Z5027 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2225,Z6284,Z2225,Z2225⟩,⟨(R u64 Z2849 64),Z7091,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z3879,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1533 93),Z5649,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2331 45),Z6514,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2996,Z7365,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 Z3169 64),Z7703,(R u1 Z41 1)⟩,⟨Z1142,(R (R Z4855 u8 8) u72 72),Z1142,Z1142⟩,⟨(R u98 Z1857 98),Z5984,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u49 Z2586 49),Z6758,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z282,Z3417,Z282,Z282⟩,⟨(R u93 Z1299 93),(R (R Z4964 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2082 u72 72),Z6140,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2768,Z6952,Z2768,Z2768⟩⟩,⟨⟨Z557,Z3684,Z557,Z557⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z5054 u12 12) u76 76),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2244,Z6386,Z2244,Z2244⟩,⟨Z2872,Z7139,Z2872,Z2872⟩⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R (R (R Z4744 u8 8) u12 12) u72 72) u76 76),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u93 Z1581 93),Z5704,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2364 109),Z6588,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3028,Z7498,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3258 u128 128),Z7783,(R u1 Z92 1)⟩,⟨Z1167,(R (R Z4874 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1939,Z6020,Z1939,Z1939⟩,⟨Z2626,Z6823,Z2626,Z2626⟩⟩,⟨⟨(R u39 Z320 39),Z3467,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1344,(R (R Z4982 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2165,Z6188,Z2165,Z2165⟩,⟨Z2784,Z6987,Z2784,Z2784⟩⟩,⟨⟨Z689,Z3756,Z689,Z689⟩,⟨(R u29 Z1483 29),Z5460,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2276,Z6432,Z2276,Z2276⟩,⟨(R u113 Z2928 113),Z7207,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u84 Z1022 84),(R (R Z4766 u8 8) u72 72),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u80 Z1649 80),Z5746,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 Z2421 109),Z6624,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3048,Z7532,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u64 Z3276 64),Z7821,(R u65 Z130 65)⟩,⟨Z1198,(R (R Z4904 u12 12) u76 76),Z1198,Z1198⟩,⟨(R u98 Z1968 98),Z6068,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u84 Z2667 84),Z6856,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u65 Z440 65),Z3540,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,(R (R Z5001 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2198,Z6242,Z2198,Z2198⟩,⟨Z2828,Z7049,Z2828,Z2828⟩⟩,⟨⟨(R u80 Z755 80),Z3823,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1499 93),Z5529,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2314 109),Z6472,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2975,Z7272,Z2975,Z2975⟩⟩,⟨⟨(R u84 Z1038 84),(R (R Z4808 u8 8) u72 72),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1765,Z5815,Z1765,Z1765⟩,⟨(R u49 Z2495 49),Z6666,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u64 Z3064 64),Z7554,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3100 u128 128),Z7662,(R u65 Z19 65)⟩,⟨Z1116,(R (R Z4835 u8 8) u72 72),Z1116,Z1116⟩,⟨Z1838,Z5954,Z1838,Z1838⟩,⟨(R u113 Z2552 113),Z6722,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3352,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1242,(R (R Z4935 u12 12) u76 76),Z1242,Z1242⟩,⟨(R u39 Z2036 39),Z6114,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2748,Z6898,Z2748,Z2748⟩⟩,⟨⟨(R Z511 u76 76),Z3613,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1408,(R (R Z5039 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2232,Z6354,Z2232,Z2232⟩,⟨Z2853,Z7099,Z2853,Z2853⟩⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z3885,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1552,Z5668,Z1552,Z1552⟩,⟨(R u45 Z2336 45),Z6524,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3005,Z7375,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3183,Z7713,(R u65 Z64 65)⟩,⟨Z1146,(R (R Z4859 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1861,Z5996,Z1861,Z1861⟩,⟨(R u49 Z2590 49),Z6770,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z293,Z3428,Z293,Z293⟩,⟨Z1310,(R (R Z4968 u12 12) u76 76),Z1310,Z1310⟩,⟨(R u109 Z2115 109),Z6148,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2772,Z6959,Z2772,Z2772⟩⟩,⟨⟨(R Z562 u76 76),Z3715,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u84 Z1441 84),Z5105,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2250,Z6404,Z2250,Z2250⟩,⟨Z2879,Z7147,Z2879,Z2879⟩⟩,⟨⟨(R u84 Z969 84),(R (R (R (R Z4748 u8 8) u12 12) u72 72) u76 76),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1591 93),Z5712,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2385 45),Z6596,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3032,Z7505,Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3263,Z7789,(R u1 Z102 1)⟩,⟨Z1177,(R (R Z4888 u8 8) u72 72),Z1177,Z1177⟩,⟨(R Z1949 u34 34),Z6034,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R Z2650 u20 20),Z6830,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R Z347 u72 72),Z3493,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1349,(R (R Z4987 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2174,Z6202,Z2174,Z2174⟩,⟨(R u39 Z2795 39),Z7011,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z696,Z3765,Z696,Z696⟩,⟨(R u93 Z1487 93),Z5476,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2285,Z6440,Z2285,Z2285⟩,⟨Z2942,Z7234,Z2942,Z2942⟩⟩,⟨⟨(R u84 Z1026 84),(R (R Z4775 u8 8) u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u98 Z1751 98),Z5750,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R Z2457 u16 16),Z6636,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3052,Z7536,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R u64 Z3280 64),Z7834,(R (R Z163 u8 8) u12 12)⟩,⟨Z1203,(R (R Z4910 u12 12) u76 76),Z1203,Z1203⟩,⟨(R u39 Z1982 39),Z6076,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2671,Z6861,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z452 65),Z3547,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1380,(R (R Z5006 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2209,Z6252,Z2209,Z2209⟩,⟨(R Z2836 u103 103),Z7059,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 Z759 80),Z3847,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1505 29),Z5547,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),Z6480,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2983,Z7285,Z2983,Z2983⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4812 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1811,Z5854,Z1811,Z1811⟩,⟨(R u113 Z2507 113),Z6678,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3068,Z7600,Z3068,Z3068⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3104 u128 128),Z7674,(R u65 Z25 65)⟩,⟨Z1124,(R (R Z4839 u8 8) u72 72),Z1124,Z1124⟩,⟨(R u98 Z1848 98),Z5962,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6729,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨Z247,Z3359,Z247,Z247⟩,⟨(R u29 Z1255 29),(R (R Z4954 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2067,Z6120,Z2067,Z2067⟩,⟨Z2755,Z6913,Z2755,Z2755⟩⟩,⟨⟨Z528,Z3620,Z528,Z528⟩,⟨Z1412,(R (R Z5044 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2236,Z6369,Z2236,Z2236⟩,⟨(R u64 Z2857 64),Z7119,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u84 Z922 84),(R (R (R (R Z4734 u8 8) u12 12) u72 72) u76 76),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1556 29),Z5693,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2356 109),Z6572,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3018,Z7386,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z3207 u128 128),Z7771,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1153,(R (R Z4864 u8 8) u72 72),Z1153,Z1153⟩,⟨Z1871,Z6004,Z1871,Z1871⟩,⟨(R u113 Z2604 113),Z6800,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3454,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1322,(R (R Z4973 u12 12) u76 76),Z1322,Z1322⟩,⟨(R u109 Z2128 109),Z6156,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2776,Z6966,Z2776,Z2776⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3725,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u84 Z1448 84),Z5418,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R Z2266 u12 12),Z6416,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R Z2888 u128 128),Z7152,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z980,(R (R Z4753 u8 8) u72 72),Z980,Z980⟩,⟨(R u93 Z1595 93),Z5722,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2395 45),Z6608,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3037,Z7509,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u64 Z3268 64),Z7801,(R u65 Z116 65)⟩,⟨Z1184,(R (R Z4895 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u98 Z1956 98),Z6048,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R Z2654 u20 20),Z6837,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3501,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1356,(R (R Z4991 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2178,Z6212,Z2178,Z2178⟩,⟨Z2805,Z7022,Z2805,Z2805⟩⟩,⟨⟨(R u80 Z711 80),Z3795,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1491 93),Z5504,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2293 u76 76),Z6452,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2959,Z7257,Z2959,Z2959⟩⟩,⟨⟨(R u84 Z1030 84),(R (R Z4783 u8 8) u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u98 Z1755 98),Z5776,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2472,Z6646,Z2472,Z2472⟩,⟨Z3056,Z7542,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R u64 Z3284 64),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z4918 u12 12) u76 76),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u39 Z1987 39),Z6084,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2675,Z6870,Z2675,Z2675⟩⟩,⟨⟨Z466,Z3575,Z466,Z466⟩,⟨Z1390,(R (R Z5011 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2217,Z6268,Z2217,Z2217⟩,⟨Z2840,Z7082,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z807 80),Z3855,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1509 29),Z5583,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2322 109),Z6488,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2987,Z7311,Z2987,Z2987⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4817 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1815 u97 97),Z5864,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2515 113),Z6683,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3072,Z7625,Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u109 (R u93 Z3147 93) 109),Z7699,(R u1 Z36 1)⟩,⟨Z1134,(R (R Z4849 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1853,Z5974,Z1853,Z1853⟩,⟨(R u49 Z2576 49),Z6753,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3382,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1286 93),(R (R Z4959 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6128,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2760,Z6947,Z2760,Z2760⟩⟩,⟨⟨(R Z536 u12 12),Z3651,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1420,(R (R Z5049 u12 12) u76 76),Z1420,Z1420⟩,⟨Z2240,Z6374,Z2240,Z2240⟩,⟨Z2863,Z7124,Z2863,Z2863⟩⟩,⟨⟨Z936,(R (R (R (R Z4739 u8 8) u12 12) u72 72) u76 76),Z936,Z936⟩,⟨(R u29 Z1567 29),Z5697,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2360 109),Z6580,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3023,Z7492,Z3023,Z3023⟩⟩⟩,⟨⟨⟨Z88,(R u64 Z3216 64),Z7776,Z88⟩,⟨Z1160,(R (R Z4869 u8 8) u72 72),Z1160,Z1160⟩,⟨(R u109 Z1906 109),Z6012,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2614 113),Z6818,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z314,Z3462,Z314,Z314⟩,⟨Z1330,(R (R Z4978 u12 12) u76 76),Z1330,Z1330⟩,⟨(R Z2157 u34 34),Z6172,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2780,Z6976,Z2780,Z2780⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3733,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1457 84),Z5436,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2270,Z6424,Z2270,Z2270⟩,⟨Z2893,Z7165,Z2893,Z2893⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z4759 u8 8) u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1627 u16 16),Z5737,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2409 109),Z6616,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3043,Z7515,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 Z3272 64),Z7808,(R u65 Z126 65)⟩,⟨Z1193,(R (R Z4900 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u98 Z1962 98),Z6056,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u84 Z2663 84),Z6851,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u1 Z414 1),Z3527,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1360,(R (R Z4996 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2185,Z6220,Z2185,Z2185⟩,⟨Z2817,Z7039,Z2817,Z2817⟩⟩,⟨⟨Z724,Z3808,Z724,Z724⟩,⟨(R u93 Z1495 93),Z5522,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2302 45),Z6464,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2967,Z7265,Z2967,Z2967⟩⟩,⟨⟨(R u84 Z1034 84),(R (R Z4802 u8 8) u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5786,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R Z2482 u128 128),Z6658,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3060,Z7547,Z3060,Z3060⟩⟩⟩,⟨⟨⟨Z194,Z3318,Z194,Z194⟩,⟨(R u84 Z1228 84),(R (R Z4924 u12 12) u76 76),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u39 Z1998 39),Z6092,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2705,Z6875,Z2705,Z2705⟩⟩,⟨⟨Z491,Z3585,Z491,Z491⟩,⟨Z1395,(R (R Z5022 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2221,Z6276,Z2221,Z2221⟩,⟨(R u64 Z2845 64),Z7087,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z3866,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1529 93),Z5605,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2326 109),Z6504,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2991,Z7323,Z2991,Z2991⟩⟩,⟨⟨Z1096,(R (R Z4824 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1824,Z5868,Z1824,Z1824⟩,⟨(R u49 Z2524 49),Z6696,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3086,Z7652,Z3086,Z3086⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3094,Z7657,(R u1 Z5 1)⟩,⟨Z1111,(R (R Z4829 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1835,Z5931,Z1835,Z1835⟩,⟨(R u113 Z2549 113),Z6717,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3333,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1236,(R (R Z4930 u12 12) u76 76),Z1236,Z1236⟩,⟨(R u39 Z2031 39),Z6107,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2720 113),Z6894,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3594,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1403,(R (R Z5028 u12 12) u76 76),Z1403,Z1403⟩,⟨Z2229,Z6286,Z2229,Z2229⟩,⟨Z2850,Z7092,Z2850,Z2850⟩⟩,⟨⟨Z883,Z3880,Z883,Z883⟩,⟨(R u93 Z1534 93),Z5650,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2332 45),Z6516,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2997,Z7370,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 Z3170 64),Z7706,(R u1 Z43 1)⟩,⟨Z1143,(R (R Z4856 u8 8) u72 72),Z1143,Z1143⟩,⟨(R u98 Z1858 98),Z5986,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u49 Z2587 49),Z6759,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z283,Z3420,Z283,Z283⟩,⟨(R Z1304 u81 81),(R (R Z4965 u12 12) u76 76),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2083,Z6142,Z2083,Z2083⟩,⟨Z2769,Z6953,Z2769,Z2769⟩⟩,⟨⟨(R Z559 u76 76),Z3691,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R Z5055 u12 12) u76 76),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨Z2245,Z6390,Z2245,Z2245⟩,⟨Z2873,Z7143,Z2873,Z2873⟩⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R (R (R Z4745 u8 8) u12 12) u72 72) u76 76),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u93 Z1582 93),Z5705,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2365 109),Z6590,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3029,Z7501,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3259 u128 128),Z7784,(R u1 Z99 1)⟩,⟨Z1169,(R (R Z4875 u8 8) u72 72),Z1169,Z1169⟩,⟨Z1940,Z6022,Z1940,Z1940⟩,⟨Z2628,Z6824,Z2628,Z2628⟩⟩,⟨⟨(R Z321 u8 8),Z3488,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1345,(R (R Z4984 u12 12) u76 76),Z1345,Z1345⟩,⟨(R u98 Z2170 98),Z6192,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2785,Z7002,Z2785,Z2785⟩⟩,⟨⟨(R Z693 u16 16),Z3758,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1484 93),Z5462,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2279,Z6434,Z2279,Z2279⟩,⟨(R u113 Z2933 113),Z7209,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z4767 u8 8) u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1654 u128 128),Z5747,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 Z2424 109),Z6630,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3049,Z7533,Z3049,Z3049⟩⟩⟩,⟨⟨⟨Z139,(R u64 Z3277 64),Z7824,Z139⟩,⟨Z1199,(R (R Z4906 u12 12) u76 76),Z1199,Z1199⟩,⟨(R u98 Z1969 98),Z6070,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2668,Z6857,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z441 65),Z3542,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,(R (R Z5002 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2199,Z6244,Z2199,Z2199⟩,⟨Z2831,Z7054,Z2831,Z2831⟩⟩,⟨⟨(R u80 Z756 80),Z3829,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1501 29),Z5530,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2315 109),Z6474,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2976,Z7273,Z2976,Z2976⟩⟩,⟨⟨(R u84 Z1039 84),(R (R Z4809 u8 8) u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u39 Z1770 39),Z5850,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2496 49),Z6668,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u64 Z3065 64),Z7559,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3101 u128 128),Z7667,(R u65 Z20 65)⟩,⟨Z1117,(R (R Z4836 u8 8) u72 72),Z1117,Z1117⟩,⟨(R u98 Z1845 98),Z5956,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2553 113),Z6724,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3353,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1245 84),(R (R Z4936 u12 12) u76 76),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u39 Z2038 39),Z6115,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2749,Z6903,Z2749,Z2749⟩⟩,⟨⟨Z512,Z3614,Z512,Z512⟩,⟨Z1409,(R (R Z5040 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2233,Z6356,Z2233,Z2233⟩,⟨(R u64 Z2854 64),Z7105,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z3889,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1553,Z5669,Z1553,Z1553⟩,⟨(R u45 Z2337 45),Z6526,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3006,Z7377,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3202,Z7725,(R u98 (R u65 Z65 65) 98)⟩,⟨Z1147,(R (R Z4861 u8 8) u72 72),Z1147,Z1147⟩,⟨Z1862,Z5998,Z1862,Z1862⟩,⟨(R u49 Z2591 49),Z6774,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3430,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1315,(R (R Z4969 u12 12) u76 76),Z1315,Z1315⟩,⟨(R u109 Z2116 109),Z6150,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2773,Z6962,Z2773,Z2773⟩⟩,⟨⟨(R Z563 u76 76),Z3719,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1443,Z5216,Z1443,Z1443⟩,⟨Z2254,Z6406,Z2254,Z2254⟩,⟨Z2882,Z7148,Z2882,Z2882⟩⟩,⟨⟨(R u84 Z970 84),(R (R (R (R Z4749 u8 8) u12 12) u72 72) u76 76),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1592 93),Z5713,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2386 45),Z6602,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3033,Z7506,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u64 Z3265 64),Z7797,(R u1 Z103 1)⟩,⟨Z1180,(R (R Z4890 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u98 Z1951 98),Z6036,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R Z2651 u20 20),Z6831,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3495,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1353,(R (R Z4988 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2175,Z6204,Z2175,Z2175⟩,⟨Z2796,Z7016,Z2796,Z2796⟩⟩,⟨⟨(R u80 Z708 80),Z3767,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1488 93),Z5479,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2290 u76 76),Z6442,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2946,Z7236,Z2946,Z2946⟩⟩,⟨⟨(R u84 Z1027 84),(R (R Z4780 u8 8) u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u98 Z1752 98),Z5751,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2466,Z6638,Z2466,Z2466⟩,⟨(R u64 Z3053 64),Z7539,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R u64 Z3281 64),Z7835,(R (R Z164 u8 8) u20 20)⟩,⟨Z1205,(R (R Z4912 u12 12) u76 76),Z1205,Z1205⟩,⟨(R u39 Z1983 39),Z6078,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u84 Z2672 84),Z6863,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z455,Z3550,Z455,Z455⟩,⟨Z1383,(R (R Z5008 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2212,Z6258,Z2212,Z2212⟩,⟨(R Z2837 u103 103),Z7060,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z768,Z3849,Z768,Z768⟩,⟨(R u29 Z1506 29),Z5548,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2319 109),Z6482,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2984,Z7307,Z2984,Z2984⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4814 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1812 u97 97) u103 103),Z5856,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2508 113),Z6680,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 Z3069 64),Z7607,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u45 (R u29 Z3115 29) 45),Z7678,(R u65 Z28 65)⟩,⟨Z1125,(R (R Z4840 u8 8) u72 72),Z1125,Z1125⟩,⟨Z1849,Z5964,Z1849,Z1849⟩,⟨(R u113 Z2557 113),Z6743,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z255,Z3366,Z255,Z255⟩,⟨(R u29 Z1266 29),(R (R Z4955 u12 12) u76 76),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2068,Z6122,Z2068,Z2068⟩,⟨Z2756,Z6919,Z2756,Z2756⟩⟩,⟨⟨Z531,Z3642,Z531,Z531⟩,⟨Z1413,(R (R Z5045 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2237,Z6370,Z2237,Z2237⟩,⟨(R u64 Z2858 64),Z7120,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u84 Z923 84),(R (R (R (R Z4736 u8 8) u12 12) u72 72) u76 76),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1564 29),Z5694,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2357 109),Z6574,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3020,Z7390,Z3020,Z3020⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3208 u128 128),Z7772,(R u65 Z69 65)⟩,⟨Z1154,(R (R Z4865 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6006,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2605 113),Z6801,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z298,Z3455,Z298,Z298⟩,⟨Z1323,(R (R Z4975 u12 12) u76 76),Z1323,Z1323⟩,⟨(R Z2133 u97 97),Z6158,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2777,Z6973,Z2777,Z2777⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3729,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1450 84),Z5419,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2267 u12 12),Z6418,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R Z2890 u128 128),Z7153,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z988 u81 81),(R (R Z4755 u8 8) u72 72),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1606,Z5724,Z1606,Z1606⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6610,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3038,Z7510,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u64 Z3269 64),Z7803,(R u65 Z117 65)⟩,⟨Z1187,(R (R Z4897 u8 8) u72 72),Z1187,Z1187⟩,⟨(R u98 Z1957 98),Z6050,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2659,Z6848,Z2659,Z2659⟩⟩,⟨⟨(R Z352 u103 103),Z3503,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1357,(R (R Z4992 u12 12) u76 76),Z1357,Z1357⟩,⟨(R u98 Z2179 98),Z6214,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u39 Z2807 39),Z7024,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u80 Z712 80),Z3797,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1492 93),Z5505,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2294 u76 76),Z6458,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2962,Z7259,Z2962,Z2962⟩⟩,⟨⟨(R u84 Z1031 84),(R (R Z4799 u8 8) u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u98 Z1756 98),Z5780,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u80 Z2474 80),Z6648,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u64 Z3057 64),Z7543,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),(R u64 Z3285 64),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z4920 u12 12) u76 76),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u39 Z1990 39),Z6086,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2681,Z6871,Z2681,Z2681⟩⟩,⟨⟨Z478,Z3578,Z478,Z478⟩,⟨Z1392,(R (R Z5015 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2218,Z6270,Z2218,Z2218⟩,⟨Z2841,Z7083,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z813 80),Z3856,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1510 29),Z5585,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2323 109),Z6498,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2988,Z7312,Z2988,Z2988⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4820 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5865,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6684,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3080,Z7634,Z3080,Z3080⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u109 (R u93 Z3150 93) 109),Z7700,(R u1 Z37 1)⟩,⟨Z1135,(R (R Z4850 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1854,Z5978,Z1854,Z1854⟩,⟨(R u49 Z2577 49),Z6755,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3385,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1287 93),(R (R Z4960 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6134,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2762,Z6948,Z2762,Z2762⟩⟩,⟨⟨(R Z537 u12 12),Z3675,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1426,(R (R Z5051 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2241,Z6378,Z2241,Z2241⟩,⟨Z2867,Z7126,Z2867,Z2867⟩⟩,⟨⟨Z953,(R (R (R (R Z4740 u8 8) u12 12) u72 72) u76 76),Z953,Z953⟩,⟨(R u29 Z1568 29),Z5699,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2361 109),Z6582,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3024,Z7493,Z3024,Z3024⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3237,Z7777,(R u1 Z89 1)⟩,⟨Z1161,(R (R Z4871 u8 8) u72 72),Z1161,Z1161⟩,⟨(R (R Z1920 u97 97) u103 103),Z6014,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2615 113),Z6820,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3463,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1335,(R (R Z4979 u12 12) u76 76),Z1335,Z1335⟩,⟨(R Z2158 u34 34),Z6182,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2781,Z6977,Z2781,Z2781⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3735,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1462 u76 76),Z5438,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2271,Z6426,Z2271,Z2271⟩,⟨(R u49 Z2895 49),Z7202,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4761 u8 8) u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u80 Z1638 80),Z5743,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2411 109),Z6618,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3044,Z7516,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 Z3273 64),Z7809,(R u65 Z127 65)⟩,⟨Z1195,(R (R Z4901 u8 8) u72 72),Z1195,Z1195⟩,⟨(R u98 Z1963 98),Z6058,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u84 Z2664 84),Z6852,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u1 Z415 1),Z3528,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1362,(R (R Z4998 u12 12) u76 76),Z1362,Z1362⟩,⟨Z2189,Z6224,Z2189,Z2189⟩,⟨Z2818,Z7041,Z2818,Z2818⟩⟩,⟨⟨(R Z747 u16 16),Z3811,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1496 93),Z5526,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2306 45),Z6466,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2968,Z7266,Z2968,Z2968⟩⟩,⟨⟨(R u84 Z1035 84),(R (R Z4803 u8 8) u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5787,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 Z2490 49),Z6660,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3061,Z7548,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3319,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1229,(R (R Z4925 u12 12) u76 76),Z1229,Z1229⟩,⟨(R u39 Z1999 39),Z6094,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2708 113),Z6876,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z502,Z3586,Z502,Z502⟩,⟨Z1396,(R (R Z5023 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2222,Z6278,Z2222,Z2222⟩,⟨Z2846,Z7088,Z2846,Z2846⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z3868,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1530 93),Z5606,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2328 109),Z6508,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2993,Z7350,Z2993,Z2993⟩⟩,⟨⟨Z1101,(R (R Z4825 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1825,Z5869,Z1825,Z1825⟩,⟨(R u49 Z2526 49),Z6702,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3087,Z7653,Z3087,Z3087⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3098,Z7660,(R u1 Z8 1)⟩,⟨Z1112,(R (R Z4831 u8 8) u72 72),Z1112,Z1112⟩,⟨Z1836,Z5935,Z1836,Z1836⟩,⟨(R u113 Z2550 113),Z6718,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3335,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1238 84),(R (R Z4933 u12 12) u76 76),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u39 Z2032 39),Z6108,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2731,Z6895,Z2731,Z2731⟩⟩,⟨⟨(R Z509 u76 76),Z3595,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1406,(R (R Z5036 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2230,Z6288,Z2230,Z2230⟩,⟨(R u64 Z2851 64),Z7093,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z3881,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u93 Z1535 93),Z5651,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2333 45),Z6518,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z2998,Z7372,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 Z3171 64),Z7708,(R u65 Z62 65)⟩,⟨Z1144,(R (R Z4857 u8 8) u72 72),Z1144,Z1144⟩,⟨(R u98 Z1859 98),Z5988,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u49 Z2588 49),Z6762,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z291,Z3422,Z291,Z291⟩,⟨Z1307,(R (R Z4966 u12 12) u76 76),Z1307,Z1307⟩,⟨(R u45 Z2084 45),Z6144,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2770,Z6954,Z2770,Z2770⟩⟩,⟨⟨(R Z560 u76 76),Z3708,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z5056 u12 12) u76 76),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨Z2247,Z6394,Z2247,Z2247⟩,⟨Z2876,Z7145,Z2876,Z2876⟩⟩,⟨⟨(R u84 Z967 84),(R (R (R (R Z4746 u8 8) u12 12) u72 72) u76 76),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1583 93),Z5706,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2383 45),Z6592,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3030,Z7503,Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3260 u128 128),Z7785,(R u1 Z100 1)⟩,⟨Z1172,(R (R Z4886 u8 8) u72 72),Z1172,Z1172⟩,⟨(R Z1946 u34 34),Z6024,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2639,Z6825,Z2639,Z2639⟩⟩,⟨⟨Z340,Z3489,Z340,Z340⟩,⟨Z1347,(R (R Z4985 u12 12) u76 76),Z1347,Z1347⟩,⟨(R u98 Z2171 98),Z6198,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2786,Z7003,Z2786,Z2786⟩⟩,⟨⟨(R Z694 u16 16),Z3759,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1485 93),Z5464,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2280,Z6436,Z2280,Z2280⟩,⟨(R u113 Z2934 113),Z7230,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z4773 u8 8) u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u98 Z1749 98),Z5748,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2435,Z6632,Z2435,Z2435⟩,⟨Z3050,Z7534,Z3050,Z3050⟩⟩⟩,⟨⟨⟨Z141,(R u64 Z3278 64),Z7825,Z141⟩,⟨Z1200,(R (R Z4907 u12 12) u76 76),Z1200,Z1200⟩,⟨Z1974,Z6072,Z1974,Z1974⟩,⟨(R u84 Z2669 84),Z6858,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u65 Z446 65),Z3545,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1374,(R (R Z5003 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2204,Z6246,Z2204,Z2204⟩,⟨(R Z2834 u103 103),Z7055,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u80 Z757 80),Z3830,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1502 29),Z5531,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2316 109),Z6476,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2978,Z7278,Z2978,Z2978⟩⟩,⟨⟨(R u84 Z1040 84),(R (R Z4810 u8 8) u72 72),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1789 u33 33),Z5851,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6674,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3066,Z7579,Z3066,Z3066⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3102,Z7668,(R u65 Z21 65)⟩,⟨Z1119,(R (R Z4837 u8 8) u72 72),Z1119,Z1119⟩,⟨(R u98 Z1846 98),Z5958,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6725,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3355,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1251 u72 72),(R (R Z4952 u12 12) u76 76),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2041,Z6116,Z2041,Z2041⟩,⟨Z2750,Z6905,Z2750,Z2750⟩⟩,⟨⟨Z524,Z3615,Z524,Z524⟩,⟨Z1410,(R (R Z5041 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2234,Z6366,Z2234,Z2234⟩,⟨(R u64 Z2855 64),Z7113,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u84 Z920 84),Z3892,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1554 29),Z5670,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2338 45),Z6528,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3009,Z7378,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3205 u128 128),Z7769,(R u65 Z66 65)⟩,⟨Z1148,(R (R Z4862 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1864,Z6000,Z1864,Z1864⟩,⟨(R u113 Z2602 113),Z6794,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3451,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1316,(R (R Z4970 u12 12) u76 76),Z1316,Z1316⟩,⟨(R u109 Z2121 109),Z6153,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2774,Z6964,Z2774,Z2774⟩⟩,⟨⟨Z564,Z3721,Z564,Z564⟩,⟨(R u84 Z1444 84),Z5256,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2263,Z6408,Z2263,Z2263⟩,⟨Z2885,Z7149,Z2885,Z2885⟩⟩,⟨⟨(R u84 Z971 84),(R (R (R (R Z4750 u8 8) u12 12) u72 72) u76 76),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1593 93),Z5715,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6604,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3034,Z7507,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u64 Z3266 64),Z7798,(R u1 Z104 1)⟩,⟨Z1181,(R (R Z4891 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1953,Z6038,Z1953,Z1953⟩,⟨(R Z2652 u20 20),Z6833,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3498,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1354,(R (R Z4989 u12 12) u76 76),Z1354,Z1354⟩,⟨(R u98 Z2176 98),Z6208,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u39 Z2797 39),Z7017,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u80 Z709 80),Z3793,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1489 93),Z5500,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2291 u76 76),Z6444,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2953,Z7239,Z2953,Z2953⟩⟩,⟨⟨(R u84 Z1028 84),(R (R Z4781 u8 8) u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u98 Z1753 98),Z5752,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u80 Z2468 80),Z6640,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3054,Z7540,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R u64 Z3282 64),Z7844,(R (R Z165 u12 12) u20 20)⟩,⟨Z1210,(R (R Z4914 u12 12) u76 76),Z1210,Z1210⟩,⟨(R u39 Z1984 39),Z6080,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u84 Z2673 84),Z6864,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z459,Z3566,Z459,Z459⟩,⟨Z1384,(R (R Z5009 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2213,Z6260,Z2213,Z2213⟩,⟨(R Z2838 u103 103),Z7061,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z776,Z3852,Z776,Z776⟩,⟨(R u29 Z1507 29),Z5574,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2320 109),Z6484,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2985,Z7308,Z2985,Z2985⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4815 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1813 u97 97) u103 103),Z5860,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2511 113),Z6681,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 Z3070 64),Z7613,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u45 (R u29 Z3121 29) 45),Z7680,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1127,(R (R Z4846 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1850,Z5966,Z1850,Z1850⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6746,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨Z266,Z3373,Z266,Z266⟩,⟨(R u29 Z1267 29),(R (R Z4956 u12 12) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2070,Z6124,Z2070,Z2070⟩,⟨Z2758,Z6920,Z2758,Z2758⟩⟩,⟨⟨(R Z533 u12 12),Z3647,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1414,(R (R Z5047 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2238,Z6371,Z2238,Z2238⟩,⟨Z2859,Z7121,Z2859,Z2859⟩⟩,⟨⟨(R u84 Z924 84),(R (R (R (R Z4737 u8 8) u12 12) u72 72) u76 76),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1565 29),Z5695,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2358 109),Z6576,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3021,Z7489,Z3021,Z3021⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3209,Z7773,(R u98 (R u65 Z70 65) 98)⟩,⟨Z1155,(R (R Z4866 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6008,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2612 113),Z6809,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3458,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1327,(R (R Z4976 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2136,Z6162,Z2136,Z2136⟩,⟨Z2778,Z6974,Z2778,Z2778⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3730,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1452,Z5425,Z1452,Z1452⟩,⟨(R Z2268 u12 12),Z6420,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R Z2891 u128 128),Z7154,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u84 Z1016 84),(R (R Z4757 u8 8) u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u64 Z1621 64),Z5735,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6612,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3041,Z7513,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u64 Z3270 64),Z7805,(R u65 Z118 65)⟩,⟨Z1190,(R (R Z4898 u8 8) u72 72),Z1190,Z1190⟩,⟨Z1960,Z6052,Z1960,Z1960⟩,⟨(R u84 Z2661 84),Z6849,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z406,Z3505,Z406,Z406⟩,⟨Z1358,(R (R Z4993 u12 12) u76 76),Z1358,Z1358⟩,⟨(R u98 Z2180 98),Z6216,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2809,Z7028,Z2809,Z2809⟩⟩,⟨⟨Z715,Z3799,Z715,Z715⟩,⟨(R u93 Z1493 93),Z5506,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2298 45),Z6460,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2964,Z7260,Z2964,Z2964⟩⟩,⟨⟨(R u84 Z1032 84),(R (R Z4800 u8 8) u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u98 Z1757 98),Z5782,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u80 Z2476 80),Z6654,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 Z3058 64),Z7544,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R u64 Z3286 64),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z4922 u12 12) u76 76),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u39 Z1995 39),Z6088,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u49 Z2682 49),Z6872,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z481 u12 12),Z3581,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1393,(R (R Z5017 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2219,Z6272,Z2219,Z2219⟩,⟨(R u64 Z2842 64),Z7084,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u80 Z819 80),Z3857,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1527 93),Z5592,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2324 109),Z6500,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2989,Z7313,Z2989,Z2989⟩⟩,⟨⟨(R Z1091 u81 81),(R (R Z4822 u8 8) u72 72),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1818,Z5866,Z1818,Z1818⟩,⟨Z2522,Z6692,Z2522,Z2522⟩,⟨Z3081,Z7635,Z3081,Z3081⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u109 (R u93 Z3151 93) 109),Z7701,(R u1 Z38 1)⟩,⟨Z1137,(R (R Z4852 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u98 Z1855 98),Z5980,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u49 Z2578 49),Z6756,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3405,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1292 93),(R (R Z4962 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6136,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2763,Z6950,Z2763,Z2763⟩⟩,⟨⟨Z551,Z3680,Z551,Z551⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z5052 u12 12) u76 76),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2242,Z6382,Z2242,Z2242⟩,⟨Z2869,Z7137,Z2869,Z2869⟩⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R (R (R Z4741 u8 8) u12 12) u72 72) u76 76),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u29 Z1569 29),Z5701,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2362 109),Z6584,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3025,Z7494,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3254,Z7780,(R u1 Z90 1)⟩,⟨Z1165,(R (R Z4872 u8 8) u72 72),Z1165,Z1165⟩,⟨Z1924,Z6016,Z1924,Z1924⟩,⟨(R u113 Z2616 113),Z6821,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u39 Z316 39),Z3464,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1336,(R (R Z4980 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2159,Z6184,Z2159,Z2159⟩,⟨Z2782,Z6979,Z2782,Z2782⟩⟩,⟨⟨Z671,Z3739,Z671,Z671⟩,⟨(R u29 Z1473 29),Z5441,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2273,Z6428,Z2273,Z2273⟩,⟨(R u113 Z2921 113),Z7203,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z1020 84),(R (R Z4764 u8 8) u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u80 Z1640 80),Z5744,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2412 109),Z6620,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3046,Z7517,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 Z3274 64),Z7810,(R u65 Z128 65)⟩,⟨Z1196,(R (R Z4902 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1966,Z6060,Z1966,Z1966⟩,⟨Z2665,Z6853,Z2665,Z2665⟩⟩,⟨⟨Z429,Z3531,Z429,Z429⟩,⟨Z1365,(R (R Z4999 u12 12) u76 76),Z1365,Z1365⟩,⟨Z2191,Z6228,Z2191,Z2191⟩,⟨Z2820,Z7045,Z2820,Z2820⟩⟩,⟨⟨(R Z748 u16 16),Z3813,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1497 93),Z5527,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2312 45),Z6468,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2970,Z7267,Z2970,Z2970⟩⟩,⟨⟨(R u84 Z1036 84),(R (R Z4804 u8 8) u72 72),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5799,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u49 Z2491 49),Z6662,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3062,Z7552,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3320,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1231,(R (R Z4926 u12 12) u76 76),Z1231,Z1231⟩,⟨(R u39 Z2001 39),Z6096,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u113 Z2713 113),Z6885,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z504,Z3589,Z504,Z504⟩,⟨Z1400,(R (R Z5025 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2223,Z6280,Z2223,Z2223⟩,⟨Z2847,Z7089,Z2847,Z2847⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z3874,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1531 93),Z5607,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2329,Z6510,Z2329,Z2329⟩,⟨Z2994,Z7362,Z2994,Z2994⟩⟩,⟨⟨Z1106,(R (R Z4826 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1826,Z5870,Z1826,Z1826⟩,⟨(R u49 Z2527 49),Z6704,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3088,Z7654,Z3088,Z3088⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41564 ok41564)
