import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s26422 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918828892922937388) (lf 57349) (lf 57349)) (node (lf 131403519221927) (lf 7527172394363048755240) (lf 131403519221927) (lf 131403519221927)) (node (lf 16309199059) (lf 137999849668628) (lf 16309199059) (lf 16309199059)) (node (lf 7986913337) (lf 7674728330355460833316) (lf 7986913337) (lf 7986913337))) (node (node (lf 42333143965709) (lf 138551552344142) (lf 42333143965709) (lf 42333143965709)) (node (lf 135252212596902) (lf 8264961095818015064110) (lf 135252212596902) (lf 135252212596902)) (node (lf 14832804045) (lf 134152231018612) (lf 14832804045) (lf 14832804045)) (lf 3211529)) (node (node (lf 12684861581) (lf 123151745400848) (lf 12684861581) (lf 12684861581)) (node (lf 4228243487) (lf 1144014369366868022) (lf 4228243487) (lf 4228243487)) (node (lf 15369543845) (lf 76969572139016) (lf 15369543845) (lf 15369543845)) (lf 3506491)) (node (node (lf 57727112241189) (lf 9372080982320913285148) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035269) (lf 1008923971792142422) (lf 128107132035269) (lf 128107132035269)) (node (lf 140203773485231) (lf 936825693676175372) (lf 140203773485231) (lf 140203773485231)) (lf 3359103))) (node (node (node (lf 1597587) (lf 1008901984982138926) (lf 1597587) (lf 1597587)) (node (lf 97318457409704) (lf 1008898681950814248) (lf 97318457409704) (lf 97318457409704)) (node (lf 12618104422856248672326) (lf 11812429846) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389566573) (lf 1062940778772758566) (lf 8389566573) (lf 8389566573))) (node (node (lf 25840603766799) (lf 85767141687312) (lf 25840603766799) (lf 25840603766799)) (node (lf 516147) (lf 8265096203806836424750) (lf 516147) (lf 516147)) (node (lf 17114587351) (lf 138004682096696) (lf 17114587351) (lf 17114587351)) (lf 3277077)) (node (node (lf 123158188507292) (lf 6346391615862070296604) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953559217) (lf 8265105220901695832128) (lf 12953559217) (lf 12953559217)) (node (lf 16040911015) (lf 91263223513096) (lf 16040911015) (lf 16040911015)) (lf 3260743)) (node (node (lf 127555161366694) (lf 810734801861902366) (lf 127555161366694) (lf 127555161366694)) (node (lf 121510062301381) (lf 16844505096) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584161873) (lf 7674584203072756809742) (lf 7584161873) (lf 7584161873)) (lf 10939662352))) (node (node (node (lf 1105927) (lf 1144021519950659638) (lf 1105927) (lf 1105927)) (node (lf 31339638464533) (lf 8264952087519248678956) (lf 31339638464533) (lf 31339638464533)) (node (lf 761931) (lf 1062939682415673380) (lf 761931) (lf 761931)) (node (lf 1148555359906676926) (lf 1071984266475061352) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 44531361898509) (lf 918828887084204048) (lf 44531361898509) (lf 44531361898509)) (node (lf 2056371) (lf 9298023803242437673012) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 1130517868967493702) (lf 1990885) (lf 1990885)) (lf 3195173)) (node (node (lf 99517145063557) (lf 8264925057125391384604) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412634141899923931268) (lf 1144024264971239496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040960235) (lf 936856480001851400) (lf 16040960235) (lf 16040960235)) (lf 3391835)) (node (node (lf 11068316684945203691532) (lf 1008893184392675358) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 61028197556295) (lf 138004547862536) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104664576213) (lf 936838887815544852) (lf 139104664576213) (lf 139104664576213)) (lf 783715955963707422))) (node (node (node (lf 9740061023700435124228) (lf 963880284506996808) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31339772796967) (lf 1008900880974069804) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056395) (lf 11811618843) (lf 2056395) (lf 2056395)) (node (lf 8389533761) (lf 9076734940747651481668) (lf 8389533761) (lf 8389533761))) (node (node (lf 47832447049751) (lf 963875879145439248) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559213) (lf 8265006136212335362102) (lf 12953559213) (lf 12953559213)) (node (lf 7047258181) (lf 1071984265065775208) (lf 7047258181) (lf 7047258181)) (lf 3506477)) (node (node (lf 88859811120685952352403462) (lf 8265060165114212745244) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 1135019264605814860) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307497500845) (lf 6124958620587021942796) (lf 130307497500845) (lf 130307497500845)) (lf 3342697)) (node (node (lf 8707709976289488486564) (lf 9371720700947792756776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843434513) (lf 1044920335097200652) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826975260727) (lf 1044943972181000214) (lf 69826975260727) (lf 69826975260727)) (lf 878307491728326696)))) (node (node (node (node (lf 1106053) (lf 1008900880973791267) (lf 1106053) (lf 1106053)) (node (lf 131403384971431) (lf 8265042157312772997160) (lf 131403384971431) (lf 131403384971431)) (node (lf 46734814781461) (lf 16844783636) (lf 46734814781461) (lf 46734814781461)) (node (lf 958569) (lf 8781587017975575740452) (lf 958569) (lf 958569))) (node (node (lf 81000834017446539126980612) (lf 123158389456992) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339772813353) (lf 8265006131814288850990) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980353181) (lf 107762541953080) (lf 16980353181) (lf 16980353181)) (lf 3358987)) (node (node (lf 10551960982613777399830) (lf 1008922871206674448) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575599) (lf 900825486107148352) (lf 12953575599) (lf 12953575599)) (node (lf 7047274535) (lf 78069083783176) (lf 7047274535) (lf 7047274535)) (lf 3473729)) (node (node (lf 31338833158153) (lf 8264898036627138740254) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302231115) (lf 1144031961552912470) (lf 5302231115) (lf 5302231115)) (node (lf 131407344877742) (lf 1098955282677432332) (lf 131407344877742) (lf 131407344877742)) (lf 89620801110032))) (node (node (node (lf 1409359877) (lf 1008905279020367907) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 9298113868637915480104) (lf 1466419) (lf 1466419)) (node (lf 16577650887) (lf 138001997414422) (lf 16577650887) (lf 16577650887)) (node (lf 1139548161054703836) (lf 7674737338654227218470) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 43433863667727) (lf 918821190502694928) (lf 43433863667727) (lf 43433863667727)) (node (lf 94905178124558540946620442) (lf 1008901981559586862) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1585320401457348688) (lf 891820488761327684) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391773)) (node (node (lf 1351843) (lf 8264852999531353325596) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 1008911877164236864) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 1062940778772611080) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457357)) (node (node (lf 90068884478223274941366282) (lf 7896071241543333707806) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306960629957) (lf 11812429832) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577896691) (lf 8707610878401625505806) (lf 16577896691) (lf 16577896691)) (lf 756694358065217564))) (node (node (node (lf 4764803079) (lf 105564055650368) (lf 4764803079) (lf 4764803079)) (node (lf 93089501971846011145191444) (lf 819749697698054188) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1007711) (lf 91269867438118) (lf 1007711) (lf 1007711)) (node (lf 8523849825) (lf 936857579513495608) (lf 8523849825) (lf 8523849825))) (node (node (lf 1225023080250851340) (lf 1135001672419213328) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9224227824150015983770) (lf 8265060178308352278580) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990887) (lf 1130533262130511942) (lf 1990887) (lf 1990887)) (lf 3162407)) (node (node (lf 125905692565637) (lf 810733702350274588) (lf 125905692565637) (lf 125905692565637)) (node (lf 47834058006599) (lf 9298167929425630068808) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941613) (lf 936857579513495560) (lf 1941613) (lf 1941613)) (lf 3318163)) (node (node (lf 11068532865973856010252) (lf 963857189192777758) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 61028197523471) (lf 138005219033096) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664330421) (lf 936838887815544854) (lf 139104664330421) (lf 139104664330421)) (lf 107212987547678))) (node (node (node (lf 9740205152083120300038) (lf 112155421147171) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 65424767508503) (lf 8265105209906579554348) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321749) (lf 107763951951940) (lf 6510321749) (lf 6510321749)) (node (lf 794689) (lf 8707800060372300988486) (lf 794689) (lf 794689))) (node (node (lf 1269787) (lf 918844280247222288) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 900819988549009462) (lf 12685058205) (lf 12685058205)) (node (lf 7852564549) (lf 1071986464089030764) (lf 7852564549) (lf 7852564549)) (lf 3506479)) (node (node (lf 100617059360903) (lf 85769423798300) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 1008923970718318670) (lf 57729259986953) (lf 57729259986953)) (node (lf 1067481769849749676) (lf 9076437672385918910476) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3375473)) (node (node (lf 61026049810447) (lf 7379508369780556333096) (lf 61026049810447) (lf 61026049810447)) (node (lf 62127843418129) (lf 1130534357749841932) (lf 62127843418129) (lf 62127843418129)) (node (lf 140204310323415) (lf 7674593222366639472676) (lf 140204310323415) (lf 140204310323415)) (lf 92369916117032)))) (node (node (node (node (lf 1597573) (lf 94568939651116) (lf 1597573) (lf 1597573)) (node (lf 8781505959783715651750) (lf 918826688195428392) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916741) (lf 127553751547924) (lf 14295916741) (lf 14295916741)) (node (lf 2056315) (lf 9076861023945032040484) (lf 2056315) (lf 2056315))) (node (node (lf 918820095354028164) (lf 1144037463741677664) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3825655849) (lf 9298059828740921819182) (lf 3825655849) (lf 3825655849)) (node (lf 8523620447) (lf 114359611818040) (lf 8523620447) (lf 8523620447)) (lf 3211535)) (node (node (lf 999903581552459918) (lf 1135024762163740688) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292319) (lf 7896125303430559924288) (lf 12819292319) (lf 12819292319)) (node (lf 7986798631) (lf 108856348950536) (lf 7986798631) (lf 7986798631)) (lf 3195205)) (node (node (lf 10920940896786378440740) (lf 7895981169550786134046) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 59928820162629) (lf 1144052852273938544) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584211053) (lf 9076734909961325903884) (lf 7584211053) (lf 7584211053)) (lf 98966985670672))) (node (node (node (lf 4630618117) (lf 98966986162228) (lf 4630618117) (lf 4630618117)) (node (lf 12282405043) (lf 9371954888128416448552) (lf 12282405043) (lf 12282405043)) (node (lf 1761493) (lf 138004682096662) (lf 1761493) (lf 1761493)) (node (lf 9335178535360133824700) (lf 114361021104184) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 96217938911367) (lf 1144001175226662928) (lf 96217938911367) (lf 96217938911367)) (node (lf 1548443) (lf 1144009971320356910) (lf 1548443) (lf 1548443)) (node (lf 1843409) (lf 1044942876092203076) (lf 1843409) (lf 1843409)) (lf 3522845)) (node (node (lf 1351717) (lf 8264898035527627112476) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1144019866925006912) (lf 1613893) (lf 1613893)) (node (lf 128108474212521) (lf 130853695766536) (lf 128108474212521) (lf 128108474212521)) (lf 3178833)) (node (node (lf 15772016811) (lf 900806794409476126) (lf 15772016811) (lf 15772016811)) (node (lf 8707800064226900869260) (lf 107762541953032) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577880243) (lf 1071953477867782158) (lf 16577880243) (lf 16577880243)) (lf 954870333855924252))) (node (node (node (lf 4765048839) (lf 1008913531800387648) (lf 4765048839) (lf 4765048839)) (node (lf 134702859460773) (lf 864785693971841068) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810635) (lf 1130517866820010022) (lf 1810635) (lf 1810635)) (node (lf 1040449) (lf 1108015258624950328) (lf 1040449) (lf 1040449))) (node (node (lf 1543675923) (lf 1144009971319816208) (lf 1543675923) (lf 1543675923)) (node (lf 4362575901) (lf 954862084565925940) (lf 4362575901) (lf 4362575901)) (node (lf 1925315) (lf 1130531063778312272) (lf 1925315) (lf 1925315)) (lf 3326247)) (node (node (lf 8412526037914533249156) (lf 7822284264148849655836) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768159698950) (lf 9372081006510169096264) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129722466349) (lf 1044949469739221000) (lf 62129722466349) (lf 62129722466349)) (lf 3514795)) (node (node (lf 130303739125901) (lf 9371954882630858309662) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412365) (lf 138000521592844) (lf 53331750412365) (lf 53331750412365)) (node (lf 1103514964915290292) (lf 936839987327189014) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 89620801781790))) (node (node (node (lf 80396297311661228071944203) (lf 112161125695564) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 93696104730989123407855654) (lf 9298167914032467279916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241820749) (lf 114361021718608) (lf 6241820749) (lf 6241820749)) (node (lf 3219847) (lf 9076843028238220197958) (lf 3219847) (lf 3219847))) (node (node (lf 1286299) (lf 109958679560208) (lf 1286299) (lf 1286299)) (node (lf 16980091037) (lf 100063074959414) (lf 16980091037) (lf 16980091037)) (node (lf 16443580645) (lf 1108015258624950299) (lf 16443580645) (lf 16443580645)) (lf 3473717)) (node (node (lf 6715398561535624495238) (lf 8265105201110486532124) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729796874249) (lf 1135030259721961550) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 738667308461096972) (lf 1957999) (lf 1957999)) (lf 3252619)) (node (node (lf 11142328842320922066958) (lf 7379517376979811090472) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62128917192721) (lf 96767426281486) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144050111280365782) (lf 936845490522816548) (lf 1144050111280365782) (lf 1144050111280365782)) (lf 92366493253667)))) (node (node (node (node (lf 1597575) (lf 1144008874291871788) (lf 1597575) (lf 1597575)) (node (lf 106114751783085) (lf 918826690477129768) (lf 106114751783085) (lf 106114751783085)) (node (lf 16443416773) (lf 138004682096660) (lf 16443416773) (lf 16443416773)) (node (lf 2089211) (lf 1098975077242667046) (lf 2089211) (lf 2089211))) (node (node (lf 918828892453707908) (lf 139651063988336) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4362543145) (lf 963865983540903982) (lf 4362543145) (lf 4362543145)) (node (lf 8523604047) (lf 138004279394360) (lf 8523604047) (lf 8523604047)) (lf 3457297)) (node (node (lf 1843359) (lf 1144037459110920208) (lf 1843359) (lf 1843359)) (node (lf 17114325151) (lf 1008911876090347584) (lf 17114325151) (lf 17114325151)) (node (lf 15638257863) (lf 936838887815544840) (lf 15638257863) (lf 15638257863)) (lf 3342661)) (node (node (lf 128104984289445) (lf 8264925058224903012382) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344827939109294114947084) (lf 137998104625160) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211025) (lf 891790796242731022) (lf 7584211025) (lf 7584211025)) (lf 112163272884240))) (node (node (node (lf 11074117765) (lf 1008906383028650038) (lf 11074117765) (lf 11074117765)) (node (lf 8929043885775664726162) (lf 8264925065921484406828) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1843413) (lf 96768030367780) (lf 1843413) (lf 1843413)) (node (lf 140204310388959) (lf 134152230699064) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 95668115988618) (lf 954855485616750608) (lf 95668115988618) (lf 95668115988618)) (node (lf 1564827) (lf 7527136372163099492404) (lf 1564827) (lf 1564827)) (node (lf 843811) (lf 1130534361507938372) (lf 843811) (lf 843811)) (lf 3473695)) (node (node (lf 88255274414891845003001860) (lf 8264916049926136627228) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111747322053) (lf 954873077803106376) (lf 117111747322053) (lf 117111747322053)) (node (lf 1049465172316979368) (lf 114354578456584) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3539285)) (node (node (lf 59926403964965) (lf 7896125284738862252062) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028331806795) (lf 138002668584968) (lf 61028331806795) (lf 61028331806795)) (node (lf 8389566549) (lf 1044913185855307790) (lf 8389566549) (lf 8389566549)) (lf 1134996726765027356))) (node (node (node (lf 108862792384647) (lf 1135014321366990912) (lf 108862792384647) (lf 108862792384647)) (node (lf 134152566751396) (lf 9298059827641410191404) (lf 134152566751396) (lf 134152566751396)) (node (lf 2056415) (lf 1130533259983028262) (lf 2056415) (lf 2056415)) (node (lf 1024113) (lf 9076689904751377694788) (lf 1024113) (lf 1024113))) (node (node (lf 10182836931262867980292) (lf 98963563118608) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4094009373) (lf 9371954894725486215220) (lf 4094009373) (lf 4094009373)) (node (lf 8929278100447367282850) (lf 1130537660848177232) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375405)) (node (node (lf 30239724199943) (lf 8265042150715703230492) (lf 30239724199943) (lf 30239724199943)) (node (lf 8486466154191170060422) (lf 954875278705459276) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127639757) (lf 1099005860212703240) (lf 139104127639757) (lf 139104127639757)) (lf 3342691)) (node (node (lf 103915728511117) (lf 7527046293573482151976) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843434569) (lf 1130511268005314572) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986896983) (lf 11811618838) (lf 7986896983) (lf 7986896983)) (lf 774711505823563816))) (node (node (node (lf 7453250302387237781643) (lf 123158389325902) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802505322663) (lf 9372080991117006307372) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305045) (lf 129754184507500) (lf 15101305045) (lf 15101305045)) (node (lf 3482023) (lf 9076861048134287851600) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 1008918473160097808) (lf 1286173) (lf 1286173)) (node (lf 4362592287) (lf 1008906379606097974) (lf 4362592287) (lf 4362592287)) (node (lf 15906676933) (lf 1130538762373087342) (lf 15906676933) (lf 15906676933)) (lf 3359035)) (node (node (lf 8486322024707295297670) (lf 9298167905236374257692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399367) (lf 963886876006727764) (lf 14027399367) (lf 14027399367)) (node (lf 69826438324303) (lf 7674593209172499939340) (lf 69826438324303) (lf 69826438324303)) (lf 3375485)) (node (node (lf 97318524510375) (lf 819747498674798632) (lf 97318524510375) (lf 97318524510375)) (node (lf 15034097868) (lf 1044920335231418382) (lf 15034097868) (lf 15034097868)) (node (lf 1144050110474928310) (lf 936838887815708708) (lf 1144050110474928310) (lf 1144050110474928310)) (lf 1144006675268616232))))) (node (node (node (node (node (lf 155653) (lf 918841537910636588) (lf 155653) (lf 155653)) (node (lf 105015240155279) (lf 900812289685913640) (lf 105015240155279) (lf 105015240155279)) (node (lf 16309215443) (lf 11812429844) (lf 16309215443) (lf 16309215443)) (node (lf 974953) (lf 7674737337554715590692) (lf 974953) (lf 974953))) (node (node (lf 42334217707533) (lf 139648916504654) (lf 42334217707533) (lf 42334217707533)) (node (lf 135252682399910) (lf 819750797209681966) (lf 135252682399910) (lf 135252682399910)) (node (lf 16980353237) (lf 138005085290612) (lf 16980353237) (lf 16980353237)) (lf 3260681)) (node (node (lf 990895282651873420) (lf 7516831760) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341871) (lf 7822320312737077985344) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 738668406630367240) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 31338833174537) (lf 6420223629252828135454) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638012101) (lf 9298167937122211463254) (lf 15638012101) (lf 15638012101)) (node (lf 140203773452463) (lf 1044912086343680012) (lf 140203773452463) (lf 140203773452463)) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 95668451278894) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105564995961004) (lf 92366493564968) (lf 105564995961004) (lf 105564995961004)) (node (lf 12618104422856248672278) (lf 16845766678) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852565098911132447113276) (lf 1071947978161717286) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 43432789811215) (lf 1008892084880637968) (lf 43432789811215) (lf 43432789811215)) (node (lf 516139) (lf 954858786031042606) (lf 516139) (lf 516139)) (node (lf 14967038111) (lf 134148203675675) (lf 14967038111) (lf 14967038111)) (lf 3162391)) (node (node (lf 303139) (lf 7526983236581629083676) (lf 303139) (lf 303139)) (node (lf 106115624304816) (lf 963875880890449984) (lf 106115624304816) (lf 106115624304816)) (node (lf 16577781959) (lf 891803990382395400) (lf 16577781959) (lf 16577781959)) (lf 3293511)) (node (node (lf 127555161366692) (lf 8264961087021922041886) (lf 127555161366692) (lf 127555161366692)) (node (lf 130306155323589) (lf 90170355646472) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312605488510992464) (lf 8560027918612425900046) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 13087146000))) (node (node (node (lf 1006706695) (lf 900827140743299136) (lf 1006706695) (lf 1006706695)) (node (lf 64325255864357) (lf 810742498443296812) (lf 64325255864357) (lf 64325255864357)) (node (lf 1007709) (lf 96768164585510) (lf 1007709) (lf 1007709)) (node (lf 9408965512754617893054) (lf 1108015262517346412) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 44531361898505) (lf 94563234840592) (lf 44531361898505) (lf 44531361898505)) (node (lf 1400987) (lf 9371810779537410097204) (lf 1400987) (lf 1400987)) (node (lf 1876163) (lf 1044943975603830854) (lf 1876163) (lf 1876163)) (lf 3227941)) (node (node (lf 125906229469349) (lf 783712104586002460) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670170696942895236) (lf 954873079682203720) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726059) (lf 1044942872669356040) (lf 15906726059) (lf 15906726059)) (lf 3440987)) (node (node (lf 11068532865973856059428) (lf 86868935426078) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 43435743043599) (lf 130852286480392) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104664576181) (lf 11811618836) (lf 139104664576181) (lf 139104664576181)) (lf 810737553727979550))) (node (node (node (lf 9740205138888510980100) (lf 109964249923656) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 31339772796951) (lf 94565516820524) (lf 31339772796951) (lf 31339772796951)) (node (lf 1663131) (lf 11812429880) (lf 1663131) (lf 1663131)) (node (lf 8389402689) (lf 9076843027138708570180) (lf 8389402689) (lf 8389402689))) (node (node (lf 10256632915856606773254) (lf 1008911876090232848) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559197) (lf 864791191529979958) (lf 12953559197) (lf 12953559197)) (node (lf 7047258149) (lf 1130534363923857512) (lf 7047258149) (lf 7047258149)) (lf 3359023)) (node (node (lf 100617059377319) (lf 918820093407363100) (lf 100617059377319) (lf 100617059377319)) (node (lf 40136939708425) (lf 1144026463994773580) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127393965) (lf 792711609138135052) (lf 139104127393965) (lf 139104127393965)) (lf 3244397)) (node (node (lf 8707709976289488486540) (lf 7379481348182792060968) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750395977) (lf 1130531059214909452) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826975031351) (lf 1108015258624950294) (lf 69826975031351) (lf 69826975031351)) (lf 918826688060915747)))) (node (node (node (node (lf 1138821) (lf 1008900885470511148) (lf 1138821) (lf 1138821)) (node (lf 131403384971407) (lf 900812291967615016) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 138001863180308) (lf 64327135043605) (lf 64327135043605)) (node (lf 958521) (lf 9002947946860493013028) (lf 958521) (lf 958521))) (node (node (lf 95118293049477) (lf 1135030262339436640) (lf 95118293049477) (lf 95118293049477)) (node (lf 3825655861) (lf 864786793483468846) (lf 3825655861) (lf 3825655861)) (node (lf 1826911) (lf 138001863180344) (lf 1826911) (lf 1826911)) (lf 3195149)) (node (node (lf 10551960982613777399822) (lf 116555749425168) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575583) (lf 9298059838636526469184) (lf 12953575583) (lf 12953575583)) (node (lf 7449927751) (lf 936826793187459080) (lf 7449927751) (lf 7449927751)) (lf 3506497)) (node (node (lf 57728185999397) (lf 756691606333358110) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772262603) (lf 1135030259722092640) (lf 15772262603) (lf 15772262603)) (node (lf 139654017663150) (lf 1107962482066391052) (lf 139654017663150) (lf 139654017663150)) (lf 107212987154448))) (node (node (node (lf 2483101701) (lf 1008905283517022260) (lf 2483101701) (lf 2483101701)) (node (lf 3691421747) (lf 8265105207707556298792) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951430) (lf 138004279394326) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1139548161054703804) (lf 8560226090190170095654) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 81605370651179753903570950) (lf 86866653331472) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1564861) (lf 9298167915131978907694) (lf 1564861) (lf 1564861)) (node (lf 1843423) (lf 1130512371275055172) (lf 1843423) (lf 1843423)) (lf 3440925)) (node (node (lf 1368227) (lf 711654510547943452) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 9298167925027583557696) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 11811618824) (lf 1908841) (lf 1908841)) (lf 3359055)) (node (node (lf 11745468587) (lf 8265006123018195828766) (lf 11745468587) (lf 11745468587)) (node (lf 130305886822541) (lf 16845766664) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662547) (lf 96766553161742) (lf 16443662547) (lf 16443662547)) (lf 810737553593761820))) (node (node (node (lf 4764852231) (lf 1008911876090232867) (lf 4764852231) (lf 4764852231)) (node (lf 93091568025198314593337380) (lf 864785691690139692) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 104576584825608356753915930) (lf 137999849816102) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523849793) (lf 1044943972181000248) (lf 8523849793) (lf 8523849793))) (node (node (lf 1225023080250851336) (lf 1144008871808172048) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1548349) (lf 918833287546896436) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 1130534361642156102) (lf 1892547) (lf 1892547)) (lf 3211559)) (node (node (lf 6641602578041397330052) (lf 8264961085922410414108) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98530627489893313900199942) (lf 9371954905720602493000) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68727060930667) (lf 1044943972181000200) (lf 68727060930667) (lf 68727060930667)) (lf 3375457)) (node (node (lf 97318390292645) (lf 9298122870339612098590) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465358) (lf 698136016963354636) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135041812513980628) (lf 96768163627030) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 954870333990141982))) (node (node (node (lf 9740205152083120300036) (lf 112163272900684) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 30239992635415) (lf 963864885774172204) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321741) (lf 138001864065092) (lf 6510321741) (lf 6510321741)) (node (lf 7584096321) (lf 9002947965552190685254) (lf 7584096321) (lf 7584096321))) (node (node (lf 237595) (lf 109956397858832) (lf 237595) (lf 237595)) (node (lf 16980091061) (lf 8265060179407863906358) (lf 16980091061) (lf 16980091061)) (node (lf 7852564517) (lf 1130534364192292972) (lf 7852564517) (lf 7852564517)) (lf 3522863)) (node (node (lf 127005875364007) (lf 8265096193911231774748) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874309) (lf 117655261069390) (lf 57729796874309) (lf 57729796874309)) (node (lf 1135037413930401964) (lf 936825693675880460) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3457393)) (node (node (lf 61026049777679) (lf 7527082322370501181480) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192777) (lf 1130537656284774412) (lf 62128917192777) (lf 62128917192777)) (node (lf 140204310323383) (lf 8560036937906308562980) (lf 140204310323383) (lf 140204310323383)) (lf 107213658636328)))) (node (node (node (node (lf 1138823) (lf 107213927350316) (lf 1138823) (lf 1138823)) (node (lf 8781505959783715651726) (lf 7822338313941447966760) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16443416787) (lf 138004279394324) (lf 16443416787) (lf 16443416787)) (node (lf 1024123) (lf 96768163774502) (lf 1024123) (lf 1024123))) (node (node (lf 918828891447050372) (lf 138549404860528) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737953542185) (lf 918829986730311726) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510338079) (lf 114357464334392) (lf 6510338079) (lf 6510338079)) (lf 3244303)) (node (node (lf 1302685) (lf 1144031961552699408) (lf 1302685) (lf 1302685)) (node (lf 17114325175) (lf 8265060184905422045248) (lf 17114325175) (lf 17114325175)) (node (lf 6912794663) (lf 747687700647411720) (lf 6912794663) (lf 6912794663)) (lf 3227973)) (node (node (lf 97318121824421) (lf 8264916051025648255006) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388872717) (lf 129752774959212) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856946257) (lf 9076861010750892507148) (lf 62129856946257) (lf 62129856946257)) (lf 105564055535632))) (node (node (node (lf 2483200005) (lf 1144013272338382900) (lf 2483200005) (lf 2483200005)) (node (lf 12148170899) (lf 1134999473396514856) (lf 12148170899) (lf 12148170899)) (node (lf 1843415) (lf 138005084798998) (lf 1843415) (lf 1843415)) (node (lf 2089087) (lf 127555160834104) (lf 2089087) (lf 2089087))) (node (node (lf 783713206178758790) (lf 900812289282998288) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056381) (lf 8264961099116549947444) (lf 2056381) (lf 2056381)) (node (lf 843877) (lf 1130531062973005892) (lf 843877) (lf 843877)) (lf 3359007)) (node (node (lf 29140078370853) (lf 756690506821730332) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926090784102505085681668) (lf 9372081002112122585152) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108541542600) (lf 134152230699016) (lf 128108541542600) (lf 128108541542600)) (lf 3211601)) (node (node (lf 8633859947400709554314) (lf 9298059819944828796958) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898132620) (lf 138001863180296) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224480056519836713138) (lf 1098975075632054286) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1008913529384468508))) (node (node (node (lf 11208351879) (lf 105564055928896) (lf 11208351879) (lf 11208351879)) (node (lf 103366241173668) (lf 7527172396562072010796) (lf 103366241173668) (lf 103366241173668)) (node (lf 2056413) (lf 1044926383417786406) (lf 2056413) (lf 2056413)) (node (lf 8523751521) (lf 7674737355146901635140) (lf 8523751521) (lf 8523751521))) (node (node (lf 29139004465171) (lf 864790088797028368) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094074925) (lf 963869283820683316) (lf 4094074925) (lf 4094074925)) (node (lf 1925283) (lf 1062963871671484496) (lf 1925283) (lf 1925283)) (lf 3375401)) (node (node (lf 8412526040113556504708) (lf 7896071240443822080028) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575462789314) (lf 1008918473160114252) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 68726792429613) (lf 1062963868517138440) (lf 68726792429613) (lf 68726792429613)) (lf 3162467)) (node (node (lf 103915728511141) (lf 1134993975838375966) (lf 103915728511141) (lf 103915728511141)) (node (lf 62127843434573) (lf 76969572261900) (lf 62127843434573) (lf 62127843434573)) (node (lf 1135041811574325428) (lf 1044926379994693654) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 107212987826206))) (node (node (node (lf 9597722763) (lf 112163273179212) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855638) (lf 9371954890327439704108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820701) (lf 138002669371472) (lf 6241820701) (lf 6241820701)) (node (lf 3227907) (lf 9076861042636729712710) (lf 3227907) (lf 3227907))) (node (node (lf 1302683) (lf 1135017065582231568) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 8265096208204882935862) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 1108015261108060268) (lf 15638241477) (lf 15638241477)) (lf 3359031)) (node (node (lf 8486322024707362447522) (lf 963856089681149980) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 114912455614661) (lf 1144037459110920270) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826572574799) (lf 7674584201973245181964) (lf 69826572574799) (lf 69826572574799)) (lf 3449251)) (node (node (lf 11142328850567594852366) (lf 7527091329569755938856) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 101553901283135817486237712) (lf 96766553710606) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1144050111280365750) (lf 1044931881579905060) (lf 1144050111280365750) (lf 1144050111280365750)) (lf 92369916395560)))) (node (node (node (node (lf 1204363) (lf 1144021519279570988) (lf 1204363) (lf 1204363)) (node (lf 106114751783081) (lf 9298077839840896450600) (lf 106114751783081) (lf 106114751783081)) (node (lf 1098999269653364932) (lf 138005084798996) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056435) (lf 1107982276497424422) (lf 2056435) (lf 2056435))) (node (node (lf 1171471) (lf 1144052854756982908) (lf 1171471) (lf 1171471)) (node (lf 499763) (lf 1008901980485697582) (lf 499763) (lf 499763)) (node (lf 6375989279) (lf 129752774836280) (lf 6375989279) (lf 6375989279)) (lf 3490065)) (node (node (lf 1581213) (lf 138546787516432) (lf 1581213) (lf 1581213)) (node (lf 1581121) (lf 105560633098304) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 1044925280483049480) (lf 15638257831) (lf 15638257831)) (lf 3162439)) (node (node (lf 96768366002340) (lf 783713204097630238) (lf 96768366002340) (lf 96768366002340)) (node (lf 114912724082885) (lf 85221680726024) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194665) (lf 6125057700878335901710) (lf 7584194665) (lf 7584194665)) (lf 13086867472))) (node (node (node (lf 13221601413) (lf 1008913531129298998) (lf 13221601413) (lf 13221601413)) (node (lf 1482805) (lf 783720900679024684) (lf 1482805) (lf 1482805)) (node (lf 1745097) (lf 96768030105636) (lf 1745097) (lf 1745097)) (node (lf 1148555360443678942) (lf 135251742343224) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 95668115988614) (lf 1008898681950502928) (lf 95668115988614) (lf 95668115988614)) (node (lf 2056383) (lf 864790089736650804) (lf 2056383) (lf 2056383)) (node (lf 106994141370981130044981282) (lf 1130537660042870852) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490079)) (node (node (lf 99517413531813) (lf 774704905331245084) (lf 99517413531813) (lf 99517413531813)) (node (lf 112713432342661) (lf 1008916274136858696) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108541313192) (lf 127550328602632) (lf 128108541313192) (lf 128108541313192)) (lf 3359063)) (node (node (lf 33538124849165) (lf 8265060166213724373022) (lf 33538124849165) (lf 33538124849165)) (node (lf 61028331806791) (lf 127553751547912) (lf 61028331806791) (lf 61028331806791)) (node (lf 8389566517) (lf 1098956382189060110) (lf 8389566517) (lf 8389566517)) (lf 1144021518205829148))) (node (node (node (lf 22541129293831) (lf 1144019869408149568) (lf 22541129293831) (lf 22541129293831)) (node (lf 1098981675319574692) (lf 7822338316140471222316) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1826971) (lf 1130534359494672422) (lf 1826971) (lf 1826971)) (node (lf 1024097) (lf 8560226106682844512324) (lf 1024097) (lf 1024097))) (node (node (lf 10182981059645083369476) (lf 1008906378532012048) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8389107757) (lf 1135006070466281524) (lf 8389107757) (lf 8389107757)) (node (lf 1876069) (lf 1130538760359821392) (lf 1876069) (lf 1876069)) (lf 3391789)) (node (node (lf 88858040197222780681601030) (lf 900805694897848348) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575395639430) (lf 963882477960216652) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127639725) (lf 1108013059601661960) (lf 139104127639725) (lf 139104127639725)) (lf 3178857)) (node (node (lf 130304007577741) (lf 774711500119310376) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523123217) (lf 1130512367516958732) (lf 44535523123217) (lf 44535523123217)) (node (lf 8523800663) (lf 108863462883350) (lf 8523800663) (lf 8523800663)) (lf 783718705078321192))) (node (node (node (lf 1155085) (lf 10939662414) (lf 1155085) (lf 1155085)) (node (lf 104465887019174) (lf 8264952088618760306734) (lf 104465887019174) (lf 104465887019174)) (node (lf 15101305037) (lf 138004548419692) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 9076861061328427384936) (lf 3514795) (lf 3514795))) (node (node (lf 10478020865789331144716) (lf 112157702848528) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228309039) (lf 9298167919530025418806) (lf 4228309039) (lf 4228309039)) (node (lf 15906676901) (lf 1130538762775740532) (lf 15906676901) (lf 15906676901)) (lf 3391803)) (node (node (lf 1384489) (lf 9371954881531346681884) (lf 1384489) (lf 1384489)) (node (lf 128107132035271) (lf 1008922872280514644) (lf 128107132035271) (lf 128107132035271)) (node (lf 61030076637231) (lf 96766418944012) (lf 61030076637231) (lf 61030076637231)) (lf 3391869)) (node (node (lf 131403519221931) (lf 9371765736944066543656) (lf 131403519221931) (lf 131403519221931)) (node (lf 15034097864) (lf 1130531059349127182) (lf 15034097864) (lf 15034097864)) (node (lf 9372058511608756486326) (lf 1044925280483213348) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 810742501865848876))))) (node (node (node (node (node (lf 90119) (lf 94568939372588) (lf 90119) (lf 90119)) (node (lf 131403519221903) (lf 7822320299542938452008) (lf 131403519221903) (lf 131403519221903)) (node (lf 8929188018558074372242) (lf 11812167700) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 974905) (lf 8560226089090658467876) (lf 974905) (lf 974905))) (node (node (lf 42334217805837) (lf 139651063988302) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107989974220161190) (lf 9371765740242601426990) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980353229) (lf 135251742646390) (lf 16980353229) (lf 16980353229)) (lf 3293449)) (node (node (lf 1302559) (lf 138546787237904) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 7896107289032050409536) (lf 8523341855) (lf 8523341855)) (node (lf 7449944167) (lf 747675606019325960) (lf 7449944167) (lf 7449944167)) (lf 3375425)) (node (node (lf 57728185999399) (lf 7379454321087469649950) (lf 57728185999399) (lf 57728185999399)) (node (lf 15638077641) (lf 9371954913417183887446) (lf 15638077641) (lf 15638077641)) (node (lf 139654017663206) (lf 1062926485121597452) (lf 139654017663206) (lf 139654017663206)) (lf 3473791))) (node (node (node (lf 1089541) (lf 107214061568046) (lf 1089541) (lf 1089541)) (node (lf 105564995961000) (lf 1144006672785195048) (lf 105564995961000) (lf 105564995961000)) (node (lf 14430134471) (lf 16844783638) (lf 14430134471) (lf 14430134471)) (node (lf 139104664527069) (lf 1098969576328593446) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 43433863553039) (lf 85769423388688) (lf 43433863553039) (lf 43433863553039)) (node (lf 417835) (lf 963865985285799982) (lf 417835) (lf 417835)) (node (lf 17114587295) (lf 138005084799032) (lf 17114587295) (lf 17114587295)) (lf 3277079)) (node (node (lf 319523) (lf 7822131141761518780444) (lf 319523) (lf 319523)) (node (lf 565315) (lf 9298122889031309770816) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 936839987327189000) (lf 16577781927) (lf 16577781927)) (lf 3342663)) (node (node (lf 1400875) (lf 819742001116659742) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 91269867290632) (lf 114912724033677) (lf 114912724033677)) (node (lf 1990771) (lf 792724803412082702) (lf 1990771) (lf 1990771)) (lf 138549404860432))) (node (node (node (lf 1543577607) (lf 918839888039215168) (lf 1543577607) (lf 1543577607)) (node (lf 64325255864341) (lf 9297969755648862617644) (lf 64325255864341) (lf 64325255864341)) (node (lf 778323) (lf 138000521805862) (lf 778323) (lf 778323)) (node (lf 1040509) (lf 936856480001851448) (lf 1040509) (lf 1040509))) (node (node (lf 44531361882121) (lf 1008900880973791248) (lf 44531361882121) (lf 44531361882121)) (node (lf 2056363) (lf 900818886755680308) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 1130531063107223622) (lf 1876131) (lf 1876131)) (lf 3260709)) (node (node (lf 99517413499013) (lf 7084360458003596869660) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 9298113886230101524552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943787) (lf 1098986069003108360) (lf 16040943787) (lf 16040943787)) (lf 3473755)) (node (node (lf 11068532857727317475340) (lf 1144001175227056158) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 61029271330887) (lf 138004682096648) (lf 61029271330887) (lf 61029271330887)) (node (lf 139104664461525) (lf 114354578456596) (lf 139104664461525) (lf 139104664461525)) (lf 819744752982736926))) (node (node (node (lf 79791760605864921497911300) (lf 1135017070347386952) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339772698647) (lf 8265096202707324796972) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956932425629850) (lf 11812167736) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 925793) (lf 9076861041537218084932) (lf 925793) (lf 925793))) (node (node (lf 10256777031044682629126) (lf 105560632983568) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16980123837) (lf 9371810780636921724982) (lf 16980123837) (lf 16980123837)) (node (lf 7315693637) (lf 1130537662458789992) (lf 7315693637) (lf 7315693637)) (lf 3408175)) (node (node (lf 127005338443943) (lf 963856087936253980) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874311) (lf 1008922871206674510) (lf 57729796874311) (lf 57729796874311)) (node (lf 1135037413930598604) (lf 7674485122781442850828) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3285391)) (node (node (lf 8707709974640019669132) (lf 783718699374067752) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192781) (lf 1062934733606715404) (lf 62128917192781) (lf 62128917192781)) (node (lf 140204310421719) (lf 792724804888477732) (lf 140204310421719) (lf 140204310421719)) (lf 918826693899681832)))) (node (node (node (node (lf 1204357) (lf 1008900880973979692) (lf 1204357) (lf 1204357)) (node (lf 131403384938639) (lf 9298059825442386935848) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262509879364) (lf 138001997414420) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7852597305) (lf 9076734923155465437220) (lf 7852597305) (lf 7852597305))) (node (node (lf 112711552966797) (lf 1135030264486920288) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737953558569) (lf 900815588220796974) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510338135) (lf 108862053597240) (lf 6510338135) (lf 6510338135)) (lf 3244301)) (node (node (lf 86441664369572064459407374) (lf 1008923970718318608) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114341567) (lf 9371846814931498893376) (lf 17114341567) (lf 17114341567)) (node (lf 7449927719) (lf 1044913185854963720) (lf 7449927719) (lf 7449927719)) (lf 3547567)) (node (node (lf 57727112224777) (lf 7379472335485979164702) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053954476615417994) (lf 1144037459111051360) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139654017630382) (lf 8560226075896518934540) (lf 139654017630382) (lf 139654017630382)) (lf 92369915805712))) (node (node (node (lf 4630585349) (lf 1008905279020490804) (lf 4630585349) (lf 4630585349)) (node (lf 3691405331) (lf 1008898683024703528) (lf 3691405331) (lf 3691405331)) (node (lf 15101255893) (lf 129752774836246) (lf 15101255893) (lf 15101255893)) (node (lf 1139548161054572732) (lf 8707908129171172032550) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 81605370723237347941498886) (lf 1008893184392282128) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1548467) (lf 9371954891426951331886) (lf 1548467) (lf 1548467)) (node (lf 1843421) (lf 936856485035114564) (lf 1843421) (lf 1843421)) (lf 3473693)) (node (node (lf 1400995) (lf 7527028272577902870556) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 9371954901322555981888) (lf 1663171) (lf 1663171)) (node (lf 7584161833) (lf 114361021104136) (lf 7584161833) (lf 7584161833)) (lf 3457359)) (node (node (lf 15772000427) (lf 864777997390446622) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132676) (lf 10402332680) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443662515) (lf 936845489046421518) (lf 16443662515) (lf 16443662515)) (lf 864780749122306076))) (node (node (node (lf 2617434119) (lf 1008911880586788928) (lf 2617434119) (lf 2617434119)) (node (lf 93091568025198314593337364) (lf 7896071249239915102252) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827037) (lf 1130511269750145062) (lf 1827037) (lf 1827037)) (node (lf 1040497) (lf 1044949469739221048) (lf 1040497) (lf 1040497))) (node (node (lf 1225023080250834952) (lf 1008901980485435408) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 4362575925) (lf 1008905279020580916) (lf 4362575925) (lf 4362575925)) (node (lf 1892515) (lf 1130538759688732742) (lf 1892515) (lf 1892515)) (lf 3260711)) (node (node (lf 8412526040113757855906) (lf 819740901605031964) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217785703672605851654) (lf 1135017065582559304) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727060930637) (lf 1098987168514752520) (lf 68727060930637) (lf 68727060930637)) (lf 3408225)) (node (node (lf 97318390292621) (lf 1008893185466564638) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929432590) (lf 137998104690700) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135041812513980596) (lf 91263223513110) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 1008895937332641822))) (node (node (node (lf 1138699) (lf 954875284275494988) (lf 1138699) (lf 1138699)) (node (lf 65424633258023) (lf 9298122878036193493036) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389402717) (lf 108863463579718) (lf 8389402717) (lf 8389402717)) (node (lf 3187075) (lf 9076734941847163109446) (lf 3187075) (lf 3187075))) (node (node (lf 253979) (lf 954873077803057168) (lf 253979) (lf 253979)) (node (lf 12684992669) (lf 918834387058524214) (lf 12684992669) (lf 12684992669)) (node (lf 6778560549) (lf 1099008061853302892) (lf 6778560549) (lf 6778560549)) (lf 3391797)) (node (node (lf 127005338427527) (lf 954848890426392604) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535120437257) (lf 1135024762163740750) (lf 44535120437257) (lf 44535120437257)) (node (lf 9298226494919463764140) (lf 936825693675896844) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3482023)) (node (node (lf 11142112669538808283150) (lf 7822230227550390878248) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 53331750363153) (lf 747682759824424974) (lf 53331750363153) (lf 53331750363153)) (node (lf 140204310192311) (lf 8707610890496253411364) (lf 140204310192311) (lf 140204310192311)) (lf 1008898686447255592)))) (node (node (node (node (lf 1204359) (lf 1135001675037114412) (lf 1204359) (lf 1204359)) (node (lf 8781505959233624260750) (lf 7896125290236420390952) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832804037) (lf 129752774836244) (lf 14832804037) (lf 14832804037)) (node (lf 1040507) (lf 1044931881714122790) (lf 1040507) (lf 1040507))) (node (node (lf 918828892453707914) (lf 138551552344176) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4362543157) (lf 8265060175009817395246) (lf 4362543157) (lf 4362543157)) (node (lf 6376054863) (lf 138002668585016) (lf 6376054863) (lf 6376054863)) (lf 3375377)) (node (node (lf 15100797085) (lf 123152819290128) (lf 15100797085) (lf 15100797085)) (node (lf 12819226783) (lf 918839884616663104) (lf 12819226783) (lf 12819226783)) (node (lf 16040927463) (lf 96768029392904) (lf 16040927463) (lf 16040927463)) (lf 3260741)) (node (node (lf 128104447402149) (lf 774706004842872862) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162573) (lf 138005084799003) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584211049) (lf 936826793187508238) (lf 7584211049) (lf 7584211049)) (lf 107215269134352))) (node (node (node (lf 4630683653) (lf 900827140072210486) (lf 4630683653) (lf 4630683653)) (node (lf 16308936883) (lf 1144006672785473576) (lf 16308936883) (lf 16308936883)) (node (lf 1761481) (lf 138005219033110) (lf 1761481) (lf 1761481)) (node (lf 8523800687) (lf 129754184122424) (lf 8523800687) (lf 8523800687))) (node (node (lf 86871016292486) (lf 918826688060915728) (lf 86871016292486) (lf 86871016292486)) (node (lf 1564851) (lf 819754095744565300) (lf 1564851) (lf 1564851)) (node (lf 827459) (lf 1062957274601717828) (lf 827459) (lf 827459)) (lf 3408159)) (node (node (lf 88253503491431971867082756) (lf 7527046286976412385308) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681079912863791333380) (lf 918844282663174216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108541542568) (lf 107756703383560) (lf 128108541542568) (lf 128108541542568)) (lf 3244369)) (node (node (lf 1417261) (lf 9371846796239801221150) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 138001997414408) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 1107982274886811662) (lf 2007157) (lf 2007157)) (lf 89620667564060))) (node (node (node (lf 13355835527) (lf 107215269527616) (lf 13355835527) (lf 13355835527)) (node (lf 1098981675319574692) (lf 8265042159511796252716) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810587) (lf 1130531060959739942) (lf 1810587) (lf 1810587)) (node (lf 8523751489) (lf 8560181070686570725444) (lf 8523751489) (lf 8523751489))) (node (node (lf 46731190509587) (lf 900818886352863248) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094074909) (lf 1008905280094470196) (lf 4094074909) (lf 4094074909)) (node (lf 1990851) (lf 1130533262801600592) (lf 1990851) (lf 1990851)) (lf 3424553)) (node (node (lf 1368103) (lf 8265006121918684200988) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 112157702864972) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 68726792233005) (lf 1098992666072973320) (lf 68726792233005) (lf 68726792233005)) (lf 3195235)) (node (node (lf 97318390243469) (lf 1144001175227334686) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523155985) (lf 85221546852364) (lf 44535523155985) (lf 44535523155985)) (node (lf 2023543) (lf 1098969576328445974) (lf 2023543) (lf 2023543)) (lf 1134996726899245086))) (node (node (node (lf 11476770955) (lf 1135019269370642508) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730988573316399126) (lf 1135001672419770412) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6241755165) (lf 127555161251944) (lf 6241755165) (lf 6241755165)) (node (lf 3293443) (lf 9003056057440805912656) (lf 3293443) (lf 3293443))) (node (node (lf 1269907) (lf 1144024264971190288) (lf 1269907) (lf 1269907)) (node (lf 4362592311) (lf 963870383332311094) (lf 4362592311) (lf 4362592311)) (node (lf 15638241445) (lf 1108015258960576620) (lf 15638241445) (lf 15638241445)) (lf 3424567)) (node (node (lf 8486285992611741450374) (lf 9298122869240100470812) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 138546787516494) (lf 13490512069) (lf 13490512069)) (node (lf 69826572574767) (lf 792724803277864972) (lf 69826572574767) (lf 69826572574767)) (lf 3187075)) (node (node (lf 11142328850567594819598) (lf 7896026211044618059816) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 123159329734856) (lf 85221681070094) (lf 123159329734856) (lf 123159329734856)) (node (lf 1144050111280234678) (lf 1062946280089419812) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 107213658914856)))) (node (node (node (node (lf 1335435) (lf 864786796906020910) (lf 1335435) (lf 1335435)) (node (lf 106114751766697) (lf 9371864816135868874792) (lf 106114751766697) (lf 106114751766697)) (node (lf 1761367) (lf 138005219033108) (lf 1761367) (lf 1761367)) (node (lf 2056427) (lf 936839987327336486) (lf 2056427) (lf 2056427))) (node (node (lf 43431850270731) (lf 1144052856904466556) (lf 43431850270731) (lf 43431850270731)) (node (lf 499755) (lf 95665028448302) (lf 499755) (lf 499755)) (node (lf 8523603999) (lf 138004547862584) (lf 8523603999) (lf 8523603999)) (lf 3522833)) (node (node (lf 1843357) (lf 139646433361936) (lf 1843357) (lf 1843357)) (node (lf 1441187619047702584) (lf 8265096213702441074752) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577847527) (lf 1062939679260966920) (lf 16577847527) (lf 16577847527)) (lf 3211591)) (node (node (lf 1044931881915957412) (lf 9371729702649489375262) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114912724082829) (lf 137998238859272) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722695761) (lf 792723703900438542) (lf 62129722695761) (lf 62129722695761)) (lf 123156241842192))) (node (node (node (lf 13221798021) (lf 100066497790006) (lf 13221798021) (lf 13221798021)) (node (lf 31339638579237) (lf 7084360466799689891884) (lf 31339638579237) (lf 31339638579237)) (node (lf 1843401) (lf 90170355810340) (lf 1843401) (lf 1843401)) (node (lf 1148555360443678910) (lf 936856486444400708) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 783713206178758790) (lf 92366493253648) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466539) (lf 8265006135112823734324) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 1130538759554515012) (lf 1892581) (lf 1892581)) (lf 3522847)) (node (node (lf 95119098552453) (lf 9371720694350722990108) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172896167502018) (lf 109958679609416) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108407095464) (lf 129749620293640) (lf 128108407095464) (lf 128108407095464)) (lf 3424599)) (node (node (lf 59927477723173) (lf 918821192918990878) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535523106831) (lf 138004279394312) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852433461) (lf 8560226076996030562318) (lf 7852433461) (lf 7852433461)) (lf 756694358199435294))) (node (node (node (lf 22541129293829) (lf 1144021520621748288) (lf 22541129293829) (lf 22541129293829)) (node (lf 134153036538020) (lf 8265060173910305767468) (lf 134153036538020) (lf 134153036538020)) (node (lf 2056403) (lf 1130537658029604902) (lf 2056403) (lf 2056403)) (node (lf 1024065) (lf 8707800059272789360708) (lf 1024065) (lf 1024065))) (node (node (lf 10182981059645553156100) (lf 100063074762768) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8389107741) (lf 7379562420672666271798) (lf 8389107741) (lf 8389107741)) (node (lf 7315726437) (lf 1062977065811017832) (lf 7315726437) (lf 7315726437)) (lf 3440941)) (node (node (lf 88859811084653856798556166) (lf 918820091125661724) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 1008918474234003532) (lf 1646665) (lf 1646665)) (node (lf 139104127590605) (lf 1108015258624950280) (lf 139104127590605) (lf 139104127590605)) (lf 3211625)) (node (node (lf 130303739076749) (lf 8264916056523206393896) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192783) (lf 936833944040112140) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523800631) (lf 135251742343190) (lf 8523800631) (lf 8523800631)) (lf 878297596123529256))) (node (node (node (lf 15944059559947) (lf 13087146062) (lf 15944059559947) (lf 15944059559947)) (node (lf 1107989974220161190) (lf 810743597954924590) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980386013) (lf 130853696135278) (lf 16980386013) (lf 16980386013)) (node (lf 3547567) (lf 9076870070726705397868) (lf 3547567) (lf 3547567))) (node (node (lf 10478164998020038606868) (lf 1135019264605519888) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228309023) (lf 9371954895824997842998) (lf 4228309023) (lf 4228309023)) (node (lf 16443547845) (lf 747674506507681800) (lf 16443547845) (lf 16443547845)) (lf 3440955)) (node (node (lf 31338833174565) (lf 1134992876326748188) (lf 31338833174565) (lf 31338833174565)) (node (lf 15638012103) (lf 9298167936022699835476) (lf 15638012103) (lf 15638012103)) (node (lf 69826438094895) (lf 936845488912203788) (lf 69826438094895) (lf 69826438094895)) (lf 3416479)) (node (node (lf 105015240155303) (lf 8265006128515753967656) (lf 105015240155303) (lf 105015240155303)) (node (lf 123159329734856) (lf 1062934733740933134) (lf 123159329734856) (lf 123159329734856)) (node (lf 974965) (lf 1062939679261130788) (lf 974965) (lf 974965)) (lf 864785697394393132))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954870334929666092) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218744414351) (lf 7896107275837910876200) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 16845766676) (lf 1744981) (lf 1744981)) (node (lf 7986815033) (lf 8707800041680603316260) (lf 7986815033) (lf 7986815033))) (node (node (lf 81000833945388945089052676) (lf 123156241973344) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737953558581) (lf 7896071250339426730030) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832738461) (lf 138005219508342) (lf 14832738461) (lf 14832738461)) (lf 3326217)) (node (node (lf 10551816850382935736334) (lf 139646433083408) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575607) (lf 8265042170506912530496) (lf 12953575607) (lf 12953575607)) (node (lf 7047274567) (lf 96766552817672) (lf 7047274567) (lf 7047274567)) (lf 3408193)) (node (node (lf 57727112241161) (lf 756691604051656734) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044949476249747652) (lf 1135024762163953750) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1144045712696983726) (lf 1071933684510556172) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3506559))) (node (node (node (lf 872488965) (lf 1144009973803499566) (lf 872488965) (lf 872488965)) (node (lf 105564995944616) (lf 954855487496159272) (lf 105564995944616) (lf 105564995944616)) (node (lf 14967038151) (lf 138001863180310) (lf 14967038151) (lf 14967038151)) (node (lf 139104664527037) (lf 7674728331454972461094) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 25840603750411) (lf 1144000075715018768) (lf 25840603750411) (lf 25840603750411)) (node (lf 1007659) (lf 9298122879135705120814) (lf 1007659) (lf 1007659)) (node (lf 1843297) (lf 138005219033144) (lf 1843297) (lf 1843297)) (lf 3375389)) (node (node (lf 352291) (lf 7895918118056491204636) (lf 352291) (lf 352291)) (node (lf 581699) (lf 9371909865326282195008) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 1044926379994693640) (lf 15503777959) (lf 15503777959)) (lf 3391821)) (node (node (lf 3154485291) (lf 7379562407478526738462) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323533) (lf 137999849668616) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986913395) (lf 747675607227482126) (lf 7986913395) (lf 7986913395)) (lf 734173611149213724))) (node (node (node (lf 2617319431) (lf 918841539252813888) (lf 2617319431) (lf 2617319431)) (node (lf 64324987297813) (lf 8264961094718503436332) (lf 64324987297813) (lf 64324987297813)) (node (lf 778315) (lf 91263223513115) (lf 778315) (lf 778315)) (node (lf 8523849841) (lf 1044942872669356088) (lf 8523849841) (lf 8523849841))) (node (node (lf 1224988445433233416) (lf 94565516541968) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 2056347) (lf 9298059832039456702516) (lf 2056347) (lf 2056347)) (node (lf 1925351) (lf 1062958374113345606) (lf 1925351) (lf 1925351)) (lf 3309861)) (node (node (lf 125906229502117) (lf 8264952078723155656732) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 1008916275210747976) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 1107993268392067080) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539291)) (node (node (lf 11068532865973856059404) (lf 8265096195010743402526) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 52232104501263) (lf 138005084798984) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104664461493) (lf 1108015258624950292) (lf 139104664461493) (lf 139104664461493)) (lf 864780749256523806))) (node (node (node (lf 9740205152082650513412) (lf 1144024269602144328) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 65424767508519) (lf 954857686519414828) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810525) (lf 16845766712) (lf 1810525) (lf 1810525)) (node (lf 925761) (lf 8560226107782356140102) (lf 925761) (lf 925761))) (node (node (lf 10256777044238822162438) (lf 1144019866924613648) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12685058221) (lf 8265042165009354391606) (lf 12685058221) (lf 12685058221)) (node (lf 7315693605) (lf 1130538761970434152) (lf 7315693605) (lf 7315693605)) (lf 3457327)) (node (node (lf 127005875314855) (lf 1008892084881047580) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120453641) (lf 116555749425230) (lf 44535120453641) (lf 44535120453641)) (node (lf 1135037413930598572) (lf 8559928838321111941132) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3309935)) (node (node (lf 1433647) (lf 8264925063722461151272) (lf 1433647) (lf 1433647)) (node (lf 53331750395921) (lf 1130533258238197772) (lf 53331750395921) (lf 53331750395921)) (node (lf 140204310421687) (lf 747687701855387684) (lf 140204310421687) (lf 140204310421687)) (lf 918841537642201128)))) (node (node (node (node (lf 1335429) (lf 1008913530458210348) (lf 1335429) (lf 1335429)) (node (lf 7010555477762724118670) (lf 9371846801737359360040) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544308438262509879316) (lf 138002668584980) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 860217) (lf 8707908128071660404772) (lf 860217) (lf 860217))) (node (node (lf 774704907278172292) (lf 1144037461594194016) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362543159) (lf 900815590502498350) (lf 4362543159) (lf 4362543159)) (node (lf 6510338127) (lf 138001997414456) (lf 6510338127) (lf 6510338127)) (lf 3162383)) (node (node (lf 12819095695) (lf 117655261069328) (lf 12819095695) (lf 12819095695)) (node (lf 12819292335) (lf 7822338327135587500096) (lf 12819292335) (lf 12819292335)) (node (lf 7986798663) (lf 91262015422472) (lf 7986798663) (lf 7986798663)) (lf 3178821)) (node (node (lf 57728185999369) (lf 7527046288075924013086) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679437) (lf 9372081019704308629600) (lf 1679437) (lf 1679437)) (node (lf 62129856946281) (lf 8707800028486463782924) (lf 62129856946281) (lf 62129856946281)) (lf 107214061027344))) (node (node (node (lf 2483134469) (lf 1008913530995081268) (lf 2483134469) (lf 2483134469)) (node (lf 7717969971) (lf 9298167911833444024360) (lf 7717969971) (lf 7717969971)) (node (lf 14430150857) (lf 138004547862550) (lf 14430150857) (lf 14430150857)) (node (lf 1139548160517701820) (lf 9076861025044543668262) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 96217938911371) (lf 86868935032848) (lf 96217938911371) (lf 96217938911371)) (node (lf 1548459) (lf 1135002771931398190) (lf 1548459) (lf 1548459)) (node (lf 15101305041) (lf 1130517868833275972) (lf 15101305041) (lf 15101305041)) (lf 3490077)) (node (node (lf 1466531) (lf 756690504540028956) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 1135012667536048192) (lf 1728707) (lf 1728707)) (node (lf 108807456308923179341512744) (lf 127555160834056) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3539279)) (node (node (lf 11745452171) (lf 7822320294045380313118) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 16844783624) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880275) (lf 1044931880103510030) (lf 16577880275) (lf 16577880275)) (lf 918841536836894748))) (node (node (node (lf 4764917767) (lf 1008911876090257472) (lf 4764917767) (lf 4764917767)) (node (lf 134702322573477) (lf 8265006130714777223212) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810643) (lf 1130512369261789222) (lf 1810643) (lf 1810643)) (node (lf 1040481) (lf 1071984262045827128) (lf 1040481) (lf 1040481))) (node (node (lf 1204243) (lf 95665028186128) (lf 1204243) (lf 1204243)) (node (lf 4362575917) (lf 98963563331636) (lf 4362575917) (lf 4362575917)) (node (lf 1990891) (lf 1044949473161969744) (lf 1990891) (lf 1990891)) (lf 3309863)) (node (node (lf 8412490009117514285188) (lf 7379562406379015110684) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 1144024264971518024) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727060930605) (lf 1107994367903711240) (lf 68727060930605) (lf 68727060930605)) (lf 3473761)) (node (node (lf 130304007577771) (lf 9298167906335885885470) (lf 130304007577771) (lf 130304007577771)) (node (lf 1712209) (lf 96767426265100) (lf 1712209) (lf 1712209)) (node (lf 1135041812513849524) (lf 891803990382395414) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 1008913529518686238))) (node (node (node (lf 1006739467) (lf 1008918479804039244) (lf 1006739467) (lf 1006739467)) (node (lf 65424633159703) (lf 1008900882047959084) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321693) (lf 138001998282822) (lf 6510321693) (lf 6510321693)) (node (lf 3195139) (lf 9003056051943247773766) (lf 3195139) (lf 3195139))) (node (node (lf 221195) (lf 1008916274136809488) (lf 221195) (lf 221195)) (node (lf 16980091053) (lf 1008906378532208694) (lf 16980091053) (lf 16980091053)) (node (lf 15906709733) (lf 1130537662727225452) (lf 15906709733) (lf 15906709733)) (lf 3424565)) (node (node (lf 127005875298439) (lf 9298113862040845713436) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259970569) (lf 123152819290190) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135037413527748780) (lf 792723703766220812) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3539313)) (node (node (lf 11142328850567594852390) (lf 8264952085320225423400) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62127843385361) (lf 1130494775464869902) (lf 62127843385361) (lf 62127843385361)) (node (lf 135805189939383) (lf 96768029556772) (lf 135805189939383) (lf 135805189939383)) (lf 1008913530189774888)))) (node (node (node (node (lf 1335431) (lf 1135014320024813612) (lf 1335431) (lf 1335431)) (node (lf 97318524526761) (lf 8265060171711282511912) (lf 97318524526761) (lf 97318524526761)) (node (lf 16443482325) (lf 138004547862548) (lf 16443482325) (lf 16443482325)) (node (lf 2072827) (lf 1062946280223637542) (lf 2072827) (lf 2072827))) (node (node (lf 7527046286980775231620) (lf 139648916504688) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3825639465) (lf 918829989012013102) (lf 3825639465) (lf 3825639465)) (node (lf 6376054815) (lf 127553751547960) (lf 6376054815) (lf 6376054815)) (lf 3408145)) (node (node (lf 1581215) (lf 1135030259721961488) (lf 1581215) (lf 1581215)) (node (lf 17114325167) (lf 963875879145553984) (lf 17114325167) (lf 17114325167)) (node (lf 16577798375) (lf 90163711868936) (lf 16577798375) (lf 16577798375)) (lf 3293509)) (node (node (lf 128104984289447) (lf 7895990176750040891422) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928551661581) (lf 85221546491912) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856913489) (lf 747675606019391502) (lf 62129856913489) (lf 62129856913489)) (lf 109964249595920))) (node (node (node (lf 4630814725) (lf 963877534855512118) (lf 4630814725) (lf 4630814725)) (node (lf 16308953267) (lf 9372080988917983051816) (lf 16308953267) (lf 16308953267)) (node (lf 15101239497) (lf 747687708499165220) (lf 15101239497) (lf 15101239497)) (node (lf 115457101795695841518534718) (lf 130853695766584) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 95667109314694) (lf 92364211552272) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564843) (lf 7379562419573154644020) (lf 1564843) (lf 1564843)) (node (lf 843843) (lf 1130533261996294212) (lf 843843) (lf 843843)) (lf 3440927)) (node (node (lf 88255274378863047984037892) (lf 7895981168451274506268) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 9371864833728054919240) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1049465172316979368) (lf 108856349229064) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3424597)) (node (node (lf 24741897609229) (lf 918821190637289502) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 114359611817992) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727329415253) (lf 936826793187803150) (lf 68727329415253) (lf 68727329415253)) (lf 107212853608476))) (node (node (node (lf 13356032135) (lf 1135012670153392192) (lf 13356032135) (lf 13356032135)) (node (lf 134153036538034) (lf 900814490990870572) (lf 134153036538034) (lf 134153036538034)) (node (lf 1827019) (lf 1062940781927301158) (lf 1827019) (lf 1827019)) (node (lf 8523620417) (lf 9002902928456405270596) (lf 8523620417) (lf 8523620417))) (node (node (lf 46732801187861) (lf 1008905279020367888) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107765) (lf 9298167918430513791028) (lf 8389107765) (lf 8389107765)) (node (lf 1990819) (lf 1130534362313244752) (lf 1990819) (lf 1990819)) (lf 3244331)) (node (node (lf 30239724216359) (lf 864776897878818844) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035937878814244998) (lf 8265096220299510841420) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 110016382146554406048989228) (lf 1107999865461932040) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3309923)) (node (node (lf 130304007577765) (lf 9372080983420424912926) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750412361) (lf 137998104985612) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800691) (lf 1107976775717404694) (lf 8523800691) (lf 8523800691)) (lf 1144003926154002462))) (node (node (node (lf 11476787339) (lf 1144026468625399884) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418983) (lf 1144008871808729132) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369885) (lf 138004279984232) (lf 8389369885) (lf 8389369885)) (node (lf 3449251) (lf 9076843033735778336848) (lf 3449251) (lf 3449251))) (node (node (lf 1269899) (lf 112155421147152) (lf 1269899) (lf 1269899)) (node (lf 4362592303) (lf 9371909859828724056118) (lf 4362592303) (lf 4362592303)) (node (lf 16443613413) (lf 1130538762238869612) (lf 16443613413) (lf 16443613413)) (lf 3473719)) (node (node (lf 8486322021408760414342) (lf 1008892085954936860) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595147973) (lf 139646433361998) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129856700463) (lf 747674507715854348) (lf 62129856700463) (lf 62129856700463)) (lf 3219847)) (node (node (lf 91277957943849737030778894) (lf 8264961092519480180776) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027423944) (lf 936833944174329870) (lf 14027423944) (lf 14027423944)) (node (lf 1112522164304265398) (lf 1098975077108449316) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 1134999476013858856)))) (node (node (node (node (lf 1597579) (lf 954870335063883822) (lf 1597579) (lf 1597579)) (node (lf 864788446912544936) (lf 963862685006020648) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 65426780905495) (lf 137999849668630) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072701) (lf 1044926379994841126) (lf 2072701) (lf 2072701))) (node (node (lf 43431850270727) (lf 900805692213133328) (lf 43431850270727) (lf 43431850270727)) (node (lf 1007677) (lf 1144009971320078382) (lf 1007677) (lf 1007677)) (node (lf 17114603743) (lf 130852286480440) (lf 17114603743) (lf 17114603743)) (lf 3195157)) (node (node (lf 1843393) (lf 1144052852273938448) (lf 1843393) (lf 1843393)) (node (lf 12953575601) (lf 954868681635692608) (lf 12953575601) (lf 12953575601)) (node (lf 16040911047) (lf 96768163627016) (lf 16040911047) (lf 16040911047)) (lf 3227975)) (node (node (lf 127554691580068) (lf 8264952079822667284510) (lf 127554691580068) (lf 127554691580068)) (node (lf 130305886871749) (lf 16844488712) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584194641) (lf 738668407972724750) (lf 7584194641) (lf 7584194641)) (lf 123158389325840))) (node (node (node (lf 107763146522757) (lf 1144014371850010678) (lf 107763146522757) (lf 107763146522757)) (node (lf 29140480991253) (lf 7527082324569524437036) (lf 29140480991253) (lf 29140480991253)) (node (lf 778333) (lf 1044925283906158628) (lf 778333) (lf 778333)) (node (lf 1148555360443547838) (lf 936857585956028486) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 9346855575561) (lf 900814488306286608) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466523) (lf 864790092018352180) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 936857584546742342) (lf 1925349) (lf 1925349)) (lf 3178789)) (node (node (lf 125905692598437) (lf 7822203199355556839452) (lf 125905692598437) (lf 125905692598437)) (node (lf 7822338331541218279556) (lf 1135017065582280776) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449976939) (lf 891820483057057800) (lf 7449976939) (lf 7449976939)) (lf 3359067)) (node (node (lf 59926403915789) (lf 963857187447881758) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806735) (lf 129752774836232) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727329169461) (lf 9076861011850404134926) (lf 68727329169461) (lf 68727329169461)) (lf 774708756708950046))) (node (node (node (lf 40134926016521) (lf 918844288233209928) (lf 40134926016521) (lf 40134926016521)) (node (lf 1499191) (lf 918828889500385324) (lf 1499191) (lf 1499191)) (node (lf 1728667) (lf 1130538757541249062) (lf 1728667) (lf 1728667)) (node (lf 8389533793) (lf 9002947964452679057476) (lf 8389533793) (lf 8389533793))) (node (node (lf 47830836371475) (lf 105558351282192) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953559221) (lf 7896071254737473241142) (lf 12953559221) (lf 12953559221)) (node (lf 7852597349) (lf 1130533264412213352) (lf 7852597349) (lf 7852597349)) (lf 3457325)) (node (node (lf 88859811120682653817520134) (lf 7822338307344378200092) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453701) (lf 9371954907919625748556) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127590573) (lf 6051171644292049518604) (lf 139104127590573) (lf 139104127590573)) (lf 3309929)) (node (node (lf 6936768500368374268044) (lf 774711502401011752) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750412305) (lf 1130517865075179532) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986667575) (lf 108856349229078) (lf 7986667575) (lf 7986667575)) (lf 864783498371137576))) (node (node (node (lf 24740957921293) (lf 138549404860494) (lf 24740957921293) (lf 24740957921293)) (node (lf 135252682399922) (lf 7896026214343152943150) (lf 135252682399922) (lf 135252682399922)) (node (lf 15101304989) (lf 138004682637422) (lf 15101304989) (lf 15101304989)) (node (lf 3178761) (lf 9076897092324469669996) (lf 3178761) (lf 3178761))) (node (node (lf 10478164998020038606860) (lf 1144026463994478608) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341879) (lf 1135007169977909302) (lf 8523341879) (lf 8523341879)) (node (lf 16443547813) (lf 96766418583560) (lf 16443547813) (lf 16443547813)) (lf 3473723)) (node (node (lf 22542605918217) (lf 1144000075715706908) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399365) (lf 9371954912317672259668) (lf 14027399365) (lf 14027399365)) (node (lf 110620845065368920025317422) (lf 1062946278478807052) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3539325)) (node (node (lf 97318524477583) (lf 864783494948585512) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 1130533258372415502) (lf 5839167571) (lf 5839167571)) (node (lf 7986913385) (lf 1071946878650089508) (lf 7986913385) (lf 7986913385)) (lf 900827139401121836))))))
set_option maxRecDepth 524288 in
private def p26422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x381c7018e050092076403286850e921b3c2d2825f1f1a37a47c880491c0a076403286850e921b3c2d2825f1f1a37a428d812b1e663e5c0ba8df11b433e0c0ff8e09079236827cbcf8b1c093e36092851302bd169602481d900ca1a1c3818725064e37247b98e0d1f1a16946f44f958b523e4e3058e0a9f23142c7048f831be13e3e21d85d09f1b146c09581771f17065c6f84f899ee637227c2c12504ca057c7c286c88b4b145c2d24f87864e0494289815f069e097c20e85f68b4b144c09283270d021a1c34287770e061d243aa87250d9e0d3c0ae841d03ce16942fb4f858eea19fc03445a5899e16942c484bb0a7e38227c1c2011e013e0638d87751eff19fc03341d9805237020e6c1d9039a0b227bec7490d9d3dee792875a9ef3091406d4f778be6160426c4f7584761742769c0571da51c867b9872101cd000e02280e70006019a7b3c26f1ecd1c867b087209ee7143c20f834e9ee31d7c7b7c06705071d24342428185020ad41414f6d89e214e2019c12300653d9e0928f668d271dc43494f6b824a060c0ae8f699e6e019a7b3c509009a057a1a9c32b06a53d9609280d104ca057c7b1c0e70d9a3d863b286a484bb01541ab425984ba0ab412c4eb180ae3ac27afc42906a53d761c084f30a653d6e7ad86630cae28da7adca2f0c9628c24c1c453089a0c4c31f45d3825200e40a545cf814602944c1456f8ba613042e7456b8ade12fc2b5464185660aac32046df8eda1b7a7acc1a703e53d5e28081529eab01cc0474f538b5213f42e64d8f8106363a7a8c30f04f53d3e26b802296a70f841f883e916a51d860418960826f1c0c3b0402f824600bc0df81369e9b01cc0594f4b80e6024a2fcc5a90ba117d62fa84c90bf13c2e1848f0a8deb1dcc37a4f4980e602427a3c0f701e20242200c4010b653d1603980b49e6701247994f4384ce057a7a0c5131e7f0c9c1a64f3d864e01441a74f3b84620b2279cc12b0a42136279bc58d0cfd1b0603286c11e6b1ddc3404f33864e0d340328f318e361dd433f48b787ba0fc445b47378ee61cda797c4d90c3616bc2324f2d864e0494364871b02be177c1a74f2b870614ca794c5150a693c9e5c0890f07be2daa19ac32506693c963ba871a9e47115423183ae9e43048c09b4f1b8c363c6a78fc32509c20dac19a4f1d839e0b2278dc5ab08c900ce12084e3006604e278cc5c90c59128e25181108133129418c8640812b025400580989e2f0f9c0644f1589020ce41d74f138c3212842f6863e9e2303b418080a902153c3e2e285c109b118be30c830d093e18fc28e82e508fa18bc2a08dd49e1b127c7844f0b835608641094f098c320c343204eed884619dc35b4edf8cb219145c64de193a2191c4e64ddf8cb225da6edcddb165a2ca43238b2a9bb7376c5c6864b1715376e32a8661171d375e242862e9bab185c316862f0b5213dc26c4dd38d0219c600386710cdd374618b86429b9b13cc19e4d9989ea065429b4d978c6a283a1adc4e3026d02ee02280470092010c02080bb1b32376c6e781ff1e0237843078dde84070c4c31e40bb818a01140238041065602ec6e8852706b610d4773410f8a3e3c2205dc0471dbe011402080431b2e080c05d810f1b99080e0238edf008a010c6cb8dcb04063736023804500823bac6e98dcd1e1618343038dd51bae10a42918eec9e17010419582830a4610a41ad4edf80823b7a784c3791dcd3c1e1bd853a9e0b10a41ac4f03894e0482780c12b0a36065c0ba4eff80ee081c0594efd846e0b2277dc23104f93be61228e0a9def06d411146438c32190a77ac329025200f40114251849e094416444af895e0e841fa4ef38eee1a7a778c501007a0d02777c7770d813bb62d485f69dd70dec0fec5191dcd01e607b807883f307f40fc82c89dd30204041893a86ab0cac1aa4ee786560d5a769c32b1da53b96329864914e93b8e7548bf09dc3124c24d8a609dbf0cac293837906ad3b3618483228d673b343594edd8cf21ae276dc3091d813b662508ed78c32190276ac5410b0905e630c81790a4214943214ed38a4e0d5a768c12b02f13b3e170821d06451cae3958ecd8f061d2a765c4a50c3203cc320820502213b26195835a9d8f045c4944ec58656149c1ad4ec3822e264a760c2e106453afe30785a28d1b1dc434646a18d42036a75ec7830e553aee3b286a08ec71dc43b14eb99716158c5374eb788fa0bac75ac6170c5d3ace3bb87109d63149c0bb473b8f061cea396c69b0e9919e633c872c8db71df436d46778cee1cf2757c21b06451c5e38b87490d8d3ab637787730d5518f630c863c9d571c443bb875c9d5303cc07b80b49d4f15042b34ea5835608422b0c5170a6514f60d58561027e078229dc53b097a14f2751c4bd097e1612750c51d0be51dae33c876a9d3f0af410a4e9d825a04bc1644e9b8cf21a6406446a98e0e1a6e3be86a88cf719ec34d4e998e0e1bb63be86ec9d2f0cb419784649d2b0ffc2114e938a9e071a748c2311d1f06ac17382c89d1303ac23b80fc8ea710fc74446eb8d7e16363ba86c88b17162c263858c817302e400980ba8cfb19f4375466d8cda1d4c25d47858f0a1b9e3b686e68dc71e0c371477b8efa1dea746c7051d171e0c35946bb8ea21aea3c0c7830f013a2622083ca9d0f19ec3574e8581d601fc07f8e8381923a06354877d0d2d) (q (ReplayFast.packedGroup 6 0x3b4083410b81da042a311c6130c4504d609181348273048c09c40ff81d603fa07dc0eb01f50cce1928332821b03b4086410981da04220b0c12502c1056e092815a869f0c9c1a7415d824a057231bc6150c6d14f610b853c86970c9c1a54351864e0d4235ec70d0d791ac638686b08d3b1c3434e46878e061a1a33ac7490ce91c8e3a487228e531db439446998eda1a62377c7730ddd1b563b986d48df71df437d46738efa19ca393c77d0e4d1bf63c186fc80e31e0c03846f38f061bca0d4c77103511cd63b887348d171ddc34544bb8eb212ea380c7570975112e3a3844a8dff1d1422546fd8e7e112a37dc74108950aa638082a88daf1bf415446898dfe0aa2339c6fb055106a636b81a880e31a2403840078ce6001a33ac675000d3b1626785668e43144c02883bd1e7d012e02587209d2301447c6425d86560972273c1291ead100630d8400805f139c0174e0d80a23d02320c49f0c81128e07984a29baf185c6eb4e0b89363c42019c18b006537361948dcc9b33146c6cc4e0780a63bfa2d9c61b0b6506ce09681b28c77186431d463f8c3218fa0bac12b02e905ce0958172871b0cb41c6410381e2040a0a9c12902a505460948150829b04a40a6414f8252053a0b8c12b02e10cfe194833e868b0ca41a245478c3a151a316c6170c5918ae30b862a8c53185c314435986560d6211cc12f047110161978404829704a40a5411181e60442318c6170c610d061948340867b0ca419e4e0580a63e62701c3131e25026630c80989c030ca47784df9874a0d026f8c023099605d26f4c51f1dcd0d5e27c83568ea30c3c74846af8d5e0aa43a887008da31c0c368457f830a15fa34fc51d0a821362211c44b0d3e108a6e4cf7b0a5d37062918f5e9ae7015c7734d19805a019a3bac10502411aa6354831c8ecb102c19bc325066d1d0e2ca852e82bf04940af457f824a14242bf473d85d60b2237cc0bf00c9016e02d860f1bf11b2601480668d3f1cf43b987428d1f015c76241378d0e04dc29746859e6e01820ecc04d1ec9016e6fc8e050d0a13c4705805b0c02383202dc05b1c0a076428c832b06ba3d7a342c1d91c0a146402d835d0a6519be3ba868e86870124068826f083e3d8c7c641d99a32380c37c8de91b92381402d83631c0213cc1948df9030607642898051024a0c9c1ae8da10d961b243bb87750cde1a7c33f868500c20d0c01d8dc11ae63d94068841d083e001c706807d0a2e381c77c80d88df3381428d805b06ba37c40cb853909e638041b18d188d4b1e0c37c82a88d071a943b286828d0b101c20c8dc11c1603447bc405b9c0a1a1402d4f2b8a323caa342cdf90a320df429984f11f25016e02d86851c093e0e0fd82c89e87131c29a4f2d8b5217c2758c10501711a4e1e486930e41382627780688e43142c1e48f3e8d43133c2c446859a32380c6e486851bf201040ec8383086a10ec7008e0903b237e419380410a36370406886a11c1a107c13487208d4337046fc8eb11c0e1c547058765048a102c3504eb19b82381c70584e908160cda703c4f10b5217442e585f704620bac12946859b92346470186851bf201040ec8e071c1337a40c180671e6e3682703cdf90a363db47c9468582f6372468c8df90082076403386850e921b3c6d08f8b1bd136861328f8c80b7016c68c471f82563ac238dc2e103bd1a8e19483428d2702b4349871e8bfb12fc2c442798eea1a8a02dce0500b609e22bfc26502bd0d5e194803b1e5901ae092806a869b14fc2ab405b86ae3d0c1ab805b02f6146c6f8834d06fa3c147b68e0d0bfa382a1a6cf831c12146c095817b02ea079c7018fa91b420d34285857f1c0d0d5e38d83571c053e660ff8f009f13132c26680229efb0c9c1378f731f1a3c767be87228e373c7470680491f121c6c3ba867f03b23e5e02480669f130c9c7c44f69865613bc01d83771e5b0eac1a04f2b89e63e7a78ecf2b1e3a37a40ec80471bf23da47c682651b913c7678e8f2b9c063c16195851706fa3c1278ec12b0a2e01247c581751e3a07640334f1d80921a1c38187251be20d367c18da11c12142c79f42799c0a0d3413c8f4304f205ec26d85a58a3614d225ac5ad059109e61ab84b484ef09dc13c82c8896b380c02484b50a36145c6f48e0d03b23e6403244b59c063c747068049096a169278ece030092136c0ec80650d0e1a1438187490e4a1b3c78e8de91f0e16a470584e91e56380278ec4db1f2d16960ec8f2d00c90d3670285a5069a3e847d447558eee1d5425d46278aca15a43138f1c9f5313bc0bd853482ef04ac0bb4fa78d02018a7d2c5191f470ddc27985388e231c44031434d86ae0d327d0c51b1e8737a40c18df88aff14fc2bf434d9c0e0d346fc476780e602da1a6ce0300920c9c0bd81831bd237c4095851b02ea3e0c6d081e71c1214fc285834d0aff1c8c3a487670b2215fa2d2ce0506ae1692288c125008e01ae2888f4280d315042b4400180d200040354f9f86ee14ca7cec325005a0cda7cdc5410b113e666fc868504ce1d243678f8c9f2b14542c44f2d8d0e1c0c3928f888b4b38142d28e031bf201240ec80650d0e1a1433f87030e921dd439286cf1f3237a42898f2d1c1a145c7ca8f869f3313bc28d8f979f1614d22d2ce0506ae16927c8c69b0d693cd60d882c88e233cd438843578a320cac1be83568b4b) (ReplayFast.packedGroup 6 0x39ec0ea8193029e13fc728860d1cfd1bfe2758d5c8783357427583c11cca1bfc1fe8e788dff35740248e7d0d0a39ec2828eeb07763e0479f43fd86fe12c41fe43c58a0a165c1dd8dc8878339f43428e7b0a0a3bac27083c11d661d743a143c18d0a39ec2708d5d009201ec73e85051dd633c467a80670cfe3c9479f834f07820f141dd86fe8d0b1a147214fcd89620fd27d9c4ed066a3c841c781b51e953e1627983810e813c1e01380608e8300ec3a046ff866e0cd423883ff07321ca437f48b3808a378a362cf111cc913ae0148dc68487090c27546859dd639f46ae86c51e0e364c01388b3032e3944717850d1f663e146df80bf03d61a140ae4f8586ba3f3473980550ee610747c28dc69f9b0d747dfcd5d06ce3f1c73c4fb39cfa3efc4594fb189da0cd2780c5191e013e362868027017e3eca459ceeb1e0e3ec47e68d931aba39e40628f8d1c22009c3628dc711660d9c7288e73048214640308f6d0d0239fc77784eb89d604e2459ceeb1e0e3ec47e68e791b26357406288b29f9b3f1c7d8cf8d1c223ec41ae8d5d1e0e364c01386c51dd639f406280650d023acc7888fcf1cc93c462768f109f1b35747838d931dd639f47e68f8d0a06146473985471cf23f461c2853a9f1b13d429b8f8d1f630e1473c4f8d9f6239946ae8f071b263bac1e78f8c9f633f3427a8f071b263bac73e8d5d1f623f0c73c80c511663f3e1bb8e731f97142c2a34fc3870214da7d8cfcd1e0e364c7758e7d1aba140c28c851b1ce638bc2a38e7907023ef22a3c027018a0eec799438b8716151a7d2c23104fd3e361d880c511693c1e6ae8fc31e0e00940158fb11c213c1e7d28fc30d8a3bac73e8d5d1e0e38bc2868fcf0cfe019c1ae8f8d1ce6146412e85371b7e13d40f58e111f9605727e7ce7d0a1a39447758fc49e0f3e947e186c51dd639f46ae8e051b7e3f34033867f1e4a012c7838e729f9b0d7429d46c59aba011c0218e2f1c0a36fa06dc6c501b53f0e73e81971c5e14346ae8047033238447288fa51dd63f0c7e5cd5d00561b3c1418fc980ce0d747e34f8d9aba3e341b1803b1cc93f1e25883fa9f4b3bac73e8d5d1cf23e940cc81971c223944717802b0a1a3f1c1ae836d1cca00ec27986a31b8e101c6f180d104823eac06d8ebb0d993f1e73e8fa51f7f065c717850d1aba011c0cc8e11005639447758fc69def3bdc09a4fa59cf235747df8e2f1c0a36fc0618fa51aba38146df80430a363bac73e8fc91cca00b4032867f1e4a012c739837d11653f2627983830a713efe73e850d1aba011c7288eeb1f4a3ef47df8e7306ee39940168fc780ce19fc7e2c58d1f873eac6f14fbf9cfa3bac1dd8e851bc536860f38da09f7b05547288de3050209944f84fa59aba0d9c7d28e729f7319745064fb789e639927dac50d008e030c7d9c1eb00ca3cdc0ae4eeb9cfa35747d98fb51cf63ee47758d9300723eda7dcc009001a002c7de8fb91cc93ef66ae8ef51f6d3ee61ae817b1aba0d8c73985190a6e394427a81891c213bae7218fb51cf600940048d5d1dd63ef2780c37b04b93bae6ae8e051e0236fc0f3804300de02fc3498e7300c619fc3378eea9f6b3f0c6ae47658eca39fa7d9ce7d1aba3ecc6c98fb91f8a3ed4708835d1aba39440c18d991c5d3ed67da8d5c9f4b35747d28f071cca0db473c4fb99aba009c7dc8e731f7e36fc02180bf00c61a0433f868b0cde3f146ae80bf00de010c7e38e1102fe38bc72180571e02079c775c0ad077e3bac73c4fc78a323574013817b09ea053c0da8089071e3f1c73283931cf20dec29b4fc786ee0d027dfcd5d1f8e3efc73d4fc780aa05ec6ae81871c5e390c0ff8fc18a4e05d27dccd5d1f7236fc7e08fc59cf63f0e0c78e509f8335747dfce431c0a3ef67178fbb830639427dcc027017e3cc27d9cd5d1f663ede7088fb5831239427c6cd5d06ba0d9c1b18f8c9e63010c7984fb39ca205ec6ae818f1c8639ec7d8c1d51f253cc60258f3100c537266e48f3e9f5f183c73d4fad806a090409c4fab809a09940af4fa189fe05427cfc231061e09fa7ccc4bd1dcd3e4e27a814e9f1b39e473284f30e813e2e28081509f0f07540a74f8583b2378a362cebb0d890ff61d283fc9e1b390c1028766916b0e4c45a445186ba0dd41bc8e651cf2165c74943b78a12061c0ae43b1876211441db4eff841a14847684777841a1dda2a1ceff1bf1038e06880e280eb150c03a4733860e0c8a398c03107260fcc39987311d663c947864f7d8462094a7bdc1b109b101d603a81b29ef3145427785349e4f129c1f88f269eef0e4478f4f199e3e3c641f94f738a2e14d27b5c31305913d9623e86289ec701342bf4f5f81be19c26fcc0311bf13d5e27483369d0b09947424f418a2e3cb278ec8dd01c2243a3c1c7831bdd3c6639a87129e2712940884f1187260cd2786c33509663cfa77fceab1d253be674984e1006a1d7475983369de3141c79f4e9389c214ba742ce0d1e3a3a426fcc3931e3d368670687250da205723c1cdf3030a37923bec2010eef14840ba43598a4e0d623b9c51906b11dc605386708edb01447c3462789ee189a3acc51d1eed1d5e0238f6a8e93060c7c2474785b23a120bcc12b02f11d1616d8e928e830ca46fc473f80a23df2386c3271ee50d6e0288da08247048c1ad47038c2e3c62317c62f1e1903f607580fc820f))) (q (ReplayFast.packedGroup 6 0x39cc28f8de9095f10d4764445188163d5a128c00b00ee09440a8437581ba01547398d5d06ea39ec1b48424884f14041bf8740884b033c06e83fd1c5e144c6f18d5d008e0fd472882811f7a0d6c1328e850e921b3c141843d00ce27dc01683df1cca0dfc73c437586ea033a1fac0dd019e05ec1fe83f51c5d0ff6029877687eb3eec6ae43a58d4a1b640e3437389921a8209bc039029d03766df8d5d008604dc7178dc7005239440c180dd1cf2030c0308de3026b19fc13c858d0d0204947d5826501a212dc0ad877101c5037609a8dc71aba394409b8e2f030600a46df8e4306e602fc6c980dd095d0dce7218dc71aba394409b8e2f030600a46df804300c20dcc70880cf0c1e39ec0cc837589ea3ca21b9c6811dde357401480cf048200cc09c8e7b09da14547ae8e6481bb1a047778d5d005203747088241006604e473d84ed1f0a399206ec6811de63574014803906e6399428083a509ce02541a2823b01f2101c06e43738d023bbc7598d5d00520dcc26d84f507ea0dbc73d43738072053c0cc8fae826b0dcc6e38d5d1ca204dc71781831b7e0dd473c8e43043a04d445e811f0cca22ea09ac1b51aba00a405f8d9303aa384409a86c7050612ba1bace431b8e35740148e51026e38bc0c181b51b7e010c06180610d023bbc1ba43739b8e357472881371c5e060c0148dbf00860ff425983731cf2030c03086810cfe3bbc2c6815d1c86079c11181b506eb0dd409a8e1086eb35746e38029026e38bc72881831b7e010c06180610cfe3c94340868b036a07546c9806f01120e3c1c98e651c020d7439083751ce50dce1fe84b31b8e357472881371c5e060c0148dbf0086390c1b980670eae1a040f3868b1dde089411181b5026a38440cc81d51cf6364c270806f017e3994044838f06fe380209ac24102690dce7218dc707fa136c6ae8e51026e38bc0c180291b7e033c1ae83731cf6145425785370d0219fc0cc8eef0b1a3844228824103ce3bda1b9c35d09b6138427184df06e639921fecdc71aba394409b8e2f030600a46df8043084a39e42138e7b0972018403380bf06de364c1fe8e64897304dc71784271cf635747288dbf008619fc2c6857f1bc5109e2128e791c86371c6ae8e51026e38bc0c180291b7e12bc340867f1dde163421381e708a112be6ae80431f91114609b8e2f1aba060c6df804308a1109672184251cf635746e38029026e38bc72881831b7e010c06180610cfe16343408eef084e079c228c15b04ca378a213c225044606640da8f211c2110966ae8dc7005204dc7178e51030636fc02180c300c219fc2c686811dde142401983b702be384472181e7044a088c145828f0276234a19fc501067d10562d6823887eb0fd47d68e1087eb136c28084ff0eca39921b9ce1106e639fa09bc1371c850f06280803d068904de1e08136836715140d943c1819e080429085fd019e0804290817b02ea00240b9817b1aba033c67b8cf31ca20624708814f02a2074c0e5823105920c4c2c540ab9e7e0d2c05584b91ebd04de06782010a4204dc73d81971e5217f4067438d9aba0d741b18fb70a6d04de06785211b7e357409b838d06ba0da46b98e72871b3574021839b1b260e34708802b00cd0e366ae819303aa00e40a785011a32399209bc0cf0402148467b8cf3026e38440c9817502e600242c58589062612fc2a2814f02a2074c79d41378d023bbc72880331b8d036e26784bf0ba1033e1c680db019e364c7758d5d0ebe0a0c0008d5d1dd6033c6c980db026d0e3673e8eeb01b61a1473d838d1c22138c2828742874307fc110439b804e010c37c438d9cfa1a1473d859507360a0c3af80db019e364c73e86851cf614147758d5d1d2614bc1c68e6509b6137c73c803d1cfe151c20c8e7308a21a8a1cdc0db019e364c7758d5d0736000605d80008737036c6ae80cf1b26009c7758066871b036c73e86851cf61414775852f1d26136c26f8e651cfe0dfc1b9c419067f00f43514137804e3dc2072c0270a0a03142cb813700c9036e3428e7b1bc6036c70884e306e5036e6ae8de3008a033c6c9835d0d0a39ec1b88e7906d239cc1b78e6501b6009c7758cf719e638041cd83a101ca01841aa867f0b1a0cfa1b9c0cf1b260d743428e7b1aba0dc473c83691ce60dbc73280db004e3bac02280611aba1a1473d836f1cca0da473983711cf20d740678d93004e3bac67b8cf30d0219fc777858d02720cfc1b983c101ca0e6c77384bd098e0d04005838c87830e8420a833d09fa371c1238e7e867f1a1473d8e7d1aba015c02a833e86e735743428e7b06d239cc1ae8354867f38bc7e78dbe81cb109c212846481b7357467b8cf3017e36fc02a84b106aa12bc1fa8427084a0e6c23240cf8d0a39ec7758d5d019e0d741b8836906de39e47398e6500760e941b98e01067e136c27e8e11080e39fc0158dc71bc6091c06880db0271033e6ae88b30d0a39ec0678e1109c61bfc73e85051dd6357403382830ebe1d0a067c6ff1dd635740678dbf0086019c0678dbf1b92390a067c03902521bfc1e08e7306561a1473d8eeb1aba01cc02a8023019e3d140828fd300ce19fc2c682791f0210740728de29fa722cc6ae4f8180aa357405b8ec903ce149c7c04dc99aba010c01c86851cf639f433f858d1b9238bc7e7c1eb076d0dce1b987409f030edc7174dc98d0a) (q (ReplayFast.packedGroup 6 0x5320cec25d03f9043e63a8c39005e1afc2c681bf1752116c15c8503071a0da4636810f0a4e148c621819d190a190c023815f0bba27821c6cc39029a2ea2198c03d187231e45e7802f0d8e0a0c6018ba9004a0ac416181e308be0cc41c68c6d0a36145c6218343990a0d0c610445f87062f3c63c8c39037e300c15882c303c6118c22a82bf076631c46e683950832320412d8247147d0e361c18c3918f206fc60182b108aa0afc77b86311902096c123862114890cc678081fd98422fc405f8efe829b0e3401740d9979e31e43c082b10586078c2318455066213941cb83b5126a06fc61c8c0317520cc401280f108aa117c06c81fd066a1c643438715029a13fc640841b0816257c03f8a528e2b2ea4012817b000107f61ae836f06c607f463a40d997520ac415f814101b20dbc1b18c7518da146452d825681b308ec6018ba9004a0cd438a87191d761a1c529807f01b203446104a5380c627660228c20926b11542318331076a2f3c63c839709ca1e0401282b10586078c78b8ba91d2a318c49a8a3f028227640c7818318ea310c28d8a5b14a60cd438c868706fa0e146368c711d630124062806294b70d747b64935980603c449a8eb101ae294c52d836f06c610c463a877318d93a56601833108aa117c640841b1d293c5e198803f0f0107f60fe8c6c9e1b3aa45fe4eff808a018277bc4f10a653bce1cb836f06693bae1c285329d6303c449a80d70876296a74ac40b14b53a165d8803d17452016214827e900302f45f8478185620b0c0f1846301ea115407b80f318f22f3c7428c39037e20041d983b50652008c09584cd0f7e310c74a817b0f0200bc63686bf0a2601442c6815d03ce02f440280a917e13a560958c43099a13143ec81811f8631d2400cc39037e03d407b8801072a0e5c6388c690652008c09584c518860d041c08ba9033a05fc3ec4e85979e31e415882c303c6118c07a80f108aa03dc0948ef500460ed4634839710061ebc03f8798900303d407b88011006008a3c0cee706ee0672136c1a70c2a071c1d286d90f021b8c31b826d03dd1c0e24182eb0e0539fe04280fe9cfb04b4095820e9cf70ca419683ac9cf311ac3804e738b86171c26c4e65899212f42e84e5b88de39420e4c05f019907160e4829d0389394616c807f01fd393e72d8d5106c6399a721c2f10c5922ce24488b29c5f0b3c6784e15894218fa708c5ed04fd37a618b8ed69bc7028c0864dcf88fa3ad26e4c1310381371e29281729b7f0b9475a4d9380a605c26b9c6ef049535762508f089a4713ec0a744db83e6136c1e545af8b5e1012687cd0f03e5344627d814c9a1f1aec3744cf7854a092a67ac4ff09f618c2678c1a7038d22ce1788eb48eef1bbc36e470187120e62034c4f700d105a60b48f508ceb19d438047718a5a1d9612f81570522387c39c8e4e8eaf04ec129474389f21a8a3a0c0e10bbe3a52086c2fd092e03842ef810d04e61cf637a86b68e7314840b9472f82fe385237fc6b10e711be60ab82708def0e241e546a180a6008a342c1f50dce1bda33ecedd0795151e11581570d121b9c0f744eb8a460d4a223c4470731104e209846489b719f439744258e521ab21fac4ff02990ede0b1820e837713d40a640df810602840858f1701bb1a6435c40cf819e0374028804f1a1d03760678d23009a3442067c045008e01246e7406d9b8e394406e81bb0dfe033c06f8fd300da0fd46ae824100ce1a04777813909b60dee28a853281bb033c06e80df084a3efc73941bb80da06ec70881991c85037e036838301bd09e6289815c83ef17442e582310e79037e03681bb0a620d74067851507ea03746ae8e65005a390c10281991ca238442768589099e037c3408eb31dde0cdc1218139080e3dd473f40df9fa60dea036cd5d116601b473980cf0a3e037402a8ec9086a1092036cd5d09d6357473d836901ba033c1bd867f0b1a09e46f1806d076e38bc10680df04be03746e38eb101c501b66ae8e7b06d20dec33f8de30b1a0fd406e80cf00da097c06f8e2f06b6394206fc0531dfd01b66ae8e7b06d20dec33f8f250a0e378c2c6834f1e7e09e4340832707ea037406785711d2238bc029806d01c6371a036c1e70136041470580df060202f435c806d0dce19c409381f686f70fd40338d5c8247138c01586810cfe3bbc2c6812302720edc16981a706f50e36363828300030004033437b8a12011c1db86f902bd0dd637281f283770fd406e809b019e15c46ae8cf119ea0ff4717804706ea3844015838d0a8e015434280650d0219fc777858d0d421d9c6c9837b1cf614242718123076e057c09c81bb036e1be611582fb03e61b16373868886f7033c06e85470d4201543b38d93071a35741fe8e2f008e0fd41ba8e1100561a1403286811d6610941bd83770d8a39e2350c38d1aba033c06e83fd1c5e011c1fa83751c2200ac34280650cfe16342a3842503ce0edc1be8e7a8d0b033c06e8547084a1a141bc8e788d0b037402a80cf1aba03147868d928a8f0e346ae83751c2200ac06780dd07fa38bc02383f50a8e3dfa2bfc319094a18fa2a3ce73019e03741fe8e2f0a260fd47e28e508973127c31f438d81ba033c6ae835d084a39cc1b4838d1cf5109602a8de8871b033c28a838c86eb033c6ae8375084a0d746f48e7306d239ec28a84f50a6d10961ba80cf084a) (ReplayFast.packedGroup 6 0x3aa405c805303ce057462b403380662f92053c00519a60dfc0314087831e326a031c0051f8e334a030c3631e7d001664d80ad065200145f2803b00c60f0462b8bbf01ca03445fe80430186021c620802b185a305409a806080c7326c5df8cc706ce03445fe83bd18f2030c0438c41005603cc0c48f330a0e142c2898cdd19d2315c0cb8201130e27940538062878303d407b812b00ae008a1d9ceb50add039604383b3188102b61e78cb501a22ff40438c41000a2f9405681b5177e030c1b6804301ca0ece0c48c9a81cb13b401b86c11e4103460438c41000a2f941e780f701e631e405681b501ca015406880b3196a079c10281ff006e13b46748c570a1a2efc0bf80470dd63c82072c08718823aa45df805318ae05fc63c80f301ca0dde10280b881cb331c2898051177e0d9c0798ce90776368405c40d1800a2f9401d8329079e31e40568087188203d407b80f300aa02cc0118089040a07fc10b8ce918ae3e8c66e81810b2e1fca056c46301e2115407b8095011e00ec1d64087800a2f9401c803381e203dc63c81d5011d001603d803317fa021c00280ad18ad021e0438bbf079e118c22a807b07660d741b68e01196900165df8671010e2efc062803317fa0f3c231845500f60ecc07a80f701a2337407280051dea066445a8cb481cb011c0aa80550e9103465df80c5004e011c03286811d66021c1e7846308aa01ec1d98df9196a380405ec43b0781021e5df8027018a00cc5c980e91882021c66e8371031a138c05e8c57008e03940918064817b00cc5fe807b015b03dc0798053000a07fc05940ab83fe02f2043cc41010e32d405682c300f60ac40f280aa815b12dc5df40ab977e03141e7846308aa01ec1d980f107061e02043cbbf004e03140198bfd06da3c4463c87191c0a1a1c62b804702fe0192019cbbf01820f3c231845500f60ecc16182b101e20344019803f03c6015c75d8cc6806703440138043018201bc1e7846308aa01ec1d98c9b006633a41df80ab015a1a2c3378691031e33741bb8cb5064a0e4c1b68869010e1cc460a43779c020d741bb8f31198d1a461e7846308aa01ec1d980f501ee28441c98cb51c023bd41ae80571f96331a337c07b05860ac407881e518820624508892f010a276a055c193032e31044618cdc8067326c0688027018201bc25b806302f6064c0cb839b188233743408eef00663052031c201008628fc6638c2d064e0ef403186810cfe3c9433780aa815b1c743488043077e02b40f38a3f198e0d9c02540d198ae0344338c1831935034625b839b1e6e034225bc36706e20db46638cdd1e5632d2068c06f0086315c6168125004e0e6c3408eff02be12dc33880d118293bfe1328c9a9def0d740314eeb887a10cc1a94ebb877a228274ac49d021532a626e81870a5d02f607b80f300a602f25d8cf5b13f92a4e10880b894b7116c529c2b91dad291663883bb18d928fe02b8fc093c31c1c18e48c386e2138c0c680e491432284461808511ed265e4cb89e1017e03045db49e1972e030c5ee499797362f2c0628bf6926b03c4496c0f3024123a618d8120917f0d9c7e5474998ae30b46638c9b19a6144c1b3874886f713bc1bd453789de14da341c683179d227e4cb80a5137d1a0e5d480c50d0631c2423c36506d632a2400c35f19611e06474889f010a22fa3b9cfa70e633acc33880d506651c5628d81950a691bae375815c83fb0ac422a81fc8d8714542c2468d8d1a0dbc1b88cac8d1b2edc1b58bb08d070ac407882b901e612c419181208003009c000445f80920d3a1d1c5411e710e366348c7101cf13e4073437d8a823b5a01fc03f06810d0e0c78c62868331d43078c62866303d407b84d51e9d091e27c837f01cf0e8c1a0403f88c603d422a80f7007e039c0118329048e31c41d78bcf065231a41c982b1057221cc3338323108d091e01f8089029a0012073c03f0112001427782c30562115409484d303be039c1c2856703fb3bdc31640e785620b0c09481df09a600fc00284ef179e118c22a80e7021f0ebc2b440e7825230e415880f1057e0e0c60186a30832320412d82470f561fec03f8790811303d407b8f88807f2ea401f817b011231a45e7800501ce31c4062836d021e0df46368049027906760f58a92827b04f47bc8c7c827b0eec2cc8730821f2ea40448c69000a00fc0738c7106da2f3c1c980c51e4623a2073c17b09de0e1429b8c630a36060c621403f811231a45e782c3057200fc28a851b0a3231f4621821118da2ea402880f701e60d8c7c6880081b30d741be838518da3f2c638403f811231a4012800509de2f3c0788c0301b21504073835d06fa0e146368c711e462ea401f8049018a0e4c2b48065028a04f434089eb125a3acc06b833281b3300c0448c69004a00142778bcf18fa043c5d4814d18e203141b68fcb18da0df429c80d9032a310a0a6c4ef1dd5043e01f8089800a13bc01e8c39175200bc1c180890a65039e277853281b3011c3b98f051842107464280d11dfe09bc34180e68113300c5d4851b0a32145c621834318d900163c080d918d200f461c8ba9000a00be0c48c62800b0ac416181e30f0231e45e780d918d200f461c81bf1752009401786c30d8e1a34141833118ea043c6388395018a0dc4044800500c9043e63a8c39005e1b1c1418ba906fe043c0ce8c6d06d2)))) (q (q (ReplayFast.packedGroup 6 0x39c638802500aa31b409c8049005e03c407b850b148a3f2c7998f3f179e030c38e8357011e2fc47598eef18d207747d98c38810f009c1bf8bce8097039c6388005004a01546368139068200bc1c18c69005a012c28b813d0111012e06c8341070631a40168005004a0154636813905860ae407981fd0096021c5f880531526005c00c800509de00bc15884550a8213646ea85a90aca159c640838f036a07742748c39066a1c5c7904087802e006401680e718e20014012805518da04e4024834109de00bc158845501860ef40328f330d0212cc2858eb3066a31f41c7854102b9012e1a081fd01b20e0c634802d01ce31c4002802500aa31b409c8049005e0b0c07a82b901ee0cc4043834300ca19fc2c68f250eda310c095802307362fc402583bd18fa1fac1a58589083a0edc2fb43438a6e31c20fec341070631a401680e718e20014012805518da04e40178c850a1e04f40fe8c7d148a138c79941fd805e01546368005004a04e40738c7106820e0c634802d027a07f4642850f01b215041a18f33077a16241068bf0868703cc0618bf1041a3d320fec1fd190904f6642813d01862fc402981fd98861cfc610413d80920d0a06cc341070631a401680e718e20014012805518da04e402484ef005e118c16182b108aa00fc3418bcf075e006400b806501b20e4c340867f18fa3acc2c685410a2a382419a84d9027a077c27481951902318c62185a900d63212073c341070a00141a0802501ce31a4016805518da04e4024802f05860ae40798fcd071e0e9c34180650d0219fc7598f2506f63ec463e8c39009636645498bf081cf0e04073413986ba0d8c1b3838c80ab0f241ae81fd00aa0cac01283c11886011c1a0802f000a0dec63e81390d9e0a0c27686831e0e2f3a276c35d06560f0407880f71ed231a41b68c71074e14ec04b81dd03350f260fe805517e20ae4195802507820b0c1078c43008e0d0428c802f000a13b45e78f8d079113b60fe82b9065600941e082c300aa083c621804706821464002802f06fe019c33f858d02720f267cd8c7c83fb0cac01283c11886011c1a08519005e001407a80f101ee00fc011808706fe3da40948c69187213b40fe80670d023acc7778fb11e420e3c1e441fd89de0d741b68c71074e07f42b2402586820014004803f007631a4012836306da31b4638851902990096004803f180600e461c803b18d200940178c6313b215ac7b786c68ad713b47d6453781e6030c7a28bf089c7030c77144b78b5213621bfc0f101ee0dfa1e4c1b5012d0dfe012837e8737014c754437f805a00ac6348c390756077404b434380ca19fc7928c210e1a32120aecdd50ac904e6286815d03d62fc2017c005027200bc5d4834318e900be0bd802f01ca00fc16182b901e63ea428c851b0a2a2a4c02c40e580720392017cba9005e30e209cc043000904d673982568157076c1d38094808705ec2318455026a04e427d803303ae00e401e83af07360dfc055804287373d0c056437f87362eec5d281851759010e09a813902f600cc01e8039004a00240eb81310efa0dfc1e484b7008632440c78cce896f327c0c78ce0808701bc1df804280df2fe40c78bf48087265c2318455075e03c402184b717c232c4608806f07260c941b688690ee6257225bc99708c611541d780f1031e22845ea43c9932e00945db8e8517362e5c5e18393077e2eec2cb868d1e310dfe27d8714827305ec1e38139175a0dfc25b8bba827305ec1e38139096e0f2209cc17b078e04e425bc4ef0b490f1e2718ba3174a05f45d640e981e203dc07443c38c9e2dda1d9c3c707662eea1d0c52104023e6a09ac17b026a0e847e88bba874304d43078bac826b05ec09a803303ae00e4004803d02f608840f38fd107360e843be83c3192e32245ea8c9f17ea0dbc05f806f00861a4c646859506f223c21e1c18f17c22fe467084b1017e01bc02183fb06ba0de43498cc287370e6c1e1413582f612dc1c2813509c7138c0c48183186d138e624817f187912de09c83c9992e063461e4139831e04e21e3c3c718a605fc61f43c7830e063461b43c3992e061c62443b3974a06045d1439b831e060c629437f8316063c5d141399776062461f40d181a2333a09ac51b0a6d03a60ed808e81cb13ec0ee814e81a3200466140ad89de15a2053c2b108aa15ac2b484f70c59021e07a80f709a2134c01140638a3a1622019c1d71a4500165df8087198e01240538cb50066310401b806306ba0014669838519ba063403380331882018c0028cd3070a33740c680a7196a13b401b835d056211543408eb31dde0cdc09c8407047616f41d98cec810f0014669837900c500ce031800519a6021c0198c15177e00940538cb500c60d740028cd305621154024838519ba13840728451066e33b420384ff01a219fc7928c2d0e1a33cc2d480ac81a3018c0688033177e01240128ef681cb018c0688033177e0124012835d0e2103460198bbf001200e45f280bf1e1900ce031800519a600cc1c28cdc815b3ad42e54033977e018c0028cd30066021e1bc8cc68067021c28380a7196a00b4270806306ba2e4c0748033015a02fc1cd8f330d0219fc14183c707860f247598f250ebe0cdc19a845f0a5e11c41ff86fd0ed2001475f8c9a815b141c5fe8049014e32d4016806306ba3dfc02480f30b1a) (q (ReplayFast.packedGroup 6 0x30fc67b8667191933a61f08ce8991b32341678a6e99ef1fac3828e8b0e1a199c5b74c9191660ba4244810301f2121c0ed83f919ee32447184cf796a60234679c3d516dd33b612982c9026206940e04ce98e1a33860518bfc99bb0ffc07083c086ff0fa4238837e99a702e46d54c3f8cce27325f0c29d03d915ae0648be10d2915163868a9a88933a2c050826b0892042a103c65d18fa15ac1188545061e32141758447187e081c4bd8a73171a2dfc168807f078a24d435682c90dbe06940e385490aa2375c5af420784620bac1034ccf81461d1a103c121061e03cc1d482c9040e0d2a2a2c56b0cba31f46568c9b04620bac090831301e602642bf82c90a8a018a663caa9170227345ae869f19873e441ab4bf197e2279a65fce971ba915ae648856a8d233e44386456b8cba1a44642856b192d32262c185811ba915ae16886670ad531c62398c4187c21d1a375c0990afe129474b87588ad72be42b582f513c105060a082588d530c5c2c182110a4a1baa2b5c6db0d360bac5378977193e01fc63885c90ad51a466488c9705ce197463e8c89195a0dec4968cb50d2231041fc8b531c611a461688b5f0d221aa2620c92d062e3a3c11a81211882026265ac2d115f22d7417a86a98d520d5a656c65d1909322632e8c890ee632146568c969963199c5544cad85a232b434d870719220c72656c7030cce327a654ca47078a2bca64fca6f078a2dea638c485090631c22b5c63104b215242b54179863212940bc4c9b8cce2e32644cc89192f199c4bb4c8985ce1974642837b191232463338c8d851e2be2644c2d10ee60c74383869b06ae199c5ae4c858cce2e2a640c3e1019131f630c8617171d31e60b183a898eb0c7416782d1127131c6168875506ae0f1452e4c6d85a20d5a634ca2f02ae2aaa631c2f90e19315e3828e8b0e1a2dca629c1c1188704c412c4c418afe160c10284a30bed30fe49a8750987318740d682c884d703b474586e304d61a923b4c49d0ed130de539866f12f530b64e6874513253086537866f12ed305637381f496ef2ddc5544c11925202844a04c038276066a5fece9b0d712fe64c9866f12512fd651c866f12812f0e5e18a4697e3262434f8a2a975319741dc46758602042a2bdc0a5163103d607a82331d1d02c60588b1884eb07b415282748163028417e82e707c215dc705895d0d72069434c86e70ed603240fa807b02aa055c4fe813b03ca067c2a4852b0b4502be05880ae8aa7051412c43b98cb22ca2117cdab1b26384a116c23101e20ba4077825309fe21a40a78dd100722ea20acc13104a501c605282fb034e0b6c30980eb08ee01fc3a3866f0d4e1ab437186a50d321b7c0f681f3045a08bc06381c7038214340ac857b0772154c01580710ce91a7e05083010d3d2d5e1d48b5702e92f9636f86ac97c33a2c5d64bcf81360d2a5e1c66f12952efe4a5835715d52eee71a86211c712ede2e58256975b268c577849b134620040854ba9889a040a5d2c54907592e8e39486a097270bdc17c899896ef02844e6417982f22d5e029834a8bfb15dc4e042c3897a17f2157c2bd055e0b0c4234a9387c2032a057c0af0045291653080a3132516ce11a85b29423202c40784d893cb221c44484d893b7099c40049d98cc228b2338c2e7090f121c338498785ce3a3c74e823509b1257670583011a1d09ae0f6826b020d24be39486a11631230e745810a916b01ec08146c18bd61b02450c2c9034a071a434c3170c3217ac2f388479d3a3dec164480195de028c4d147eb85f20bd44d147dd80723e4a3b9c2f70ee51e0602981768ee70bd4540476d846a0b223b4c0a102151d564b5835716ad16de26084bd0bed096e2db825a8e93279c5108e0b13111cc61648e9d035a136238ac7151536028c4cc4717942e0d5c4984715814202944e045cf8b9e2882388ce8d063902365ae808d12ed1c36051849b02151bf62b886eb894a0c6432146c78b061362360c5e709b11af604186a187aa1c0234fc49702151a4e2c0838a877b1af41de469185ee0bd4556875115f91a3601c8f868d17038424b81088ce30234081466f88ee39422dbc2bd03c916562db87548ad704c40e2425185d2040a07bc0f704a1037e18080de81b30d9406c45438a1232a2068c36b0a85021e04380d080c301240304563862638420d4c3d11cf103be174825680e303bc0384127824e06a20b2c21702c90e6e16c84b284f30b741cd405180a209e2228c03508a114e6027870c868313ec1a0453785ca373a287c4891c850d6602b835889cf00f427344ed861a3c2434f863e82cb0c5c2c181651d49138e67b81c0896711d473f444b88ea1aa473f444785d6172412b43c982c63d42167c2cf06390f162398e5086af11d41ab43c19dda042206ec10b01ba032a1dbc30f076d0ef61c4847108950ea6188827a87470af4156813b03c101ce108821300e61a821cdc47701fd0e361f480c8870311d4040837f81921a5434b8e8b0e4e111c085437b8ac6375a1abc08101fd0d2e18c8f12868709840f64341807207740a94331873e0ea423241fd89ee0e8a0aec5170a7104f62a081398a3e1612073c0f701e602cc4cb40d980a20f12044c32b1b81021e4238cbf06c232b202ac0f501ee1f6c3ee8022804b00945d4404b80a63d12012c341000a012c012837b18f9009600280870096) (ReplayFast.packedGroup 6 0x72c0ea85c317aa07da698c64d15f134360938aac86ef0ddc601c9d117e319344e6437786ee28c45f0c64d14590dde12f837702e6364c0b8851b0026002402982e706f6046c5f0897b01222ab45c68b5f010202842968d6686ef1e145f08aad171a014c173837b16be0fa40ab80a105fa046c4bd83810522164471183771b4d2f8602982e706f60bf408d812701421da40ab86b50d72305434d86e712ee2d745f083568f0b0b9c3c2899913a227342ba8bf10e66268a5f8c9891332097c0ab8bf1173705cc39c851b1a6238dc0c78e408f0b1e1402982e702360dec19182f3060e2a0457e8aeb15f2252c050876901022a4e1f48bfc8f0b014c17382fd0f0a279c2e78a310ed21ad435c869b0dce28b42ba81f306f60a7408d87168f0b097c3c2815502e6364c28d8f2a8f0b1e1463e8aac8f0b0a447098157024f193455441078e2a3432029c10700a6049c1848e2f062e1e123c3c0a31631049e0298127061a2ea4083478185ce0ad43ab41279c5e1e0402982b505ce1d5c093408d811a191c4bd412780a60c1c54981550f0e0c2c0838ee302e6364c28d8de117de02847834007824e001a549c7871806041c029830706163bb43c38ee3152637845f7815701423692549c053061602e23c3c31f00a51e065968645020d1dfe2508de880a738bc02987868ea3028c54944b78e1a2c62243c0f303561864354875103471e041a5417586c23522029c05304323cca0b7c77f0c45014e5cd8e2f05ce3cdc75d80f702763df47178b9b1e6e3aec07b813b15120b9c0b789ab02420284243825303462c4c1d1851b1da22ca402983e9029a36b20b7ce2f1e6e2a2457082fb17363aec07b813b02aa05e459681a30a363b440298e7881ef2a24426885105ce27f479f82310c6e26ac09080a101e203bc61c8253028e03dc0b784b704fd03de0ba851b1e6203dc77f463784622a240aa8f4f00a60d2c13f8b19165a175418186369e9f08c40ba852504fd3cfe54489fd02e6364c28d857b1dfd3aee7178f371d762e6c6018e2f1e6e27f4544815717362fc279bcb9b1e670b9c1914eff9a0e3bfc6d54f319756319c0c78c769e571c54783cd07045e3bfe0c78dae9d0b347c6d280bf1ae9390e7218c6681ef03dc0594e43988a060c5d54cd38e2a334a686cda51a0e060c6d54c7d82ae2fc61488e128aaf1d8c2ab4b9b820e0b9c63e8e431e0e3cac1188bf11dfe09fc292817500a63b7c5cd8e851e312e6e6868d091735343630c823105ce0b240e582529a1319645bb4d039a0634240c58d0c9d0b051c2788254973701bc5cd4bf18462055417389e7145a3cc42e789890602191c51886191c062fc435c86e703ea07b42b881a51d0a3c22798ca2d0c8e28c404c83fd87fa0d2a795cc7d1e0e041c78bc7391b8e18f476f4f0782b23c1c77f81071e2e3c8e32c8af89e2f3c5c790c65915513c6629a8f290a2e18f278bc1571e1a0284788c2911d353c3632c89cc9e0f31f478081069e0b10142324eef84f23a040634bef9dde2aa25f6cbef17da0b22776ceed15f13b8e7718a2c9e0319645164eff822e390a77bc67b0dd13bd62bb8b729ddf191c5564eed8c8e2bf2771c64714613aee0ac8ae09cf3128c5908b190bc618da721cc7d04491e163228b2c8c6f15f424c8e050f0a18da63ece2f043a1e1e5948659020d1b4e2b88ed684c70f8458c41079c5e2cac1738e79139e041c1188307064608645558b8b0602098c24e8769182a15d435d81550f0e09f42ea863684c739e44e78e2f16560b9c08383070646086455580a106022e2c1188e43145e31f45c78e0317061a7c35c86e704c605540ac426383ea07b42c881a5005e0b220acc23104f5041e73c89cf1c8628bc7178b2b05ce2bec083832306122aac63480a1052208ba083ce79139e2bec17e8e43145e38bc59582e704322aac6348b8b182a2e3c18689cf15f60bf45558c15171e028434282a504520a6c0f684490dd21b4c35d810704c614b40ac8190982b02843b48575182a1ae2342c0a10d093a6e05c8da68d0b0bf4148810d1706128431f8ed70baa15c434286f89d0b116c1644e7f8e72371c31e4e799c5e045c5954e43827638bc595821d05ce0c8c15a82529c5f0c6c03a450d862e1432704ce0915dd384604581de9c0b15f47024e09814a0f6c0654e05814a07d2700c769139d31a66348afa8bdb17b43214dcf8aea343a5c9c2eb172537061ab8e5114b9310e62181c49b43264c1e289c69b330bac1bd4cb59f221da25dfc94b05a22efa648ccb512ed32363338af883df3a2c3718769139e0ea40aa81ef0afa2dc203ac65100e932162a4862a9727122412c810303ba18c24c3c0990a1b160c2c08986888b0bac12b443f8db203242cf8cf086fb15240e3422d84b2095c27d82b506fa15a2103c3e116e101d632e8c7d040e03c41748c8d046203bc12984ff00ea1d441168489020600e41e4814e845b08c407882e918fa0c3c164875104a603bc27f8b8f111a21a413e8163041208b203acc8d0462081c07785b505d2094c078865d18fa321424484470206044c03d8b93116615240ee80e502f601d41648313155a27445bf8a731c5e02840d386d90dba1b6c74586e30e6e1c1c08581070d3e07cc0f682cf087e111428681d9081d17f64cc85fd139932366568207022632446464cf78c7a12842fb4c8d8fd6))) (q (q (ReplayFast.packedGroup 6 0x2ea459543438c2a0d0a0fbc1170ac617240fb8d051806344c49489c7139a11cc38a8c411381344e18681a70b920b7c05086d31a2634864bb89671a3f15dc4ae4d138db21a9c16c807f0eaa071c686c5491bad1b4e1808e8b0dc6042c0f9848b0da5300e0fb8d050b92014c4618c031a1a02840d382d900fe344c5c68b7f08e60f143a386a70d5a1b8c36f81f30b26071a689c7690d6a1a6c3268c9e9a1b25ec683c64d12ed1d5616c83c50ea934160fb85c912822a8403f83c50d5a1a645548c9b8e2a320454d4741863e35ea0fbc5c70b86172430b82df00a624e4407880b132628e453280a1060211cc537864d14e60c34770810b0d6a1ae435b869b0dce19dc64d845b094229a453087410aee257452381a503ed326e1868ed709da15c46eb81f3053a3702358cd691ac214942f94563822e16d402986b10c4a069c2b189cf0e922fe45f28c2c8ac7014c2da86b1034e07bc0508301193625e45c5889105b2081c74584490d3e2bec5c182310ac5081e34a82070191326e64d82310ac6377c65ac1a700fe19bc35386ad1d161b7c34f87451701326e6ef826b85b6184c18080a1034e01fc33786a70d5a09ac36f874515f118960298a7100a610fe32c8a6e84db374c03341ef80a6230c63e826d0c4a069c0588231093a25e45c789cf03de2e2c44882d9014210fa24ecc7d1186378424e8c9392f6191c4bb449d834e01fc33786a70d5a3a2c36f87690e8a2e32136cc7d118618946498979171e273c5c5889101d60b642ba849d014203242cf826c992731f40d388c305b6378422486a71842191c61b43438ed21ad435c86730dce0d0a63eca7117ab191453946b19556250451c8aa917ea11dc16e854f02df1ac40b74b93861a0c8a5c2cbef155526ee03f8eee930f341c6d581891b3924b665a866e91870c0418189d0912329c403f89788f0b25ec03f8a728ee33484689818b1a4d1d264c9807f12511cbe0ab86fb8c6e3412348c0eb0d5d19c65558a8113322fd454d82fd0d2118de0ab8da70312366a312c6951d1618947008b8e8c4b1a5c34d86951d162fe43b48c368bdf3e4474a456b95f62f0c4d18aef0d4e0c0424d88c28aa72aac4a08a3917ea051e03f80f58d5a1b7c0e240b195f62f0c57e89a30d4e0c0c745876880e701fc6b1405380a603d4287805305ce01cc09d80b1041e156c2e385c3028e01d4428884d165213640b28748890f194464d4409894a3a5a1e0c3d50747029406440b181ea01cc09d814705ce01d40898a891356094c1188ae101622ca207ac073027603d412c43458bbe0ffc24b83c0841f06ac10b81e081eb014c6cc8147024203cc03a8053109a0b9c594820f0ab603d2107c14700ea255458980731652048409d82e704a602041f4814700ea01cc11883a315c2085c54482fb041e0d5c14e8b19014a15dc0648ef703e5083e35686990c9a03245e78b2c83bb3a0406640f781ee37cc3978d2e81ef17bc0c3818d1bc903d6312877081170bf406e407380e6051c029861700ea0774045823101ee048407983a91d1e18da045c053028e01cc03a81dd13fa0b9c570820f165203d424481130ce22e4c4d58b13020617242e380ed05fa0fa40458b1d068a0a442388b1907f2126c38683891b8a324c72286b508121bea07ac14700ea014c30b80f5109a214409084870aa602bc789888e890f014c30b80f3028e21442e38987111d083e0a3822500e5077615a80f702420c5411240f785ce122408181d504a501ce0a38075109a214407b80530c2e077407a81ab00e62e4c2a98121015e083c243888e80e7051c03a805301ee077442688510c2e03d40d582e70b8e1e1407884890ad6040c039850d111f1d245944785828e21340d580530c2e0b9c090892d1d1e093c0f0855b0c4a2ca43b8c3110e91077607b814700a60b9c15a831503b90c4630b857f0132129428e8cbe81ef0c440a3807513fa2a2407b815918fa2b82188c2b5028e014c17387710622077609084890206094c0ee88b28f0302fc695477180a609fc0a3807513fa2a245708b2902ae14b41488e330b4a384a3a4c64d1659051e1738147043a1e0419145ef9a2a060468f414785ce051c2c3c30904320c8a2b5c2e7028a3842290c4cb09a216121dec29115f90e06290858686ef34c457e4147822e014c173811b06f6051c2e78a2d1262285c04083e901921a5414fce8b0e91051e029814704fe0b9c186837b1e320a7c4e6838113750a7e0a3830d00a60b9c1bd827f06ee3c642f7870302360c04050856b053e14b405c83f916a636f214fce0301da25dc5bd8b5d198e2e0414f869f092e0ffc1de8b6e8ad7014c173837b15f22bac4a583e9010215aa2f7caa9152a0e0629683e901721c541fc8dbc86ef014c0a3827f061a0ddc4cc89cd0bfa3c643b8437784be39fc029827f1e320ddc05081571e210dde173837b15522a54148852d07d20fe4726427f85ce171c2af862a828f014c173837b0236051c49889e70b9e26245188a2d142e02041808a931d29051e601805305ce0dec1bb8785063e046c68683010142051c4478afd11222e345af897b04620fa404083810192152434a862b1b7e3a2c22a869f18722e1473985ef04fd051e05083010ed21ad435c869b0d321b9c698864d0462014c173837b0e06185c4bb8b5d01020d5c063829d03da094c12b8183028e) (ReplayFast.packedGroup 6 0x2ae1dc870300a602ac072837705fe2f840dc80c302d906e602d817f031a38742d28e4c82db19344e685ef193d02b61bb829117c101e61dc8053012a1d8403c8a73171a28c45af83bd0a5a15446c18d85015a13bc7a1407980a61d8404a83b90e06352403c854902da02b42678e80815b15a405685c71b0618246c4416d9b261d5435686df02da071203cc053012a1d846a4814306120ee417583230e06185c3158dbf0b86171c22a80791b0a0ddc17f81b91b9e0b240fc81fb1aee361c2c88635145a27946c581870a2e360a0dcc0530ec202545e986150452093c6b881bd03721a9435383a480f3014c3b0809507721c0c6c982d90eaa1dbc35686df00f206940e0816d83122f8203cc3b905d618ac2e385c3028601e404d80c916a6372457c407987f201e410a8ea11e520984061816d1ad109860648d7913b6364203cc3f902aa169403c80c30d6205b63018d6680f3183c6c64023822e008c4e88b8d15fa39e45b9402382360ee4175861f1cfa375c75d802300b301fc68340238046340401183b905d639f46eb855d02860c24191811b022e014c05583ab026e0af403c8059027b0854063cc031e89016609e8f7900b101e638f85a500b30e1c59d8d388047014c1dc861f022e39f41758dd7090a18b475d854902860c2419187030236185c6c980eb05b2031c04d869d04c204bc15e82330ede03341e78b3b02da0854290813d1ef20e1c1cf833b00f20164011416d8ab2157438f85a5070e0ca41cf833b1ce601e40b6476f8d2e1a6c1d2c64d193d098630a8b9706ee0b240fc82ff034a33f413083a48d3b014c08b83b90e06046c6c980c7013639f41758dd70a9215740a18309064602ac1d58137057a354410a8571027a3de41c38b3b019a1a5c34e869b0ede3afc64f4d518e3e16941c38b3b0c1e3542063c0c70d2a1a5c745869b1b423a561828e949d77193475c4e7d80a6046c04a87611cfa3402740c4c70be6362c31a85411b0d39f6029811b0ec235241dc8703022e364c3aa86ad0d3203340638b53100237261488a2c9b2724c4148894a9a9319345374ced9b362dca5a3cc9f1ca2252c5a3892897f329cc5c68b7f16be25ec1e28e8117f12d1e6cd89668ea71d4c34a4b3b968e2dbc1f78b3a968f0f845a349c785fa37a42508e7c8c87366c58c43b98772190c08b83b90c860ee44e783b91716271c16f805314e208c408d889112f20b645b880a307c2032434a86971d161b6c3868253054637221dccced00ea0ee2676c11b028635244e3830f00a610fc76f8ddf05b6186403f866f0d5a1b7c676845b1e1208040ac4ced85be0c3c1188cec97f30fa404180cc938f271c029811b022e2fe40298f0d1e46308632c8d931841371676f8b8f0c9a2e2a5fccafb112237144e741dd8e9227045fc89cd07c2077273eccad0d162da2045c993148e29bc770808b14c139e624d808b81460f840454e4181462dca71bc4cf098e17da3a9cebd0ea538be11883c8968f0f6c5a34e239bd218f42508e118a4a17da321c075165505b60b6802284271284321404b8426012c1084e01816a39f26f9c2531886053a6e9c4fb0acd35266a489c69b9f187479a4dc5971637065b88d9b81460f845fe8cac9b33131c2b34d938d4e3a2c6b0ccad16dd31e61188c789a93050c698c2df1d9932b617e870c8edb186c3b64c9f993e25da2b1ccad0ac534be555865d15111d9e60187668ec31d8449c808114b906ce325895480ef01dc0d94d0f9d3a341624480f111660c442a08098988312146eb855906211d8603f8760954329cc3258a4e85d313ec12a41ef84ae310c78d85ca826f310c09b82528287050c17480f1154218646208489116607bc18c80991d3a150418841ef83de01d40298a89149e2ca44d581a70142347c58c425189120942620c1ef00ea3102629c66114dd310e12984ff04ad31060f78562954307bc55081ef00ea07bc3268b28954301d459644db860602942be849907aa0e2426d496b95f2347c5774961834e347a447c57714c10dfe050837e8c4b0f84530437f9b9e1da20fbc5711a1d07be08d81438c4a223c312894100a624e40f782eb03ee1c0c315862d12d61524226848512c2020c4bb8aa1061a3c241918541044215a40a182550462252c17d837e954318940f781f705d618b4242896112ee014c49c80830c561524381896b128225ec181837f86fe3b1a312caa1188207bc17581f70e0618ac3168549090a18946824c4180a62a840f782eb03ee1c0c315862d0a921134242862514de2974620822d14e5310604080530e0629941818ec306ff02841bf4aa180a628e403f81ef05d607dc381862b154215241e286ad0dbe310a312c2d900fe069c3aa826b97ca071a0f7c1ef111e0b7c0f789790c26014c49c82db1282069c0fb811712ce24a470580ed06021ad4339822904ad07be71781f700a607bc5958a89149e0b6c337807f034e1ab436f8c5283df045c68981ef061a0b7c0fb8625034e095c620823104d6273c693c0a10da509ae1358f0c9a273c8455541ef970a045c0f74c4180fe0b6436c8c5284c7069c16c80eb0c2a1a9433986a70d6a19bc70041f783ee098c447c07512a9098e0fb8c4104c634122bdc487111d098e03a8b2900ea2a242e48b1d08e615ec13187469a0b014c03a8a4e988307dc4e34c0380123d524e3c0750ac7)) (q (ReplayFast.packedGroup 6 0x6ce0118ad7128e29ec4cf8a4115b2230c49641738046045c33887150ad60a2456b8829105a251c038ca4100e22b320b8c08d00460c8c179830d061604f405881711c26055c53d8a39128204cc03f8def0ba61d02058c0b1150105c60118289128e29ec4cf8a4115b203ac16c80a1034e0d0a046c08d0ac505be18a8eca827b05cc26484bd0b99041e0d9897a81cf27f44ec8a2e819738cc0c38d2a817f02fc559829315c102fe144828d157902362c3811701190276756824c811b023419185b5004602740d280bf13de279c517898913ee24c451685cf027a0b5c115861301da0c0436984770d121de437386230b2207ca05fc1a5017e39fc06581bd1555032e0d280e70196268c050896a8197073c0e581a50172055c17d861301960b5c1448c471b4e151c05085fc8197055c011899f15aa028436986371b521a542cf80ca81cf184c0118a7b12822a044cc82d7045603ac17e82a90d76151205fc023017e184c7768bef1186055c073899f125227444e682d701d615d42a340e78c2603b4050816d03da0b5c11586c4813b023419185b50046027407381e50a92041c4f78a2f12620b5c23b8623053e1de2083c4f70a92008c01781070c320b242d685cc820f008c05f8eed020e05c45f781571bc202840b682891896369c16480b3003610520b6c02302b32b643238ad4820f008c00a84150592186c2e640e78b6a01ec0738a2f126228b42e7814302de09e2073c09d01ce39fc03d8023020e05640de8f4d02d906f60118ad715f631a44e7822b0d0905b60738e7f00f616d40b6894b13462be40a18279014205be35686990b3e03220b6c1571a121bea0acca8113322aa46cd8a9a820f186400a8415078e0732073cedf017d027601181d51f4200f40eb800b001a00240b880b3082a039c04e86190592115423183b481cf05c404e861905920fe4073409d827a027405fcaab171e0c0c0a0409d9dda2fbc0ab8bed01423782046c5b500460adc179830d06160c7c09e81070a9202fc1c781411dda02740ef807b011a050e23b82dd02de09e204ec0e51f42002c004817101663a1404e8157051229ea0a0caab18d22e3c4e78c151715041e0f181e100723e8205fc0bf001600240598171020e04f205fc13d00463e840ef8f49017d04f67718a2e826b02844e740d5803a003c04840bf8e2a261a055c62514dd027e6c08d39017e36da04ecd7b0f0236aa03ac5810d8d014e1fc80591c61008e029809d0226008c03a89ab077209440a1809f1c5e2b8204fcb2900f6190a029c02300ea014c1dc82eb013a044c128816d15c201ec4d58643165102760118075028604840558c7916522b840bd895510a20c541dc82eb0c2e03cc74e809d0c5a050412b844d046602bc088409d80a601d452783b90e062c741e286ab0e6e1ab434c86a70e7611cc03f884f1096050c18a85b516320f843a380cd0136027404f84a3164212542ef83ff084210342078349006a035413640ab804601d4428814302420c541dc82eb0c2e03cc74e80ab0046014c03a814307722b841138b2913fa293c4aa807f02420c54175861701e63a741488d7b012a19346208b2c815708c40558dcf026904361fc8059012a1d846be40ab82d6056203cc3f91afa01665a98cf316b9008e0a1830907720bac30b80230646086c02c8231037a36fc31685c70156152422d802f14b618fc3f687ef0b021b0202cc3b905d6008c08d811700a6070c0978229057a08d413080590c5a1134242822c80b3050c18483b905d60c8c130821b00a6171c78c813d0536050c1dc82610b8e0bfc02980590b0639cc4f28a110f6620ec43c807f1b3501660a183b90e060c240298f091c46128410a809b00b201e45778af9129631c4579407980a601640a183b90e06271c35a869b073e01e403f810d12e10e7e64f8d9b168e259c2398b6480b3291c02c810d14d10bfe18484d1098e160467b84ec827b025405685591ce6160c711813c84c3050c1dc830905d6014c3158dbf1bae171c22687611e1218fc2c085830eb227943e7883b1b3621e20e1c14306120ee417580230646185c0de862d00a60ee430b82eb02860c240118323043606f46df8549026e046c08b85c30b8e3c6413082c9034a07ec784863d091612842ea82530262070c14dc9a3131227343a482910a5a360a0e1c3b90e06014c17f839f038a070c03c807f0536252c4b38de312e10e7e1dc87030286014c36c86e11d163a1c4e38ca912950bfe5238a6514d20bf466e42618a92116c0178a5b0c7e1fb43f78758837b0c2422684551f063c22011c14307720bac01181b986123aba056c01f0022023a011c11b02860c241dc82eb0c2e014c0118231088e05b40568a73146225ec3c28b7f05b20f1435686df0372152401788a08373014c51883b905d6375c4bd8a7316fe0f1435686df0f0a2e345fc8b5f0aa236140c481c4815b008c056814307720bac18482310c2e0c8c2a48be1005e02aa0b6c231026d02b61dc802302860bac11883090c2e0c8c6df8455015707e40ac40799b2601fc02cca4705222772011c0530236045c01189d1171a2bf43c28cec80470ee417581170236008c03c8dd70c3e3aec02c80530772187c08b82eb0236008c03c8dd71d7615242ae814306120c8c38180ad01562f840b681c50dc23a1c1d2416d82fe06346bb85a51b05) (ReplayFast.packedGroup 6 0x1ab436f807f034e32d46164179811604f424e8b851bb605c6187814784360c8c15683c8827b045c2b140d3834e0bdc0f6867302aa08a41d440cd852a293a03bc20b00ed031e35386ad0d4a1b7c152823d0381022e04580710241022e517811713fa192c518893108ee27741a5809b0e8e28841f08a2c80e3051c003c1170116008c0388ad712f22e2c4e782d5000e0864538889102662dc405183e101921a5434b8e8b0db61c3415181c0800f008c56b8171000d01c60458071043210fc06981331bbe19bc35686df0d4e3a2c03f82dd02f101c6003830700460c8c16582e1027a01c40668dab087e01fc0638d7a819b008c52280cd00fe030c6bd8e310ba602541d38def1c6a04cc2a78ad4827b008c02e8023037a07340c4813d0366153c14b8ad4839b008c4dd813c837b291403f866f0d4e1ab474586df019a06240bcc1b30382153c15189cd02e71c345b740cd948a19bc356869900fe008c0ee80cd01462dbc566859f037905c6183832305c20a5c0e64071928e0c8c1708071127104f614b8a40826b0a5c56c408b822e001c011808b15ae2aac4bc8b8b139e19345c78e0317061a7c35a86b90d361a6407e8b7d026a017c21d8b48826b1d445b8408b9bbe001c04580d304423b7c79082970cb2380c23b82d70642008c4e68b771702331c180869f0b761ad435c869b0dda1dec373827901fa188c03d8b7b0a92120405c8dbb026a15c40f981a5054a0794098824a826b3c2410184571ea60ed2073c1f5054607c2069c0230cb22b52058c1891b45022e08b8cd300461c5405c860b0c1e18146d98daf1b6a15bc21d84f102b901f61838ec080bb0a5c4a34007800e039c0038931145e017417089dd0cde1a9c74589f7043e05c2003c56300ba008c170832100fa017419082e10046001c4a3894b12720a24038c1331bde0fd46888bba800f045c02e807105c2022c0f380068117008c520866f0d4e3a2c0118ab3022e267c6568acc80e30174165802300e2048405f808b15ae2aac57d8c6916560bec115831d0e0a1b8c37986f90baa2dc40528e0503ea1bf45c7408b80e204841128023026a1974570407180ba008c170832100e201f656b8afb05120732038c05d05c20c840118071128e25044a5893905f6055c14481a7045e384c630822d02f23042038c11700ba0aac170817301d60c84038807d1502291c5e180b11346069c69386a680fb01f473f8e1302ae19c203ec0d300fa0bec04540d38046034c126813d1c25087e6568a2081fb0b5423980d701f907a65e780c8839f02ac1fd8e30839b2b5c5388891026635ec2e98dee839335844e641c385fa1a2a0b8c1171311017602e81479e0228ba02ec56300ba0c241918219028e2e2c448811715f637044e7414780ba0c241918219022e051c0f38171000f051c6ef80070c4210fc0dec133036701fc07a866e82e3008c0b8414780462acc4a58af9148e2f0c2a78133028d05c64a38a4115aa267c03f816d9b362b3202ec02300ba048405f816d15ae2aac4bc8afb165608ac17d82d1063a1c1437986f90baa15fc2ee8b8e82db008c02e80bf02da2acc540894b15c20b5c3b9831d0e0e1c2434d86991d12035c579843b15ce017c704416d8046017409082250269050601e8f8a826b02fc69781571c2605e46ed405d80ba2bec0118ad7051204d418f811715f62aac17d81bd028104d66348aab064608bc1858134820f1aac377824880fb188403e40d3836608ac65181cd05f608b40d38c7c8117055c116822f1c2607a45cd407d947204cc2a9405d80ba01f408b80231566022c2dd8a811346028405c8dba8117008c14b8ab280fb01f414885bb01150236070849704e61cf4084408b804629ec0ab808b063e045c0118a7b02ae267c050816d1cfe3a6a045ca7b064608bc18580a1133d01f602e82911e42055c71c8e25063e3c5a02ec5b5011a01744ee8a2f126201fc0a1854f1459017604685b500ba291c57d894b00fe050c2a78af880bb008c04683f502e216d402e8121017e01f456b8a71165608ac09982d305ea0c7474c824a80fb008c05f85b5039e01f40b7810705ae08ac0e18aa080fb37bc0998c53149d01762da81cf04560a2402e8a7111222e2c09982d304961bc434c86df038a167c2cd805b039237ec1c28b4880bb16d41848323039e0a2411581e705ae087c0b78007127224a44b3813305fa1c3412586ef0d6d001e16b82890456070c23b80eb05ae184c115880d1012264c5378a6101160bf43868d9b0176017435a807d0d361dec3398e890c46034c2a58006843f073c16b82890456324c5ea81c38266070c33741cf80462b5c4a38ad5148201fc2a7814282e302342da8023039e05c410f80bf027a384c634824d17862b8434d87730e0e31d2126c02302ae29ec11581cc839f008c4f789dd13ce28bc4fb89310456069c16d866f05f6184c3484171811a05c418f8173039e39fc08b80b90ce21c546d381570ad5073e0468171063e05cc08b81ce80e3008c56b8829105a251c559807114f5073e0468023016204f40d9822b039e29c45558979171e230c13141cf845616d401181cd02ae312c62481cf082a0b240d28c47118608b616b861304561b5c15485470dea3a1c37c8635186d073e0ab801b001a00540a5808f016635dc39780a10e91073616b8a3917ea04cc0e1cd730d55))))) (q (q (q (ReplayFast.packedGroup 6 0x1340f9823705aa2a241bd8b1301020d5c356869907822c6211bc56303e701340f98219024e082e1868ec0827f082c0d586a9013215fc2c085b109b208e429e813f0036003404881de83e7049c186804d05c2008c0f9837b022e3b3c49889ef142e0b5423a808101fe0a7c353422d8ab60c420f9c071024e0134170821d172507b6356869907822b32093c1f3024e121c596412783e6049c02681ed146107ce0f98127045a08dc02682ef0b0d08de32889fc845b049c026822d024208be10c8eda845b07cc08b8bb083d308b40f48abc845b0a541458ae0843f08dc13e420f928e020456441f383e615ea105c4d5004208e20f9c127009a07b617081b8839b083c3158eb5027e071e2d681ec824f013401181f5024e24c44f785cf1462262416a8e950d6a1a6c38b81c702f22ec20e3c931004627bc16a89890b9e3a5435a869b0e2e0134170837b145e191c5164127824e2ab40fa89d1014225ec0118ad905aa071c5af808106ae1ab434c838d1719071e02681791b89049e68381271b8a07d402681cd11861da435a869b004605e40f98357053a0b540e38ad483e719345ae41cd83ea0484026821d03ea27342ba87150172162c6d8417985de0dea055c64d15a902761c483d50795022e06b809c80fb087403e404d809a022c05589dd02f229bc0dec667149d05e617281b882e315445d186ac82473a2c0e6404d809a048c071ca2d019b199c4fe404d8246013403ccc9712a9013609180ab009a038c09080cd012a01fc03c40cd82de05c40118207019a0bd416c82870896324432a8b5e819b01fc5df8af915d61ab42a88729019905c603f82d916522c4c25984750aa224bc35640e3824604840de808b009a01fc09180ab01c607cc646857f0baa008c0b8882b15aa2b3414783e102f105c617a822b050e0b3c6bd87050de609c40aa8171069507ce03f8023157a21345948ae116320f841458179894a03cc24286171c6235ec1fd83a7073a18a471a84650b56166c37585311c6505b6011899f02da2b520adc9ab1652190c57040e3824615ea026c179012a01fc09180ab0242058c12f81e7020a01641fc8d791ada01340ad86cd1ec2038c6b541798156048c04581bd0242121403f802302f206ce55e866715a905e60d980f302c6185c0bc81f30752129404c857f025e0ab474b8c8882f305e46bd41f3852a2cb20eec787135506f609181210156048c0b7857a836718cc2bd417982c606cc1db8171843e3d52091c0ab01160b9409181b91261048e08b80ab01160b940dc898900fe0b6451681230546288405183e10e8e032423386971b7e1b6c1be41238156022c1728117037228b44c4807f19d22882066caeb15de11d435040c78a9236fa055c08b019a28e40638993014229bc05d893902e229cc05581208177008c520893905aa1d8452e835707d23a0a055ca6f111e0b9418080a10046290416a80eb1016203c2428dd70c5a15242ae85b502f21ad435c869b0dda1a6437386790ed603f40f980e714ca0a9415385c109da29840558ee1094233a43a883cd0b463afc53480bb0692092c091800082e328e4180802314820b5430f87690d6a1a6c1ab8a5d090a193475c8dbf0ca2293a0a3c2e50c59033606380cd0241034e050807f034e051c34b86b50ed2034c06485991719033606381bd00fe0b6404582e5018e008c066899f15aa29ec05081a7038e2b6418686d302e21b6467841c786020dfa066c0cd1552031c03f82d901160b9410582a303ba071c370867b1935082e4cc807f19d22a6a0e7c51909b1033606380cd0e2a01fc0e78301139a17f44e083e101921d4c3a341cf8e2a069c10580d30d6a15c42fe8f090916042a066c0c70e2a230c06680d31dea2e32066c1a7018e230c10586b50ed22fc2063c0c71472045c52782f70046290449c8223019a31d4383869b01fa299421d81ce843f00e40cd40d3834e082c1ba40c7822e008c11181f5018e251c4a08955052a255417b81a70046251c1698c6118ca0b3c38287070dc61a94115894b179e034a063c1170046031c56a80230cce2af20f4c28f1565031e0fa81170446031c544829500fe07a2105c07f0d36051c2218e50818f07d408b8223018e022a0f4cd7b0ece0d2a0e0c009016d031e0d3807f05b203cc04c8571018e0bdc17d884d16522b840f483571626310415683a90696055404d80e70dca1ba436d867b038107a60d3807f05b21ab434c86df0383071c2cf81e8818f02642b881a700fe0b6407580c71ca2110c0a386e5179e07ca063c1a70d4e1ab436f81c1018e090411f8c650d49081e55e8ad50caa2b620fac1170af5031e6e18c0505a6031a0f8ccf117ca12ca0f6c4830ba107762a485511bae2a520b8c5490aa2375c564414785b203ac34d86db0ce603ec09ec23f0381022e09e8121028e2e2c09e89cf1122022c0f6889112f229c44e781dd02e22aaa0f6cdc115f5077616c81a701420c041038e8b0dc6112434f8e95021607cc57d8b83171e122c2b883070bd9073638282ce828f051c6ef41bd9252250460881a71a41051e0a3843e82f3382c5304147827a23a409e81470cde1ab436f86a71d1601fc7868c2115f22eb41518744828f04f4045814702f106ce15e83c8828f19bc35686df0d4e3a2c03f814713562ca43a282a3096d051e1898e030366051c68941b38cde) (q (ReplayFast.packedGroup 6 0xff40c880bf0196384a0d1cf191ef209ca0c8c2ef013215fc0bd83a9057a06440f08f7901ed06461778159002200e411e81e282b33e840a884fb0c55002e00581c0826b01c4003820b015502be0058009016901c600d817b000e02ac05781d303ae04d400d817b00460c340388dbf0c56113424184ff0bf218fa057c159015e04820b7ce1f02fe34ea058cd03031e02c20b6cd9f1b7206346814159803605ec055811702de089209fc0a316dd04d6112816f024102be003801b02f601c410c811702f202bc38a80b907f2016402d81891a1502be05c871507f201646db405d815e018a003c05d0242006c02e8023000e02fc0bd8227015615fc04c851d0346006c011817b1c2604d46f781bb019504d60bf8d2a800f01740038120811b05ec12881330379001e055857f0bd60264189805d003605ec003808d021a0ab45ab83a9041a0d2a086c0f30c323a74620408d803605ec113810c80bb02ac186800705ca0174191405f861a0b9478c84f109de18aa02ec01b00ba008c08b808d14de24e45208993148e29846568e790d6a017c34d8a5501fa10ec532408d8156006c0bd822100ba045c186800705ca186409f808d0c7a18fc0fd844d08b636fc31681351d3a0b2427b85ad0f6601d2046c01b022e0174055817b044204fc0998023000e0b94083830d0baa023476b8581040a0564494894b12ce0a24103415981560c342ea81170036017409f808d1dae14740998023000e0b940bd81070c3201fc09a8159090a0a2404a88011abd04fe0118947156601fc0b6408d81561284226805d0036045c09a892912e2252c17e82890456023209ac01b0266001c6df82e50c5a13dc2a4805d004605ec083811701560c3403f81c50db23a2c05d8f19026902ee0e48af880bb02ac186800705ca0c8c055801b02f60884011800705ca041c08b830d0c320174101863f1306160c1008581040a116c6df862d04fa3a7427b85ad142201d43e787b3015a20bc43c807f0266028c6af405d8156045c00382e50bd60174537880f1016291405d84851bae15646ea405d815617ac00d817b0442008c08b830d000e0b9409f8ed70b02081402e8ad5128e20bc415899f03222b3202ec0ab061a04fc76b85810bd6008c00382e5003605ec08381170c3204cc0fa892912ce0174103c0a31b3d07d600d8133004605ec083807f052e05620c8cdd507c2028c233874682b330f46b88e9d012a121465f413f8156008c00382e5003605ec083830d089a36fc31684f71e3204fc4bb894700ba04cc0aac52d1bf504fe003844d1b7e0b9431684f701561864186845b1d3a008c08b813f15aa20bc4cf8acd0d820f8405185590e8e11d4564413f81560c3400d817b000e11346df82e50c5a13dc78c8023020e04cc13081358a5a0a5c6fd4007800e158a069c2fd0119001e00d817b000d032607580ed125102ae011813f01562b6451881f513a2032459682cd05f20a4c62b831c8193046c05581f513a22e340118ad912f60b5412f80d302f22d7c1f4835701021ab434c8e410191034e09f80ab171a07d40118a3104be0b94083897b01a604d40118ad9146229cc09982e5020e1e144bd852d02aa02546b8415582660b9416a84851bae18b42a485b5038a1b7436a86ef0322092c0aa822904563d4457e40d380462b645188a73026627445568221118630ec06940ab8046098c56a80ab040e056456b8179022e046c011899f15920b84107828d0b0e29ea146c3050ed20284549427389e218aa131c4870c9a098a11bc8b309120bbc11b40dd81420372138c3030ed1098e1318b2884db3b7404e4263823602ac170897705aa098c1bd8b5d06ae1a9c745826d022e273418289cd01560b843b48ecd155109b64bb82d501560b84131837b16ba0d5c35686990102086455483c116dd098e09f800714590946516813314dd02ae24380aa820f0fd4688862a815702ac083811b1bb6044c4d582f1091222d41828ce91631041e055811b165102ae0118251015637142bd801b04c60ddc11582890c9a0b9400d897714de0b5403f8133020e2dec2418dbf0c5a15242da81c50eee092a131c64d04c30b9400d897714de0b5403f8297026609845ae84b30d5a1aac36f86ef09c607142da8c8484c3006c5378133052e25dc03f82d51112221c1728309090a375c2ac862d0a9216d40e286dd0dc21bbc743824b193e08a4787816b04f5041e16a80d7020e0f1212fc01b027e001a128c64d0af61854011897715aa29bc554830301a6045c4e6424d85ca0c8a09fc17b027d092645982f10912088c11bc1db020507ce2918f2e839b1ad40b3c1a705a619ca09fc13f0af505960b381a0827f046c00dc1f301c607cc00d8120824f330c386404d803a005c700401b8046013409381f3003608dc09f80990b0215fc0798165062e06ac30c856305de0b242d881cd0abe199c4f2423f9d3a0bbc445413f8afe03cc10b831703561864428884d16560bbc164813f047a073211bc1f31751006e00d804d05de08da11cc4fd0ba107b627d856481170b5404580fc80f3007400b80b2803707cc03c8237009a07cc011801b14f62af4168837b041e2b240f68356803708dc026823919620bdc333801a847b156c2af86c0845b0c6430c80f31d3a08b475a401b85aa0a5418e87070d360d5c1bd8b5c802b006c00a80b68473) (ReplayFast.packedGroup 6 0xd2429781390623163c6504027804e137477942f5872e0cd2001c60500050aa620c85ca8343187430b81a08273187430c81388343075c6e9400380d6066416082bb04f605ec30d8619000606840af8bc88343186c30c81a118be057e291815e8343011c0ec852319ce30d47b186cf0506084465e81a106ba0cfc20c831084230dbc68c41d98656187430d86190252136427f81d902be0c420ecc61b0c32339c0afc4290bf5000e035819905820aec13d817b0c3618640af82ff00060ddc1ba82dd0bf60bd420e8211019f0da41b78caa8007033c30d8619000617cc5e440038552000c0ec42a98c3618642f98c3480070994001835b1ec63312001c61b0c321b343678f610506000c033841d005a17ec65e41d98c3618642f98c5e82bf033c035819905820aec13d817b0c32140c0af8c55174e313c62f836903b219fc792834f083a17d20ecc36900ce00a4600415f819e01ac0cc817b02be14746738bc9186a33341b48f630d9e0a0c0d0c067005230720afc0cf00d6066416082bb04f61864294815f04ca2e8461585f518520da425e85030c36185c20e834f0e3a3acc3068c330b9610642038c2709c23e720afc503033205ec0af86cf0e46068420e82a91852076460642a982f60d3c108836918560764609421182f62e840ec8b9e834318642fa406b85820aec13d817b08b211740d083410686140c28a85190856321c06782bb058209ec6338c6f058a0aec108861900d6307c62d8269083e0d4457b857515e901ae03586cf0e460aa4611435194fe176c54242a984ce186420f82a915ee2bd40ec857318310d0e09482c1057609ec0d084f50682187430d82ff09b2116422e832b08560b0415d827b06a60d0c1ba835106ef2f24666836319790d4630c835104ce09bc6124375974e313c1b18c4c86a70cac16082bb04f605ec1ae8349188a116422e832b08561864643826706a321042ed88368693312c6128c8f0e7e329a1a1c45908ba0cac21582c1057609ec30c883510c2219c2f18ca718be099461a43418c36186428b85f28623183467d43038c1e180c65342ff8c3a186c09483290a02136217ac5070a12313a16eccc519660d8c5de42d785ae246c2aa88fa85af15442a788fc8553013c20f8350854f02a44b042a58c321432151c2e71d1e30e42c4429f83aa1f7214dc5131e790a4e24083b4851b0d6413d428982fa3492143c2871a3a34f40be8d28850f0a1c0c481831bd90a1e6fe817f1c4109ce39684a884c70b94315425b85ce04ec12d4261862e18f212fc46f04a31994452424b8a320d4a124c559071508fe253877482db02a468f40b1816205b211ec2f11a0908de0d88692805700ac02d423585a6138a119c1e70ec9083e16c80fe841b04ac6f8403b89e600ea105c41904ad07d6050867483e3149c26c41ef85d618c20e0c129038107a6244863083bb11bc3a341c98f320f8c3cb403b80761a8a0e0c12d03c106f62358469161d06ee2a48024836713c427a8254835f13cc35141a388de11ac234895e83370bac7398630831b07bc11982c1046a3c1209fc129027d05ce040892082df08c4189827a82d3105c209416585ce1cc20adc46d08de11a44b7413f8256066a09ac4f90679048e18985e7043d04263598108821b020c03f892281eb18641188f6a81c7038c08680f5030206343b8410d81c6063c0c2877081eb345c0c38de681c7038c0b7817d03121dc2071cdfb1bd6060c68d40cd8b5213f42e540cb84ae16a46218bb6818f135426585f6817f135426185d081770c6408640ab810a154407a839a811b02142a881f080d3143c03488b281171154063802e803716f40454007804602ec09a801b0156001c1898317044a032c66940538aee36c2003c0bf011a04d40038165026a158c0bc8052800f001c046823703e902fe05d813501c502360038135011a0bc42b1408d817604d4113801b019a048c05f85630366041c0468dee824727f44c489ef13ba27dc51087eb050e048c65640cd803602ec09a815b019a089c0b4813f035d05a605d8135044e006c0ad80ab019a05cc00380f102d208342b181b30346041c046878282d318640b48202835f04d40b28daa82d3072410882bd035e05a405a4173826a006c6698165852e06ca0adc0bb026a006c5948a2d139a2b5453782f905260b3c3828e8b02e502ee01180ba827f04fc0ee40bb800e07d424482f10376056c00d80ba82b7008c00381bb0ac622cc178848902b605940b181c10335059605580070036056c0dd85630a1e22cc05c8715037a07a410185411f363e540b241e989ee179c7c741bb82b6001c0dd80aa833f1624784419189de3a9a0adc023000e07d428788b309ee0bc407880ab0c3204d40ad8191062e3a7431e854103f6160c16485ad00ea279433388508177040c03d80ba827f30fc333813e82b7006c09a80ab000e07d428788b309ee16a42e8823704460bc4244810300f60d040cf80bb82b61fac0f481b30cce0b3418e8e8d0175067e2f58163033e10ec299420789fe17320fac0070236158a0e4ce0704ed07061a08102837b0fec59d8dac83770b8c5c941918492001a09ac11b000d032e05f89f713de0a1c4fe4071863203c430c82f11a1d006e0898007826a048400d817b026a01c401180070156026418c856305de068c30c831901e6187c11f817b0132))) (q (q (ReplayFast.packedGroup 6 0x1240b080cf0002114c22e841b04ae09f4217842d140228241e88a0284fb033c000861904fa0bd41818a07086e28ac1e88a1e860718642ed8a0f086e28c41e88a2485eb28742ed8a1484fb13fc30e861704fa15b40eb8c870c323d0463b427d8c32337c7a0806c84af101c28385a11df1091e283859d1d2509160008cef01ca2faa019c4f5000200cc072868d18f5082e50d85b9142507c601882f4806700045f3803317a1054665280010fce187430d82bb058204a427a84d90a36145c13e8c5d19f6099c4f940ef81de0124607820b02c2033c000845308ba106c27f81f102a2304a105c00107220e4c60b80e5179907c630c8a01143a10bc50a8f410bb630720a8c61d0c2e141c0a88bcd01a216742b28c1682a300040f840ef8092058460780ef0c36185c2e5815083e31a3460341518092303c1a380cf0002187430d82b30c2e0b040948c1b04ae0c0c0a88011007213645cf8387179a22fc28a8c1881df000415984530c2e0b0422e84fb09fe310c60b8c1b08360e445098a1b0b7e27aa027c5790ae61fc42ca8a268093013c3048048809f091c1058ce71966012430d82bb0c320b040f884bd09f617c42f98cdf083a30ac13d8bbd18ee013c14f8ce2809f00b402784e90b6a033c00082c10a160d3c38e8eb3066a0e3c1cb8be303aa174c077809483e3091c1058ce70092326465985b50002187430d82b308a60b0422e812904ae106c6098151048a102c00889ed09b22ef4292818318a90126123820b009232646728ce703e20c4462a818317790c4630b84ff0c360d0a0f8c0490416339430b84ff00c2337c0008cb308c2114c30c8c770d1a2f8c1da8397019728743228a1a80c3068463b404983e2091c067861106821d743ad875f1d663c941418049194a2e5465d8311178e141c0168f9d008a117c030833507fe12541c484710845012606783510196302c5d980490d91032e27f80cf0c36185c2e58407066e032c01a8b9e8683141c06780010c2e18641a083510a5e19643268a3686a313fc2838247019e186c30b8349194e322c60480350b96101c19b870f1e4a0d440e78c25083a013c1a743519896061c5d74349831e06145d384ff0c36185c5e483438b9610c40e743418c1e3292188c18f178d0c0e5068a050b7e27a217fc18f17650b760c18c98853f187430c8201070108460c38211178107c627084dd03e1091e14f8246855332740c78bc0848f082c123429f8baa0c0a142c2c104ad082e1c2820a84bb060c288420b8416000406786170c320974142851b1c850a1627a80cf0c3a186c15982bb0c2e186409484d910ca219c191864b1085097650786451419082e1058fcc842306845d5420b8002118422981a1053e0ed20b0c00108c2114c1d780e50759033e067835d000214ea067c0cf02c20d7400082b305820b741a18140819f05841ae8001019e050419f80cf05660b0410540cf819e2ed41b08bb282c3058401e832b0c3a1184163845908a604a41088cb30a0207cc67382478c0a3262108c16106ba036419f860308b20cac09484530c3a1184163850103e610643048cfa81b3186c30c821101b232f2108c607191507c665b81eb834231aa0b0c1f106de04a40b08029174e186c30e832b09b2147c5e2845908a6118416381f31792000415d82c117420a1413781eb040f06145d741eb8c3218d44fd416183e20dbc1ae804189fe13ec25e84e1064a0aec160825d1f32010402b8ba1174e2f045e38b9d0a1204e45e2853f03d605845e4827b02bd058609285a704de12ec368816083e300f40f88bbc807b04a427a803c83e30d740cacc990002186c15d86170c320b04615800318aa09ec0c1826513f6057c67386010bb633944fa84ff0862172a0afc61b0c32057a001c71f100a0d62000c00303e200040c98195025200a427f820718ed01160228210840f319c3068c8283e300040c98c6e827700b47bb406789f631ea014c61d0c360cac0f840038002000c0c98baa800700040c9819518ee000401482ff0a4a019c3068607000633ea033c0010326319a014c6090002064c0148c83009205ec30d861709fe08443408eb30b96101c065402986d2141c024817b005204ec22f40298e4a1a1c0338029181504ee0008369184e107430d86190a7204ec65e41cf8c36186409dc5250be1036629184290be1032e270836f1f3901ae3238866807b187430d832b039d009e01c81d51e95000e280861b0c2e0aa2000c17b05760b0413d806b0332000c5d78c4b1932011c2848027194e0d040008c8b007a186c30c8e9303423a841888c9c807b1d7c141821080032ebc0cc8c990682011c0bd861d08c20b1c22c845302520ca428082ff03e614746478ca1007a1d6c3af8f2505063bc41dd8001192a109c5eb403d85fe1474650845902520ca4229861d08c20b1c28081f3191e00f45d7819919320d040bd861b0c2e036465280cb0276081a06cc50909be03642978c950b1e091c64e40cb89ce0acc30b82c10832032a1a0c36f06d2322c647852305fd009e0018baf1896011c612806b033232640bd82b305823d9c3678283004e0d041ae836f1916139c1a1c20b067d0d063648c08804f01ac0cc80031932312c0bd8c251ece1b2c7598baf03ae075464e8bd7004e322c1a0835d067e10642ff8ca4868313746258c251ece16343ad85d50a12) (ReplayFast.packedGroup 6 0xc401a80328093187430d851509b2185c30c8058808b000c1e7816103d900ce0188bb500060f3c0b08033178205445d5404199be054463b403380660cac30e861b02522ef45e2851f09b213fc5e3860d175d00ce00180cf0002164c5de8bb30a0a2eac0208b9901a237e4389873500662e741038ba703fe28fa019c593006501060018bb3072215c41e7816100020b1415d868d004e12f427f8b9d178e0efc0208ec900ae2e9c10a819c808310a42ff8bc880670efc06040038062000c0198bbd006b00f45da4033800600cc0188035198a13d40188001191e0e140ae8605199900d60018033007a0de40ca40038082000c0188bb502722f12001c033000600d40188c8f031e000430b8619146a191451940358b3600d2001c041006604e41bc852b019e000415d82c11942063c022800304f630c44f8826903b10116291860719f10106019803509ba14ac067858f0a0a01046358bab1e6214bc3af8283008a308a020c03300ce141401a858f019e000402080491d660de4030818f1415018601a84dd019e000415982c1191607c40308bd6809314142c784dd019e1d742978543031e01246254041806a13740678baf00821d74297860d0c0e0d245e34041976600d426e80cf00023acc0f88b9900821a32033c035006232ac6378bb50a0a163c26e80cf00020acc1608c8f031e3a4c3ae8eb303e22f6c030c1d5026e174a020c379008100d60188035199206846374035807a00d40308cde806b04e4067800105760b0401a81a119d6019c1bc812500da10a4146815e824b18646cb406783420aa201ac129006a04940338028824b084462240ef808a30ba01ac32b019e000430e8461058e11642298619025231fc63d84fb03e600d4643404986f23b4a01ac63506f2283a019c031198200f466880350066336201ac031198200f4668832b0c3a1184163845908a604a427f81f319b6181c64a40338c1a3252018c049006600c401a8cd1192a063c5dc4035806201240b0803502a231ca01ac4f5006200d402480cf0002187430d812919aa03bc66b850b0a7e091426c85170a36336c628812517be1f740ea8c72824b0494272832703e21c3c792866d0bb20a6a122c031009233540778cd70a7e00d427284f502c2033c000861900223e4c0da82450d1a2f7c1cb81f110ee21ac38985730aad0916018824481df187428a86190b0900c630e861900621b0c123803501de0e4c000825701ca2f4212bc247006a03bc1c88c7a848f00d40778391072601240b0800102a2337c5f3868d09fe182467740ef806200d4024816101de31dc0f68cdf0c32091c102858a848f0a7c62a84e5019e000430c8bfb1d461c84346871d17c63acc0f840ef809205841a380cf0b420e1c59a40cb98aa183c625405990ee191443a40318196012401a816100b2338c63f84f503da33ac27280cf00021a345f4803103e21c643438eb11789016601a80cb009205840f68ceb0722033c2ce8b55166a23ec1ef843d00b1032e0248161006a0d1c07783bb019e032c0f68cdf0b2e0e1c59e420b87262f42077c3bb0c3a186c30b8619025213d410580ef09b1082e27a83bb019e000430e861b0c2e146c2b280cb18b2383438e8c7b1d661a345f3803107260ccc19a840709d2172c67740cb8722164c5aa40358092058430e8617006a32cc27a80cb0aca32da077c8810c8a2212065c03519660124657861d0c32032c2c986c31971032e0248caf019632e41dd80ee819700d465984f5009232bc0b0861d0c3604a428a84d901962f641ca88728197000401a8cb309ea032a077c035196613d40248caf02c200040778b5481830e5406083f282a3187430b84fb03ae15b201ac03305fe322a019c0490066058430e8617006a32dc27d856d03ae31aa01ac049006632bc0678001006a32cc2ce8a0b006a01241a38386806b0004024803309ea32bc0b0803501df0e545ec80cb8d1a31aa01ac6170c32032a019c04902c20c9c06780010c3a186c30b8619025203bc01a803309ca054427a820b0722286c3f387e3143a0cd426c870f0a06145428b8a190b26152c67c85d70cd9082e0a884f50066139407780350092058406780010416091c20383370e321a1c7cb8bb8848f186c30b85ca8417114c30b845d08363364205820b145215345134151806603bc01a804902c2033c00084530c2e11740a884ff0836095c283824719b2102c5148a130a9a3be2123cf771d56091a12bccd119ca0e442058a1282a300cc27280ef006a01240b08327019e000430e861b0c2e1864094815119a20e4450d87e70fc6287419a8a190a96136438785930a061634671866d1e72147462a8ce70bc23a420a8c0330092058400081510722167450c41518a0e00cc27280ef006a01240b08327019e000430e861b0c2e186409482450d1a05445ef858f072e07c466b8a1b0fce1f8c50e870f0a961364336851d0bae336a122c04918e5054627285070a5e1d747598f7703e22f7a019c04902c2187430b803319aa13ec2b681d718e500ce077804902c2095c13e824502a207b466f8be7007200ca0f6c61d0c2e07b20a8c0010726284c205815119c90916024816104ae09f40778001048a0e4c509840b19060684677424581de01240b0825704fa141c0678001048a102c5098ef907d222e213ec61b0c2e13fc2e5425781de)) (q (ReplayFast.packedGroup 6 0x46c02b830d09a2132c26180110196013c31f844d024a043c2c481eb029a09341d0821b029e038c09b404f8a42046c019804f00ae0b94186861909a2132c0088639049a016474b862d057e02fc0368df280b31484019811b00ae016418680cb049a134426584c3090a15a4036803309860064008814f0efa0a1c09b40598a4200cc08d804f00ae0b942a48dd7019606740f8808700b2154434d874d10fa029e24784a8810f1994409405980b2396c1cd879880b31edc2a887ae80af02b40ec80058c32127c25684d10986159c19683291d2e0ed40028059112a205c2a88874809f015c08d80330a42186426884cb009e03442418dbf011615240128087019601b409b40878a42186406884831b7e1344053806b896207aa027c11b0066148426884cb09860cac1948567015a07cc02780cb08f210dc03580310a6612c404341f3865a0ca414941d9809e032a02bc11b0066148426884c3089a116c24f80cb0876015c2b3810f865a0ca405683b50249015e26884c3065a0ca46df80ad00ae043a0d0c7b710fa1e8c3e9881302d3028c0ee412589a2130c2b48dbf009d01b610d8588809f196c3328894806700cc08d85210066010e032820a8067134426585890a42004400f81d90122084402180330342032a019c04f00661482027c1d909a2130c02185650a42132c2c4801f0022024410881f3003211547548005024a013c25889968087148426884cb0b12076400f8011012208440b482ef048e11f41228eb500da085c02186670fc1091e29084d1099616240ec801f00220244108820a848b11f4018421183560c5c26884c305c208640f1824d0ac9082e0ea80ca83e71e543338168824b14840928f0283b305a40bc84d10996162429081d9043207cc103c665019507ce196832908f600c401284b11749076632c866710b105a626884cb0f6e05a4065846f0cb62254177858910fa123c254874d0d361c9c0bc81ab0f461edc008801f012221cc04083570d420b442a481d910a905a6290887d0032007c3d184ad024a02d409280310fa6028c2588bf681a30cb4194832f02d20342046c2d9011907c6332887283db00d425441eb89a2130c1968329015a0ebc1d884850acd076610c81e280c301843d141d58cd2199442a41a18342215433188948343197c0d040c181820f741f8879a834319ac42c419d88de11a43d8418d86560ca40c68e4f06c206561b48d40831b0cac1948e53008e399a0c3c4a902eb1ca43a7412581e604920b0cebd0ae20f2a0afc14b1c15057624784930f9105461728b9282971acc25441419c160e2405483d10cf904ee237846b0f5d037618080dc8273199441241378cca1fd2092c619081103be07e86ff081d03660d380a912b9034e1e9870081a3120c20d40cf84560a2c2ef80d28197001c3cf409d813a3af435340c58f161e6c705878e81871f2c436881f01be201a060c7a307be21f205ec6510cba2272035c85f10c6134426188650aca1534002803100d501b600c80111e8e00fa033c3e107a61e62032c0f108fe00c2030c7d30142209202cc05910e6155440940598a9a153c401405787ee0fec23d8030809f134426584c309aa2794437854d1119012623d8e7a808f0dbc0ba404584620b9c3ab404181463a5201ec3d510f900d601a886b07ca21f201ac3d107ba21ca019c4ad0063186424f8e96805b14747cd4029897a131c2b44027804622ea001ca2307be22f2000c0030052009c000814108c20b1c159845908a6185c0168339031900b600180bd00530acc001833f083200041428140804f000c21a8431067d000e018800300ae149c2578ed28007009c63580030052033c0198031007a009c63b859d02763acc3ae85431889009e0148031007a00cc00180cf006a32cc62a802d09ca0e4402383350e321a1c01382dd00c9009e018803d0066000c1e78161018603145fd802717c500d601a80d9006100d606780330052000c2ce813b1d661d742a18031007a032a014c031007a0cac0198003079e0584067861d0c3604a40208045196e337c016839317ce00a4675851f09b213fc677804918b2061c0238c7b004e2ffc061803480930114018802919d6000402b877d18f500d603286811d66114460b4029808a32dc018803d19be13841928003019e000430b86190252165c282804918b200a427f8cef00b200d47498a0b146a28cc3ae868f144610bc0274059808a32dc00180310092316402b80010e3e149c51f804107262f9c01c81d502963b242148f9e809301140018041196e0e4c5f38031007a337c019802d079e058406781871f6a2ffc0138c7a808b010400183cf02c200040728151041607aa020c003079e05840208cb702a231aa020c031007a000c1e78161008200cc0168003079e058478f87190d0e07b402280ef006501160198003079e058401a818f02a2327201ac031007a00cc0948c7718f6061c27d8029188900c600183cf02c200c401a8cc902a231ba01ac031195600d46628003079e00cc1c38161019e00041c88a01031e323a01ac033006232ac0168003079e0584067812909ea011466484e507220cd43898763006a06d402c8049199501662c9834c806b00c46558003008a33241c88033005a033c27283350e1e163427a80010c3a186c0948f930022136428b851b199a313c12e8c8e8067) (ReplayFast.packedGroup 6 0x82c320820510920f846b280a302321f1a105c12d025e193442d831710920b241f08bdc840f0f8442441f380fe02043fe8179108906fe026811f10a6035423e861709a604b40978129044a1f7c11382ef02f207943168549005e189c326831710b504ee7548996809b185c26684c5025604b40978129040e04ec18b804d03e60bbc10b82c90a6a0ecc0df41f3840e127c09d8de9009a081418b820b05a2035430b81190cce1f44408887b05f201fc38680a30d761c2c5e5831d1d3a0a541758830809b081c09d83170232013209dc11906361334262812b025204ec0bc8223027e14d407b81bf8cce1fca09dc31b037e01e410582d1040e035423e861709a61334096812f0cce1f4443881f318da02045e58d630d36088c38382ef063a18b4164828f062604ea105c6670f69077e096812905ca077c01f40b781e6185c05b42078ca2199c44b41fd87ce0fc443841eb824a07660508bfc837f0be417b81190f8102ce07980b2830703841a240cb8cd6195c44b40c78cba199c44940b38c320c6474e409787be029a039c64d10b501260248073018e3762039c26f0196384a024ce3b0196377201fc049007e0aac097812904a5012601f830b00920c243e087bf0f86069c16983070f8a0bcc115830d0fae18543c4811f02361f343d380eb0d5e396a024c03f06120c1c18680491066206441f882700e604fc3fc4073825604a40ab81331bc9012601f8309002e007418580b301da0c1c1798183023e046c0398097009209c4327879c809308ac30a86b502ce0122039c00f003a023c3fd87910f5602840394183807e0c24327811f1041025e32788388093193c405403f8092003c0968017025e00740c182e503da0b24012803f0a92375c04b418383b207f416f813f037e060c08f820683070b7c09f81bf05c6003c00e8182837f131426b85cd025604a43ec81eb0415060e0c1808f0419060e0958129037e060a106c12b025235d467f817f1add081e17187a90fee1fb423b878d1ca21a9c74581170f7a124c0fa804d0fb507f6096812f03fa0b220ecc1d9040d082e6fb8e1902fe34ca0c1cd151bde060c6f242078f4a047c32d879c83b3009474e84d3098a159c171800f003a023c09581291afe37d470b8e3502fa04fc0ec41fd801e005c00e80f1011e00fa0ddc12d025e0b840e081bb059102de18582e51d39014e429881d09a6133400b801d016e162442480a500a507ce3d080a1104507c60518c8081ab003c00e808f02f203520f6c0f10c2e0bc474e41eb8ff616ec40a41d98fb201fc3d441d58cd2196c42b41c9810e080a0e2c3d30ded06860ce88f107ba23aa0cec3ed07d60f5c481419b87e20f7c531418d8106020449e416585ae2304463854d119102461f883df1385004e00980090121027604e8356827720f4035813a829b06c41244109829a047457c811b02122b8a0a6c11d15f2046c571807b029a269417c88dd15e2057638683df19c1053608e8af902362b8c41e86570cc62c0411e8afe82770a5455a4139818618fa09bc5e90bca013a092c49303e9048e03f826b1cb5043e1ef8af08213198c57f80f585e2122408140ef894218ea074c2eb0c59035e24f847d0c7e030c76b40d188e6035c07740cb84d2099470d40c79bba099c6e540c5800e1e72061c51d1d6a150403040c18926042425440bf8bee03d42f84005800a059205ec00503350176002805c80eb001403a40b5800a0a92056c005108d024e00282ae810f0014360407d800a21a2036c00503f901ae0028e7280cf00147874065800a18ba030c0051ba9013e00284d880630c34109402182660712008c005024601d2002c011006200840028061009e199c44c404f8ca20012008c06501950016008800500ce217403280cb0866127c02740678022193442a4031895a12ac018406580220752018c00514a600c2030c00514b6091202cc49f0c75013e76b863b0626031a01ac3131dad0086008804e803f11bc25440118236004200cc3071f49004601a84cb00420064008801f00c20164768807d04190186002803500ce047c065811700ca199401a811f01961edc3e9806108de196c24983010216225474581790e9607b2033c30904323a92032c11f0272032a02cc035000a006400f80591e1500d60328117023600d41e7811f0342032a032c11f040d016608b80b4807b0c3431e4035806a046c0f54035823e032c01a803d00b2019c1958e690652397401a8d5306c60192033c4d1098615a2032c85f0ffe004400f80931b1e1e5a02cc03500ca063402c4065806a132c261853280b31ffc42f855110c500d61958329070e13442618569006a047c00284cb03b20b944598dbf089a120c29a8f090372047c065811702760574254874b0e9a3a2c34d80c50c9e030c3dd83c5103500d608f80350195015e1b283711a7d013e05e88590c8a2172024c2b30645010e0508d64807b07241f383ed10bd00ce16f8732800b001401980c1019500ce00283cf0a4200cc008832d065211ec0248031075e15240748024806700140198873007a1e8a019c06710d60fa43cd4005808600cc2908011003e013c0328057011e001202bc47d048a0ac475a404f809e082a021c521009e010c01984d1098615a402b806b0195015e0ea804f823600cc29084d10986015c027853700d615a2027c5210066)))) (q (q (ReplayFast.packedGroup 6 0x2c440fe89a884932a1c0278b11164607140738249164e15d458b8499014a136c14e809d022a254a124c47d00e2032c4a9808d1499059e1ef8cce827b1b6c16682f7034e04f40b341c5838a19a43328b22848f0f845b440258abe156c0124245954a25cc5ad808f1391078623781e084672c9c2ee8ade83e72e242ee8af483b309dc2d88e1081cf09140738b83009e07cc119824903b2091a124c11b03e5091e08b89ca846708cc122c11f01ce2c943338b8681ff0b5407f408f87ce023a11ec1251d161d2c249846b03c108ce0f982e10b0e039c5c1804f03e6046c4ba846f170e0fc45538233044a272a0f9c0e703e508ce073811703e72e0c5c3866b1649039e073811f03e5081e2608ec483e7197432c8b2281cf197407341c5800e013a073c0e7038a07ca0abc49302ad07160278007009e08bc08b811b0cbe0714535897300fe3c9c5b580a3040d039e07381f282af123c4df40e7822e013c003846d1e4e197c5528b6b13920494247814a81bf055c07380df0ae2175401e4205840a227a116cf911cb507ce0f98b2083a7072c0e982c8844b124c0a58124842f197c00342138c363bf2108cb6b0e1a27220f1c2e704b608940f141c983921a8a106c49b0139082e2a486a0840f3a0c13c42058142028c54c41fd81522c5a0f9c65f0cc62c8a0f6c2191a6107a63b680be83c30f9c25441d992ea2e1c536846f07e21d1c0518b6c838b197c4e4404f921e07140ec86590cce244402788e08153126c05441df85de01d20e2c913038a194447041c5823e0762054c5770152382c76e81c483b32434332890e83ab12441e883891c1602a42be867c8393003420241c18906014c31441bf89f60962036c06d050106ee241862d0c520ab42ae855900ca02f42008066833f100c2d9416984560a2c00d40ef8166029c07783170a3e162209fc3190945010e2418042826f17542104135867a04d427e8628825b0c5c03a40d18b7a0342095c2f100e904a6189807481af0b7c79d40c7818e029405089c2818f2a74051899a818702040ec81f4801f0c341728485001d007615a8e9e801f003c00e4043801e010a024c00f0091029e00780a6816f003c05b40bd801e0722059c00f026d021e00780c280eb003c06b4011801e0042035c00f01790176007805c80cf003c03a4065801e021a030c00f00d5014e0078066809f003c032403f801e0182012c00f009d005e25a862c801f00943338017001e1e82012c017004a014c0954025802e003c3c9401783d202cc01f82e1004a07042a4802f002e047c0f64025816604fc012800f0f19009601280c70fbd0096059812d025200fc17081e10a92009400b81f2825702cc09681290e3600fa062c2eb0ba102ce0cf80c503aa03140cf812b11261e941f881bf0642086440a81df037602cc3dc887f02d21f52095c0c5033e077c0fe80c50cbe06fc095812910a60c8410d8017078e1fca0fec663018b031408f81fc83e71fdc3fc86470fe506fe0fe81bf023e03120dfc1f3037e07f60cf81e883db077c06241e9818e214c32c885683bf077c44d86531125077e32f8649112d06fe190801708b63c2426984cd0b1106ee07882e3002d067e00787a10cce19943c9811f0f39060e39c8dc70c7504e617881e8825f0f7c106410985fa060a023c36b008d04061838efa81270adc04940f78212253206fc2fb04e903560bd823281970bbc1164093858a024a05bc4a11ba2053409b40a7894204dc31f40798cca22f202ac6650c9e28d2024c4a100870b94186801d82723c2200bc12d025e186418682c8801f010c30b800f002e0074177804903da3a740798935037601e410e821902f2022c02a81fd0fca1ef43d4808f810207aa024c049063e077c029c11b01a9012606f801d05de010c059817900a60c3418b80c503fa023c03d80490cd61f440f58822811f007417780b30086014c18681be80a700740bc82ef0166010c30b800f002e07b474e812101aa022c3418ecf018a1f943de87a9043207f404081eb00a9012640e81eb0f8d0076021812b001e04a400e80a700f6023c08081ed05e602dc065813f040e02cc10280f703da0c5c02184c502563dcc02980c50092067a103c00f003a029c04781ed016e037a065c00f003a029c04781ed016e088c007801d014e023c0f680b700860c5c0658006840b1fb43de815d0fd102de18f803e814f010c06280a707e20f7c43d40a7840e029c3358810814f029c05b8205062a07b4103866b0f6902de10280b709a613342c480990195029e103820503ba195c04d80a70696220a053ce5b0d361d3423780a6840f010c05b884d0ffa081c3d6846f1cb61a6c3a6820b014e2122106c0a503b9082e021884d07be2122103c043016e213410280710195081602180b7037d067e065866b0626042205bc61705ca02dc0ef831f00f207b474e808b033e086c3de87a90fb21fcc23783f10e8e028c3f4419f83be0c7c30b82e51d3a01e422d84d3099a067c0f9c6650c9e225a0dfc0f50241037e03c80cb8196216c329885280f3010c06240738926037a026c2d506ad010e08e80d5009a047c42987ad03e612c402182071af9010e258804d023e1eb40f9885301aa06fc03982ef02f2085c422881d07d2193442d80b30f8e01e40214073809a047c4298073023e013430b80d510a61eb40f984b10446) (q (ReplayFast.packedGroup 6 0x6ec0e085c50167160c05e40878d36083c07d8443027901ae03585590aba093405985c3033d01ae24281ef046e01ac2e38583016d01962e1806500ce3bec0a6816b00c101962428087029a0192145c5590aba0192144c0870c7d004e178848919ea004a143ce651e5903461ff80d080eb0bac03a40d397ca0082042c4750aa202141cd842501a50a163328a96850719945ad427d914e194c45241a18c9e068213dc65b12f909e64bf864912f9057e1e8815e84ef294435e8b1a807319a401c427591f6394452f42718cd2255a137c669163509b63348a5082b3193c0ac41cb894e3b940e541d58c9e07520c4c67901460622135c489116600a40a942698cd226b2127c6690029091e4c0865312f909163328942843f0f941f388ce843b19944cd41e58cca079210bc66515950846332896883af19944ca41d58cca29da0e5ca79042e29da0e3c66512c506f6533816914910686332897e833b196c3328a748283124c0a0417389120122041c08302e5063e452839b118d06360c688a7010a232a0c4c3d1043d060e0ce81a082e309141234053861e014a06bc30701ad017602e856282c3002c0b0412385b2048a0a9c2eb00c218b20a5c6651515035617585c70c55022e3328b1a80f314b406a40398cca2c52009c153007203d2005c00b05c2161c009817100f2060c0ad40798016045c009814b02e2004c00582e1094e12841868ed704ce12fc78c832303fa01e40bc808b07f2091c01281e283071284701818282b7193c0ad41718016004c08b8ecf061a052e0a5817902c5056e332891c829705c40ad814b0ca6240c0ea88fa82e322bc32988b082b7233c32988d08297247448388b1015223fa009c00b045e004a00bc6171166122400b4013886a004a085c3df07e2196c5ba409f8cb62bfa009c00b0216004c0bc84a70a760fec0ce825d005a045c05c81c5092602840f580dd1b7a01ec0c7809e82931994327865b1721042e21a800b05c20874009817902360c8c186811704220bcc0b884930296042c745874b0862056c254414586760e1a009c1450016004c6ae81170172129c1fc8245029636b20a2c00b022e004c18f811b1db202e412284a707f2087413480550116009402d814b1a1606246db40258c2e087417081d7039600946df862b059205240a281c68297031c329814a82b319944ea40258c2e075c0e581bd02b1005e00b8024843f123c37b41bd837a18aa106c3f107ce193c5b140138016004c1708323061a162a0f2c64f156106066ce8daf03023692060c2fd018100b632d8665155d004e00582e1094e087413581170b160dcc1fc82450c3212841868e030c7e083413385e9005a12fc794811b04d2010c024862b0ba21154151824f03ca078c03d8013086a0914773833d032a087a135c2b7035a099a134c1c50cb619944be8aaf011e2d82133c58b00c63852132c9f902d2289a12ec6650cb628ca10fc9e303d62612108c3df07da087c3228b3e82970844050814a84232714052899c82ff016c1088d3902fe3872108c1890511078e02d81e3031605f471541e39c9a060470e41bd849e0b220a5c0a3153d04e632d8ac08017002c077c6690cca2392005c00b02f20176334814a801710c42538669002a052c077827f00ba048430c800a80bb052c00a81bd048a03c403888b303c6199402e40ef8cd20054701814b01de199412e40ef8422128445981390abe03bc059842a801703cc04c80b50015082e394820b0c55097655f8b1f12ae05a4571414b8cca196c597405d935a096c249814a802b193c3328b30801703cc17380990afe04fc18c80150bd2002c7a482a3035a150402e81e484b72a2c09289ac84af0f7c1f88b1a83c712842ad855f016a02cc6e8405d849e078a00ac13f0afe026400a800b00b901ae242806a849b019c05b424988de11a44a8421185de113c201862d04223ad20cec3df033a0fc459e4247848e0f741e888fa848f240c1f288f68273156c06d8138848b0fc41ef83e716a906567278047032a394a10fc3ed07be2d02108c55f0ba1083639c8dc7006107f632d8665123507c633288ae838b196c33289d282e3193c32d89d682c7058c48f865f1239058e324865312350586020822f025a058402780e702f219941224161822e0102096c11b008104563328a6a802302f41d0801081973c9c1238b8080a7058c10f404181ce013c0208053025a032c4e482f904221ad4745869b0e0a04544b982d102f229ac18e83c5052a2de43818ad280370a541e2801b0d360a844f0412d8cce014a065c1190389014e0298b27022a254c5918041038a039c0278179149a01fc58b811913520c146744053822a254c5918041038a039c027849f02f2293403f8b1707c204644d48ce90936028c0f882f30e8e1a5476b844102c101060e280e7009e01040658b5b16d60e241ea811d12e6020463684750d5a1a6c34c87290e0e0e8c1cc8aa50a9205c423e849f025a37a431482eb05de160c2c08ad314d6014c14a82cf16f20a8400d41718ca22e2208ac11d0389032e3338041838a039c0278b23162207f406589a9162e028c0208b27093e04b46f482cb05e215c410689528083028c24d80410ae609b2065c1fd009e2c8c58881c501ce032c3268b26819704544a98475010211f409680cb0596293458b817106ad07f654382491646) (ReplayFast.packedGroup 6 0x4400f866502c212340bc88cf11f6057c4814011803a01b400f8043003a004433280f7019e00f44b982110092357465684850ae21ae40c481c6807b05cc0964011803a01b401e801d0086007c11d811b0cca0b94253821102fa004405183f9038e02547748d650e6606e40ff810702fe24ca01ec01d007a01b608d81f4807b02e400e8043003e19940638665094e01b42b88f09007a11346df828b02e20fe40a88db70442183c6ca8dbd0482066402d406d80da046c49d406d8236084406c8244803b010c00e81d71cb61a6c3a6846f0cca025c4e1401d8086007c249801d0926199403680190092120c24281bd02e20292036c0cf021e01b200ccb6b15ea0064535406d8926033c0528a48803b01b4021801f0022129c1fc81711c0611bc11d8665003a02440528a6a812303440528a66803b380c186810105ca186424181471b7e17142e08029015a019c01e81cb003a06e404d805f020e1d1c0f189de80230b946eb855d0ab20042036c06d0086007c11d80db0196055c05e81d701220292065c46f094e081433280ca81b70c340248d5d0906099c06d854104c5032e065874714d502f633280cf15060434524408387e20f9c4de406d803e380c07c804300da05c405e81d7010608140ee40bd88de1994063806d02e208943a38a3a80db0b942428dd70aba15641458147017a0dcc03640438086046c128404383e2007c172823b094e010c0dc810701fa013c7018049090612140b883f900b619941078133118d03f6172804301fa05c46eb855d0ab203fc008c0110e6503f6021849301fa03fe33280cf11b903f6237827301f203f4332818f121602dc47d404380861994467404388de03e4249802d0d6a3a2c34d874b01fa03fc03d8665031e242c47d804308ae058c254402d9c161994481401f83c208bc0fe810b038a124c0168125043e3a2c3a5801e83c3078410fc11b01e507860ce81c503fa06b6249810b0149020e04181ad091a03fc34d874d012e07844db421d8cca2682107c66504c907ee3348abe83df19940f741f78cca25220fac665125507be32d8ada83d308c417580d50b8e0ba20ecc5db0bbe2b9209bc571077604dc31e415f88d6057a0e7c665163d06ee18081ba814f1dfc2c080a6836718cc0d940fb85be03ea00bc2ed002d072e0e781ca81870fa406141d38002074a0e6c24f0af504061588100811b08ec046401b85a2006a00bc0f1002d072e15e81d883830a5c0998234837708ac0e641ad88de11ac4914145828a05c2086c22d0d3d020e041810d131d064e208833082a70c2401e863f0b061604226815283070f1452c4145879e05140c1409f8cca027a0abc48d02ad063618b806703f61db2018c5830bd200c2052c0a5003d000e45b800282c70f3c78a818282830fc41ef83c2827f0b7c0dc412f8cca262a091c665018d0456332826c811f1994134408d82c2001400a813f011e023408a812f024629aa097c11b09260f9409189370186013a091c073009d045600a8005027e023c04680e7050604b416f8dd70a92048c027814d0229048e4b98937054e2592046c2df139204b402780e7124e05844c8808d029a34344dc408f827e048c002812f0016023c1c7811b08d605040b181ad04f9050632983e5032606340f5408f823635742b8800b028219940dd808f120506ee12881ad80e624ea0c9c65311960234453412f827e001400a811b03e2002c0eb8665125604bc4e14123832604fc0918004834f193c3328b6282c7056c0ea80a1041a1d1a091c1230016046c0b186a71d16049433288fa82c7071c237866504e9048e0058493023606b4091816303ea072c35a869b1cb6091c32f827882470b7c0cf815b1bae069c09181a0835b1284007800b0602124c0fe819d1aba07d405081a703ed064e09f8005002a002c0c988a9131e046c491812f136d064e0ac84a1001e07120b7c46f08d2249209fc005002a19941348669027d052e05c8bf2827f129c02e870311ca2c7c2348257044904e6237846912d9044e04888af07ba22aa002c0050cca29f200cc07f05fa0572002c01502260874016813903ca0c3416f810102a21c0c30b866515462a940848a830462006409f85eb0bce088413f8004827f0b7c0a8816f03263df209cc11b092610c409c81e5048a1284007800b050a087c254874d0d360e6c3328a3a827311bc234893e822719a40a54015802a19a408b814a814b1cb472d4015802a19a40dd8015027e19a40d6811302c2123404c8571022e251455d846f02720bbc0b580a507122ae209fc0150cd204fc0ddc11711a506b608b8abf0ca62b0a09fc0150cd2044c08b813e830b199455f413f947a25140978aba80c70fc40c24015835a19a400a813f05ce018a0d6c1170cd2044c0d681c1011504fe218800b022e044c09f809b035a09240dd81c18cca23940978a508377237c58d8a4b07e21d1a0d6c66512ad03ce332827a814b02943958096814b0f7c05283ca80c70c6407980990afe018c28e81ad03d106ce2ed8232802b19a408b8014833f05e40ea41238a92048a0c2c3df159d05f61f883df12d105ae05d824e829b069c091413d827a062c0be8e2c827b383c0c28dec8203115422d828914b503ee11881b30a6a169428b8100816f02dc0dd85590aba170403380bc80cb08c422282eb062e171c03240b7846e))) (q (q (ReplayFast.packedGroup 6 0x23640138023157d009e08f806a8007000c013408d80060322045c00311b5020e00188cc8103000c48a407b800623e203bc00315cd01ce001890880e3000c456406f80062c1a036c00311ad01ae0018ad480d3000c462406380062562030c0031145017600188ba80ab000c48040538006245a026c00316b9012e00189188087000c5a5403f800623ba01ec00302322b5201cc003023a2b52011cc63159d0086011802080630c5c25c402d81a226ba014c65d1365009600188d7052a238a003c11d000d008e32e86590c8a2cc2010c0210c9a194459740219666199c5c840078236000c00380198006238c0018018803f000c011401d8006008c00cc667122900560018023115a042446d401385ee1c4434f40118006001c466400b8006001a002c003000e238a001c4a700060734009800b0cd600140018011094e03bc02e8019011e00741758015013205ac23782d104de16042c1803906ae0184040820b0d59002e0058013800a000c253805d00e2023a005c0050006004425380ef00ba0064047801d05d6005404c80bb0b02160c01c8061010218ac2a480130006022a002c003094e073400180ef000a0fc41ef826e800b000c010803908d6129c02e8011003203bc082800b01e2143c45985c701ea009400f81db03a208940028317016a012a012c4a70006017400880190a1e170c45980f100720bac07781b500e609ac0348029000a06c43bf80bf04c1008600180ef094e01740bc80210cd60be4012801d01ea01ec0ae826e804b000c0364021894e000c02e8011003205e438180ef0926073c234801f014a007407a807b03d600140358065008212a43328076803f000c08a401983f619ac0c2400b847e000e005800300a5002e24980030042002c381801102b6046c0d0801903aa067c117820d034e0014061801e8033000c0ad81410006056c08d80550341000e0058021061a040408b8151000607c400c827f045e05e476780251e32020c09784a701720fe402d812300790066010800b022e046c00181f503e21c0c0b781d71cb61a6c3a68019022600c40ab84a88033008400581170236000c0fa81f103ae396c34d874d0e0605bc008808d000a123404b814d04e6167c4e140038016008408d830d02020b7c001802d02a607b4021803f0062199400c403182a20c3408082df0061006600c8972807f00840058703007e0fc41ef8af102122d9a01fc0210016046c3818665092604e403b84a8805b000c005802102361c0c0088005005a05e40d18171044900b60018011000a0084046800b02361c0c0318665003f04e411240038016000c0bc81710006004411780050236097c24984a90e963a2c0164003801600840a8830d02020b7c00f8003009e00c66ae80310b02063403081bf01a9000e01082df00160c34080801f02a6010c09f805f02a2107471b85b7031a3c24226803f0a4a148c0268003028a053c071404d883a046c12f86650099010e0f4823100f9007e010800b0236097c249830d0e0600440468005005a199435b8e8b118e242c48186770e960ffc06c81370951002e0a4800b022e0712005c0430016039c2498105061a008416f801103fa07b419180051d9e0494050825d0d721adc37386f5003e027c07d82310172042c06e806f03a602c203bc74b0e9a3a2c34d81c301ee396c5244063833604340be404d91ba3c74060404383fa067408d81ad01e500860108011022e0872010c021045e046c0268043002207dc031805589260292010c04300420044002805502f208f410b40558086004400281250d6a1a6c0268e5b023607da026c0110cca290a021c0110cca2362010c01103dd007e07080de802f146c14040118022129c0e6811b00220684021801705ca06e400f801100aa01dc0d38021045e0752010c04d0d561bbc35686df010200842a482630b6a070203bc0111bae05e42a481d500fe034c72d40438022068400f801705ca00440f28043034e01343538e8b024a014e08b8158808700446eb81790a9205340ea401f8022056a00bc0110291004e23581a902ea025a008c6650026129c008805d00e2005c077801d02c211bc1368e5b0d361d3404b826e802f19942468011094e01740098071003a0b5407780990ae20c64252826f002e05e401c81110136027200bc01101de09bc1ef84a700ba004c038801d08de09b45e787468027129c008805d0086143c45984f7003e0c5c00980a70081004e00f8317094e004402e80430a1e22cc27b808f047619a433280cf15c6004c0d5855b0166005a009c0ef04ae129c02e88b30a92023c2498013007211ac0c382768027129c02e801301de023c13780a3062e143c45984f705e203c405b828b0ba209840298213044e3c644ff80770412060200fc011012201040b08e030446023c07786690cca007c54580a102950246008808f01de129c02e809102f200e41f3846b0cd219941128a8a8123129c008805d008622cc04780ef0cd21994067826d04b62a2c57180730d72028418080390dce0a2c7ac8571040501b623780ef04de059c136404380223c0a00fc08f01da03bc334866515c609b412d81bb1515007633282708023045c008822f0cca007400f81f0803b199400e403d9b7a062c6db401d803a007e00f830d00223b3c02f8179094e05c41fc80b9018e36f43078db6803b) (ReplayFast.packedGroup 6 0xc72640419a6a00447234037808239ac6aa80151cbd00ae02d802b006e3502020c0411cae006c6a24041804e010201fc03f03e501162d482388027351c0098d4e8087398473680151aad01066a680131aa900fe2ef85db160100ce00486a2805f356473a801b1cdd0096017802480070dbc001402f87b6000a016c3d9000500a61f78002804f0db4001402386d6000a00fc3690005006e1b3800280330d94001401586c6000a009c35f000500461b88002800f0e0c003400f85720402005ceb5018a18a2003c4391b9900161c3802f0005000600580070001000e0018005001e2c2c32c8b08801f0014001806f087200140018b03001e004c55b400f800a000c0378011161a01d41898319001e269c08484331609004e002800300222c34024801502d203440078e03160900460218003823e000a002c667000604740018433000a006400d8005003e000c18d8041000a00541688047087200a401680130d3e0a3c14c865d0d6a003c7dc8b45158e1a6c0228182800b0054008800500060c6c0bc804d008200cc17b88f114ae009c35a87070d3e0b3c4d88295063201d4011402d85a20a54068802d002623b2019c019151d009e002817914ae1a6c02583c500461c0c5a1400580060014019401f8cba23ca002c025003e00640018005023226c200dc65d1521006601f80190036187c0278049002a19bc3538e8b18c6009a027c04f0037004418b80030636006c479812b00ea005446a84330872010406888ec8037014c001811d003200fc17c801500fe33a401380150006004400c831700ea2b1400d84391671014e001801100320c5c0128b4d025601d400a80230872006c5a1404d8866000a008c651002100fe00181190cce26c200cc651008e00fc4da8317003100fe026865100a601545a78661007e05e45a8405580a6000c18b81df0cce19745a6404d8ca223d402680538cce295a026c04d009f1984012404d80060c5c0ef88f28033000c4c689b103be0062024c11d0005011e08c8002808719443268b088023010c0088b4e8087047c021403f966e002c019866705f20b440938b3c8067047400a400585a20be40938a8d18da1a6c38386a71d160b4417c831b0d3e0c7402084330009007e333801e804f2cfc3308b3c803319844d9401592b6018c08f8667129d003e0078add023e01da007c66715d1000e005803e8003009432c800100ae0184029804700061284007807b009a015c00080150032000c18684a10c7e17946ae857100a6011c045827f1d9e3c64033805d00f2020a00cc06100ae000400a808b00da05a40398027008e120c0248064802b000470180028003000c02b830d0c32013c00c807100be01b40138703020201cc00a803301ae000402381a502da015202fc04f004e006403880cf0116015c172804700aa1ccc00082a7015201a40bc807a80af048400cc1170031013602a808500d1012e07582cd00fe021a023c00b004900e630b8038807b0094333864d11cd00e630c8020805f00bc0ca804700ad00be0ca802f06da0d7c6a5402f9a860d9c72a401f809600bc5ad804d003e008c58a865116c600e4576803d16b219740848b61137a0c6403a4039809a007c011831300ea00e2017c4330099007e11d802f003e0132017c023009a00bc14a8025059a0be418e87051d161c345aa404b823e013201ecaed007a008c0268119137a033c2188b5a807b2c5438180398cba2d82017c1191379009601288af02320202012c025009e10cc04040258102009400388a501a210e44854025805e0094472402f805e194448e402f8102047c47280390102008c01782eb0b9204a448588dd021210cc027402f810200bc08f88e4805f0204011802f0073197448d402f88fa03a2012c11f0101007e08f8b14803b06cc0ec8b268023199c3268b0c8003002c01e8011003a0b9400f805d000200947be804a804b0174148808a803b00f400880530102007400f805d004a00bc000861900720a5c03682df0522022c11881f901f604f201cc03900970a5c0364039805e0b7c025877f04c200e4118807d09ee095201cc2190072081c2fb404b843208040c880e2803f020400f802500020864034805d00d601b40998dfd0102012c02f81548097015402e8081009615cc6ff8ed504021454071406b80ba0094017800105be3df412c806b0b8e172403982df0102045c326804b002a06343bf804e80d7000416f8253045209642da8f7d0116009410c80690102014c30982db022e046c0388061011a0bf423b81430c461de474586a5038606dc0278dfd09ee3a9c323877f0095009610c806901021524012854f00a60b946eb40658c9a012a000c00b043200041fa8d110102098c00fc65900a50006000801f004f009c0294001803e04c416f8001010208640348dd7116601ec05580608003007c00080038096193404040018a92000c0178219003e01a40408d23001213ec07282df000204c40c68de90efe0264226804f015e040c03080ab00f601ac0328703002a01ca035c309040e00e4049821501ae05da01ec21b023e004201cc4bd1b3100960b2853700f601a42a88080803b191c0254005804a0074002402580160092013c6590101008e011803d1341008e46c8027157e00e44a4806b00461ad434d8c6d159610e4568865d078a2b6c0bc8a428047)) (q (ReplayFast.packedGroup 4 0x72020c02500a60142019c2870c5900be28c8028803f1814020401b808e0124019824b09d6000a00cc0110c1e182c01740118032006c72480111c95006e00f801b1c99009e0138e771ab6006c73840199a7234dc00c8d3a80670124025802d809a0d5425e8032804f00b46a780111cd9004e0218013004e006c72c40538a2a00a2000ceb70001001e003800080a30164000404f9eca0002026ceeb0001012e21c8000809310cc0004047887a000201bc11f000100d62568000806312ac000402383261d0a001c0310006355c0118d5a8007000c0138e768063398c6a380111cc100b600c801f1aad00ae2588000805314ec00a8532802f14ec00a8025002e14ca012c53b0ac20056012804709e614c40008015032e3b4c0168e3c802b13bc2788f65009214c4012804709e600a401580290a620224014849f09e2011c01284f509e614c40bd80150d7e163402582c3006a10cc2db402b811200c4692401580b600ac01b82431c8a392400a8d388097079c0bd8051011239243058e6a8093047c01040478a623f1a018ce27002a38a2016cd2d002a38fa014c05900620b0a012c4ef09e214c40008f65004a00a401686591209009600084ef09e214c4023811f004a197458d404780023d940128b748083011c0208027004634ea023ce451a72) (ReplayFast.packedGroup 3 0xac00185d50036011c0018025005600c401a80370072012c0248005000e0024000800b0269000602780010089002e0118331001a16ba004c005067e00240668258800f012c023802b00060094002833f057e0ac41298007001e00262b78018800f000c01a804b009200dc0198020800700ac0188035008e00dc01c804b00920044001853b0052005401780410992004c01e80210392002c00381af00760cc4004813a800700ac001802d004d004602480470096004401680470056005c00f4011802e00ac02386050021005e02380370092005c020803f0cce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26422 : (runProg 6 (evenMask 217) (s26422,get4 s26422 0) p26422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h24 h60 h64 h72 h76 h80 h103 h108 h120 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26422 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4334,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1181,Z5373,Z1181,Z1181⟩,⟨(R u109 Z2115 109),(R Z6184 u74 74),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z3056 60),Z7523,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z262,(R Z4644 u103 103),Z262,Z262⟩,⟨(R (R Z1410 u75 75) u92 92),Z5527,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 Z2360 109),(R Z6482 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3352⟩,⟨⟨(R u80 Z711 80),(R (R Z4878 u72 72) u103 103),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1567 29),(R Z5704 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2558 113),(R (R Z6720 u68 68) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3595⟩,⟨⟨Z993,Z5192,Z993,Z993⟩,⟨Z1856,(R Z5853 u120 120),Z1856,Z1856⟩,⟨Z2828,(R Z6984 u92 92),Z2828,Z2828⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4402,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5392 u103 103),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R Z2210 u44 44),(R (R Z6246 u24 24) u75 75),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u64 Z3169 64),(R Z7583 u92 92),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z308,(R (R Z4760 u72 72) u103 103),Z308,Z308⟩,⟨(R u29 Z1473 29),Z5567,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2420 109),(R Z6520 u92 92),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3417⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5058,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u80 Z1646 80),Z5738,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2614 113),(R (R Z6807 u68 68) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3647⟩,⟨⟨(R (R Z1040 u68 68) u92 92),(R Z5243 u120 120),(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨Z1961,(R (R Z5968 u68 68) u75 75),Z1961,Z1961⟩,⟨(R u64 Z2857 64),Z7087,(R u64 Z2857 64),(R u64 Z2857 64)⟩,(R (R Z4034 u72 72) u120 120)⟩⟩,⟨⟨⟨Z88,Z4512,Z88,Z88⟩,⟨Z1321,Z5438,Z1321,Z1321⟩,⟨(R u45 Z2299 45),Z6382,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3261 u128 128),(R Z7674 u24 24),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z357,(R Z4804 u72 72),Z357,Z357⟩,⟨(R u93 Z1495 93),Z5606,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),Z6572,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3489⟩,⟨⟨Z923,Z5110,Z923,Z923⟩,⟨Z1761,(R Z5767 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2708 113),(R Z6840 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3735⟩,⟨⟨(R Z1116 u24 24),(R Z5287 u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1989,(R Z6012 u68 68),Z1989,Z1989⟩,⟨Z2978,(R Z7207 u74 74),Z2978,Z2978⟩,Z4198⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4568,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1362,(R Z5483 u103 103),Z1362,Z1362⟩,⟨(R u109 Z2325 109),(R (R Z6449 u24 24) u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3279 64),Z7746,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z531,(R Z4853 u72 72),Z531,Z531⟩,⟨(R u93 Z1528 93),Z5658,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2525 49),Z6658,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3533⟩,⟨⟨Z962,Z5160,Z962,Z962⟩,⟨Z1821,(R Z5812 u120 120),Z1821,Z1821⟩,⟨Z2779,Z6888,Z2779,Z2779⟩,Z3800⟩,⟨⟨Z1143,Z5326,Z1143,Z1143⟩,⟨Z2040,Z6078,Z2040,Z2040⟩,⟨Z3012,(R Z7364 u75 75),Z3012,Z3012⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4349,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1187,Z5377,Z1187,Z1187⟩,⟨Z2145,(R (R Z6192 u74 74) u92 92),Z2145,Z2145⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7542,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z270,(R Z4696 u120 120),Z270,Z270⟩,⟨Z1415,Z5537,Z1415,Z1415⟩,⟨(R u109 Z2365 109),(R Z6494 u92 92),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3361⟩,⟨⟨(R Z747 u16 16),(R Z4884 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1581 93),(R Z5713 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2579 49),(R (R Z6737 u68 68) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3617⟩,⟨⟨Z1003,Z5203,Z1003,Z1003⟩,⟨(R u45 Z1873 45),(R Z5859 u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6989 u92 92),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R Z3982 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4449,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1254,Z5401,Z1254,Z1254⟩,⟨(R u108 Z2223 108),(R Z6260 u75 75),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3205 u128 128),Z7597,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z320,(R Z4775 u72 72),Z320,Z320⟩,⟨(R u29 Z1483 29),(R Z5577 u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6534,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3452⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5068,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5743 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2626,(R Z6813 u68 68),Z2626,Z2626⟩,Z3675⟩,⟨⟨Z1065,Z5262,Z1065,Z1065⟩,⟨Z1967,(R (R Z5982 u24 24) u68 68),Z1967,Z1967⟩,⟨(R u113 Z2921 113),Z7102,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4126⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4522 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1328,(R Z5450 u120 120),Z1328,Z1328⟩,⟨(R u45 Z2304 45),(R Z6406 u92 92),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 Z3267 64),(R Z7697 u92 92),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4811 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1499 93),Z5620,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2512 113),Z6584,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3498⟩,⟨⟨Z928,(R Z5123 u120 120),Z928,Z928⟩,⟨Z1770,Z5781,Z1770,Z1770⟩,⟨Z2734,(R Z6848 u68 68),Z2734,Z2734⟩,Z3756⟩,⟨⟨(R Z1121 u24 24),(R Z5299 u120 120),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1996,(R Z6024 u68 68),Z1996,Z1996⟩,⟨Z2991,(R Z7312 u75 75),Z2991,Z2991⟩,(R Z4224 u103 103)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4589 u103 103),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1370,Z5494,Z1370,Z1370⟩,⟨(R u45 Z2330 45),(R Z6454 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z7771,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨Z618,(R Z4859 u72 72),Z618,Z618⟩,⟨(R u93 Z1532 93),(R Z5668 u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2530 49),Z6674,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3542⟩,⟨⟨Z979,(R (R Z5168 u103 103) u120 120),Z979,Z979⟩,⟨Z1828,(R Z5823 u103 103),Z1828,Z1828⟩,⟨(R Z2783 u120 120),Z6899,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3826⟩,⟨⟨Z1164,Z5342,Z1164,Z1164⟩,⟨Z2046,Z6088,Z2046,Z2046⟩,⟨Z3042,Z7493,Z3042,Z3042⟩,(R Z4282 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4354 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1196,(R Z5382 u103 103),Z1196,Z1196⟩,⟨(R u108 Z2164 108),(R Z6210 u74 74),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3105,Z7559,Z3105,Z3105⟩⟩,⟨⟨(R Z295 u72 72),Z4708,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u60 Z1422 60),Z5549,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2385 45),(R Z6502 u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3384⟩,⟨⟨(R Z776 u75 75),(R Z4892 u72 72),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u93 Z1591 93),Z5719,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2590 49),(R (R Z6770 u68 68) u75 75),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3633⟩,⟨⟨(R Z1011 u24 24),Z5216,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1936,(R Z5871 u120 120),Z1936,Z1936⟩,⟨(R u64 Z2842 64),Z7014,(R u64 Z2842 64),(R u64 Z2842 64)⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4454 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1281 93),Z5411,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6280 u75 75),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3209,(R (R Z7635 u24 24) u92 92),Z3209,Z3209⟩⟩,⟨⟨Z343,(R Z4783 u72 72),Z343,Z343⟩,⟨(R u93 Z1487 93),(R Z5583 u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6546,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3458⟩,⟨⟨Z883,Z5083,Z883,Z883⟩,⟨Z1712,(R Z5749 u120 120),Z1712,Z1712⟩,⟨Z2670,(R (R Z6825 u24 24) u68 68),Z2670,Z2670⟩,Z3689⟩,⟨⟨(R u93 Z1083 93),(R Z5273 u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1973,(R Z5990 u68 68),Z1973,Z1973⟩,⟨(R u113 Z2934 113),(R Z7114 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4164⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4536,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1351,(R Z5460 u120 120),Z1351,Z1351⟩,⟨(R u109 Z2315 109),Z6420,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u60 Z3271 60) 64),(R Z7725 u92 92),(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4825 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1503 29),(R Z5634 u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2516 113),Z6608,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3506⟩,⟨⟨Z933,Z5141,Z933,Z933⟩,⟨Z1791,Z5788,Z1791,Z1791⟩,⟨Z2750,(R Z6857 u68 68),Z2750,Z2750⟩,Z3763⟩,⟨⟨Z1131,Z5306,Z1131,Z1131⟩,⟨Z2032,(R Z6056 u24 24),Z2032,Z2032⟩,⟨(R Z2996 u124 124),(R Z7324 u75 75),(R Z2996 u124 124),(R Z2996 u124 124)⟩,(R Z4238 u120 120)⟩⟩,⟨⟨⟨Z218,(R Z4606 u120 120),Z218,Z218⟩,⟨Z1382,Z5501,Z1382,Z1382⟩,⟨(R u45 Z2334 45),(R Z6462 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3320,Z7785,Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4864 u72 72) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1536 93),(R (R Z5683 u103 103) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2550 113),Z6681,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3568⟩,⟨⟨Z983,Z5178,Z983,Z983⟩,⟨Z1837,(R Z5830 u103 103),Z1837,Z1837⟩,⟨Z2787,(R Z6948 u92 92),Z2787,Z2787⟩,Z3854⟩,⟨⟨(R Z1171 u24 24),Z5353,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2050,(R Z6122 u24 24),Z2050,Z2050⟩,⟨(R Z3046 u124 124),(R Z7504 u24 24),(R Z3046 u124 124),(R Z3046 u124 124)⟩,(R Z4297 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4366,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1229,(R Z5386 u120 120),Z1229,Z1229⟩,⟨(R u108 Z2176 108),(R Z6220 u74 74),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7575 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4720 u120 120),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u60 Z1431 60),(R Z5560 u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2396 45),(R Z6512 u92 92),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3395⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4897 u72 72),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1595 93),(R Z5727 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2604 113),(R Z6798 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3641⟩,⟨⟨Z1028,Z5230,Z1028,Z1028⟩,⟨Z1948,(R Z5956 u68 68),Z1948,Z1948⟩,⟨(R u64 Z2848 64),(R Z7059 u75 75),(R u64 Z2848 64),(R u64 Z2848 64)⟩,(R Z4016 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4494,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1304,Z5426,Z1304,Z1304⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6354 u24 24),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3254,(R (R Z7640 u24 24) u92 92),Z3254,Z3254⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4792 u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1491 93),Z5599,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2498 49),Z6556,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3464⟩,⟨⟨Z907,Z5097,Z907,Z907⟩,⟨Z1749,(R Z5761 u103 103),Z1749,Z1749⟩,⟨(R Z2678 u124 124),(R (R Z6831 u68 68) u92 92),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3715⟩,⟨⟨Z1102,Z5279,Z1102,Z1102⟩,⟨Z1980,(R Z6000 u68 68),Z1980,Z1980⟩,⟨(R u60 Z2958 60),(R Z7122 u92 92),(R u60 Z2958 60),(R u60 Z2958 60)⟩,Z4182⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4548,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R (R Z1357 u74 74) u92 92),Z5471,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u109 Z2320 109),Z6432,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R u60 Z3275 60) 64),Z7739,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4834 u72 72) u120 120),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u29 Z1508 29),Z5646,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2521 113),Z6620,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3527⟩,⟨⟨Z953,Z5152,Z953,Z953⟩,⟨Z1815,(R Z5798 u120 120),Z1815,Z1815⟩,⟨Z2768,(R Z6871 u68 68),Z2768,Z2768⟩,Z3774⟩,⟨⟨Z1135,Z5318,Z1135,Z1135⟩,⟨Z2036,Z6064,Z2036,Z2036⟩,⟨(R u60 Z3002 60),(R (R (R Z7332 u24 24) u75 75) u92 92),(R u60 Z3002 60),(R u60 Z3002 60)⟩,Z4254⟩⟩,⟨⟨⟨Z244,(R Z4632 u103 103),Z244,Z244⟩,⟨Z1404,Z5508,Z1404,Z1404⟩,⟨(R u109 Z2356 109),(R Z6474 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3335,Z7810,Z3335,Z3335⟩⟩,⟨⟨Z671,(R Z4871 u72 72),Z671,Z671⟩,⟨(R u29 Z1556 29),(R Z5698 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2554 113),Z6696,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3589⟩,⟨⟨Z988,Z5185,Z988,Z988⟩,⟨(R u108 Z1849 108),(R Z5839 u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2801,Z6963,Z2801,Z2801⟩,Z3873⟩,⟨⟨Z1175,(R Z5359 u120 120),Z1175,Z1175⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6146,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R Z3050 u124 124),(R Z7514 u92 92),(R Z3050 u124 124),(R Z3050 u124 124)⟩,Z4310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4336,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1182,(R Z5374 u103 103),Z1182,Z1182⟩,⟨(R u109 Z2121 109),(R (R Z6186 u24 24) u74 74),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7531,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z263,(R Z4646 u103 103),Z263,Z263⟩,⟨(R (R Z1411 u75 75) u92 92),(R Z5528 u120 120),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 Z2361 109),(R Z6484 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3355⟩,⟨⟨(R Z722 u74 74),(R (R (R Z4879 u72 72) u103 103) u120 120),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u29 Z1568 29),Z5710,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2575,(R Z6734 u68 68),Z2575,Z2575⟩,Z3613⟩,⟨⟨Z997,Z5194,Z997,Z997⟩,⟨(R u108 Z1858 108),Z5855,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2831,(R Z6986 u92 92),Z2831,Z2831⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4406 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5393 u103 103) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2212 u44 44),(R (R Z6248 u24 24) u75 75),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3183,(R Z7584 u92 92),Z3183,Z3183⟩⟩,⟨⟨Z309,(R Z4763 u72 72),Z309,Z309⟩,⟨(R u29 Z1474 29),(R Z5568 u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2421 109),(R Z6521 u92 92),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3422⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5064,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1654 u92 92) u128 128),(R Z5739 u120 120),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u113 Z2615 113),(R Z6809 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3649⟩,⟨⟨(R (R Z1041 u68 68) u92 92),Z5253,(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨Z1962,(R Z5974 u68 68),Z1962,Z1962⟩,⟨(R Z2863 u24 24),Z7089,(R Z2863 u24 24),(R Z2863 u24 24)⟩,(R (R Z4036 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4516,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1322,(R Z5439 u120 120),Z1322,Z1322⟩,⟨(R u45 Z2300 45),(R Z6402 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3263,(R Z7680 u24 24),Z3263,Z3263⟩⟩,⟨⟨Z360,(R (R Z4805 u72 72) u103 103),Z360,Z360⟩,⟨(R u93 Z1496 93),Z5607,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2509 113),Z6578,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3491⟩,⟨⟨Z924,(R Z5111 u120 120),Z924,Z924⟩,⟨Z1762,(R Z5770 u120 120),Z1762,Z1762⟩,⟨(R u113 Z2714 113),(R Z6842 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3737⟩,⟨⟨(R Z1117 u24 24),(R (R Z5288 u103 103) u120 120),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1990,(R Z6014 u68 68),Z1990,Z1990⟩,⟨Z2979,(R (R (R Z7227 u24 24) u74 74) u92 92),Z2979,Z2979⟩,Z4202⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4576 u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1363,(R (R Z5484 u103 103) u120 120),Z1363,Z1363⟩,⟨(R u109 Z2326 109),(R (R Z6450 u24 24) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3280 64),Z7757,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4854 u72 72),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1529 93),(R Z5659 u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2526 49),Z6660,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3536⟩,⟨⟨Z967,(R Z5161 u120 120),Z967,Z967⟩,⟨Z1822,(R Z5813 u120 120),Z1822,Z1822⟩,⟨Z2780,(R Z6889 u24 24),Z2780,Z2780⟩,Z3813⟩,⟨⟨Z1145,Z5330,Z1145,Z1145⟩,⟨Z2041,Z6080,Z2041,Z2041⟩,⟨Z3018,(R Z7390 u75 75),Z3018,Z3018⟩,Z4277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4350,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1190,(R Z5378 u120 120),Z1190,Z1190⟩,⟨Z2156,(R Z6196 u74 74),Z2156,Z2156⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7543,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z290,Z4702,Z290,Z290⟩,⟨(R u60 Z1417 60),(R Z5538 u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2382,(R Z6496 u92 92),Z2382,Z2382⟩,Z3373⟩,⟨⟨(R Z748 u16 16),(R (R Z4885 u72 72) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1582 93),Z5715,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2587 49),(R Z6740 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3618⟩,⟨⟨Z1004,(R Z5204 u120 120),Z1004,Z1004⟩,⟨(R u109 Z1905 109),(R Z5864 u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6990 u92 92),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,(R Z3984 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4450,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1255 29),Z5403,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2241 u75 75),(R Z6272 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R Z3206 u128 128),Z7606,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z322,(R (R Z4776 u72 72) u103 103),Z322,Z322⟩,⟨(R u93 Z1484 93),Z5579,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6536,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3454⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5069 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5745,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2628,(R (R (R Z6818 u24 24) u68 68) u92 92),Z2628,Z2628⟩,Z3680⟩,⟨⟨(R u93 Z1070 93),Z5263,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1969,(R (R Z5984 u24 24) u68 68),Z1969,Z1969⟩,⟨(R u113 Z2927 113),(R (R Z7107 u24 24) u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4533,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1329,(R Z5456 u103 103),Z1329,Z1329⟩,⟨(R u45 Z2312 45),(R Z6408 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3268 64),(R Z7699 u92 92),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4812 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1500,(R Z5621 u120 120),Z1500,Z1500⟩,⟨(R u113 Z2513 113),Z6588,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3500⟩,⟨⟨Z930,Z5133,Z930,Z930⟩,⟨Z1787,Z5782,Z1787,Z1787⟩,⟨Z2736,(R Z6850 u68 68),Z2736,Z2736⟩,Z3758⟩,⟨⟨Z1122,Z5301,Z1122,Z1122⟩,⟨Z2001,Z6030,Z2001,Z2001⟩,⟨(R Z2993 u124 124),(R (R Z7320 u24 24) u75 75),(R Z2993 u124 124),(R Z2993 u124 124)⟩,Z4228⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4592 u103 103),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1374,(R Z5495 u120 120),Z1374,Z1374⟩,⟨(R u45 Z2331 45),(R Z6456 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3284 64),Z7773,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4860 u72 72) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1533 93),Z5675,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2531 49),Z6676,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3543⟩,⟨⟨Z980,Z5173,Z980,Z980⟩,⟨Z1830,(R (R Z5824 u103 103) u120 120),Z1830,Z1830⟩,⟨(R Z2784 u120 120),(R Z6909 u74 74),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3829⟩,⟨⟨Z1167,Z5343,Z1167,Z1167⟩,⟨Z2047,Z6092,Z2047,Z2047⟩,⟨Z3043,Z7495,Z3043,Z3043⟩,(R Z4284 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4356 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1198,Z5383,Z1198,Z1198⟩,⟨(R u108 Z2165 108),(R Z6212 u74 74),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7567 u24 24) u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4714 u120 120),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1424,(R Z5551 u103 103),Z1424,Z1424⟩,⟨(R u45 Z2386 45),(R Z6503 u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3385⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4893 u72 72),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1592 93),Z5720,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2591 49),(R Z6793 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3635⟩,⟨⟨Z1016,Z5217,Z1016,Z1016⟩,⟨Z1937,Z5935,Z1937,Z1937⟩,⟨Z2843,Z7029,Z2843,Z2843⟩,(R Z4006 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4466,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1286 93),(R Z5413 u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6284 u75 75),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3211,(R (R Z7637 u24 24) u92 92),Z3211,Z3211⟩⟩,⟨⟨(R Z347 u72 72),(R Z4789 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1488 93),Z5593,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2490 49),Z6548,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3460⟩,⟨⟨Z894,(R Z5084 u120 120),Z894,Z894⟩,⟨Z1734,Z5752,Z1734,Z1734⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z6826 u24 24) u68 68),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3690⟩,⟨⟨Z1091,Z5275,Z1091,Z1091⟩,⟨Z1974,(R Z5992 u68 68),Z1974,Z1974⟩,⟨Z2942,(R Z7115 u24 24),Z2942,Z2942⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4538 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1354 u74 74) u92 92),Z5464,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u109 Z2316 109),Z6426,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3272 64),Z7733,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z465,(R Z4827 u72 72),Z465,Z465⟩,⟨(R u29 Z1505 29),(R Z5639 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2517 113),Z6610,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3508⟩,⟨⟨Z934,Z5142,Z934,Z934⟩,⟨(R Z1812 u103 103),(R Z5791 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2752,(R Z6858 u68 68),Z2752,Z2752⟩,Z3765⟩,⟨⟨Z1132,(R Z5308 u120 120),Z1132,Z1132⟩,⟨Z2033,(R Z6057 u92 92),Z2033,Z2033⟩,⟨(R Z2998 u124 124),(R Z7326 u75 75),(R Z2998 u124 124),(R Z2998 u124 124)⟩,(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4608 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1383,Z5502,Z1383,Z1383⟩,⟨(R u45 Z2336 45),(R Z6464 u24 24),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3321,Z7789,Z3321,Z3321⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4866 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,Z5688,Z1553,Z1553⟩,⟨(R u113 Z2551 113),Z6682,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3572⟩,⟨⟨Z984,(R Z5179 u120 120),Z984,Z984⟩,⟨Z1845,(R Z5831 u103 103),Z1845,Z1845⟩,⟨Z2795,Z6951,Z2795,Z2795⟩,Z3861⟩,⟨⟨(R Z1172 u24 24),Z5354,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2053,(R Z6123 u24 24),Z2053,Z2053⟩,⟨(R Z3047 u124 124),(R Z7506 u24 24),(R Z3047 u124 124),(R Z3047 u124 124)⟩,(R Z4298 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4368,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1232,Z5388,Z1232,Z1232⟩,⟨(R Z2187 u74 74),(R Z6224 u74 74),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7576 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z300,Z4730,Z300,Z300⟩,⟨(R u29 Z1469 29),(R Z5561 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2397 45),(R Z6514 u92 92),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3397⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z4899 u72 72) u120 120),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1606,(R (R Z5728 u103 103) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2605 113),(R Z6800 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3642⟩,⟨⟨(R (R Z1036 u68 68) u92 92),(R Z5231 u120 120),(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨Z1951,(R Z5958 u68 68),Z1951,Z1951⟩,⟨(R u64 Z2851 64),Z7082,(R u64 Z2851 64),(R u64 Z2851 64)⟩,(R (R Z4020 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4496,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1307,(R Z5427 u120 120),Z1307,Z1307⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z6355 u24 24),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R Z3258 u128 128),(R (R Z7641 u24 24) u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4794 u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1492 93),(R Z5600 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2505 49),Z6560,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3465⟩,⟨⟨Z920,(R Z5098 u120 120),Z920,Z920⟩,⟨Z1751,(R Z5763 u103 103),Z1751,Z1751⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z6833 u68 68) u92 92),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,Z3716⟩,⟨⟨Z1112,Z5280,Z1112,Z1112⟩,⟨Z1983,(R Z6006 u68 68),Z1983,Z1983⟩,⟨(R u60 Z2959 60),(R Z7125 u92 92),(R u60 Z2959 60),(R u60 Z2959 60)⟩,Z4188⟩⟩,⟨⟨⟨Z147,Z4550,Z147,Z147⟩,⟨(R Z1358 u74 74),Z5474,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 Z2321 109),Z6436,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z7742,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4844 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1509 29),(R Z5648 u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2522,Z6624,Z2522,Z2522⟩,Z3528⟩,⟨⟨Z957,(R Z5153 u120 120),Z957,Z957⟩,⟨(R Z1817 u103 103),(R Z5803 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2769,(R Z6872 u68 68),Z2769,Z2769⟩,Z3793⟩,⟨⟨Z1137,(R Z5319 u103 103),Z1137,Z1137⟩,⟨Z2037,Z6068,Z2037,Z2037⟩,⟨(R u60 Z3005 60),(R (R Z7334 u24 24) u75 75),(R u60 Z3005 60),(R u60 Z3005 60)⟩,Z4258⟩⟩,⟨⟨⟨Z247,(R (R Z4634 u103 103) u120 120),Z247,Z247⟩,⟨(R (R Z1407 u75 75) u92 92),Z5516,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 Z2357 109),(R Z6476 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3337,Z7835,Z3337,Z3337⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4872 u72 72) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1564 29),Z5700,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2555 113),Z6704,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3591⟩,⟨⟨Z989,Z5186,Z989,Z989⟩,⟨Z1850,(R Z5843 u120 120),Z1850,Z1850⟩,⟨Z2803,(R (R Z6971 u24 24) u92 92),Z2803,Z2803⟩,Z3874⟩,⟨⟨Z1178,Z5362,Z1178,Z1178⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6148,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3051,(R Z7516 u92 92),Z3051,Z3051⟩,Z4318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4338 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1184,Z5375,Z1184,Z1184⟩,⟨Z2133,(R (R Z6187 u24 24) u74 74),Z2133,Z2133⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7540,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z267,(R Z4648 u103 103),Z267,Z267⟩,⟨(R Z1412 u75 75),Z5531,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2363 109),(R Z6486 u24 24),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3357⟩,⟨⟨Z724,(R (R Z4881 u72 72) u103 103),Z724,Z724⟩,⟨(R u29 Z1569 29),Z5711,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2576 49),(R Z6735 u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3614⟩,⟨⟨Z998,Z5198,Z998,Z998⟩,⟨(R u108 Z1861 108),Z5856,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6987 u92 92),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3884⟩⟩,⟨⟨⟨Z35,(R Z4408 u120 120),Z35,Z35⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5396 u103 103),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u108 Z2217 108),(R (R Z6252 u75 75) u92 92),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3201,(R Z7585 u92 92),Z3201,Z3201⟩⟩,⟨⟨Z310,(R (R Z4764 u72 72) u120 120),Z310,Z310⟩,⟨(R u29 Z1477 29),(R Z5573 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2424 109),(R Z6524 u92 92),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3427⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5066,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5741,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2616 113),(R Z6810 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3651⟩,⟨⟨Z1042,(R Z5254 u120 120),Z1042,Z1042⟩,⟨Z1963,(R Z5978 u68 68),Z1963,Z1963⟩,⟨Z2893,(R Z7095 u24 24),Z2893,Z2893⟩,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4518,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1323,Z5441,Z1323,Z1323⟩,⟨(R u45 Z2302 45),(R Z6404 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 (R u60 Z3265 60) 64),(R Z7689 u92 92),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨Z366,(R Z4808 u72 72),Z366,Z366⟩,⟨(R u93 Z1497 93),(R Z5609 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),Z6580,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3493⟩,⟨⟨Z926,Z5116,Z926,Z926⟩,⟨Z1763,Z5772,Z1763,Z1763⟩,⟨(R u113 Z2720 113),(R Z6845 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3738⟩,⟨⟨(R Z1118 u24 24),(R Z5291 u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1994,(R Z6016 u68 68),Z1994,Z1994⟩,⟨Z2989,(R (R Z7240 u74 74) u92 92),Z2989,Z2989⟩,Z4206⟩⟩,⟨⟨⟨Z164,Z4584,Z164,Z164⟩,⟨Z1368,Z5489,Z1368,Z1368⟩,⟨(R u109 Z2328 109),(R (R Z6451 u24 24) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z7761,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4855 u72 72) u120 120),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1530 93),Z5662,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2528 49),Z6664,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3538⟩,⟨⟨Z969,(R Z5166 u103 103),Z969,Z969⟩,⟨Z1824,(R Z5818 u103 103),Z1824,Z1824⟩,⟨(R Z2781 u120 120),Z6893,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3823⟩,⟨⟨Z1146,(R Z5332 u103 103),Z1146,Z1146⟩,⟨Z2044,Z6082,Z2044,Z2044⟩,⟨Z3037,(R Z7489 u24 24),Z3037,Z3037⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4351,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1193,Z5380,Z1193,Z1193⟩,⟨(R Z2157 u44 44),(R Z6200 u74 74),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u60 Z3067 60),Z7544,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z293,Z4704,Z293,Z293⟩,⟨Z1418,(R Z5543 u103 103),Z1418,Z1418⟩,⟨(R u45 Z2383 45),(R Z6498 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3375⟩,⟨⟨Z750,(R Z4889 u72 72),Z750,Z750⟩,⟨(R u93 Z1583 93),Z5716,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2588 49),(R Z6742 u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3620⟩,⟨⟨Z1005,Z5212,Z1005,Z1005⟩,⟨(R Z1920 u103 103),(R Z5865 u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7010,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,(R Z3986 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4451,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1266 29),(R Z5408 u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u108 Z2269 108),(R Z6274 u75 75),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3207 u128 128),Z7618,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z323,(R Z4779 u72 72),Z323,Z323⟩,⟨(R u93 Z1485 93),Z5580,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6538,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3455⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5079,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5746,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u60 Z2646 60),(R (R Z6821 u24 24) u68 68),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3684⟩,⟨⟨(R u93 Z1077 93),(R Z5264 u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1971,(R (R Z5986 u68 68) u92 92),Z1971,Z1971⟩,⟨(R u113 Z2928 113),(R Z7110 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4534,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1330,Z5458,Z1330,Z1330⟩,⟨(R u109 Z2313 109),Z6412,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u60 Z3269 60) 64),(R Z7706 u92 92),(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4821 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1501 29),(R Z5627 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2514 113),Z6596,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3503⟩,⟨⟨Z931,(R Z5134 u120 120),Z931,Z931⟩,⟨Z1788,(R Z5784 u120 120),Z1788,Z1788⟩,⟨Z2748,(R Z6853 u68 68),Z2748,Z2748⟩,Z3759⟩,⟨⟨Z1124,(R Z5303 u120 120),Z1124,Z1124⟩,⟨Z2002,(R Z6036 u74 74),Z2002,Z2002⟩,⟨(R Z2994 u124 124),(R (R Z7321 u75 75) u92 92),(R Z2994 u124 124),(R Z2994 u124 124)⟩,Z4234⟩⟩,⟨⟨⟨Z194,Z4596,Z194,Z194⟩,⟨Z1375,Z5497,Z1375,Z1375⟩,⟨(R u45 Z2332 45),(R Z6458 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3318,Z7774,Z3318,Z3318⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4861 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1534 93),(R Z5676 u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2532 49),Z6678,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3564⟩,⟨⟨Z981,(R Z5174 u120 120),Z981,Z981⟩,⟨Z1831,(R Z5826 u103 103),Z1831,Z1831⟩,⟨Z2785,(R Z6924 u75 75),Z2785,Z2785⟩,Z3830⟩,⟨⟨(R Z1169 u24 24),Z5345,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2048,Z6118,Z2048,Z2048⟩,⟨Z3044,Z7496,Z3044,Z3044⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4362,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1200,Z5384,Z1200,Z1200⟩,⟨(R u108 Z2173 108),(R Z6214 u74 74),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7572 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4716 u120 120),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u60 Z1426 60),Z5554,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2393 45),(R Z6504 u92 92),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3392⟩,⟨⟨(R u80 Z807 80),(R (R Z4894 u72 72) u120 120),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1593 93),(R Z5721 u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2602 113),(R (R Z6794 u24 24) u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3637⟩,⟨⟨Z1019,(R Z5218 u120 120),Z1019,Z1019⟩,⟨Z1940,Z5942,Z1940,Z1940⟩,⟨(R u64 Z2845 64),(R Z7045 u74 74),(R u64 Z2845 64),(R u64 Z2845 64)⟩,(R Z4008 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4476,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1287 93),(R Z5414 u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z6288 u75 75),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u64 Z3216 64),(R (R Z7638 u24 24) u92 92),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4790 u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1489 93),(R Z5594 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2493 49),Z6550,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3462⟩,⟨⟨Z904,Z5093,Z904,Z904⟩,⟨Z1735,(R Z5757 u120 120),Z1735,Z1735⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z6829 u68 68) u92 92),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z3691⟩,⟨⟨Z1095,Z5276,Z1095,Z1095⟩,⟨Z1975,(R Z5996 u68 68),Z1975,Z1975⟩,⟨Z2946,(R Z7116 u24 24),Z2946,Z2946⟩,(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4540 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1355 u92 92),Z5468,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2317 109),Z6428,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3273 64),Z7735,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z466,(R Z4828 u72 72),Z466,Z466⟩,⟨(R u29 Z1506 29),(R Z5643 u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2518 113),Z6612,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3510⟩,⟨⟨Z936,Z5143,Z936,Z936⟩,⟨(R Z1813 u103 103),(R (R Z5792 u103 103) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2754,(R Z6860 u68 68),Z2754,Z2754⟩,Z3767⟩,⟨⟨Z1133,(R Z5309 u120 120),Z1133,Z1133⟩,⟨Z2034,(R Z6058 u92 92),Z2034,Z2034⟩,⟨Z2999,(R Z7329 u75 75),Z2999,Z2999⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4616,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1386,(R Z5504 u120 120),Z1386,Z1386⟩,⟨(R u45 Z2338 45),(R Z6470 u24 24),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3325,Z7805,Z3325,Z3325⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4867 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),(R Z5694 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2552 113),Z6683,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3575⟩,⟨⟨Z985,Z5181,Z985,Z985⟩,⟨(R u108 Z1846 108),(R (R Z5833 u103 103) u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2796,(R Z6959 u24 24),Z2796,Z2796⟩,Z3866⟩,⟨⟨(R Z1173 u24 24),Z5357,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6126 u92 92),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z3048 u124 124),(R Z7507 u24 24),(R Z3048 u124 124),(R Z3048 u124 124)⟩,(R Z4300 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4378,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1238,Z5389,Z1238,Z1238⟩,⟨Z2189,(R Z6228 u74 74),Z2189,Z2189⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7580 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z304,Z4732,Z304,Z304⟩,⟨(R u29 Z1470 29),(R (R Z5562 u103 103) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2398 45),(R Z6516 u92 92),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3399⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z4900 u72 72) u120 120),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5733,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2612 113),(R Z6801 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3644⟩,⟨⟨(R Z1038 u68 68),Z5234,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1954,(R Z5960 u68 68),Z1954,Z1954⟩,⟨Z2852,(R Z7083 u24 24),Z2852,Z2852⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4498 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1309,Z5432,Z1309,Z1309⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z6358 u92 92),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R Z3259 u128 128),(R Z7644 u24 24),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4795 u72 72) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1493 93),Z5603,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),Z6564,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3467⟩,⟨⟨Z921,Z5101,Z921,Z921⟩,⟨Z1759,(R (R Z5764 u103 103) u120 120),Z1759,Z1759⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z6834 u68 68) u92 92),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,Z3719⟩,⟨⟨Z1113,(R Z5281 u120 120),Z1113,Z1113⟩,⟨Z1984,(R Z6008 u68 68),Z1984,Z1984⟩,⟨(R u60 Z2962 60),Z7146,(R u60 Z2962 60),(R u60 Z2962 60)⟩,Z4190⟩⟩,⟨⟨⟨Z153,Z4552,Z153,Z153⟩,⟨(R (R Z1359 u74 74) u92 92),Z5476,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u109 Z2323 109),Z6440,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 (R u60 Z3277 60) 64),Z7743,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4845 u72 72) u120 120),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u29 Z1510 29),Z5653,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2523 49),Z6654,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3530⟩,⟨⟨Z959,(R Z5157 u103 103),Z959,Z959⟩,⟨Z1818,(R Z5807 u120 120),Z1818,Z1818⟩,⟨Z2777,(R Z6876 u68 68),Z2777,Z2777⟩,Z3794⟩,⟨⟨Z1140,Z5322,Z1140,Z1140⟩,⟨Z2038,Z6070,Z2038,Z2038⟩,⟨(R u60 Z3006 60),(R (R Z7341 u24 24) u75 75),(R u60 Z3006 60),(R u60 Z3006 60)⟩,Z4260⟩⟩,⟨⟨⟨Z249,(R (R Z4636 u103 103) u120 120),Z249,Z249⟩,⟨(R Z1408 u92 92),(R Z5517 u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2358 109),(R Z6478 u24 24),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3339,Z7844,Z3339,Z3339⟩⟩,⟨⟨(R Z694 u16 16),(R Z4874 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1565 29),Z5701,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2556 113),(R Z6718 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3593⟩,⟨⟨Z991,(R Z5188 u120 120),Z991,Z991⟩,⟨(R u108 Z1852 108),Z5845,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2807,(R Z6974 u24 24),Z2807,Z2807⟩,Z3875⟩,⟨⟨Z1179,Z5368,Z1179,Z1179⟩,⟨(R (R Z2082 u72 72) u120 120),Z6150,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7517 u92 92),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩,Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4344,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1186,Z5376,Z1186,Z1186⟩,⟨Z2136,(R (R Z6188 u24 24) u74 74),Z2136,Z2136⟩,⟨(R u60 Z3061 60),Z7541,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z269,(R Z4694 u120 120),Z269,Z269⟩,⟨Z1414,Z5536,Z1414,Z1414⟩,⟨(R u109 Z2364 109),(R Z6488 u24 24),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3359⟩,⟨⟨(R Z745 u16 16),(R (R Z4882 u72 72) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1580 93),Z5712,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2578 49),(R (R Z6736 u24 24) u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3615⟩,⟨⟨Z999,(R Z5200 u103 103),Z999,Z999⟩,⟨(R Z1867 u68 68),(R Z5858 u120 120),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2835 u120 120),(R Z6988 u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4418,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5399 u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u108 Z2220 108),(R Z6256 u75 75),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3202,Z7589,Z3202,Z3202⟩⟩,⟨⟨Z314,(R Z4767 u72 72),Z314,Z314⟩,⟨(R u29 Z1481 29),Z5575,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2435,(R Z6528 u92 92),Z2435,Z2435⟩,Z3451⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5067,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5742,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2617 113),(R Z6812 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3672⟩,⟨⟨(R u29 Z1044 29),Z5258,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1966,(R Z5980 u68 68),Z1966,Z1966⟩,⟨(R u49 Z2895 49),(R Z7096 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4122⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4520,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1327,Z5449,Z1327,Z1327⟩,⟨(R u45 Z2303 45),(R Z6405 u92 92),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3266 64),(R Z7691 u92 92),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4809 u72 72) u120 120),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1498 93),Z5615,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2511 113),Z6582,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3495⟩,⟨⟨Z927,Z5122,Z927,Z927⟩,⟨Z1765,(R Z5779 u120 120),Z1765,Z1765⟩,⟨Z2731,(R Z6846 u68 68),Z2731,Z2731⟩,Z3741⟩,⟨⟨(R Z1119 u24 24),Z5293,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1995,(R Z6020 u68 68),Z1995,Z1995⟩,⟨Z2990,(R Z7285 u74 74),Z2990,Z2990⟩,Z4210⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4588,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1369,(R Z5490 u120 120),Z1369,Z1369⟩,⟨Z2329,(R (R Z6452 u24 24) u92 92),Z2329,Z2329⟩,⟨(R u64 (R u60 Z3282 60) 64),Z7770,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4858 u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1531 93),Z5667,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2529 49),Z6668,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3540⟩,⟨⟨Z971,(R Z5167 u103 103),Z971,Z971⟩,⟨Z1825,(R (R Z5819 u103 103) u120 120),Z1825,Z1825⟩,⟨(R Z2782 u120 120),Z6895,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3824⟩,⟨⟨Z1148,Z5335,Z1148,Z1148⟩,⟨Z2045,Z6084,Z2045,Z2045⟩,⟨Z3038,(R Z7490 u92 92),Z3038,Z3038⟩,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4352,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1195,Z5381,Z1195,Z1195⟩,⟨(R Z2159 u44 44),(R Z6204 u74 74),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7552,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R Z294 u72 72),Z4706,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u60 Z1420 60),(R Z5547 u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2384 45),(R Z6500 u92 92),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3382⟩,⟨⟨(R u80 Z758 80),(R (R Z4890 u72 72) u120 120),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1590 93),Z5718,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2589 49),(R (R Z6766 u68 68) u75 75),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3632⟩,⟨⟨Z1009,Z5213,Z1009,Z1009⟩,⟨Z1924,Z5868,Z1924,Z1924⟩,⟨Z2841,Z7011,Z2841,Z2841⟩,(R Z3996 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4452,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1267 29),Z5410,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u108 Z2270 108),(R Z6276 u75 75),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3208 u128 128),Z7625,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z340,(R (R Z4780 u72 72) u120 120),Z340,Z340⟩,⟨(R u93 Z1486 93),(R Z5582 u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2476 80),Z6540,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3456⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5080 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5748 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2651,(R (R Z6823 u24 24) u68 68),Z2651,Z2651⟩,Z3688⟩,⟨⟨(R u93 Z1082 93),Z5270,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1972,(R (R Z5988 u68 68) u92 92),Z1972,Z1972⟩,⟨(R u113 Z2933 113),(R Z7112 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4156⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4535,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1342,Z5459,Z1342,Z1342⟩,⟨(R u109 Z2314 109),Z6416,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R Z7719 u92 92),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨Z406,(R (R Z4822 u72 72) u120 120),Z406,Z406⟩,⟨(R u29 Z1502 29),(R (R Z5628 u103 103) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2515 113),Z6606,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3505⟩,⟨⟨Z932,Z5138,Z932,Z932⟩,⟨Z1789,(R Z5785 u120 120),Z1789,Z1789⟩,⟨Z2749,(R Z6854 u68 68),Z2749,Z2749⟩,Z3761⟩,⟨⟨Z1125,Z5305,Z1125,Z1125⟩,⟨Z2030,(R Z6054 u24 24),Z2030,Z2030⟩,⟨(R Z2995 u124 124),(R Z7323 u75 75),(R Z2995 u124 124),(R Z2995 u124 124)⟩,Z4236⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4604,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1380,(R Z5499 u120 120),Z1380,Z1380⟩,⟨(R u45 Z2333 45),(R Z6460 u24 24),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3319,Z7784,Z3319,Z3319⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4863 u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1535 93),(R Z5682 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2549 113),Z6680,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3566⟩,⟨⟨Z982,Z5176,Z982,Z982⟩,⟨Z1834,(R (R Z5828 u103 103) u120 120),Z1834,Z1834⟩,⟨(R Z2786 u120 120),(R Z6947 u24 24),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3832⟩,⟨⟨(R Z1170 u24 24),Z5347,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2049,Z6120,Z2049,Z2049⟩,⟨Z3045,(R (R Z7501 u24 24) u92 92),Z3045,Z3045⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4364,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1228,Z5385,Z1228,Z1228⟩,⟨(R u108 Z2174 108),(R Z6216 u74 74),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7573 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z298,(R Z4718 u120 120),Z298,Z298⟩,⟨(R u60 Z1428 60),(R Z5555 u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2395 45),(R Z6510 u92 92),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3393⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4896 u72 72),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1594 93),(R Z5726 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2603 113),(R (R Z6795 u68 68) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3639⟩,⟨⟨Z1022,Z5229,Z1022,Z1022⟩,⟨Z1943,(R Z5954 u68 68),Z1943,Z1943⟩,⟨Z2846,(R Z7055 u75 75),Z2846,Z2846⟩,(R Z4012 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4492,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1293 93),Z5417,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2279 108),Z6350,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3237,(R (R Z7639 u24 24) u92 92),Z3237,Z3237⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4791 u72 72) u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1490 93),Z5598,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2497 49),Z6552,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3463⟩,⟨⟨Z906,Z5096,Z906,Z906⟩,⟨Z1736,Z5760,Z1736,Z1736⟩,⟨(R Z2677 u120 120),(R (R Z6830 u68 68) u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3710⟩,⟨⟨Z1101,(R Z5277 u103 103),Z1101,Z1101⟩,⟨Z1976,(R Z5998 u68 68),Z1976,Z1976⟩,⟨Z2952,(R Z7120 u92 92),Z2952,Z2952⟩,(R Z4176 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4546,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1356 u74 74) u92 92),(R Z5469 u120 120),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u109 Z2319 109),Z6430,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3274 64),Z7738,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z478,(R Z4833 u72 72),Z478,Z478⟩,⟨(R u29 Z1507 29),Z5645,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2519 113),Z6616,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3521⟩,⟨⟨Z941,(R Z5144 u120 120),Z941,Z941⟩,⟨(R Z1814 u103 103),Z5797,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2757,(R Z6861 u68 68),Z2757,Z2757⟩,Z3773⟩,⟨⟨Z1134,Z5312,Z1134,Z1134⟩,⟨Z2035,(R Z6060 u92 92),Z2035,Z2035⟩,⟨(R u60 Z3000 60),(R Z7330 u75 75),(R u60 Z3000 60),(R u60 Z3000 60)⟩,Z4250⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4620,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1401,(R Z5505 u120 120),Z1401,Z1401⟩,⟨(R u45 Z2339 45),(R Z6472 u24 24),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3333,Z7806,Z3333,Z3333⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4868 u72 72) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),Z5697,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2553 113),Z6684,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3577⟩,⟨⟨Z986,(R Z5183 u120 120),Z986,Z986⟩,⟨Z1847,(R (R Z5834 u103 103) u120 120),Z1847,Z1847⟩,⟨Z2797,(R Z6960 u92 92),Z2797,Z2797⟩,Z3868⟩,⟨⟨Z1174,Z5358,Z1174,Z1174⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6138,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R Z3049 u124 124),(R Z7509 u24 24),(R Z3049 u124 124),(R Z3049 u124 124)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4396,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1248 u72 72),(R Z5391 u103 103),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2209,(R Z6244 u75 75),Z2209,Z2209⟩,⟨Z3158,(R Z7582 u92 92),Z3158,Z3158⟩⟩,⟨⟨Z307,(R Z4758 u72 72),Z307,Z307⟩,⟨(R u29 Z1472 29),(R Z5565 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2411 109),(R Z6518 u92 92),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3413⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4903 u72 72),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u80 Z1640 80),(R Z5734 u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2613 113),(R (R Z6806 u24 24) u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3645⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z5242,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1956,(R (R Z5964 u68 68) u74 74),Z1956,Z1956⟩,⟨(R u64 Z2854 64),(R Z7084 u92 92),(R u64 Z2854 64),(R u64 Z2854 64)⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4510,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1315,Z5434,Z1315,Z1315⟩,⟨(R u45 Z2297 45),Z6378,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3260 u128 128),(R Z7652 u24 24),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z354,(R Z4803 u72 72),Z354,Z354⟩,⟨(R u93 Z1494 93),(R Z5604 u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),Z6570,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3488⟩,⟨⟨Z922,Z5108,Z922,Z922⟩,⟨Z1760,(R Z5766 u103 103),Z1760,Z1760⟩,⟨(R u49 Z2682 49),(R Z6839 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3733⟩,⟨⟨Z1114,(R Z5286 u103 103),Z1114,Z1114⟩,⟨Z1987,(R Z6010 u68 68),Z1987,Z1987⟩,⟨Z2965,Z7165,Z2965,Z2965⟩,Z4194⟩⟩,⟨⟨⟨Z160,Z4556,Z160,Z160⟩,⟨Z1360,(R Z5477 u120 120),Z1360,Z1360⟩,⟨(R u109 Z2324 109),Z6444,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3278 64),Z7745,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z525,(R (R Z4851 u72 72) u103 103),Z525,Z525⟩,⟨(R u93 Z1527 93),Z5657,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2524 49),Z6656,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3531⟩,⟨⟨Z960,Z5158,Z960,Z960⟩,⟨Z1819,Z5810,Z1819,Z1819⟩,⟨Z2778,Z6887,Z2778,Z2778⟩,Z3799⟩,⟨⟨Z1142,(R Z5323 u120 120),Z1142,Z1142⟩,⟨Z2039,Z6072,Z2039,Z2039⟩,⟨(R u60 Z3009 60),(R (R Z7344 u75 75) u92 92),(R u60 Z3009 60),(R u60 Z3009 60)⟩,Z4270⟩⟩,⟨⟨⟨Z261,(R Z4642 u103 103),Z261,Z261⟩,⟨(R (R Z1409 u75 75) u92 92),Z5526,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2359 109),(R Z6480 u24 24),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3351,Z7846,Z3351,Z3351⟩⟩,⟨⟨(R Z695 u16 16),(R Z4875 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1566 29),(R Z5703 u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2557 113),(R (R Z6719 u24 24) u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3594⟩,⟨⟨Z992,(R Z5189 u120 120),Z992,Z992⟩,⟨(R u108 Z1855 108),Z5846,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2810,(R Z6977 u24 24),Z2810,Z2810⟩,Z3879⟩,⟨⟨Z1180,(R Z5369 u120 120),Z1180,Z1180⟩,⟨(R u45 Z2084 45),Z6152,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3054 60),(R Z7518 u92 92),(R u60 Z3054 60),(R u60 Z3054 60)⟩,Z4332⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26422 ok26422)
