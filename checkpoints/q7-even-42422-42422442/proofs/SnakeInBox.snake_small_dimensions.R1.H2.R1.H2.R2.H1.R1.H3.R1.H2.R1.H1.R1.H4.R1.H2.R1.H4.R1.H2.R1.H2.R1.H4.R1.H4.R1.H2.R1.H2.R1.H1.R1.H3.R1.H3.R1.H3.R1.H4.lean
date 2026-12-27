import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s33594 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 130851414065166) (lf 57349)) (node (lf 221203) (lf 810742495423397932) (lf 221203) (lf 221203)) (node (lf 8523358271) (lf 109961363914776) (lf 8523358271) (lf 8523358271)) (node (lf 14967038111) (lf 698136016694919176) (lf 14967038111) (lf 14967038111))) (node (node (lf 13355835527) (lf 3178809) (lf 135249997512726) (lf 13355835527)) (node (lf 15637880999) (lf 12885426211) (lf 15637880999) (lf 15637880999)) (node (lf 48933703852103) (lf 7896161312436369653788) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986815079) (lf 738675561106538518) (lf 7986815079) (lf 7986815079))) (node (node (lf 96216999387275) (lf 3211631) (lf 13288603718) (lf 96216999387275)) (node (lf 7583834157) (lf 6420151563962208682000) (lf 7583834157) (lf 7583834157)) (node (lf 1513271052884049936) (lf 7896026213243641315372) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 13503584177088541540398) (lf 1107993270875504708) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 7822122132367603810436) (lf 864774695835664408) (lf 8560181070686570725444) (lf 7822122132367603810436)) (node (lf 9076626847213796245654) (lf 9371810759746200797200) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 9371810779537410097204) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798732086116386390102) (lf 7305739390291907379208) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1204359) (lf 3244303) (lf 7969876223440722624526) (lf 1204359)) (node (lf 10551960965571011592206) (lf 1080971124496269356) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325151) (lf 6715326497336932417564) (lf 17114325151) (lf 17114325151)) (node (lf 15101264080) (lf 85221279006728) (lf 15101264080) (lf 15101264080))) (node (node (lf 10268778631) (lf 3195205) (lf 891795198181949462) (lf 10268778631)) (node (lf 90068884478223274941366282) (lf 1144019869408149568) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135164195684672269221896) (lf 9371720695450234617886) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781959) (lf 13154345028) (lf 16577781959) (lf 16577781959))) (node (node (lf 1140973577) (lf 3359103) (lf 135255768875116) (lf 1140973577)) (node (lf 16308953267) (lf 85771570872336) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 116559775957036) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946257) (lf 1071975465952673819) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118207768879251) (lf 1144021517937393688) (lf 9002983999846767853648) (lf 118207768879251)) (node (lf 12953526455) (lf 6420169582758764707864) (lf 12953526455) (lf 12953526455)) (node (lf 48933972287513) (lf 7896071254737473241142) (lf 48933972287513) (lf 48933972287513)) (node (lf 9372058511608756486326) (lf 9076842994153359736840) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4630618117) (lf 3522845) (lf 127553281785876) (lf 4630618117)) (node (lf 1466531) (lf 878301994975412276) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 9371720694350722990108) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 1107970729880502284) (lf 1876131) (lf 1876131))) (node (node (lf 5033517067) (lf 3539285) (lf 129753378816036) (lf 5033517067)) (node (lf 130303739125925) (lf 14227767363) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 7379562407478526738462) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145161) (lf 747687708499165220) (lf 16175145161) (lf 16175145161))) (node (node (lf 114358941221000) (lf 819744752043212816) (lf 882795695508586532) (lf 114358941221000)) (node (lf 134702591025301) (lf 6420241635954756255760) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319301) (lf 8855256906177794457646) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507057856721) (lf 630578723212591112) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7896026205551489900678) (lf 963859940924637212) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564861) (lf 6641602569237720039448) (lf 1564861) (lf 1564861)) (node (lf 119311307448473) (lf 9371846814931498893376) (lf 119311307448473) (lf 119311307448473)) (node (lf 134155989614776) (lf 118756651761676) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 1006706695) (lf 3309863) (lf 8560226080294565445652) (lf 1006706695)) (node (lf 10847144912193109418018) (lf 1080971125033140276) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12027736550504451858498) (lf 9371765730346996776988) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693637) (lf 1107970730014720014) (lf 7315693637) (lf 7315693637))) (node (node (lf 95117487743109) (lf 3440993) (lf 134152767569976) (lf 95117487743109)) (node (lf 131403384971407) (lf 1080980471888609364) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906463941) (lf 6715398563727063498796) (lf 15906463941) (lf 15906463941)) (node (lf 1941739) (lf 1071947981182058534) (lf 1941739) (lf 1941739))) (node (node (lf 46732801155093) (lf 1080953530431176720) (lf 8781623047872106397734) (lf 46732801155093)) (node (lf 65424767508503) (lf 9371729694952907980816) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151174) (lf 7896161322331974303790) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1675403390463148084) (lf 8559964864919107715080) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 84122774184073) (lf 10940039198) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074909) (lf 98966247473176) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 117661166649416) (lf 1663131) (lf 1663131)) (node (lf 140204243271870) (lf 1062926486464200716) (lf 140204243271870) (lf 140204243271870))))) (node (node (node (node (lf 90119) (lf 3178761) (lf 6125057700878335901710) (lf 90119)) (node (lf 1269899) (lf 864785697394393132) (lf 1269899) (lf 1269899)) (node (lf 4228243487) (lf 117657945423896) (lf 4228243487) (lf 4228243487)) (node (lf 70925010280529) (lf 738675560167014408) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 7305658333200028598407) (lf 3391803) (lf 8560027923010472411158) (lf 7305658333200028598407)) (node (lf 15637717129) (lf 954868679756480547) (lf 15637717129) (lf 15637717129)) (node (lf 48933166964745) (lf 8855401011470265925660) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927751) (lf 936833944711200790) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938911371) (lf 3482023) (lf 130855843250256) (lf 96217938911371)) (node (lf 1369155863667130384) (lf 7379382255796850196496) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 14027399313) (lf 7379562415175108132908) (lf 14027399313) (lf 14027399313)) (node (lf 132507192058031) (lf 936857584546742342) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7822230220957885309060) (lf 900827138058944536) (lf 9076734940747651481668) (lf 7822230220957885309060)) (node (lf 35737953558581) (lf 116557896908816) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076770979996205891734) (lf 116560312827956) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880279) (lf 7305793433487435923464) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1335435) (lf 3277077) (lf 972855593428254734) (lf 1335435)) (node (lf 855771350710796430) (lf 819750800632234030) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11806492703664705601592) (lf 7822131141761518780444) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 827459) (lf 698140415009931276) (lf 827459) (lf 827459))) (node (node (lf 110510650499205) (lf 3211591) (lf 9076734915458884042774) (lf 110510650499205)) (node (lf 11745452171) (lf 13423108168) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 8855220868584682405918) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 14496235547) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 44531361882121) (lf 3506559) (lf 135256305746036) (lf 44531361882121)) (node (lf 31339638579221) (lf 9371648630159615164432) (lf 31339638579221) (lf 31339638579221)) (node (lf 1744981) (lf 139649520484396) (lf 1744981) (lf 1744981)) (node (lf 8657969263) (lf 1071984265065775208) (lf 8657969263) (lf 8657969263))) (node (node (lf 100615582834823) (lf 783715955829489692) (lf 1098992666878574672) (lf 100615582834823)) (node (lf 12953526453) (lf 7895909108658213191704) (lf 12953526453) (lf 12953526453)) (node (lf 12691792317210304249880) (lf 116560447045686) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16577798361) (lf 1098953084459974664) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 9463472261) (lf 3490079) (lf 9933160468) (lf 9463472261)) (node (lf 55528357404677) (lf 900818892459933748) (lf 55528357404677) (lf 55528357404677)) (node (lf 55531042021381) (lf 95667980976156) (lf 55531042021381) (lf 55531042021381)) (node (lf 1892515) (lf 10403037198) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3490135) (lf 101166210285606) (lf 1155085)) (node (lf 1062952877763674276) (lf 14362894422) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7969930299079227113608) (lf 8855301933377975222302) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960523) (lf 972867689868099620) (lf 7449960523) (lf 7449960523))) (node (node (lf 82814444134824463330082835) (lf 878307490117713936) (lf 8560262117887677497380) (lf 82814444134824463330082835)) (node (lf 9002857885867424759972) (lf 7379472327789397770256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 7822284274044454305838) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507124990160) (lf 6051198663690790535176) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 31337759301653) (lf 1080971123422527516) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564851) (lf 94568200896536) (lf 1564851) (lf 1564851)) (node (lf 14564270233) (lf 131954281152576) (lf 14564270233) (lf 14564270233)) (node (lf 16376496316) (lf 9396289548) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 1543626759) (lf 3457325) (lf 8707836061681529323540) (lf 1543626759)) (node (lf 11745419399) (lf 900819985864613942) (lf 11745419399) (lf 11745419399)) (node (lf 127008023060679) (lf 7896071240443822080028) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778560549) (lf 9933119508) (lf 6778560549) (lf 6778560549))) (node (node (lf 10537246853) (lf 3195235) (lf 114362363281476) (lf 10537246853)) (node (lf 1071961176664260774) (lf 1008923970718318659) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15906513037) (lf 8264925065921484406828) (lf 15906513037) (lf 15906513037)) (node (lf 1974509) (lf 882806692436803640) (lf 1974509) (lf 1974509))) (node (node (lf 83418980840614172431630340) (lf 1143993478645571600) (lf 7674728341350577111096) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855654) (lf 7822230214356251344912) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748167) (lf 8855401021365870575662) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007283) (lf 107761266884616) (lf 2007283) (lf 2007283))) (node (node (lf 119307280507017) (lf 963857187447791646) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953559197) (lf 7084369463003828371480) (lf 12953559197) (lf 12953559197)) (node (lf 6241820701) (lf 9371900862525073948744) (lf 6241820701) (lf 6241820701)) (node (lf 70927023743073) (lf 82472901722126) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 548883) (lf 3293449) (lf 7969732108252646506510) (lf 548883)) (node (lf 10478164998020038606860) (lf 11544059948) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575599) (lf 8855392002071987912728) (lf 12953575599) (lf 12953575599)) (node (lf 12987084341976450695248) (lf 891797947497889800) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 79791760533807327459983364) (lf 3350935) (lf 7674674279463350894614) (lf 79791760533807327459983364)) (node (lf 127554490237064) (lf 963875884313002048) (lf 127554490237064) (lf 127554490237064)) (node (lf 44535120437257) (lf 6420241643651337650206) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 1098963531296833558) (lf 6912794663) (lf 6912794663))) (node (node (lf 783705509597364358) (lf 3211639) (lf 129756868477016) (lf 783705509597364358)) (node (lf 3557187603) (lf 8855121781696298680336) (lf 3557187603) (lf 3557187603)) (node (lf 132506252353737) (lf 8265006130714777223212) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144046262788374758) (lf 1107994370387132486) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 47830836387863) (lf 954852741401444376) (lf 972885280242204740) (lf 47830836387863)) (node (lf 1405154423445291032) (lf 139647641436176) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 53332287348821) (lf 139650057355316) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783927) (lf 882780302345797640) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 7158066364012550996100) (lf 3326231) (lf 7674521155976508391444) (lf 7158066364012550996100)) (node (lf 8191210140077751713934) (lf 900815587818102830) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953567420) (lf 6420241642551826022428) (lf 12953567420) (lf 12953567420)) (node (lf 843843) (lf 828747552983023628) (lf 843843) (lf 843843))) (node (node (lf 10268844169) (lf 3342663) (lf 972859991474765846) (lf 10268844169)) (node (lf 3020251173) (lf 954873085252239432) (lf 3020251173) (lf 3020251173)) (node (lf 128107668906183) (lf 98966650126366) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621357445551800392) (lf 15973179502) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 114908697059469) (lf 878287698908119056) (lf 7969741127546529169444) (lf 114908697059469)) (node (lf 64325255864341) (lf 6715326490739862650896) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610133) (lf 8855401020266358947884) (lf 64327403610133) (lf 64327403610133)) (node (lf 8657969261) (lf 130852286627950) (lf 8657969261) (lf 8657969261))) (node (node (lf 118208171532435) (lf 864780749122306076) (lf 9076870059731589120088) (lf 118208171532435)) (node (lf 12953526425) (lf 6420178589958019465240) (lf 12953526425) (lf 12953526425)) (node (lf 119311441764505) (lf 139650191573046) (lf 119311441764505) (lf 119311441764505)) (node (lf 16443580601) (lf 639588121490604044) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 10000375941) (lf 3227941) (lf 7674728321559367811092) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 12080144436) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953940565910645915652) (lf 9371729701549977747484) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990851) (lf 828747553117241358) (lf 1990851) (lf 1990851))) (node (node (lf 24740957888517) (lf 3359067) (lf 135251071254566) (lf 24740957888517)) (node (lf 1062952877763625100) (lf 16107044931) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8560262142083443753096) (lf 9371846796239801221150) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1071986469458493610) (lf 1107975678689460260) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 12013723795) (lf 9664225296) (lf 1044925282094219300) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 8855211853688846254096) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098995421161226388) (lf 9371810776238875213870) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577896691) (lf 7674512142180183867400) (lf 16577896691) (lf 16577896691))) (node (node (lf 48932092846103) (lf 810737553727979550) (lf 48932092846103) (lf 48932092846103)) (node (lf 1466523) (lf 8855211858086892765208) (lf 1466523) (lf 1466523)) (node (lf 1007709) (lf 8855392024062220468288) (lf 1007709) (lf 1007709)) (node (lf 2089087) (lf 747674512547692556) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764917767) (lf 3195187) (lf 90170020102166) (lf 4764917767)) (node (lf 15503515783) (lf 963870381587324982) (lf 15503515783) (lf 15503515783)) (node (lf 1035937878814244998) (lf 109961632350236) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443613413) (lf 882790749048438804) (lf 16443613413) (lf 16443613413))) (node (node (lf 17043571204107) (lf 3211625) (lf 135253084520516) (lf 17043571204107)) (node (lf 8781505959233624260750) (lf 1144037461594194016) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 129756332376204) (lf 7084360466799689891884) (lf 129756332376204) (lf 129756332376204)) (node (lf 15906676909) (lf 1071957876786708536) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108525670547) (lf 878287699444989976) (lf 882806690624864312) (lf 117108525670547)) (node (lf 101717107859607) (lf 100065222246416) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 100067638165556) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007253) (lf 127552476479496) (lf 2007253) (lf 2007253))) (node (node (lf 828746454143238280) (lf 1080971123556745246) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548469) (lf 9371765728147973521432) (lf 1548469) (lf 1548469)) (node (lf 6510338079) (lf 139652204838996) (lf 6510338079) (lf 6510338079)) (node (lf 3162371) (lf 90169483231246) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 9076536752677232869390) (lf 1204357)) (node (lf 103364630364308) (lf 954857684640227372) (lf 103364630364308) (lf 103364630364308)) (node (lf 12819292319) (lf 9372026936926361485336) (lf 12819292319) (lf 12819292319)) (node (lf 123709958062288) (lf 1071941932593037320) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 9740205143287027277828) (lf 3506497) (lf 8560172038198548529174) (lf 9740205143287027277828)) (node (lf 1400875) (lf 1008913531800387648) (lf 1400875) (lf 1400875)) (node (lf 57730333810761) (lf 94568603549726) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257831) (lf 11141341222) (lf 15638257831) (lf 15638257831))) (node (node (lf 1187857) (lf 3449251) (lf 129757942218856) (lf 1187857)) (node (lf 12282405043) (lf 6420169578360718196752) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 7822320301741961707564) (lf 5839167571) (lf 5839167571)) (node (lf 1144046262788341934) (lf 1044949473161969744) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 47832447049751) (lf 963877532842246168) (lf 936857582734803014) (lf 47832447049751)) (node (lf 12416639157) (lf 9371954874934276915216) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348761) (lf 9371909858729212428340) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204310421719) (lf 8560226073697495678984) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 2483101701) (lf 3391773) (lf 107762072190996) (lf 2483101701)) (node (lf 417827) (lf 1080971124630487086) (lf 417827) (lf 417827)) (node (lf 581699) (lf 7379472334386467536924) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 972862741059141644) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379382255801213173892) (lf 3244369) (lf 108862657576996) (lf 7379382255801213173892)) (node (lf 7315234853) (lf 1080973874818842696) (lf 7315234853) (lf 7315234853)) (node (lf 128107132035269) (lf 7084369466302363254814) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 16510050422) (lf 15638257865) (lf 15638257865))) (node (node (lf 936828446616682632) (lf 878296495001272336) (lf 8560118002699601379364) (lf 936828446616682632)) (node (lf 93091568025198314593337364) (lf 7822131135164449013776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 100067235512366) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8657969233) (lf 7305541231908302716936) (lf 8657969233) (lf 8657969233))) (node (node (lf 6715326495144419672198) (lf 10469531676) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516157) (lf 86871619387416) (lf 516157) (lf 516157)) (node (lf 119311441666201) (lf 9372026953419035902006) (lf 119311441666201) (lf 119311441666201)) (node (lf 135256306679992) (lf 90169349013516) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 13221666949) (lf 3162407) (lf 8560181044298291658772) (lf 13221666949)) (node (lf 15369281669) (lf 954870335466537012) (lf 15369281669) (lf 15369281669)) (node (lf 14295801989) (lf 8855247889082935050268) (lf 14295801989) (lf 14295801989)) (node (lf 7315726437) (lf 972862741193359374) (lf 7315726437) (lf 7315726437))) (node (node (lf 95117487743115) (lf 3539291) (lf 114361557975096) (lf 95117487743115)) (node (lf 3154436111) (lf 963886874261880899) (lf 3154436111) (lf 3154436111)) (node (lf 1663115) (lf 139648580960286) (lf 1663115) (lf 1663115)) (node (lf 1639371844329750572) (lf 891803996086911014) (lf 1639371844329750572) (lf 1639371844329750572))) (node (node (lf 29139004465171) (lf 954870333050617872) (lf 882796795020214310) (lf 29139004465171)) (node (lf 65424767508531) (lf 95667175669776) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426915254343) (lf 116559910174766) (lf 65426915254343) (lf 65426915254343)) (node (lf 1108019665060905138) (lf 82472499068936) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 48932092846089) (lf 878301993499017246) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575925) (lf 8855220865286147522584) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 9371909865326282195008) (lf 1827019) (lf 1827019)) (node (lf 115457138711704186097745982) (lf 7969930265536739541004) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 11208302727) (lf 3506485) (lf 118757322850326) (lf 11208302727)) (node (lf 12416508069) (lf 1144014371850010678) (lf 12416508069) (lf 12416508069)) (node (lf 44535120453701) (lf 117658213859356) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 1044920335634071572) (lf 16443547813) (lf 16443547813))) (node (node (lf 81604190059559036492267526) (lf 3342697) (lf 127556637229126) (lf 81604190059559036492267526)) (node (lf 4362461201) (lf 1144046259834699888) (lf 4362461201) (lf 4362461201)) (node (lf 62128917192777) (lf 8855247897879028072492) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574823) (lf 972885282054144068) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 99516339626117) (lf 810731500307120152) (lf 8707836081472738623544) (lf 99516339626117)) (node (lf 135801968320663) (lf 105562780467216) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 105565196386356) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443416757) (lf 9127854088) (lf 16443416757) (lf 16443416757))) (node (node (lf 972878684850667656) (lf 783720896249823267) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564735) (lf 7896071238244798824472) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 139654083887216) (lf 15101321431) (lf 15101321431)) (node (lf 3227907) (lf 108861181181966) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 134149948997646) (lf 90117)) (node (lf 1286299) (lf 819749693805658147) (lf 1286299) (lf 1286299)) (node (lf 4228309039) (lf 8855337958876459368472) (lf 4228309039) (lf 4228309039)) (node (lf 17114587295) (lf 698139315229851656) (lf 17114587295) (lf 17114587295))) (node (node (lf 11208417415) (lf 3211577) (lf 10067378198) (lf 11208417415)) (node (lf 15637733513) (lf 12886237248) (lf 15637733513) (lf 15637733513)) (node (lf 57729796874311) (lf 8265096193911231774748) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 747682760361295894) (lf 7047274567) (lf 7047274567))) (node (node (lf 87420906365063) (lf 3260783) (lf 118761215164496) (lf 87420906365063)) (node (lf 7583670289) (lf 6641512492847125954576) (lf 7583670289) (lf 7583670289)) (node (lf 12396716473473078722576) (lf 8264961094718503436332) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 140203907735787) (lf 107760730013723) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7822230220957885309074) (lf 878307490654584856) (lf 9076689904751377694788) (lf 7822230220957885309074)) (node (lf 9076653869361651826838) (lf 109960827043856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 109963242962996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13798732086116386390070) (lf 7674674271766769500168) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 1335431) (lf 3326223) (lf 882783600880680974) (lf 1335431)) (node (lf 10551960982613777399830) (lf 1144008874291871788) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 7084261378811794538524) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 74775381630984) (lf 843877) (lf 843877))) (node (node (lf 13490004103) (lf 3293509) (lf 7969930271034297679894) (lf 13490004103)) (node (lf 11745468587) (lf 1144019866924638272) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 7084333437505344225310) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 13288128539) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898505) (lf 3383707) (lf 15838740588) (lf 44531361898505)) (node (lf 16308920467) (lf 7822122127965194256400) (lf 16308920467) (lf 16308920467)) (node (lf 14430134419) (lf 117659287601196) (lf 14430134419) (lf 14430134419)) (node (lf 7584211053) (lf 1071975468972752984) (lf 7584211053) (lf 7584211053))) (node (node (lf 87421443301511) (lf 734173611149213724) (lf 972891877311971408) (lf 87421443301511)) (node (lf 12416639129) (lf 6715317487938654404632) (lf 12416639129) (lf 12416639129)) (node (lf 53332287234073) (lf 8265006136212335362102) (lf 53332287234073) (lf 53332287234073)) (node (lf 16577896681) (lf 1044909888931430408) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 2483200005) (lf 3359007) (lf 130851816718356) (lf 2483200005)) (node (lf 1351717) (lf 864790088797028387) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 6641611578635998052380) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 85221547442188) (lf 1925351) (lf 1925351))) (node (node (lf 9597722763) (lf 3359063) (lf 134151425392676) (lf 9597722763)) (node (lf 130304812884133) (lf 14228676692) (lf 130304812884133) (lf 130304812884133)) (node (lf 119311039013001) (lf 105563719991326) (lf 119311039013001) (lf 119311039013001)) (node (lf 1974505) (lf 828752501791981604) (lf 1974505) (lf 1974505))) (node (node (lf 1204243) (lf 878301992559493136) (lf 7969885242734605287460) (lf 1204243)) (node (lf 134702859460757) (lf 6641602564839673528336) (lf 134702859460757) (lf 134702859460757)) (node (lf 117112149942421) (lf 9371765740242601426990) (lf 117112149942421) (lf 117112149942421)) (node (lf 1085498367919587536) (lf 78074452492296) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7896026205551422750854) (lf 1008895937198424092) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548467) (lf 6715389545532692463640) (lf 1548467) (lf 1548467)) (node (lf 14564368537) (lf 116561118134336) (lf 14564368537) (lf 14564368537)) (node (lf 1040507) (lf 127552744914956) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1543577607) (lf 3326247) (lf 9076734914359372414996) (lf 1543577607)) (node (lf 10847144907794593103878) (lf 1144013269854871604) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027664485213765386246) (lf 7379562406379015110684) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315693605) (lf 85221681659918) (lf 7315693605) (lf 7315693605))) (node (node (lf 9731940485) (lf 3490145) (lf 135252279214136) (lf 9731940485)) (node (lf 131404458746023) (lf 1144030862041055299) (lf 131404458746023) (lf 131404458746023)) (node (lf 15906463885) (lf 7084333445201925619756) (lf 15906463885) (lf 15906463885)) (node (lf 15906726061) (lf 1098969578946330662) (lf 15906726061) (lf 15906726061))) (node (node (lf 29139004465157) (lf 1080943082922860560) (lf 9002983976757023670310) (lf 29139004465157)) (node (lf 65424633258007) (lf 6715425569931664982032) (lf 65424633258007) (lf 65424633258007)) (node (lf 103366625961301253300994070) (lf 8265096203806836424750) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724904574675183108148) (lf 675614719486377992) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 101715094462613) (lf 10603749406) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094009373) (lf 7896017195049270280216) (lf 4094009373) (lf 4094009373)) (node (lf 122059885199514) (lf 123158724870216) (lf 122059885199514) (lf 122059885199514)) (node (lf 140204243140798) (lf 1098955283483230220) (lf 140204243140798) (lf 140204243140798))))) (node (node (node (node (lf 155655) (lf 3211529) (lf 6789140487533087719438) (lf 155655)) (node (lf 1286173) (lf 900814494413422636) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 123155503644696) (lf 8523341871) (lf 8523341871)) (node (lf 106390194929471084095537232) (lf 747682759421771784) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 1122313) (lf 3440955) (lf 7969741119849947774998) (lf 1122313)) (node (lf 15637880969) (lf 954868685058244672) (lf 15637880969) (lf 15637880969)) (node (lf 57729259986953) (lf 9371909845535072895004) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 972862741730230294) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911367) (lf 3195253) (lf 135253889826896) (lf 96217938911367)) (node (lf 1369155863667114000) (lf 83572547584016) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 16175079633) (lf 105564659515436) (lf 16175079633) (lf 16175079633)) (node (lf 140203907735727) (lf 972886381565771846) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1237015) (lf 10939990040) (lf 936856483223175236) (lf 1237015)) (node (lf 31339772813337) (lf 117657408552976) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061472918) (lf 117659824472116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880247) (lf 7674728314962298044424) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1597579) (lf 3162391) (lf 82473304375316) (lf 1597579)) (node (lf 999886538786652302) (lf 864786796906020910) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115624304824) (lf 7895918118056491204636) (lf 106115624304824) (lf 106115624304824)) (node (lf 827427) (lf 10403020812) (lf 827427) (lf 827427))) (node (node (lf 10268778629) (lf 3227975) (lf 936831194455736342) (lf 10268778629)) (node (lf 15772016811) (lf 13422362691) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013063) (lf 9371729702649489375262) (lf 119311039013063) (lf 119311039013063)) (node (lf 1621357445551800420) (lf 14496784472) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 5435957261) (lf 3539327) (lf 16375611508) (lf 5435957261)) (node (lf 64324987412517) (lf 6346391609265000529936) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610195) (lf 7896161321232462676012) (lf 64327403610195) (lf 64327403610195)) (node (lf 7584211025) (lf 1099005862830047336) (lf 7584211025) (lf 7584211025))) (node (node (lf 118207768879239) (lf 878297595318222876) (lf 8781695132953935151192) (lf 118207768879239)) (node (lf 106115288703129) (lf 8855139800492854706200) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622509781) (lf 117659958689846) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577798329) (lf 78074720927756) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 10000343173) (lf 3522847) (lf 7305649324896429572116) (lf 10000343173)) (node (lf 10773132750418740527108) (lf 900818886352986164) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11953868501719538221060) (lf 7822203199355556839452) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1990891) (lf 9530466318) (lf 1990891) (lf 1990891))) (node (node (lf 24740957888523) (lf 3539287) (lf 118758396592166) (lf 24740957888523)) (node (lf 1062944631225090188) (lf 15033172035) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560226109437932765320) (lf 9371810767442782191646) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 1044925283906158628) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 900809545336029200) (lf 8707836070477622345764) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 94567664025616) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098997070630109380) (lf 7896071250339426730030) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 132507124957392) (lf 6789068426640514777096) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 48929945346069) (lf 1144003926019784732) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564843) (lf 7822194189957278826520) (lf 1564843) (lf 1564843)) (node (lf 8265118743802991411352) (lf 139650862661696) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 1999036) (lf 7305649320498383061004) (lf 1999036) (lf 1999036)))) (node (node (node (lf 2617368583) (lf 3178801) (lf 9002983966861419020308) (lf 2617368583)) (node (lf 15503581351) (lf 13087719478) (lf 15503581351) (lf 15503581351)) (node (lf 118210990497927) (lf 8265006121918684200988) (lf 118210990497927) (lf 118210990497927)) (node (lf 107598678076773038304034852) (lf 738675560972320788) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 11611119757) (lf 3309923) (lf 118760409858116) (lf 11611119757)) (node (lf 1071952929991475342) (lf 1080981565829988419) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15906414733) (lf 8855220876281263800364) (lf 15906414733) (lf 15906414733)) (node (lf 16175177901) (lf 891813891691561016) (lf 16175177901) (lf 16175177901))) (node (node (lf 86321931657363) (lf 1144021517400522768) (lf 7969876246530466807864) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 8264952072126085890064) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 8855446057362144362542) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662517) (lf 108860778528776) (lf 16443662517) (lf 16443662517))) (node (node (lf 119307280490633) (lf 963877533244899358) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581245) (lf 100065759117336) (lf 1581245) (lf 1581245)) (node (lf 1826911) (lf 9372026963314640552008) (lf 1826911) (lf 1826911)) (node (lf 70927023743041) (lf 6051207674188580175886) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 8560027918612425900046) (lf 77978150488493595035746308)) (node (lf 85837127663780156267462668) (lf 13087637548) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575583) (lf 9371900836136794882072) (lf 12953575583) (lf 12953575583)) (node (lf 12987084341976450662480) (lf 936833943771676680) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 9740205138888510980100) (lf 3375425) (lf 7305793441184017317910) (lf 9740205138888510980100)) (node (lf 1044936279761125512) (lf 963875879145463872) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57730333745221) (lf 6641602572536254922782) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 85222218530838) (lf 16040927463) (lf 16040927463))) (node (node (lf 783713206245908618) (lf 3252619) (lf 130856380121176) (lf 783713206245908618)) (node (lf 7717953587) (lf 9371630615761105649680) (lf 7717953587) (lf 7717953587)) (node (lf 132505178546321) (lf 8855301941074556616748) (lf 132505178546321) (lf 132505178546321)) (node (lf 9372026984762366017710) (lf 108862054072390) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47832447000599) (lf 954846689523949592) (lf 9076843027138708570180) (lf 47832447000599)) (node (lf 1405158271937331224) (lf 8265096187314162008080) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 48934106603593) (lf 8855392017465150701620) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781975) (lf 7674737322161552801800) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1089541) (lf 3408153) (lf 90169885884436) (lf 1089541)) (node (lf 303139) (lf 11678277678) (lf 303139) (lf 303139)) (node (lf 12953567416) (lf 6641602571436743295004) (lf 12953567416) (lf 12953567416)) (node (lf 942187) (lf 882790748511567884) (lf 942187) (lf 942187))) (node (node (lf 110511187435657) (lf 3375433) (lf 91270471270436) (lf 110511187435657)) (node (lf 3020251149) (lf 963880282359513160) (lf 3020251149) (lf 3020251149)) (node (lf 119310502125705) (lf 7822230222052832739358) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621357445551784008) (lf 16375832692) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 114908697059465) (lf 878288798419763216) (lf 8560036937906308562980) (lf 114908697059465)) (node (lf 64324987297813) (lf 7084261372214724771856) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 8855446056262632734764) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084153425) (lf 134150821511284) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 100615985488007) (lf 900809546141335580) (lf 1071975467160813656) (lf 100615985488007)) (node (lf 1581241) (lf 6641539518842936737816) (lf 1581241) (lf 1581241)) (node (lf 15101272279) (lf 8855392018564662329398) (lf 15101272279) (lf 15101272279)) (node (lf 16443449529) (lf 81373255860236) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 11074117765) (lf 3260709) (lf 8560172037099036901396) (lf 11074117765)) (node (lf 12148121765) (lf 13087703092) (lf 12148121765) (lf 12148121765)) (node (lf 14295834821) (lf 6715425576528734748700) (lf 14295834821) (lf 14295834821)) (node (lf 1990819) (lf 882790748645785614) (lf 1990819) (lf 1990819))) (node (node (lf 9887580933094851559428) (lf 3391835) (lf 11141120038) (lf 9887580933094851559428)) (node (lf 1433647) (lf 16107724912) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 116558836432926) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 90170356400164) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 13087408144) (lf 7969822193439333613606) (lf 14161207443)) (node (lf 1499191) (lf 9371720687753653223440) (lf 1499191) (lf 1499191)) (node (lf 1098997070629994644) (lf 109962840309806) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16443662547) (lf 8559955857719852957704) (lf 16443662547) (lf 16443662547))) (node (node (lf 31337759285257) (lf 810734798842003486) (lf 31337759285257) (lf 31337759285257)) (node (lf 1400987) (lf 9371720692151699734552) (lf 1400987) (lf 1400987)) (node (lf 761883) (lf 9371900858127027437632) (lf 761883) (lf 761883)) (node (lf 70927023792239) (lf 7674737324360576057356) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 4765048839) (lf 3375413) (lf 101165136543766) (lf 4765048839)) (node (lf 100617059360903) (lf 963877534855512118) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 7896107269240841109532) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 891797948303196180) (lf 15906676933) (lf 15906676933))) (node (node (lf 17043571204103) (lf 3228009) (lf 13154385988) (lf 17043571204103)) (node (lf 4362461229) (lf 1144037459110920259) (lf 4362461229) (lf 4362461229)) (node (lf 129755929673868) (lf 98967589650476) (lf 129755929673868) (lf 129755929673868)) (node (lf 1941677) (lf 101165472677944) (lf 1941677) (lf 1941677))) (node (node (lf 86321931657349) (lf 774708756306296856) (lf 7674737348549831868472) (lf 86321931657349)) (node (lf 135802102669479) (lf 8264961079325340647440) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 7822239241346715402292) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007221) (lf 130851011411976) (lf 2007221) (lf 2007221))) (node (node (lf 972861642219094152) (lf 1144003926154002462) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12684992669) (lf 7379562404179991855128) (lf 12684992669) (lf 12684992669)) (node (lf 8523604055) (lf 131955757547606) (lf 8523604055) (lf 8523604055)) (node (lf 3187075) (lf 91268994875406) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 738668412804562958) (lf 1335429)) (node (lf 103364630364300) (lf 963864884029186092) (lf 103364630364300) (lf 103364630364300)) (node (lf 17114325175) (lf 6346391615862070296604) (lf 17114325175) (lf 17114325175)) (node (lf 123709958062288) (lf 1098963530357309448) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 84122371432583) (lf 3522881) (lf 882787998927192086) (lf 84122371432583)) (node (lf 3154485291) (lf 1080969474624847936) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852041) (lf 7822194193255813709854) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577847527) (lf 12349300792) (lf 16577847527) (lf 16577847527))) (node (node (lf 9346855575561) (lf 3187075) (lf 130857453863016) (lf 9346855575561)) (node (lf 12148170899) (lf 6641530507245635469328) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 7896107278036934131756) (lf 14430150867) (lf 14430150867)) (node (lf 1144045712696983726) (lf 1071971070926241872) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 84023517546404981246148614) (lf 1080947480969371672) (lf 972886379753832518) (lf 84023517546404981246148614)) (node (lf 101717107974297) (lf 9372026932528314974224) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106505241) (lf 9372026952319524274228) (lf 48934106505241) (lf 48934106505241)) (node (lf 140204310421687) (lf 9076734907762302648328) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4630585349) (lf 3440925) (lf 108861583835156) (lf 4630585349)) (node (lf 1351843) (lf 1144009971319816227) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 94568469331996) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1044920335097200652) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 3375445) (lf 114360215797796) (lf 1138699)) (node (lf 7315234829) (lf 1144024264971190339) (lf 7315234829) (lf 7315234829)) (node (lf 114912455598217) (lf 7822239229252087496734) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908967) (lf 16509788278) (lf 1908967) (lf 1908967))) (node (node (lf 936828446616682632) (lf 783715955024183312) (lf 7305793448880598712356) (lf 936828446616682632)) (node (lf 93091568025196665124454420) (lf 8264852992934283558928) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726246480931749908) (lf 7822239238048180518958) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107241) (lf 7674476113383164837896) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7895918115861830975622) (lf 13087506460) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1007677) (lf 7822131139562495524888) (lf 1007677) (lf 1007677)) (node (lf 14564384921) (lf 109964048269376) (lf 14564384921) (lf 14564384921)) (node (lf 135256306548920) (lf 101164465455116) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 13221798021) (lf 3211559) (lf 8781541973183208931348) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 963869282075697204) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 9371756723147742019612) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 1044920335231418382) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731940491) (lf 3318163) (lf 118759604551736) (lf 9731940491)) (node (lf 7449468967) (lf 963886881576763476) (lf 7449468967) (lf 7449468967)) (node (lf 14027415749) (lf 9371900839435329765406) (lf 14027415749) (lf 14027415749)) (node (lf 1639371844329701420) (lf 936839992360697894) (lf 1639371844329701420) (lf 1639371844329701420))) (node (node (lf 46731190509587) (lf 963849490866397200) (lf 891803994274971686) (lf 46731190509587)) (node (lf 34638441930791) (lf 7895990169053459496976) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106488855) (lf 117659421818926) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 7231799291609604079624) (lf 2007157) (lf 2007157))) (node (node (lf 10330573011789929414664) (lf 864780749256523806) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362575917) (lf 9371729699350954491928) (lf 4362575917) (lf 4362575917)) (node (lf 1826971) (lf 8855446067257749012544) (lf 1826971) (lf 1826971)) (node (lf 115457101795695841518534718) (lf 8707836057283482812428) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13355786375) (lf 3522869) (lf 127553416003606) (lf 13355786375)) (node (lf 11208532105) (lf 900825489529700416) (lf 11208532105) (lf 11208532105)) (node (lf 48933166964805) (lf 123155772080156) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369543845) (lf 1071941933398343700) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961448974183116652550) (lf 3195245) (lf 129755660517446) (lf 9961448974183116652550)) (node (lf 7583834159) (lf 5756068777307456864272) (lf 7583834159) (lf 7583834159)) (node (lf 53331750363153) (lf 9371756731943835041836) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826572574767) (lf 1044942876092203076) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108525670533) (lf 878300893584719896) (lf 8781623057767711047736) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 7822284257551779889168) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 7822284277342989189172) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 738665114269679624) (lf 2023543) (lf 2023543))) (node (node (lf 972878684850651272) (lf 783720904101576748) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362592311) (lf 8265006119719660945432) (lf 4362592311) (lf 4362592311)) (node (lf 17114603743) (lf 9371909876321398472788) (lf 17114603743) (lf 17114603743)) (node (lf 3260675) (lf 114358739402766) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 135249460641806) (lf 155653)) (node (lf 1302683) (lf 819749701120606252) (lf 1302683) (lf 1302683)) (node (lf 4228309023) (lf 9371846792941266337816) (lf 4228309023) (lf 4228309023)) (node (lf 1144037465621446814) (lf 698140414741495816) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 13355901063) (lf 3277113) (lf 7305649325995941199894) (lf 13355901063)) (node (lf 12416491657) (lf 12885450816) (lf 12416491657) (lf 12416491657)) (node (lf 44535120453641) (lf 8855392004271011168284) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 882790749182656534) (lf 7047274535) (lf 7047274535))) (node (node (lf 96216999387271) (lf 3285391) (lf 127557308317776) (lf 96216999387271)) (node (lf 7583834129) (lf 6715299469142098378768) (lf 7583834129) (lf 7583834129)) (node (lf 15101206729) (lf 8855256905078282829868) (lf 15101206729) (lf 15101206729)) (node (lf 132507192090799) (lf 107762542444612) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7822230218758660702340) (lf 900809545872900120) (lf 891820486949388356) (lf 7822230218758660702340)) (node (lf 9076653868811560468630) (lf 7896107262643771342864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 7822320306140008218676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13798700558169410289718) (lf 8560117987306438590472) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1597575) (lf 3490067) (lf 8707836058382994440206) (lf 1597575)) (node (lf 10551960982613777399822) (lf 1144008871808360492) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575929) (lf 7379409283991684235292) (lf 4362575929) (lf 4362575929)) (node (lf 876645) (lf 698136016963354636) (lf 876645) (lf 876645))) (node (node (lf 84122371432581) (lf 3342661) (lf 8560226081394077073430) (lf 84122371432581)) (node (lf 11611234443) (lf 1144021520621748288) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125765) (lf 95668115193886) (lf 119310502125765) (lf 119310502125765)) (node (lf 15503777959) (lf 13288824902) (lf 15503777959) (lf 15503777959))) (node (node (lf 5435957263) (lf 3408255) (lf 135255903092846) (lf 5435957263)) (node (lf 1482805) (lf 8264843985735028801552) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 123156845821996) (lf 16309182611) (lf 16309182611)) (node (lf 62129856913489) (lf 118757658722392) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615985504407) (lf 711654507528044572) (lf 9076843033735778336848) (lf 100615985504407)) (node (lf 1515703) (lf 7084252369413516525592) (lf 1515703) (lf 1515703)) (node (lf 12691792317210438565960) (lf 8855301946572114755638) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16577896665) (lf 1062924287440945160) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 4630683653) (lf 3408159) (lf 134150351650836) (lf 4630683653)) (node (lf 29140078338053) (lf 864790095440904244) (lf 29140078338053) (lf 29140078338053)) (node (lf 1728707) (lf 6715398554930970476572) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 698139315632504846) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3408215) (lf 135250937036836) (lf 13624270987)) (node (lf 130303739076749) (lf 14362632278) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035209) (lf 7822284265248361283614) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175145161) (lf 882795697320525860) (lf 16175145161) (lf 16175145161))) (node (node (lf 1543675923) (lf 864780748316999696) (lf 8560181053094384680996) (lf 1543675923)) (node (lf 134702322458773) (lf 6715389541134645952528) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771141) (lf 7379562416274619760686) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507124990184) (lf 639585922467348488) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1253401) (lf 1008892084880957468) (lf 1253401) (lf 1253401)) (node (lf 1548459) (lf 7084324427007554584600) (lf 1548459) (lf 1548459)) (node (lf 15101272265) (lf 117660629778496) (lf 15101272265) (lf 15101272265)) (node (lf 16443613373) (lf 134149814779916) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 2617319431) (lf 3162411) (lf 936830094944108564) (lf 2617319431)) (node (lf 10847144912192639614982) (lf 864791194952532022) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12027736542807803314182) (lf 105563585773596) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564549) (lf 698140415546802196) (lf 7852564549) (lf 7852564549))) (node (node (lf 10537279629) (lf 3514795) (lf 12349079608) (lf 10537279629)) (node (lf 131403384938639) (lf 1144030866671910996) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906513093) (lf 7379481350381815316524) (lf 15906513093) (lf 15906513093)) (node (lf 15906726061) (lf 1107976778201088038) (lf 15906726061) (lf 15906726061))) (node (node (lf 46731190509573) (lf 1080971122617221136) (lf 972868787567788070) (lf 46731190509573)) (node (lf 65424633159703) (lf 7084360451406527102992) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 8855392014166615818286) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724904574675183108148) (lf 90169080578056) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 119307280507029) (lf 13087522846) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953559221) (lf 8855247886883911794712) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 131954818023496) (lf 6510321749) (lf 6510321749)) (node (lf 140203706269886) (lf 81373390077966) (lf 140203706269886) (lf 140203706269886))))) (node (node (node (node (lf 548871) (lf 3227913) (lf 7231862345302922264590) (lf 548871)) (node (lf 10478020865789331144716) (lf 900814488306475052) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8523341855) (lf 131951596797976) (lf 8523341855) (lf 8523341855)) (node (lf 12986944728738600517712) (lf 828747552714588168) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 40133852274697) (lf 3506491) (lf 7231952421693516349462) (lf 40133852274697)) (node (lf 101166211170440) (lf 954868679756505152) (lf 101166211170440) (lf 101166211170440)) (node (lf 48933703852101) (lf 9371954881531346681884) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798663) (lf 1044920335768289302) (lf 7986798663) (lf 7986798663))) (node (node (lf 6420178585566483398790) (lf 3277173) (lf 13959692368) (lf 6420178585566483398790)) (node (lf 1466419) (lf 7822104113566684741648) (lf 1466419) (lf 1466419)) (node (lf 15101206673) (lf 7822284272944942678060) (lf 15101206673) (lf 15101206673)) (node (lf 140203773485231) (lf 1044943975603830854) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 17044108140563) (lf 10201096216) (lf 8707836088069808390212) (lf 17044108140563)) (node (lf 35737953558553) (lf 123154966773776) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798001593970114710) (lf 123157382692916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 8560172030501967134728) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335443) (lf 3211543) (lf 7231799298206673846292) (lf 1335443)) (node (lf 999903581552459926) (lf 900815587817930787) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115624304824) (lf 8855148809891132719132) (lf 106115624304824) (lf 106115624304824)) (node (lf 876647) (lf 738675560435449868) (lf 876647) (lf 876647))) (node (node (lf 110511187370117) (lf 3260743) (lf 8707836062781040951318) (lf 110511187370117)) (node (lf 15771984011) (lf 13423370312) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035271) (lf 6715425577628246376478) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282160193960349040712) (lf 15570526312) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5435957257) (lf 684626312694005776) (lf 16509829238) (lf 5435957257)) (node (lf 31339638464533) (lf 6420178585559972954128) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610181) (lf 8855392013067104190508) (lf 64327403610181) (lf 64327403610181)) (node (lf 70926084186217) (lf 1108013062084804712) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 118209782161559) (lf 810737553593761820) (lf 9003074076237361938520) (lf 118209782161559)) (node (lf 1515701) (lf 9371648634557661675544) (lf 1515701) (lf 1515701)) (node (lf 119311441764553) (lf 123157516910646) (lf 119311441764553) (lf 119311441764553)) (node (lf 16577667257) (lf 6051171644292049518604) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 11074084997) (lf 3178789) (lf 7674674278363839266836) (lf 11074084997)) (node (lf 10773348927599370608674) (lf 900827139937992756) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11953940559313576148996) (lf 8264925057125391384604) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925315) (lf 738675560569667598) (lf 1925315) (lf 1925315))) (node (node (lf 24740152582149) (lf 3178841) (lf 130853024677926) (lf 24740152582149)) (node (lf 1062952877763674252) (lf 15033983072) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8560262138234951729288) (lf 109961766567966) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 1062939680268189732) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 900827137522073616) (lf 8781623046772594769956) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 7822194185559232315408) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 972894631594852500) (lf 8265006131814288850990) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132506990739664) (lf 7231790284410349322248) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 31337759301641) (lf 1144021518205829148) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564827) (lf 7895981166252251250712) (lf 1564827) (lf 1564827)) (node (lf 778333) (lf 7896161332227578953792) (lf 778333) (lf 778333)) (node (lf 1933500) (lf 7674584201973245181964) (lf 1933500) (lf 1933500)))) (node (node (node (lf 4764852231) (lf 3211569) (lf 972858891963138068) (lf 4764852231)) (node (lf 12282290311) (lf 954863182198366262) (lf 12282290311) (lf 12282290311)) (node (lf 1035945575462789314) (lf 8855301932278463594524) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906709733) (lf 747682760227078164) (lf 15906709733) (lf 15906709733))) (node (node (lf 6346382602072256233604) (lf 3539301) (lf 127556503011396) (lf 6346382602072256233604)) (node (lf 1071961176664260750) (lf 1080981571400237142) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 129756332376260) (lf 9371729710346070769708) (lf 129756332376260) (lf 129756332376260)) (node (lf 16175177901) (lf 936849887965347896) (lf 16175177901) (lf 16175177901))) (node (node (lf 117108257235091) (lf 734172511369134104) (lf 8560172056890246201400) (lf 117108257235091)) (node (lf 93696104730988573316399126) (lf 8855247882485865283600) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610110881991) (lf 9371954891426951331886) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443662549) (lf 114358336749576) (lf 16443662549) (lf 16443662549))) (node (node (lf 119309428007061) (lf 1008895937332641822) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685058221) (lf 7822239225953552613400) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 123159530176596) (lf 6510338135) (lf 6510338135)) (node (lf 70927023611969) (lf 7969669057857863204878) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 8781388847497343172622) (lf 1106053)) (node (lf 103914386137229) (lf 954857684640038947) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114341567) (lf 8855401009271242670104) (lf 17114341567) (lf 17114341567)) (node (lf 12987084341976316444752) (lf 972862740790706184) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 9740205143286557491204) (lf 3408193) (lf 7674728322658879438870) (lf 9740205143286557491204)) (node (lf 127555698213000) (lf 1008911880586788928) (lf 127555698213000) (lf 127555698213000)) (node (lf 48933166948361) (lf 6715389548831227346974) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 11007123492) (lf 16577798375) (lf 16577798375))) (node (node (lf 783713206245908614) (lf 3277175) (lf 135254426697816) (lf 783713206245908614)) (node (lf 3691405331) (lf 5829873768000938803216) (lf 3691405331) (lf 3691405331)) (node (lf 1080987069898621072) (lf 9371810775139363586092) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1080995317913796782) (lf 108860242092102) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 30238650327059) (lf 954870333587488792) (lf 1098986069808808004) (lf 30238650327059)) (node (lf 1405158271937314840) (lf 8855391997673941401616) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 48934106603545) (lf 9371900851529957670964) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577781943) (lf 8560181037701221892104) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 872488965) (lf 3424537) (lf 91269397528596) (lf 872488965)) (node (lf 319523) (lf 13087653934) (lf 319523) (lf 319523)) (node (lf 12953551032) (lf 6715389547731715719196) (lf 12953551032) (lf 12953551032)) (node (lf 942147) (lf 891797947766325260) (lf 942147) (lf 942147))) (node (node (lf 13490069641) (lf 3195211) (lf 101166076067876) (lf 13490069641)) (node (lf 24741897609229) (lf 963880277192015939) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147913) (lf 8855247890182446678046) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145191) (lf 16375570548) (lf 16175145191) (lf 16175145191))) (node (node (lf 114908697043081) (lf 774708755769425936) (lf 7305739405685070168100) (lf 114908697043081)) (node (lf 93089501971846011145191444) (lf 7379409277394614468624) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632900) (lf 9372026947921477763116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8657969257) (lf 135250333139062) (lf 8657969257) (lf 8657969257))) (node (node (lf 118208171532423) (lf 900827138327379996) (lf 1098997064925085784) (lf 118208171532423)) (node (lf 12953526425) (lf 6715326495137909162008) (lf 12953526425) (lf 12953526425)) (node (lf 123709622509721) (lf 9371900852629469298742) (lf 123709622509721) (lf 123709622509721)) (node (lf 15638143161) (lf 7969669056758351577100) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 13221601413) (lf 3309861) (lf 9076680871163843870740) (lf 13221601413)) (node (lf 11611185285) (lf 954862087988478004) (lf 11611185285) (lf 11611185285)) (node (lf 13490495621) (lf 98966515908636) (lf 13490495621) (lf 13490495621)) (node (lf 1597603) (lf 891797947900542990) (lf 1597603) (lf 1597603))) (node (node (lf 9887652990688889487364) (lf 3440987) (lf 107764488110136) (lf 9887652990688889487364)) (node (lf 3154468903) (lf 17046683715) (lf 3154468903) (lf 3154468903)) (node (lf 1486246156182241290) (lf 117658348077086) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 13429734148749317144620) (lf 828753601303609382) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7748434236364146507923) (lf 954852740864573456) (lf 7305793449980110340134) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 7084333429808762830864) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 8855337970971087274030) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 9002677715489687502856) (lf 16443662515) (lf 16443662515))) (node (node (lf 48929945329673) (lf 819744752982736926) (lf 48929945329673) (lf 48929945329673)) (node (lf 855787295240175770) (lf 6715398552731947221016) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 104576584825608356753915930) (lf 8265105220901695832128) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457138711704186634747998) (lf 7969885229540465754124) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 9597689991) (lf 3391797) (lf 107762206408726) (lf 9597689991)) (node (lf 127005875364007) (lf 1008906383028650038) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 9371846795140289593372) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676901) (lf 936833944576983060) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603766799) (lf 3260777) (lf 114362497499206) (lf 25840603766799)) (node (lf 3154485265) (lf 1144046257687216240) (lf 3154485265) (lf 3154485265)) (node (lf 129756332327052) (lf 7822230229749414133804) (lf 129756332327052) (lf 129756332327052)) (node (lf 1957999) (lf 891820488761327684) (lf 1957999) (lf 1957999))) (node (node (lf 117108525703317) (lf 878296495538143256) (lf 8560226100085774745656) (lf 117108525703317)) (node (lf 100617327796375) (lf 9371765723749927010320) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 8855256909476329340980) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443416757) (lf 134149546344456) (lf 16443416757) (lf 16443416757))) (node (node (lf 972878684850667668) (lf 1144001175226966046) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548461) (lf 105563317338136) (lf 1548461) (lf 1548461)) (node (lf 6376054815) (lf 139652339056726) (lf 6376054815) (lf 6376054815)) (node (lf 3195139) (lf 101164599672846) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 7969741115451901263886) (lf 1597573)) (node (lf 846763051944411276) (lf 1008900885470511148) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819226783) (lf 6420178592157042720796) (lf 12819226783) (lf 12819226783)) (node (lf 15101313240) (lf 1107970729612066824) (lf 15101313240) (lf 15101313240))) (node (node (lf 9731907719) (lf 3547567) (lf 7674737329858134196246) (lf 9731907719)) (node (lf 3020251147) (lf 1080969471201927232) (lf 3020251147) (lf 3020251147)) (node (lf 57729796874249) (lf 7895981169550786134046) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 13153894427) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140973581) (lf 3219847) (lf 135255500439656) (lf 1140973581)) (node (lf 16308936883) (lf 6715317483540607893520) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 8855337969871575646252) (lf 16309199059) (lf 16309199059)) (node (lf 1974385) (lf 114359612211280) (lf 1974385) (lf 1974385))) (node (node (lf 87421443301523) (lf 1080971123154092056) (lf 1044943973791891526) (lf 87421443301523)) (node (lf 12953526455) (lf 5829873772398985314328) (lf 12953526455) (lf 12953526455)) (node (lf 53332287332425) (lf 7379562420672666271798) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310323415) (lf 936823497874341896) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1409392645) (lf 3473693) (lf 114359142055956) (lf 1409392645)) (node (lf 1368227) (lf 1144009973803499566) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 7895981168451274506268) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 1071941932861472780) (lf 1990885) (lf 1990885))) (node (node (lf 1006739467) (lf 3391829) (lf 118758262374436) (lf 1006739467)) (node (lf 59926403915789) (lf 1144024269602144328) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906181) (lf 8855256897381701435422) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241481) (lf 1269888) (lf 15638241481) (lf 15638241481))) (node (node (lf 114358941237388) (lf 878297594512916496) (lf 7969876235535350530084) (lf 114358941237388)) (node (lf 101716973625493) (lf 8855148803294062952464) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307530437) (lf 7896026214343152943150) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192107217) (lf 7969624018563054534664) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7896026205551489900690) (lf 954852741669879836) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1007679) (lf 8855148807692109463576) (lf 1007679) (lf 1007679)) (node (lf 15101272277) (lf 7896107289032050409536) (lf 15101272277) (lf 15101272277)) (node (lf 1108019664322756792) (lf 108861046964236) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 7231862348606289805445) (lf 3227943) (lf 9076689878363098628116) (lf 7231862348606289805445)) (node (lf 1368103) (lf 1008905283517022260) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 7084369465202851627036) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 1071941932995690510) (lf 7047258181) (lf 7047258181))) (node (node (lf 10537246859) (lf 3375457) (lf 127555697705016) (lf 10537246859)) (node (lf 7449468943) (lf 1008922875703066708) (lf 7449468943) (lf 7449468943)) (node (lf 15906513099) (lf 8855401012569777553438) (lf 15906513099) (lf 15906513099)) (node (lf 16175177963) (lf 972868789379727398) (lf 16175177963) (lf 16175177963))) (node (node (lf 29139004497941) (lf 963877532305375248) (lf 936839990548758566) (lf 29139004497941)) (node (lf 31339772698647) (lf 8264925050528321617936) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254295) (lf 131953073193006) (lf 65426915254295) (lf 65426915254295)) (node (lf 1675403390463279188) (lf 7305586267904576503816) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10330573028832560988180) (lf 900806791725080606) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362575901) (lf 6715425574329711493144) (lf 4362575901) (lf 4362575901)) (node (lf 1728715) (lf 9371954901322555981888) (lf 1728715) (lf 1728715)) (node (lf 140203773386943) (lf 8781623033578455236620) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 10134610055) (lf 3408183) (lf 130851950936086) (lf 10134610055)) (node (lf 15637733541) (lf 900825483422752832) (lf 15637733541) (lf 15637733541)) (node (lf 57729259987013) (lf 131951865233436) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 10403102742) (lf 1892455) (lf 1892455))) (node (node (lf 9961448981879765196806) (lf 3244397) (lf 134153707094086) (lf 9961448981879765196806)) (node (lf 7583686673) (lf 5829855753602429288464) (lf 7583686673) (lf 7583686673)) (node (lf 62127843385361) (lf 7379517379178834346028) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503521126143666995246) (lf 1071964473856475204) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 117110136348821) (lf 819738699561877528) (lf 7674737355146901635140) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 8265006115321614434320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 8265006135112823734324) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975260727) (lf 747672313524437000) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 237595) (lf 810742494416699427) (lf 237595) (lf 237595)) (node (lf 4362592303) (lf 8855301930079440338968) (lf 4362592303) (lf 4362592303)) (node (lf 15101321375) (lf 9372026969911710318676) (lf 15101321375) (lf 15101321375)) (node (lf 3293443) (lf 118756785979406) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 9530507278) (lf 548869)) (node (lf 1269907) (lf 864785690750451747) (lf 1269907) (lf 1269907)) (node (lf 8523341879) (lf 116558433779736) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 10402988040) (lf 1843297) (lf 1843297))) (node (node (lf 13356032135) (lf 3359035) (lf 7969732112650693017622) (lf 13356032135)) (node (lf 15637880997) (lf 13087801408) (lf 15637880997) (lf 15637880997)) (node (lf 57730333745223) (lf 9371900838335818137628) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986864231) (lf 891797948437413910) (lf 7986864231) (lf 7986864231))) (node (node (lf 96217938927759) (lf 3342703) (lf 129756331606096) (lf 96217938927759)) (node (lf 1369155862459154448) (lf 7084234350616960499728) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 16174948553) (lf 9371765739143089799212) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735783) (lf 107760730464324) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7822230220957683957892) (lf 900803493190197272) (lf 8560226106682844512324) (lf 7822230220957683957892)) (node (lf 1515577) (lf 8855337954478412857360) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 9371846808334429126708) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783987) (lf 828737106817253384) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1204363) (lf 3195157) (lf 8781623034677966864398) (lf 1204363)) (node (lf 122606218043535) (lf 810743601377476654) (lf 122606218043535) (lf 122606218043535)) (node (lf 8657575993) (lf 86871887822876) (lf 8657575993) (lf 8657575993)) (node (lf 942181) (lf 698139315498287116) (lf 942181) (lf 942181))) (node (node (lf 9731907717) (lf 3162439) (lf 9002947939163911618582) (lf 9731907717)) (node (lf 15772000427) (lf 13422362659) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 7822203200455068467230) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 13959913552) (lf 1908841) (lf 1908841))) (node (node (lf 1140957193) (lf 3441023) (lf 15972958318) (lf 1140957193)) (node (lf 31339638579237) (lf 8855139796094808195088) (lf 31339638579237) (lf 31339638579237)) (node (lf 8929188018558074372242) (lf 131952938975276) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584211049) (lf 118755846742104) (lf 7584211049) (lf 7584211049))) (node (node (lf 118208171548823) (lf 774708756574732316) (lf 1044949471350030416) (lf 118208171548823)) (node (lf 12416639129) (lf 85772107743256) (lf 12416639129) (lf 12416639129)) (node (lf 12691760790363645214744) (lf 109963377180726) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577896633) (lf 1071931486695702536) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4630814725) (lf 3440927) (lf 135249863294996) (lf 4630814725)) (node (lf 55528894341157) (lf 864790088998453300) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 7084333436405832597532) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 698140415144149006) (lf 1892547) (lf 1892547))) (node (node (lf 7453250302387237781643) (lf 3424599) (lf 11006902308) (lf 7453250302387237781643)) (node (lf 846771849111306380) (lf 14362001475) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560262142083443769540) (lf 8265006123018195828766) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908937) (lf 891802896575283236) (lf 1908937) (lf 1908937))) (node (node (lf 3422740499) (lf 864770297789153296) (lf 891802894763343908) (lf 3422740499)) (node (lf 6936804533563976614036) (lf 7084324422609508073488) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307415701) (lf 105564793733166) (lf 119311307415701) (lf 119311307415701)) (node (lf 1085498367919587536) (lf 81372987424776) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13745439023113) (lf 1080953531236483100) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548443) (lf 7379472332187444281368) (lf 1548443) (lf 1548443)) (node (lf 15101272217) (lf 123158187999296) (lf 15101272217) (lf 15101272217)) (node (lf 1999084) (lf 135249326424076) (lf 1999084) (lf 1999084)))) (node (node (node (lf 4764803079) (lf 3195179) (lf 8560262109091584475156) (lf 4764803079)) (node (lf 12282355879) (lf 864791188510081078) (lf 12282355879) (lf 12282355879)) (node (lf 98531217821732469624815622) (lf 7822284264148849655836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 10403086356) (lf 7852564517) (lf 7852564517))) (node (node (lf 11611021453) (lf 3539297) (lf 108864805060676) (lf 11611021453)) (node (lf 855780147877691534) (lf 1008923975214694486) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027366541) (lf 95669054717996) (lf 14027366541) (lf 14027366541)) (node (lf 16175177957) (lf 91269868027942) (lf 16175177957) (lf 16175177957))) (node (node (lf 46732801187861) (lf 1144003925214478352) (lf 7305793459875714990136) (lf 46732801187861)) (node (lf 93694038668630720082395158) (lf 98965710602256) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038389123694614) (lf 9371900848231422787630) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1675403389523623988) (lf 101164197019656) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 101715094462601) (lf 954849988058832926) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559213) (lf 9371756720948718764056) (lf 12953559213) (lf 12953559213)) (node (lf 6510321693) (lf 139651399532616) (lf 6510321693) (lf 6510321693)) (node (lf 1148553160883421374) (lf 6051198666989325418510) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 155659) (lf 3260681) (lf 7305649321597894688782) (lf 155659)) (node (lf 10478164998020038606868) (lf 900827139401121836) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575607) (lf 139648178307096) (lf 12953575607) (lf 12953575607)) (node (lf 12987084341976450695256) (lf 882790748243132424) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 9739988966106397196292) (lf 3522875) (lf 7305739397988488773654) (lf 9739988966106397196292)) (node (lf 127555698213028) (lf 954870336271843392) (lf 127555698213028) (lf 127555698213028)) (node (lf 57729796874309) (lf 9372026939125384740892) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 1071941933532561430) (lf 7986798631) (lf 7986798631))) (node (node (lf 711647915559436422) (lf 3162487) (lf 127557845188696) (lf 711647915559436422)) (node (lf 3691421747) (lf 7895891089861657165840) (lf 3691421747) (lf 3691421747)) (node (lf 16174948497) (lf 7896071249239915102252) (lf 16174948497) (lf 16174948497)) (node (lf 140203773452463) (lf 1071965573368102982) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 30238650343447) (lf 13087473688) (lf 9002983993249698086980) (lf 30238650343447)) (node (lf 35737953542169) (lf 131951059927056) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777753) (lf 131953475846196) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 9076680864566774104072) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597587) (lf 3277079) (lf 7305586274501646270484) (lf 1597587)) (node (lf 999903581552459918) (lf 900815593925050414) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115624304824) (lf 9371657643955939688476) (lf 106115624304824) (lf 106115624304824)) (node (lf 942183) (lf 747682759690207244) (lf 942183) (lf 942183))) (node (node (lf 13490004101) (lf 3293511) (lf 9002983967960930648086) (lf 13490004101)) (node (lf 1417261) (lf 954873077803057219) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 7084360459103108497438) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621353597059760200) (lf 15838961772) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 79724190736521) (lf 878285499884830736) (lf 7305658340891777351716) (lf 79724190736521)) (node (lf 64325255864357) (lf 6641539514444890226704) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972254741) (lf 9371900847131911159852) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584194665) (lf 1108016360619688046) (lf 7584194665) (lf 7584194665))) (node (node (lf 100615985488019) (lf 878301993364799516) (lf 1062968267906056280) (lf 100615985488019)) (node (lf 12416622745) (lf 6346391613663047041048) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 131953610063926) (lf 14564384981) (lf 14564384981)) (node (lf 16443580633) (lf 7969633027961332547596) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 13221568645) (lf 3195173) (lf 7305793440084505690132) (lf 13221568645)) (node (lf 10773348923200854310916) (lf 12080930868) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681115941660810297348) (lf 8855220867485170778140) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 747682759824424974) (lf 1925283) (lf 1925283))) (node (node (lf 24740957921293) (lf 3277145) (lf 134151559610406) (lf 24740957921293)) (node (lf 8707709974640019669132) (lf 16107462768) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262142083443769480) (lf 8855337962174994251806) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 1071946881670430756) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161191059) (lf 10939924496) (lf 972867688056160292) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 8264916043329066860560) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098997070630109332) (lf 8855301942174068244526) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7986913395) (lf 7305577260705321746440) (lf 7986913395) (lf 7986913395))) (node (node (lf 48929945346057) (lf 774708756708950046) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466539) (lf 8264916047727113371672) (lf 1466539) (lf 1466539)) (node (lf 761939) (lf 8265096213702441074752) (lf 761939) (lf 761939)) (node (lf 16376496316) (lf 738667313292935180) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 2617434119) (lf 3244337) (lf 1098959681529741332) (lf 2617434119)) (node (lf 15503646887) (lf 954870335600754742) (lf 15503646887) (lf 15503646887)) (node (lf 963880284776317062) (lf 9371810766343270563868) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241477) (lf 828747553519894548) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3178857) (lf 130855037943876) (lf 1171471)) (node (lf 1071961176664227982) (lf 1144031961552699459) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114362766885004) (lf 6715425585324827770924) (lf 114362766885004) (lf 114362766885004)) (node (lf 1941733) (lf 972878684984377400) (lf 1941733) (lf 1941733))) (node (node (lf 99516339626131) (lf 702645109250031640) (lf 9076680890955053170744) (lf 99516339626131)) (node (lf 105015777091751) (lf 9371756716550672252944) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881943) (lf 9372026949020989390894) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007269) (lf 118756383326216) (lf 2007269) (lf 2007269))) (node (node (lf 119309428007049) (lf 1080950779504255006) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685058205) (lf 8855256894083166552088) (lf 12685058205) (lf 12685058205)) (node (lf 8523620447) (lf 131955623329876) (lf 8523620447) (lf 8523620447)) (node (lf 70926084087873) (lf 675618018021261326) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 1138821) (lf 3195149) (lf 9002749776382260445198) (lf 1138821)) (node (lf 86321998758028) (lf 954857689941966892) (lf 86321998758028) (lf 86321998758028)) (node (lf 12819292335) (lf 9371909843336049639448) (lf 12819292335) (lf 12819292335)) (node (lf 123710025179345) (lf 1044920334828765192) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9740205143287027277830) (lf 3440961) (lf 7969876227838769135638) (lf 9740205143287027277830)) (node (lf 127555698196616) (lf 1008911876090257472) (lf 127555698196616) (lf 127555698196616)) (node (lf 57729259970569) (lf 7084324430306089467934) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 11006861348) (lf 15638257863) (lf 15638257863))) (node (node (lf 783713206178758790) (lf 3342711) (lf 14496563288) (lf 783713206178758790)) (node (lf 92487031301390908245950482) (lf 6346382602065745772560) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 109962706092076) (lf 1728595) (lf 1728595)) (node (lf 1144046262788374702) (lf 972891879123910736) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 47830836371475) (lf 963853888912908312) (lf 8560226107782356140102) (lf 47830836371475)) (node (lf 106115288719541) (lf 9371900831738748370960) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348809) (lf 8855401024664405458996) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577650871) (lf 891787501600555016) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1409359877) (lf 3375389) (lf 101165002326036) (lf 1409359877)) (node (lf 352291) (lf 954858784151855150) (lf 352291) (lf 352291)) (node (lf 565315) (lf 7084324429206577840156) (lf 565315) (lf 565315)) (node (lf 942115) (lf 936833944040112140) (lf 942115) (lf 942115))) (node (node (lf 13490135177) (lf 3178833) (lf 107763145932836) (lf 13490135177)) (node (lf 3020201997) (lf 963880284506996808) (lf 3020201997) (lf 3020201997)) (node (lf 119311039013061) (lf 9371756724247253647390) (lf 119311039013061) (lf 119311039013061)) (node (lf 132506789404873) (lf 16509747227) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 79724123619464) (lf 774698305241579536) (lf 7969822192339821985828) (lf 79724123619464)) (node (lf 93091568025198314593337380) (lf 86871082516496) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762089264516544363790356) (lf 98967723868206) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584161873) (lf 76974940848136) (lf 7584161873) (lf 7584161873))) (node (node (lf 118209782210711) (lf 10940022812) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515673) (lf 7084261376612771282968) (lf 1515673) (lf 1515673)) (node (lf 14564384969) (lf 8855401025763917086774) (lf 14564384969) (lf 14564384969)) (node (lf 135256306680024) (lf 675616918509633548) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 11074183301) (lf 3326245) (lf 7674737328758622568468) (lf 11074183301)) (node (lf 15369347237) (lf 954862082686738484) (lf 15369347237) (lf 15369347237)) (node (lf 15369674949) (lf 7822230220953321111580) (lf 15369674949) (lf 15369674949)) (node (lf 8929278100447367282850) (lf 936833944174329870) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 86321394720907) (lf 3490139) (lf 108863999754296) (lf 86321394720907)) (node (lf 7449468971) (lf 17047249022) (lf 7449468971) (lf 7449468971)) (node (lf 1925323) (lf 131951999451166) (lf 1925323) (lf 1925323)) (node (lf 13429734148749317144620) (lf 882796796832153638) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1220629) (lf 954842291477438480) (lf 7969876236634862157862) (lf 1220629)) (node (lf 31339772796951) (lf 7379481334988652527632) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106587207) (lf 9371846805035894243374) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880275) (lf 666607520231620616) (lf 16577880275) (lf 16577880275))) (node (node (lf 48932092846101) (lf 819741998096760862) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548349) (lf 95667712540696) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 8855401031261475225664) (lf 1827027) (lf 1827027)) (node (lf 115457138711704186634616894) (lf 891789700623810572) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 10134560903) (lf 3424565) (lf 108861718052886) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 1080971125167358006) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 116558702215196) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 972862741596012564) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603750411) (lf 3309929) (lf 118760544075846) (lf 25840603750411)) (node (lf 7583686701) (lf 1144046255204073539) (lf 7583686701) (lf 7583686701)) (node (lf 1712209) (lf 8264952087519248678956) (lf 1712209) (lf 1712209)) (node (lf 69826572574827) (lf 936856485035114564) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117108257235077) (lf 810737553325326360) (lf 9076734934150581715000) (lf 117108257235077)) (node (lf 135802505322647) (lf 7379562399781945344016) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116164807) (lf 9371765743541136310324) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443547861) (lf 135249057988616) (lf 16443547861) (lf 16443547861))) (node (node (lf 7969822186296669536392) (lf 1144021518340046878) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548445) (lf 7822284261949826400280) (lf 1548445) (lf 1548445)) (node (lf 8523603999) (lf 131956428636256) (lf 8523603999) (lf 8523603999)) (node (lf 3219847) (lf 107761669537806) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 3211535) (lf 7969822180245194080270) (lf 1138823)) (node (lf 1302559) (lf 1080958479508570156) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 6641539521041959993372) (lf 17114325167) (lf 17114325167)) (node (lf 15101313232) (lf 74775380844552) (lf 15101313232) (lf 15101313232))) (node (node (lf 110510650499207) (lf 3178821) (lf 7969885235038023893014) (lf 110510650499207)) (node (lf 7181017131) (lf 1080971125838446656) (lf 7181017131) (lf 7181017131)) (node (lf 57730333745161) (lf 8855211861385427648542) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 13154607172) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898509) (lf 3416479) (lf 15570305128) (lf 44531361898509)) (node (lf 12282388627) (lf 7084252365015470014480) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 9371846803936382615596) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946281) (lf 1044953871208480856) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615582834835) (lf 1143997876692082712) (lf 1098987169320435782) (lf 100615582834835)) (node (lf 106115288719513) (lf 6346382606463792283672) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287332377) (lf 105565330604086) (lf 53332287332377) (lf 53332287332377)) (node (lf 140204310192311) (lf 972852294893371400) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2483134469) (lf 3490077) (lf 118757188632596) (lf 2483134469)) (node (lf 1400995) (lf 1144009971319988270) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 8855211860285916020764) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 1098963530625744908) (lf 1876163) (lf 1876163))) (node (node (lf 2885804043) (lf 3424597) (lf 127554355527716) (lf 2885804043)) (node (lf 90673421238057828838834188) (lf 14228414548) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119310502109321) (lf 9371765731446508404766) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908965) (lf 1048699) (lf 1908965) (lf 1908965))) (node (node (lf 114358941237384) (lf 810737552788455440) (lf 8560172045895129923620) (lf 114358941237384)) (node (lf 134702591025317) (lf 9371657637358869921808) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530389) (lf 8264961095818015064110) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192074449) (lf 9076428662987640897544) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7896026202252887867526) (lf 954870333855924252) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558540946620442) (lf 9371657641756916432920) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14564368585) (lf 8855337980866691924032) (lf 14564368585) (lf 14564368585)) (node (lf 135255501242552) (lf 114358605185036) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 1105927) (lf 3260711) (lf 891794098670321684) (lf 1105927)) (node (lf 10846928735012479320070) (lf 1080962874132160564) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687899719) (lf 100066027552796) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047258149) (lf 1098963530759962638) (lf 7047258149) (lf 7047258149))) (node (node (lf 86321394720901) (lf 3408225) (lf 129754720993336) (lf 86321394720901)) (node (lf 25841409253391) (lf 1080980466318344259) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027415693) (lf 9372026940224896368670) (lf 14027415693) (lf 14027415693)) (node (lf 16175177963) (lf 1044926383417786406) (lf 16175177963) (lf 16175177963))) (node (node (lf 46731190542357) (lf 1008885487811190800) (lf 8707836071577133973542) (lf 46731190542357)) (node (lf 65424767508519) (lf 8855220860888101011472) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 139649654702126) (lf 65426780905495) (lf 65426780905495)) (node (lf 1675403390463279156) (lf 7674521149379438624776) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 10330573028832560971784) (lf 900827138461597726) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4094074925) (lf 7084360455804573614104) (lf 4094074925) (lf 4094074925)) (node (lf 1728667) (lf 9372026958916594040896) (lf 1728667) (lf 1728667)) (node (lf 140204243271902) (lf 972854493916626956) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 134150485868566) (lf 11208351879)) (node (lf 12416508041) (lf 900827140743299136) (lf 12416508041) (lf 12416508041)) (node (lf 40136939708425) (lf 139648446742556) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 10067337238) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365067) (lf 3162479) (lf 135253218738246) (lf 87420906365067)) (node (lf 4362444817) (lf 6346364587667236257808) (lf 4362444817) (lf 4362444817)) (node (lf 62128917192721) (lf 100067101294636) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503584177088541573166) (lf 1098986071620747332) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 6641530511650192507012) (lf 878301993096364056) (lf 7969885260326791331908) (lf 6641530511650192507012)) (node (lf 9076653869361651925142) (lf 8855301925681393827856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 8855301945472603127860) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826975031351) (lf 7231952413996934955016) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 253979) (lf 810742501865848876) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 9371810764144247308312) (lf 4362592287) (lf 4362592287)) (node (lf 17114587351) (lf 698134917183275016) (lf 17114587351) (lf 17114587351)) (node (lf 3326211) (lf 129751902421006) (lf 3326211) (lf 3326211)))))))
set_option maxRecDepth 524288 in
private def p33594 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x404c53319026224445892b4a65f1b2c38a523983c648e2996c73b0d261c52991c43f26454cae39d8714a54320e442248a1a5422282994c03b25214c9e34b8441096211c2991c05926454c9611a869104c90c26398842706114c8e25e845aa55708d40e6835d2556025a990c2d904c54c7e028926ea63b1084301822ca63723dc35748f991f2218a98cc35d066249cc9775317802a009433b854508b54c562a38180a6274814454531191b621822b7c813112222c4959456b8ade15ac2f1530fa51223ba986c2db04c54a4621b86650a5a113a2c5c44109524a422c4c5890bae162a985c08724254c262d893078a36161a982c7510cee195a981c52f089d4c0633b85452525473621f91cca5ff0d9497748f9912223e43554fcd807200d47e6468d8d1a157c23352fd812a4bee46d881087071a8403d847287030e041e48382a4ef08cc93b52ef846a4bba97cc85d1043244c41052f78ae611ca97ac019002a06e2979c01503754bc611a826325520252977c68500de0992236c44108d94bb611a814503920d74132819b10be4bae482882e86a30204238434d86a20f0c1a652e98bf2186a973c1a70c02161a972c57108d9070620d87e2837b070401081bca48f1e4492352e3829605fa288c51125c317143104909804e03748e94869921221a296fc6830d5d4b7633d825aa5b7150c2f152d9818603b213bc419083a09da96bc41706f54b56329803088cb10e423252d3912223e2232c4650d654b4635792cf91de246c45392b2849f08cc01f82bd049d4b360a58184a597030c08851db840a476c2f152c982e246ea963c23d258b1a8c13b52c3876610ca447c92b077e227444752c186d6249c43fc91910fd1196477928908c9086e101821aa57f0ecc21552bd850a1ef295dc51d0eb1242e48e890aa573030c087529980ce4a6295bc35f04c94ad634892b388721192958c43900e6119a3b2c765255f214c486c90512194ab611e869f0cad4aae13292a98e2e2022953c1530ad6149a79fc12b025a3cfa952c53d25254a8e049884f909e4a8648e880a91e723cc437c91310dd4a7e356929d84c64a6e38b88eea53310e42328093252f229c48d8808a52b0084013810e917f246445f5293887e12fc948c04f08b54a3e32b87570bc54a3646f860ea5170f74214444d886e1132230c43908c14a2648d88a6a50f1784277528580120352941c233049d4a0603b80b8a4ff0b9c38a4b0f961e2c140cc8afca4fb10dc32e848f089949ee40c8850a4f31d4c2f15277865a197c0218250a4eb197424986aea4e70e4442c891b110149c63bc87caa4df052c0c0526d8c0610843f251cf8832473a935c45309dd1e7e2ff879f0fc549a60ff8405031e088a933c6c10a0e1d32932c7870fc5498e3bb876d0cad498647188e5113108b6102822ca4bf1dc43e7525d882a1f9292dc565086b200c42341898f961f343a886710cad060e0c18019031110ce21a83c10865496601380210c02043a92bc80b0fef004c3fb87f488eb021423a52558f0e1f8c2eb8758a4a718443ec92519242237241ac919106911d622085810d4211d2927c41f0fcd4936393867f0d61492e32f824ea45311049145249874e1efa923c41b0fc149162a085e2a44b00340009224a4870c841ea5241888212b434b8472a47f01640c2523da45e220a91dc91b11dd48e60a581be910b2414442446f888211ba91bc43f0476016c0185223a446169a91ac4a7245548c691886ae904f247441348ff923623fa919ce5d0bc548c691788f09147236c451522f923a213a237c573095611ba916c4ad24571a5c90f52298ae612ac239485780ae0d140c248019002215a913c031018f082406352258cba1abc8fc844ea44723d4467c905119d4886220846ea43f110423852198d4a0ba2909c4412431201e4258611100e239a421d2131085487637a82eca4371b2c38852198d4a11c290bc23d04ed48560a581b8a427248c46e521182f605c4018520f82da05dc018520d888211d2905c4410d4a11d2904c23d0d4a09da40cc9131031481e2e48614a403080c9004829920a20a247ec91311f921ee403887aa40b2474450520391ba230e49188c2919320e446f48c791ca2322401c803118d47d610191f4a4030fa410d51ff9146236c42a51fd8d8e13428fdc877123220ea8fcc8a1123a23c28fbc2050412043a8fac3f7043547ce34d8710a3e30a8c17451ef8c8a192c38851bf876210aa1d5c3ab237d47b61c291eb879e0bc28f4c0e90435479e11f824107a947961828b82a3c70a8c16651d5a3aa2e1c17f8d1ca3c313642f151df87ea1bcc3e751dd80fa043a432c8951073247c41c47f38fe62194150422f821608ba8edc153045921d648f8874a3b3110c22285e2929b25344a58030a3af14642b243ed86320a8c1f683d4a3ab0c041828b48a3a7086c10b83ef030947461d181f8a39f08140d2822ca39b19dc22d4719909a1c5e48d8858822b1c5c32187188227044c00f81149137201c44d51cb829600c28e4c205045d471e28d854ea38b224c8e1c92310854706494884991ca2122490c92312410ea61d491bf87ca10aa8dec9211246224a41fc20301d60fcc10d4805900a20fa10cc20302ea08628ddc203043146e60fe85e707ba083a8dbc1ff0be20ffc1114615816e07ea309c4d709d9173630a85cd0c25) (ReplayFast.packedGroup 6 0x44d402493a521754ea603b913b122a44d4025804f003242ec48f81e9037606fc20c91c90bae17f42e587af0aa14e9e8078479201944ee89d8077226a00640df81bb0832013c02491c90bb213ba89dd0bb226a013c024913b274b02945c1936b9fe2047c7dc513b80ee44ea988c125170547e68fc93a0a5374a6c9d0513ba4424dac8a2848f227544fe24c848d227d44d69889135051642d289ad0bb26224e9489a5139a742197402288f1240a113a89ac07724424e9c05c8119275209fc8059139226a01b439b868311574acc45593ab911a14029d4d22126cd4e9e0f390b4a74b01dc9c2d38521754dce0359372a7471a1413153a18cba1ab29cec69d08e54e6e8098483201d4d4e809848f20194be603582d904c64be407e531180ee42ec9109353273a07a418480b8a1834ad498893248613046414190bb1fe242e409e90b300da0b64348939b04c611e442e90b710de13ac8608309218d4e769ce90baa73f0acc19487faa73b4d4c03b9221260a4e6e1419366a6a701dc910935300ee4e16910933aa6d7120c23c913ea6cf3fc485c90b323a701b48e9492392464ad29a9cff1217e42e49a2c06d123b1a0c39b891ca0971afc3d487af0eb2195a0a1d00f225e412c7e5823505b201ac01e80bd01f6207c410885d04be098c1a98631037e050c3fb533ba17e120c85c5305a17a120485c40d781ae00c2981c0b117054bc61988be0a53f10648a1c5fd2391246e48d914309064522925c5d70a9d474e95a869105b2248e458886304c5247e48f914308f244f248fc48d090244ea48ed2b3251223bc358491b893212048a249198d4a11ca48ac69708e5244e8ec9384920b019497848ed8406474a475c685253d239632c936691c701cc9a248db890e4daa46cc06126e5235e03293208c5701bc31548d5887e4c12469c07326751a3621c868c91a301cc9a948b98466492a107c1fd041d08960ff8224849b08cc126424b8466092a128c23304a108460fe8210842707f4109420d83fa0832225c4370895114621b8450844707fc111422183fe088212fc23504bd119e21c846684c708d41314261846a0982117c41d045d1f6e3e187da8faf1f0c3eb47d58f861f523ecc7c30fb122762499302909722744254841913a2102438c8e510e1052647281489123239447147ff91221ffa411c8911045204e44888128ffb236c3fe48af91b622ba40dc8db103521de48c887690cf247c43347fb923e1fea444c923111122d64828914911b244c45c44d5923a135218bc91d062d0a8648e82a0902f247440b47f192361fc2335c8ed0cd518e647586388bab23642ea488b91aa1752444c8d10ba921c646b85d490cf234c2ea44d5916a13521dfc88d077d209644583be8ff722241df431790e20c5a150c86705410526412814880271fec00947f98ff2004a3f8c7f100251ff63fe80128fff1ffc009533980da4ce2992c07326490e0e220838286a311041a84277847a09da96ec23b25b9093e331824ea54f111495352b580e64ad2237c08508dd48a6042922882ab081c0aa42178406085a10ec2030439096e11d825a88e711042394527888a149a115c205045508c610282308453081411453618d424d823cfc41b0f3d48260439208a71b0f3c1e5837ca667067401842d189264cca132c685046a4e3413242cb85960f14168490f82ae07d23fac4a9243d18de47888ef123a246c3fa890f002618dc3c25399817a03ea981c04526054e5e03d93958d3a487a989c681271a4bfa91dd31325652166341885924764b7a1f6c41707d9229e192818490c722444314859846a10e442c88a704ca119c1a98555037d4a7611a924d05b64a7294fc23505b61c9c94f5393a5361ab29c8c1bf271f009c0885333808a49d48fc9302a4a717bc92948318f0a4ccc418538da5361aba9c5c01702214b4632e868325a14b9635092e4a713237c45ec91f11794c0e21b865d26054e1e11e8292a6eb10e49ba5385a4f2178c0a98526a707053c2f153818ab63782227c437089d4dfe11a8264a68308d43429340a6fb1a0c959537b8236024a962c083047a0de4962537980b200c29bbc03703aa02529bac55b08cd4c3611a930ca6e71a149905371810248329b7c65d0cfe1c9c356536d824e024a9b5c65b25bd4b4e40992d30d594da69698812a6cf1cbc3565365a552023a2bbc57d0aed4d8e34b8477243d12c604284b08a7f14fc2f15361888202142c08472a5db01bc976535f801e03ea9aec69708e3110403d8470a6b71bf4319878491f7247447d481d92362072991c66f26454d662fd861ea647151c99148879246221c1df482f905e24144075321846a4c82408c4391026204444888db11622184233819326494d162ad9344a6af204c44888b108c710e423153558c961c529a2c4390d224d149a9c35d26494d460f5804b01714d3e36380b8a69b110434b84b508e14d2e3cb8380a6930cc458153478f2e162222dc43f08b54d169888466a68703ec41088aa9057246c415462b8c56188c9a0c35d04c94cc603393310129026611a8098a5ef0d040c144b18d2e110425892f6a67f191c3248030a67b0b4c088533b88720d94346932526234c4445745778aee178a99cc68925654cde3c38656a66b1cec99753339122245a474c91d11d218e295bc91b121d0016002819a81331a3c95b4097812e)) (q (ReplayFast.packedGroup 6 0x4fce12d80eb03054fc603f9012a7df053c0bf53ed8072049c95193c6a7d7404c17281b7022d4fa60938096a7cf1a1432f87370d594f9608c9298a7c717ec3f153e181024e5280ac53320294f7e34286aea7bb1a1493a53db817a097c07c81950fed4d563229354a7b3127435853d7865a092a9d7c67b275d4f563338333011e4f4e4278250914f19a445353d18c0247229e7c42707294f3646285609f5b12947d653cb82424a629e4c57f24194f1e32f92eea78b4f0404b53c381264f0697d91eea77f1a0c24580390cbe4b4a9dec03525314eee01d8094a7731c7435853b78bc6053c29353b58cbe19fc393814325dd4dee01a806126f54ece0a5833d03094ec62b984a512314ebe02d845aa5a74b4c04945698ada15a42f150b7a16e094298dd2fb26354eb697d88f72499119633f872508c94ea63348b84a74f01649d4530d8d164c329cdc2b701a94e060439234a6d71a2c46b4701865e4daa37fc6ff0c5a1c029bac08524554d0634b9340a6d7199c12853678cd211329a9c689006a04a494c534989ae1b429a2c31906fd48f691e8390a16f42dc0b4534381264aa41315341895a0d42989c06126724a5c04853118e6e120c3565305902a0352981c1e925014be623c91d2a5e301d409780c3202d4bbe01f82b725054a6e0229239865a0942918c06f06ba4dfa913c5732749489645f888a91e70c1c47986b0a417039c27a4143a45e050a8fcc6a50fe947be47b86b0a2a3175c30d5149808e19a45c2832d228b22944008250a26722141ca4b858a5e113a0c6c18d0fe12cd65c28b0903222cd2897d2770cbe48c285fc07b269942de4148852a113011c32f901b8d5a23c480cd2050899229e023844f04a214a44534fe78d0a3f9a0cbc717202e4c94013819692471a4403982db1245405e34880730e2e4cf4131501385ca1a7c90b500fa3f24212806c07126e940263b4865681fb03f47f84feb8c1e219c46f4fcb80da4ce416e9342923b0c8495d46a98556195a0a1c8f10d5103f607e8143050642fa0a1d0bb1f9601b40a1847712393f2e85c80fd00f2482a587d1ef0f4122b641c91b88d670f1410d45038cb61aa21ccc06f268103f60a186c7028642ec1cc80fc829b05341c240fd88ee404c89991d3228a12cc8a482d9024a01ac05b80b50d6642248a887390c12140c45b881d0e2e03f412f821f06a6063c58746b3814602dc913901322660a3c456821f0b4b0e940de4399851e050c85d839908ee16943599009201e01bc342873711a61ac480c88ef25123f2c23346b380d21acc48e912e8b4b11dc25984a925de4024808900d00de1a1432e92752626099447a9019119e1e9c80b901b0a5a18242d481930b490e660a1839921753f9e9b9873725350e66147847707323f9c804900f0e6e42dc3584fe78d664d148974399814602dc0578477096612a49778feb2012404480686850cba0b447f3814b24720d4c1cc8265030a14a491252efa1661ace9b987370d65489e33e920ca16f23bc48dd28925691ace38b86b291ab108430191c8916323bc96f48ab8d962352184d20511e249d20cbc353037d050e45581970612050c85b48ab91560a0c85d8143032e0c2445588b1123544fe32d86aea10b010493e491b80f22464842806d1235430639b86b0a16f22c47f550158cca113a458cc011bc2064c0c88da711623332805c19308cd3f2e2ad87ad20213eb62a3845a91574e941849366904319744754309a1760c24410900900f22464141939a9043050c1848feb115642ec7d687b5061242ec0cb88ab02863fac7d69385274e4c8c7f39301202e402c1a688209f5b4e6c809935300f60e0c9ce86852602406480a901706ca1c9432d88f925dd24561e083848ff31fe407d482183924bc2184d311051642d485d8143274a4c440cb88ab024a0c24838828b10424c04991834d216a40cc48a90c29b0b176430f491583924d22456c12525f122ae85d93a52609065e7f88915274a065c0a188ab03de07ac0e28283217201b48389033216a42cc0a2835d256a22b4975819b0abe1ea486248aba17201b485d90bf0d06049439b88aa954f0fa48dd491f882608a248dc91d211124569d28197123d22c620c82288fff0d748604197a1764e049d2819703d64c1485d4197832e01243ff93110cde170c22d47ffa74a050c85d81f50516246a0cbc14321764c0c48a81eb03de4e049d281971f5a40347f58fe72016403c3ff90130f5e405c1a683310a66170c6c247ff80e244fa0cbcfb92176050c981891503d64e049b593a5216e41c405e8041086e01a46f08aa715522e0c55680a50136489c666819721721fc43ff889f11623f2a9c0d3a5104342e423c90b68ff320843fc523b8a9a1774277513f808249f4341923a922b4e9485d9303122a247e0a1907121724e0485e4915923e01ec48a913f227a123c8a452278456175c91346b391de1ac635986230d614cee0a2803d017a1fda981d0bb26d64cec98153a98a9247329d2c07b24414e1603d8914a6770284988804f0cde116c2e1933aa44f08a411583c9079617640aa9226a6774c4485d891526094c4685d938500f64cea8f6c4d9018d44ee76385e2a26b105c8f64fcb889a188c9594143a2760a0c89a80a700ee00649d281bf06a64ea448a804b009242ec0a190c1262240220a1d00f1f96047c0a153a5a752) (ReplayFast.packedGroup 6 0x82491b80091c5a197c01c8e1b11e223dc91792fb04a2530c19281c5039e07547148e271d2301649714e1b8412081c91b8e2d0cbe1ac492692df0e6e38f471a8e370683128c9ca400980120d021b9c7350d610d060938209040e48dc1a092fb11ee1ac439b84e521750d0601a8207040a4fa404981c503b2073c0328ec31d0253947604009824e00d415b93c727da2144004881901a90b467208ed127da4ed403280611e5e3b94a758e6080bb535402e880b25f6481447b86b11e6249d202ec2d11e66197402e920511e21ac49b792752a164b7c39a867d0d0a3bcc1a08e351e1e3c4476c937b06e64fc472a43418b1e176c2ef8209241a0d0477285871e5e39049f5937b1cc10d0623a8e932a1e390a02ec03b0cba111c44e844f252214a474d8341024e4fa404981c500ba01941018ee325ee39b202ec341024e024c03393e9039e07141038209047a09e470d8e7300ba3cd270dc203040a386a1a0c2031c4e38fc1a08183038a078c04a80631c51386e90a818306823a42479c2070406015c0c042d19e6637fc70682d10cfa19fc34086851c3238747058373242e4fc413c82d31c02382408e82b7278e23cc42a88a31e610b46020865d040e080c35782d111e2380c902922f089e4a44a0185291c3638241a08057030d3cce32e820704064ca435782d111e223dc902922f25f63ccc6ff8e030082500c22792911c1214a470d8057068a061a994d329101623c479986b10e6a3882994c6850d06081c1049205245e227479886b111ee4bec7998dff1c22382c7019403047a382402b8f35888200c2799c03b03b24fa4a614f318d0a1a0c340867f0e6a544c71093291e663cd433887511e623b9ca8ac6cb2559544e2208f12aa2308ec11e828eaa1f073c9f4550d840e08142b981baaa171a0435752d5840e082432892d4aa13019ca83c1d901294cfe1038209267d54161748116aa070f1c3d787ca905f20bc0cd55018ee2153a38fc71f0d5553fe427808ea9e353c412754fd89564e52a7dc063038e023aa7cc0bd023a0352a7bcea508fa3ab2a7ac69129a54b4e033872f0cb2122c34192d2a9e70dc477554f190aa4bec9f454efa9de3c2424d8f0aa9df12142448f16a9db11344508092a9d7082410282e5022d21b6917886ca9d30dc497a54e7840e08140e281d3038e3b0c74094e586e206e2a71c5f1292153869b48092a9bf019498654dd85ba047418354dba9b60b7416c8ee0a9b717842ed85df1c9e0b6c91954d98412081408b54d79dae0b6472954d5878e1f32a69c209040a045c8fb82d302324d0aa68d2a90125533e1ff8428a99b081c1048a11142600c2a65c62d0d55532609991f6a637019c341865d2636024aa63c1431171531691788f10d55530e1048205012e4ffc08c810f1c4949c61f89270a983099c1d18294a97f19cc338854a912f18043cb81b70b0d0d9e1fd8367085221fc44b54bd8d9e178aa5dc23f047a0b9aa5cc5e7284952de8fa805128d952d60d881b500611ade28386e90a3616b422986b70a96184c93154b38bde1f0c0fe85e710cd52c61a29480a95f0aa417654ad8dce1b7432b54ab883218040db822ca953179ca4654a788320694114422b8c02069c11554a58c02069c11654a3883206cc11454a18dd213caa4fc5e7291a2324307549d8bce5234a4dc8c90c21526642185cc8d6f1adc23484c6a92f19dc9d3845b292b03a410e54938bba17642c35491844a523e421860ea91b0f8c0678210a30f17bc2f88cca9f33461c7cc847f232d522e23c84911f0152263b89484a90f099c175461b8bf216cc30d547f8a32165429c544b8162512aa1bc3b728fd09a61e283c104d250daa42c3f70f95520e0588140a90319e412d547f84d20a32a3ec41f28f71e3c177c5ff0fc50bae17783cb05d551e60ba8216a8ef1ba4276547584ce0e02a39c267271a0ba2a38c5fb083e1f92a37c0e523e951b61fb91baa8d70fdc8fa84e90f9951a6072821682ab148c0aa543387d650cc3e5540787d6501aa33c3b528ad519637d9463881a17dc3ec5461882a10ba1d5c4110755517e3ab8526a8bb0ac419a521586e2020c90a42bf81920afa90ec0ef2439516e3c887e2a8b30f94a03545787d210baa2ac6790cea1f3aa29c0e5240151461fb87cca89f0fdc10c544d8e16491aa25c3b70d860a5aa18c5c70c41231e20087d68acb231c2b240e187ea50c206cc0e101b1512637d87d881b3036401854478ce6116aa22c77b03160e02a21c0e7028151062fd861ca87f21fc423543d92421f62a1dc5fb0c3550e628f8154a86f0414173543590822302a19c4150bf610bc3d387e2a8631bac3e6542f8dda50b607382cc961f1a6c587542b8bfa473aa0cc7c30efe0c3ca0c5429881e0e84217542787d6505a350c6a108d950960ae820ea847146c2a5542187960b22a0fc7730f9550762fc85b30c39506e3b887caa833223c3ed5417882210c2a0ac77f0fad16ae2fc85aaa82716f430e43b1876210ca2d5c5ab0c39504608382ec918f231c4944833907220caa07c3a1086550360c5877b06fd502e13382e6a81302149105407881e0e7c217540580ca12243488095252e119aa01c66925dd4e1625a9384a8031c04197923ca7ff0184090808ea7fb074c94d884f012d472e03e91caa7f704b404b53f98d22098a9fbd2ef024e4a8a9fad2fb012d))) (q (q (ReplayFast.packedGroup 6 0x206445194f9089a38049a08e112a0611ec70a446f88de122423f8ef888df3bd424a8f0a868300e401a8e2c85a3015ca58418d80123ab434994d50d961cf42ed83cd031a0d02119c95d0b2225620c6c3c700bb1e8c3e54009a9aa002402e818d09ca11dc9ca8233093e125c245931a8467384423e8e0e831b01740048477040e08241b99237031a37fc7048e13056e00fc9e3848310a2384440c93e129f238020c6c3c707a60824103800906e648dc163805d08ee081424f849d091649d478b8e371f9a42ec7848233056e4f1c9f0939d109a215409d8e570ae64bec49b8b2b017a0184744818d27fd0176004820704120174168923706e70dcc24b849d1ded0dce709848f1c1d0b4602e8009041208141688dff1c3238247098727056e4f1c095885110de53741838e0105a6050408642d1840e082424f8497093a122c93a8ef71e2e38dc7e68f1b21763c2421f8727056e4f1c428885510de4bec18382db1db608f49d880311d120164a7d8e7480bb002423b94d500ba0dcc24b848b05a2139471942d185a21a9c90942d18bc2176c2ef913b05a23c3a1b9c05d1bfe386470482d18e4e19fc32f94c5278d01760048477040e082491b82d11bfe386470787270cfe11f42498e111c2a01747008209040e08ec220803100ae380c05e92371c1e010432e843725ca11bc910921f1c3a38142aa86a500d2051470586ab06ca18da168c209040e48dc11d847707a6176c1e6849f092e122c77c8e331dfa3bd401a8127088200c402b8e7100ba0bb472980bd00c20b743f28f0508824b942378f011d0a1f4ca7d8145147e28ec92b405d87a60f341048205022e48641a840098012381c02e82d11e4600d409383730ae2543c479457186e6381c004805d1d560f4c1e68209040a12ac2b8921f0d4a0ba408b81369d0301840318e592452391a479c127006a08241039237040a3c3c77a936f0cba23c447b920525f6113c9f480930a520714032806311e63b647438e730372074ca7943738012017416883731c0e3c8ca6a8e810412081c91b931b0d9619d411d85db079a3c4c78584410d3a195c90687110f321f8a789c65d0d96049c01a94fd1e261cd479a867d0d0a1c5476c82e51caa4dec80c880aa6373be4a7e8ef486e7381c004805d05a23c8c09380350412081c91b806701264bec47b931b06e63c1298dce07001201741688f23024e00d498d4f238412081c91b8e391c664ca47918e3ca653535439393b529c13c8e01d932885a30174703800905a21c9c7918e391c5a38f401c9329a9fa38d49da950e9e470b44393805d1c0e0024791951b00ce4fb474a4f239e4653f475842d180ba381c00486a729aa0b4401a81272652546c9f58f239e463b229f5c4ab2427484c14853298d06019c97b809325f623dc9d084e51d890b4671c8e2d0cbe00e41689329276b04648fb8f3085a353f471e85710cfe0464356936929850176703800929aa49d49da8e391c6e1cdc9f594e11c5a197c01c94c325f623dc356867d0d02017416853b58bc2082410393c127694ee6a868e84a76b381c93a80091de6546c74a93c7276a3c8c42a94e525f61cdca858f1a9de700d4a874e819c0e0024a6a8ef324ea4ee401a8e812a26543ca8dc6a70bc2176c2ef913b27da4ed4032806100c63c3c76c8e551d0e404ca8cc371052d545e77a92f71d89544e2f0820704124f02a87c68325313a0670394d500123bcc9dc85e1040e08247408f231d924f0691b84ee9e474fb49da806500c23c8c76e94eb1cb13a06a6a80091c0e3bcc9dc92750e3a539474a8ef329aa381c00493b927821c7493a94e50882081c104823b246e00c402b950f1dfa39c4926803511e223dc90292fb27d253ec0e2950d1d01543e22080352a2623c447b920525f6543c84293e929f60714a868e88aa274dbc9d0867d0d02017479753c18e3a49d49e0950aaa1f081c104823b246e00c402b8e75210a39c2740c20704123a047449237210a3a12a85c03527d24dec04981c500ca018ca868e8329d6391aa72c2b7278e4fb4428885500c2018c43792fb060e4fa416981c52a1a536472353b9a4ea1c7471c93eb29c238b401c94c325f623dc9dc54c3a986024c0e2806329c953869f58441040e082411d8675246e00c4719803300ae389ca7094c329f60714a72d50d1c51538640592fb240a23dc80a936f274238fc71e86810d0a1b2c7208e2f0ea24ab29f5c207041238d4994868300ce48dc719803b277f53849d05275825a049c71b4ef39c0e3bcc93a93ad824e38aa93ad4d50e7a1c742f085db0bbe49d499493ad22764ed478753ad806a1c7403392f701264eb476753299c5a38d497bc067277d49d6a6a873d040e082491b92751c6638f471a803b26de019ca7052758412081c91b871d24ea3bf478786831e6949d61048207246e1c7433f8e9f1e6b00d49d088f725f63cce04980671d493bce0048eab29aa1cf42558ef28ae347dc25583d3078e0f341e882ed1e622d5ca6d86a5242e2464914857106fe09e41ce82c716ee0bcc5a44f318242049c7124ef3840a0f4c1e68209243e1a94174811729b6354a768c07311d5386e05e811d1f950d063f1871080bb15c49064009840e082402e80091bfe383c91b8e09278e4ed49178e1911e2082410392371c12197c35892df0e6e38441a08e1280133a7ca6a82070406) (ReplayFast.packedGroup 6 0x143c72482e70752387474c82d919c939dea6a818d09ca3a7c004818d1c56010474a82b72806214440c94f91c5938ce74a8e9f0ae3011c2b84e2da992392270cce2d1c3211f42498f0a9c5b3bd477d84871df1386670c8f0c9c3b53dc74f4e1988f63c7a0a1d3c70cbe050a61cc483091e3bd20c6c009031a08f461c928686173af42138e9a831b06341858a3a9c07380c715430b831a0c2c8fb4a0b89524f82185c18d0012544c1e383d3058e0c2c5058e15016a4f8270ac5e10bb6177c71a82b72275282e05394cc831b0c2c1e995131d4e0024a6a83cd05ce282c0c694db1a32383c01f82b71c264f1c42888551032228c70a908529ad3856a7c8e55009e4cfc3fa4e139cb60b6476f4e0f9d820b647264d198d964cb20c6ca0b079a0f4c173830b078e544c1638009031a19244fd82b71d8e1fd4943418d9d4e282c09583cd07a60b9c1858009040e08240c68d189873081c104843f009e00c2505c3cd07a60b9c1858ea7001238d47178e25024a0b6422082070412282c99f8031243e02d449d4a0b814e2d62185cea700120f4c10383cd04120c2c50582e7187238bc712812505b228cc68ccb59014e00c261cc3d31416178418583c72a260b1c753800929aa13bc1e683d305ce30e409582070412013c0188aa9016a253a61cc207041211e461c804f267e00c43278d1926563826a6d8a3298733b147298ed7056e0b646734a0b86160f1c1e99513058e3a9c00494d50bc238ac61c84ef040e082402780311a32282c05a91f69417282c701c2b71d2934661e383d108ee120c24094471d963c7c2a28547056e3cac73c834f066627fa61cd4d5078e0024943804f0982506ca234a3b87a60f34707430b8bc210fc277418d88823a92004c3d3079a0824102818d0616384c93a8d191e3600241748edb022e0b6c450c13b16b100260c6830b1c2639dc7848067187249d471b80091142081c104823d1c0642ec15b82811dda38547048031087e3bdc23f8a3a9c13019c704805908fe3bda70aceed1cea385470bd4ff27ad382615b809327ee202c334922f1dee4f5c70e4e03831a002473b827d1141346668c94d50d9600240c68e7711421cec34987150616384c784806718720f4c1e68e0305ce53d476d4e03a9aa00240c68e7711421b2c3369019250d34660c68e770616384c0048d19114137fe34892989873081c1048341246e2dfa185c18d0bc2081c1048c3906164f04704430b878e0f4c12182c7187237fc15b818d0616380c10382091422284c9bc928686170f1c1e98243058e37fc15b803f025639dc004818d11420f34104820502ae385c70c872b16960c2ca82813a9c2f090ca6a8009031a39dc450866d0d964a1c80c8637878e18dc1464c398012063473b88a118723466a8194ee9873063493a80091cee228461c8e3500ce081c1048d191c5a48dc5bf8e330126202c9028f349a33019ca6a866d0072024c4058809101a4814944888d26ce38cc7e68e3d0d96406495a8e2e987306342f084ef1c2e484c21f83c707a6090c163818d24ea081c1048c390062050449a4c39878e0f4c12182c7006a063493a8e770406016422a8459169230e468c813b202639cc0af8167012e213c1255013806a0824102806726a64fdc0498623101648bc125811729a6059c7368e7b04ce404a909c18d001239dc45094d50bc2176c2ef92192276019c01a92750cda4d4c0498ecf10121b2c9449212a4330634a894fcd8e56140270bce1710124a2415b818d29aa002473b88a10cda3f349a995131d9e1b2c909d28720324ad47605019887e0f1c3d892ac9e6b3cd42264fcd856e1784103820927823b1a70bc2b7031a002473b88a11c2e019c0328ed904fa3b1a70bc035031a49d404948a18bc2081c1048e3b1c2e0adc4504e179c76385c78c8f0d24ea178410382091f9a22869e08eca889722842254fcd80ce121401a8209040a4d4c04993f71e52202c311881729f2396ca69811705ca3b7a79ac623253139de0048e771d593cc63b487589e473c8c77c84911e2d3c8e24a849b1ded39de363922a9cdf3ba40ec8ef89c1b39dc0ec8e6e8617380c1408e0d27ae2144437830b084e3882789c09325524c3270ec0591ce9385673a81d31dd9382e76d84911dad28fe032936526191ec63b487ca8ae3500c8ff9366831b00240c68eac83db081c1018057067a07b40bf418d831a53541e983c7079a1d042b882c7147e386413e82871c160ba43d84e119c5e3b8476c8e1b1c9d28fe1e383d30ae20b1c0c68a3f04fa536c79883cd05da08ec103820904aa00c409b893c9c1f0ba4a6c4b7f806a00ec7194a3f878e0f4c2b882c7031a08241e983cd040a045c13e82e88ae353542728571275a0634a6a84e50ae21b1c1e983cd16fe0ba4176827d26820d041408e0f1c2228fc74a8e2b1d7a0adc2138d089c233a7c23f8ea49c1f0f1c1e6842a96ff2dfc1e383cd257d2dfea6c94d50e8204dc5afcb5f1c0a2d1c17b8b7e9c0b0bcc17d8b5096bf2d045af830116a933966728d5506023512700c689253128fe7188eeb1dd23b0c0338a3b8cd24fda2b8c18d29aa15c46ff4937a4f60352479c719261915c67078e1907a60f342b8827d05d20a1c3a0827d1c161ec616d8e0d078e0f34710842d0e52109c6a745719c1219a42b892ee8c6f1ec43e545718cd20adc020885110aa)) (q (ReplayFast.packedGroup 6 0xca878f0f11a64dbc32e88f111ee481497d844f0126025c294805f00c6071474381b906e23bac0e9931f1ce5234e4698eae904313a42758ef6800708f47578207041200040198003007600dc410872711a63f2c281807f006210fca8b8e71058a52c477f84e90cb6119477b48d389d63bd2410c4eb1df9140e2758e52867f04c48fb41ed83da3ac43428065253907b6044808b1d5e3b6477080670e4e4bdc7608675058a014c14a825b067e13a47718edb0cb61192044ceaf001202bc02f81ed011201fc2819219104238bc76c8ee1006a4d4c0498edb25f623dc2728e7890430024044807f0a063abc0f69219104201f402f80af0d0a234c01a8e351c52390471e8ed12556196c71887a71c7d234e004805f015e024c404871727460b6c34280af25323c3a410c00900be02bc71d8edf1e5200d4789450383da3abc90c80890a063abc365800900fa01fc0f6805f015e20844698e351db23a1c01a809310121c5c9d192ff05a649d478848d3815e002402f81ed011201fc03e8eaf0d96140c4108ef31c5520867868e3b1dbe3a3401a869111a6024c7968809246e49d2281ceaf0d960024044807d00fe07b402f80af0e3a1cf44108f1f1c362ae4169935f015e002402f81ed011201fc03e871d1c363cac71d8e2f1c821a0c9d187510e2e38fc47785029e57002402f80af006a024c40487170012022403f805f1d5a4e8c74c4f1f8012022403f8023004a022c75786570cea0a42410ceaf0e7a1c7434d88211e1a38d476c8e871e123c4401a849d29a24bfa410ceaf1c8200d478f88211dbe3a344698f2c9e3f122c9e14e419c7638a47178e410916234a55cc0891d5e1cf404582051571386e7868e351e1200d424e93c2811307b4004805f015e3abc0448f0d1caa38d405e8f1f26f6202497d8717103a23dc9b98ed901f60b4c16e8f0f0d3e4cbc39e8e1a9c4b06242ed83cd0fc5386e8608f088113002402f80af0112122c34193bd0d06122c712856f265922ae32e844c8113002402f80af1d5e38ec72d80351042024c404871701123a340418edf04e31a4446b40899d5e396c71d80091042386c79486cb015e017c01a809310124a24138867503da0094045818b0d1a0224796869f255a22ac16987870e3522ae757882100be00d40498809103a4e62138c1ed0012017c0578eaf06824864049880b245e09c47868e1511723b1a138c0af06823abc0f692192a1e0024045829104e2020c057805f06823abc0f6921901262024944880b245e008c7658e3b1cb63a34a0193f71c361a3477d86671e523cb44558f2aa43348649afc48b104320842428f18a4333c3478fc49d092e3c242728ef49043122c23f84e51df50dce72693391d9d07b6004808b010e0a441e6800901020f4c04382e7010a017c057808b1d5e0a541b98e5f09ca07b478f8e5d1cb6393c4108e529e3f4cb440492fb0e2e23dc73c88d926d63ca273ccedf1dc24dbc76b4e5f8d961a74526c73d0e2907b675784e516fe397c73c8497149a3b5c74281ed11b239c443092fb29f539e672f8b7f1c763a3476f8e131df602f424a8e789cbf396c24b8e5286e7022c0048087052a0f3404083d305ce021402f8015015e04ec72f83731cb6127472b437388ee022c7578f1f093a0dcc24f8e891c6e3b6ca238f17006a02f416c854701f239d440494fa9e3f38ec7468edf1c263c6401a80bd093639e607c8f1f101207b4a7d8e789cbf0204042808700be397c71d8e8d1cb63b7c70992189cbf017c04380850102484c72f8a0ea427395c7448e371db64cb401a80bd05b2484a72fc0231d5e1b2c33a80250d3a195c0408085010e017c39b935f1c9e391c7128685006a024c40492fb0e2e23dc97f86ad1cc2196c3a88e5ea6bf021c99688090e2e4dcc74c532da6f638aa994cedb05b2395a98dd35f0335252602c8948a62b1ecc3e552d5835a07d295fd1f7025e0022951c773069d49ee10382090c9a193c01852758d361c5291bc2d3246d42de3338333216d48de38b8262a43300d49bd80bd242703e4404513b85b207341ae93ff2552097a842c207041208f40438030a0334a8c9415013839a025a807c06501253cd6247900e81f308d440e871704c6097c07c8631032a1fc273bd33f243d38ce2fb82249c5b0dcc9df8ef69c073c6c9868eda99cb47142144ab98282044a526c497093e3be2507d4db16b125362cd81911d1525261038203262921b69e3886d060d23969b488e4885712149a943a9884e390a12bc78f0b05095624488e2831b073c2ad9404815f0024715811d024e392403a8e06801302bc004818d1c56047471640af8012095405a80af07a6081c1e3820904ae00c411d82c71c0624d212bc18d0012095425794d509ca02dc05a84c508ee24bc7158e9f1d5a3a9432e8e33078e0f3413d82851d3210ac74d807312920e341324255a9aa00240c684e507a60f1c1e683a9058e095c12a82530dca08ec1448285267e4b5432b8441141e10ac70e8207041225345268a7f1d3602c41c78988941f5354004818d09ca0f1c1e983a9058e095499f825704764b54372865708820a1414486ed079a10ac70e8ab9060a29fa1d4d4d5001206342728207079a082473b823b0cea013413d828904b600c42208ce50752387453f82ff141d339622084e5040e08246728e1d129933961e983cd0266) (q (ReplayFast.packedGroup 6 0x814174871311ae4f9408948d78e264a643a8c12d1c510cfe00186931d5e1cec365863700ce022433683d3079a0cfc3a881190126202438b871505a64fe446b82e7255a1b1c55648d785ca3a623a8c20304121bcc076433f8d261cec365833e8c6f3abc00186370d1f119c004463780ce02bc049880925121c5c00186370d1e4a6431186891c7a4fdc13e83728c6f02bc004807f0c6d1c4e34486911dc11a3e22e8e1129b64fe231bcdff25321a2477044678046009433686cb0e761a4c32b833f8e22176c1e6926483db11348ff928281130054004805300a20154019800301120cfc0f684670c6e0a0434780670ea2235c0e98a3b012a1c4c404928906e528ee77e8e5302424c4a46bc015001201440198e7b1c1a38023a8cef11ca21a249e547139042074c97e88548d1f3bd47398ec71caa3bac334812127f918de001808903da119c00a803323ee04647528e011d61119e00a800900aa540c23741ed80060cfc34c8eaf0e7607b219fc46701123abc001833f002a002402a8ed71db211fc0198ee114761a249e58e4e8a5f176c1e687e488cf0054004825d00a6000c0458636867f1cec34981ed8d96006c00e83c71c4a1c42044c0150012000c045808904ba0cfc99380650d2e014c02880550066006c00a801d1d5e19b479181ed08ce39ac73a812d0a07024c405920526cd119e02a8f2300ca00cc281880b1012481438b930d089a014c75786230cd2098c76782d308cd140e0499377025a3c5a233c01b003a0de61e386cb0e76389438941ed9e4601947578e711d8a3bdc77c81ed025a4ddc51f93d510123bf477f87170d96195c3a88f010d1e235ca698e528113000c00a922d1d32022400180150012014c028805506f2140c096828108cd140e00180150012014c0448e9906f201540198503050238b40ea80971016203c902922f110a14bc77493a91d8514be00a800900aa014402984670bbe15347178ec50a5e0f1c2ed83cd085a186476984270c12373a717c32d10424f3c7824e2d9df23b2477788d98cd24ff2410c66925351a063408b0302be2c6a340c16702c22bea281c0150012014473344679dee39d485d8eed22923c5a1bcc015264d0cfe00a800900a6081c2ed85df040a490414683b70f560e943da81b90b0d0a463da828c83db07541488ef8811300549b180039d5e022400181ed093a125c4104291838a071c9dc41ed8006022475784eb1df612442748f1880073ab40448eaf03da000c01d8820800702240f6846703da000c0448eaf06f20a4402f808109d21a0476d429186f207b400180891d5e0a4419f8edb00ca140a19fc3d3079a397c19f82e68a071a1428194d30d03395c09094d111b1140e75783d3079a397ca6982e685230de432e844703da022428194db052201843408ab98242024a340c80925f61c5c47b93a31cf10a46727829100ca23aa281c08b01de47dc1488119026219fc3938edb00ca38b21bcc1ed000611040448087210a0144340811902420de48fb8e4486f338bc08c8441210a014c35280870cba048414885030cfe1c9c47888f7227248bc97d852f157202548fb83789c5f021ca758e1b1c53048472b4e1b89d23aba706c1211c891a0604480030882421402881ed1d5e1a042748e748d03000c04481ed1d5e1a0440592051c351a06220908500a2014c32e8e0d0d4a021c049809700c207541bc94eb0a074dbc148437980c23a0472b42918bc2176c2ef9233067e3c6a0f6c003011207b4148801500aa01440298503025a1cdc1bc94eb0d0219743588e0d802a081447888f7240a48bc97d844f0126025c03181c515723994a74950d1c192ae671494e68d0308147628e710cbe3bf433f86ad11e223dc91792fb24ee025ca7d8ee9038a53a474243798e6e0154096805300a2110475783791d8a39c4729865f00c2024c40592fb245e23dc12886ad06661a0433f8eff1e022ae477e43798e6e04b493e8205114a481440988f10126025c9d0806100c607143408e471cc20de497a4e2982c2094255cc6cb0ea219c49564503825a02241488051002a07b400185030126025c0328063038a39b4741950d03aa3b72281c0890522014c0288055003607b400192fb11ee140c55c92fb11ee202c90284411d5e3b5c73c8e6d0e6e1b2c34e901527423b8c34086711dca1d4432b4ab9a5f623dc9f345039d8a3b0432e87370d0a1ab2148c1ed000611040448eaf040e082484284eb025a0a4455c809310162024902871724fa3b1476b823b11b200c404085029573081c104805f00ca00c411d8ec08523000c22090850116090c14841ed80061104044808b1d5e00cc01d8039006e42142758ec51ce219d4162825b067a0a52001c0891d5e000c0f68801807613ac74f446790423aba0f6ceaf040608242338ab903da046427480ed1c360abc16288a5100242ea0f6cab92a1e07b270dc8ab10412ae60968ab910163cca55cd205157249f474f4ab989d63aba233ceaf002a0154028805301c6119c90288ab1dea208476288d3825a1cdc97b446791a6081c102880b1152024c04a8121038a3a9434184670aaa47dc0dd8e45038e391a469c209040a019c03280611db23954172810c9003200445c40038112000c757812d03da234c2748f1a91a73abc410868300ce4b3c9b741ed9d5e13a478440038112081c101820503da) (ReplayFast.packedGroup 6 0x119c0048075079a01e41e982e7015e283a07ec63705223abc10185db0bbe082427480ed0d1213ac157830b267e017c03d807900ea01dc2c280fd06f2386434983a886f3082410180ed055e07b42f0430b9d5e18dc275868909d20c2c1bc80b90a06110484283b7051d140e7578209040603b437282af0d1202241488e190b523b2c77d81ed8cd207b21bcc6371d5e082410180ed0dca0abc04484e900be01ec03c807506f20ea2185c6371d5e082410180ed055e13ac274828308e20c2c02f846700ea0ea2185c2911d5e18dc274820908e20a2c103850300620f1c1e6842d1d4a3aac753830b090229fa281c291078e0f342168ea51d563a9c185848114f50d0633480470a050a461a0829100f612cc31b8e7688df02e40f7828e88c7005491542918006381c23784631d5e18dc148868d001213ac3478713840e08245548aad00611a3e61c8f0908fa3bda346c2910c6e11bc2318eaf078e0f4403c80750d1e3b647848e5526e60b6439b812510ba1a344378c39060e19cc980929309d60abc70a854704b60a141a5468f80ea3924231846f052201e403b805f0c6e3abc10182090d1e1a3404e80af024a13ac07686891dee0abc85d865d03d91a3e21c8eaf08fa120c77b8edb1d1219cc94984eb046a4dcc2a38e3710b64cec73a468d813a2e0a148c4632a063abc1e983cd09ca13a4148800900f201d4173868d00ea3922346c0791c3a3a6416c809d16ad11bea818eac88c7540c103820908ee118c1a084bf098618dc2378f0d1e321a343478edf047a00c495f8e5b024a02d44a9468f8d1a474c95f8e5a8d1b01e403a8edf23a6396a31bc01500920022237c637016a11ba344c20304121a22237ceaf040608242378689858a03b231bc46f08ee3abc1e982030bb60f342ef8209016a03b415786e50b52017c03c807500ee0ea417392750b1a03f432f81ed0bc33bd476b91d31ca516a6101820901da0abc103933f0b5200c42f0865d03da42ec39b896523ee0d922f0cef70e6e25948fb83728b5347dc2d441ed808e07b22d4c23d079a52ec1bc8e088a074054199914488c7000c703846308df028c00444639d5e012405a80888753118c7578203041203b416283a888c717842ed85df1dc23bf478d8f0f25f248ca1d4d4db07a60f341748b5906ca0dcc19f884d0e2e4c3470181251c9d0dce77b81251ca50d9685d81251c990d060018e06867f011c33492828113080c10486ed01d9000e7578003067e0224a81846f09ca53ba148c4e9015d0226044800301163abc1e983cd088242141488009015e0204173846329b622842208089210a0a4400480811d5e000c1e683d305ce118ca6d8085067e176c1e884e506823b5c7418ee1092a3b743d487b50fce0e147728ee71daa0d843e98d428683000c19f84410112421414880af001202140408eaf079a0f4c173846309ca0dcc34b84770682536c02f85db0bbe0d941d487ab0b0e11b21d4c3a9092a3bf47378a3e87533a2c89d8eee86cb02bc04583c7079a1ed4216813706162d521a0ce531c9e39747238495147e073472c87b51ca10a4619f8eaf09d6110404490850006022c103820906824d040408f23006208ec14843419d5e1104044908500060f4c1e682e708c60cfc23b800326ea1104044908529b60f341e982e7067e11dc75784eb07a2386c7058f2325ca0e1475384911d0a3c041b28d38867f0224757800307a6081c1e6820906821d041b9833f08824214256934105ce397ca6d8a2f1aaa00c402f808509d20f341e982e729b628b451880af0126202c4048717103a0ea498687291dcd0ea62f085db0bbe38f4770923327b63a3a1a0c341067f0cfc752437987a60f3493f4341868202247578441210a13ac281837923ee04642d48e9f088242141048207006208ec1d4803b0126202c90294d30c4611322d4c0651d310de62208089210a0de403280611c9d0de61e68441011242141e982e70412081c2818031047649ec1a080031d5e13ac34b932b06f1140e1a080031d5e13ac2208089210a0f4c1e6805f010a02043a882e708c6536c1bc82870a0600ec049880b1012481438b88ff089a380c31182631dce3b8431287390df9140e7428ed71dfa3ba434592aa88c71a5c99a43798ea20de42318ef71c0600eca6843799d9e0de477e44638e560ea498693ab10b90ea67608ed706f300e42814341867e022400480af0682017c0128f09210a02140409212868300240118025015e0224757800301160f4c1e683a906821a5c842808105ce04ec5ab837929b50d06004805f015e0cfc0018eaf1c6a119c01a8093101a22341a043a9a50e002402f80af067e000c75784a71c6a00d4049880d111a1a3c1a0cfcd1e1d0cfe0448003040e080c19f8035006e118c0578b7f0682389c99182871c7238c40ec8097101e22142d48187064a0ea41ca45a98006118c19f8035006e389c5bf93231c7202bc1a082871c62076404b880f119e3abc1b98e370a5216a43048e4288c73abc400833e86e713942748b7e867f3abc31b84e9067e18dc033808900061c4c13e84630ea2024c404928906e6019c049880b240a3abc94c868909d64d9c77e4463847a1174033808b040e0824102807f257200c408b8119087e024c404928925322ab423186890992155410382050f523cbc3468e8f04ce070a389c3d3079a))))) (q (q (q (ReplayFast.packedGroup 6 0xb9a90fc31f07a93a268e189211d1a0f3c7444e818a0e3a0290ecfad0bba49aa90cc3e10bd2059c107521587f610a2744c40d1d11391e2028e46a4270a6416651f78b861eea8f4c839041d475e41d88770669471e0cc85f506d650fc11151c190ee211a8dfd1fb06711d9e222843f0a951d860af8f468c4f1d9c31387609ca71c347295145802a060289dc02b003a03b289cc5f7081a088a1b0c40d06c138ce2068e32a1831724268508588524714763501581060bc27f3c2a901ba47b272bc29905e1376e72b8d110606376a7e6c6f501de0baa7e5c5ad0a363eb6229854c9ca339443ec4f938a3616b4229854a83671bd4a3141af836606bc0184363880e17dc59a836304453cce00a81109e5f080ca2886e11df93cb641c948c9e57211c791c83503b905f63ba817c9d1b17dc20691c312423a3278fc41b28b539c67918e7099d333a478f8d4c9e53055ca36417d82fa3c62791c849077d3c7e17c82f51a213c6e03e81b89e3316bc8e34f178c0208c2789c601036e08c2788c80512513c3e92b80949e1b0bf417a8d329e1709741464f098d861d32782c7070fc11b7e38186de941f219421448338bea283a0efc83303bd3bfe2f48efe9e0317a41ee8eff82be083a77ec75124da180c34d8ec0885b50842164efb82be51fa77cc6470c9a1c42217c413085d3a663bd818b1d311d1637587448ed7044c7f4431d8a421e243b5831c9d1f10342fb8e8f28c53bde869835f21c93bd62dd85889de711f47c94ed1881a3b42778c31906f53bb6116807d23913bae16d91249dd34b2c1144ee5809202e2771c01702193b8603a92ca9dbf17d42068a7b03323a3a76ac4091da93b760e68f9e9db7149ca5e4ed980ee06fa768c2a305ce47c407786f51da238ca03cc079258d3b5e0ab834e9dab1bec7388ed1a382518a137c26f06f93b3e3c887509d97063c1b54ec78bee49a2762c3fb071a10a236dc5db0fc51b663b994848c4b1b6c31286d88dbf1b7c9a44ea78b923a9a761c3f1283d3b068ec81889d63107c30191d90cae39dc38782f09d5f1ba43e64eab80ea01f40f94ea78d8e1f02728ce5112553a6659a8e8fa382088a746cb35281a088a279c5dd09e53a2e36187448637090418d4e89a8c648747194e718bee39c2743c1a326653a160ce94389d0710241124e77821639da727c0f50812393a0bcc603239d05be0b7817900613a0622984f49cf752d41164e79837e08b2732c7510f22399273bc109006139d605b82969ce708b48ed81be863b0c743ac431b863600c2722c4531c8a152a354d1e70d520f52674c2f905fe33a2738c0f5044939be47e88509cdb33949344e6b845a472403e81109ccb180c2108751045a47243c7807d2721398601381be9cbb443472dc4e9043539660948f789caf0c1417f8d329cab1d4493a926c9ca71c3c32b42a7854e4d2271fc5bf1c7d394644d84289c9f17d411243f387e603ac1664e4d831607d2723c1990bea088a722c5dd09d9390638287449c7f114c2a947958f161e5432b470985460b22382c7050e12195a71ec05127e538ee02193d49c731f0c929437980860de271bc065227538d603295069c631224a84446589061192717c683262138b62478fe69c5311f49684e2780ca4aaa484c017121138962059448900317b440042658cce0992702c2f91c0938761f591be9c3700dca7d4e1987c2509270ac04327ad2e160228b84840301ac99041498402052218bc239062d1fce11b87f2854308dc15044d588761352709c1c926312cd62fb8b3494f7101c53d468f87e21a3a708c04726cd383e03993f89c1b0faca304e0b8d3a4f22704c1e32429380e02c8fac9aab02149d84c39840647a2117c205045d2dfe1f482188a0719d42814919810e24625adc05b25b92d5e20994a4966b10343eb4aa984ce4b5a53dc5f3282907062fd81c0947f17a4a4643618bee470c490822306c21f5a51dc7ed0bde183a135c26b0e1247c2518c79106fd28be2f685e70c1d28b6385926c941f496c111494d8bea064411148d78b321732453c60f114349443eb48018b22475a3f3c41728151d4630184210fc51c4e0d2841906f51a3e3b987c88d1b0fac344c413237d18de37987cc8bc3107c38587e08b531e3499b450380a60b1412d446789c2178a1d4c6712a290de6298833302d10dce03293a286cb481491788a6861713049ae42af80ee052c0f081be85231b2c34e871084cb0ccc12840fd802a487a057c45309a1028e9c9826281130d7413240038006381c04482911d5e028c04e84770c6e002499f84e909d6487c0578f0b1e12123477a40af815e3be42408ef6815f11ec23c8f168147022431b809d016a1c4a044c6371d5e081c10480a3001213a42758089047a00c422082830a0502260518009040a4ae405180090c6e3abc34480af08ee13ac104820301da0abc27483d3040e0f3417380fd0112383c49d893d0061022605784771d5e18dc051800909d21a242758209040603b415780fd0112081c1bc81ed088212d477d8ef700621cdc4b040fd86e607b41b240a3814602be14880fd001202bc1e6807907a601d417383a9061601ec2ed85df00ee161475782051c26119c2d480a1166916a674182d91c8d119e70c84e52652120c24c8f0a875301ec2ed85df00ee16141028b5716b62cb4050894d16010c2e07e80091d5e) (ReplayFast.packedGroup 6 0x54248cd848523455426244849b2331541e7cf8f9d09023e5aa82d5051f3e075c7ab550583b2074c83651479ef6453c2449146a9cb53948cc9185091a466a837c32d065e41baa81c4950076459471b90b0a9ff461424a919aa9f740a424a9022a317462c7c88f9f091a3e728c5d4fb093612548c554fba32212448d154f7a9ee3e7c23f9190a9ef11ec2448f90a9cb53948c884792345539622e848129c95346a68914ea9eb039427a54f380ea02e2a77cf1908d94db601a936ca9d700e404954e980c60252a73c7ab21c94ac634892b0a9cb462c23d9198a2e345c48ca9141213645640e8835d065e0e42a70c7630c5e48c2a6dc0470e01536619786270e01535e03d922ca9ab164451753bfa77e231a8a2c5dd0a9522862f788a0885b00848a243e787ce10b27c3cf8703b212548b84f879f223e1c23d81d11f2e4d847b152af88fe07348cd93612161189e9578626a9a7152c2eb861ca9a3451c23d9140a99b0fac3e44e7b882639ea056c017002a02b49ce52a19c324a844a65237861e48da6b5d2871ad61d42a64c41f0fc1530e34b846ca97349442e654b18bce2c82a50c6e12691524637787770f9d223e3e1829b111e3892a47c3e1041d3a9e1db8ea69c6300e47184909840624229b3c3f526cd496e1d1925a9d0b05b4742426580860992292c3e129710c8e19185249c17021470542cd87a6000c36983c7059915be039856e90b301cc42c419780fa065a07cc06901f150662039418a0971aec8254a0f87ba283aa12c5ef284a183aa1fc573287d520620083fd07f6350aa3fc3e304215186a308ab70b222ac2a30c5970b3a2b6a507ca0f04214eb607a93aca8b717bc2f88b3ea8930ffc4a6528b87fe4a2a741c0f51d0550fe0428472a87b17c441b88392386237c11281250c2150e62ee854ea77f4efc49448a191421842a12d43d11b9508617a8d14a83f0be417f8ceca82b053c0c0540b8476502a737c5c9099d05be0b791ba8dab39bc36a540d87ba0842a05c23f05914ff63698002a7f34fe461b82f918614fe617f82f5188d4fce337845aa7d7321c2cf8bac9b9b4fac5fb85991b994fae2cf859117f12d865a98b6105e62e02453c5ef114d0c6e1f7831b06960d2411d816ea70f08ec9c34fbf84763efa49dd3eb12760bcc49a53eb85fe0be44fd53e79c8e2a429f2c0e300614f6e00b801502194f5e45e85349f7f08f4146479b88361e6c98c4f37a7ae3cdc7df811b1ed93cde08f81231e6d4f5e7fd8fab02523d0a9eac5f1291e088a9e4c5ed0c1d02260378088a783064483c46458c8a149a866c2dd05b243329dfc8910c21458616e82d922c14ef603e807503ed4ee6072821aa76b17c41ff88438c22210c11253b199ca08929d6c40929c54eae8a982db22f54ea62f883ff292139862f68560803f007c73053a3a4324a8472353a1804200540c3525383fa059c9299218a73b170c90781faa6571d6c9955399861e4cca9c9c1a904e60e02336c66d0ce21ee2765c4051d9547fe8ff8820a723025442792829dc701d477180b8a71b0e94133938d0fcd4dee33a825a9e374dd478d4f2f8842080c1fb91e71e5d4de62108ecf28f606fa799c0171e654dde00b8015021d4dd6013802102194a3e8ec928e870b0904016802303760e129b5c029021d4d9e37893658ede1f226b5c6e11ad5471e1878405238d4cb60b9932ca4b7067c92d536383e207e42e181869cf7180473d4c8382ba320a9afc601260d3a2620b8e88a6a7057c824534f819247d299fc30f237d4cee1f5941a86730f6419c532d81d2085a18fc31f26594cde3ad87b69d97211c43f8ecaa6670a6c1ef87fa9d970c3c1c58ecaa65b0e94554532b82ae0ce2994c38b06714c9ea3694b7030910c61fb841308614afe07792be9d33105c133840d0bee2aa474c837c8f630fd43d85321a38a485298fc3f507a9484e0649212a5a30edc3618294a37f0f848df92189dfb00a4011810c90e7108410291e710e61f3243cc78f25a10dae1c5836a90e71b8c77e45d187c207f44398879110e20142e88e18904b05741f081fd263e0cd42e88824a63f0f840ae91d71c311d163618744a10b1034842531986420df2768c267082e3b4219bc30f066d47c6133841723e139462008e508a4b14943ac4367861e0d9a989d34f05190d9e1c483668fab1bd43ea531187160cd2057c6c70b7e02ba97ec77123bd320e0b08c8295332a6431bc3f50c6d4be61c78a0f1c3146fe0b391bea5eb060c0af9036a5cb04441185237832648da96ec31f06fd4b462d79306a573213438b8e0e95332a64692513b8dd21f1a6edc3a506f935ae95585a8920b1224348890495334ae46b58ddb0dd21f1c36192ab0ed20bfc54c4e41887e110c89d94a095332a6454a8e409bb74ae46ed52cf908a20e410652cb88ce152a960c1671f6549061479241052947de3b891f6a57f062c3bd86f522694ae6a138d6aa3f747ec1064d6b9ad63492955c6ef20131dbc3e34d6b9ad633a2786c7cd0f961b8437790089ad70fac75783031e1a35aa94ec3c306fd495e3b89256a5371ba4943c7710f8d3c4e20c8f12904b21dc412442f87660fac217527f84ce44d293dc6c7052949963f383cf15513c8e791883aa4b70c7c55452578b861f02929c8371076221c43b945ca4830134a405237880e1dfc9608a7aa4670ac41df437586ea)) (q (ReplayFast.packedGroup 6 0x11048808fd108f63af488b4ef78882440447d847f08f6445c7bc80050f5e1ed4896912b21ca0a2414190c721a63bdc02393250e321c027e8c441087e43cc23c91009de7125c7794ebd9d7a44327e7c41d0459095e220844504ad3ede220843f0d8e02dc2664fb1907622fc29b4adb880210a2119cfb115b62bb42cf84ff046626627d8c5910b322b844ca84ff046702cc1194ebd9d7a185c8ec48fb887e43ca004c66300110116022866923fe11423b1c65b0e5e0aec35588f111f6242c36b86330ec53ea60308123093a024a7c8c0631f213e9e38b928920164dfa7d2c067007240627cfc65f0d593e4601c81cd01293e1e2fe861c9e5719847954f7d9efa41dc2ae90fe9efb156c2ac90809ef7198c3914f638b86154a75ac7711d693d5e32f8e2e9c4f1a44242812d1c4d3d162fd85149c731a1409687371c713d06093806526850c2618492909e5701042264f1d86a615541574ee780ce00dc0e980949dbb109c6ef46998d320df2769cde70df63792749c08729f9398e01d927c9c87015c9d94e398d5a4da48074e23892e4eea710d30f0a591c7e32c871e9c3f15cca044b478966489a451c69104021c6419f488187d61f2a427d3030fe70134147472385724a0a332c8f926e518be03582d9014518ae036937c8afb1fb4463452d8cba11f496f40a38d0a028a1bac3cf06e912360af8f231dfd11c6058813e84bf1bec71c40fd882a1f8a019c5fd082608b2005c18f24d20e2c795400985724e42002c00500120a0c8694009801211dca7387ab0f52002c7c39191255e3e7a005c7a90012002ca7b94ff1f2d002e3d194e7001200143d494f72316002c9a08f7900761254a7d91b522ca4ffc13e880b229e48bc380400ba32a45647c8918504fa4d048a0902300724ffc4278700800b002487987a90f46539c36180090f5600140058477092a11ec01993611f2e467c14486650a5a5344023870110aa228c22840338f521e8ca7386c300121eac002800b092a03f401982891ef103f63d487a329ce1b0c00487ab000a002c23d8495233e46a4a6b8fa880671ea43d194e70d8600243d58005001611ec29680fd29a24284197803281fb1ea43d194e70d8600243d58005001614b4332849501fa011c19787010066213442990ab0e2e24349a087631fde18bc10040fd88ee1a542388f7a8017097423b9191236a468c00594f71f3e466c9b093412a0653ea005c289229e011c380884d0e2e002c9b0919b0d22383c10082d3205204cc0898515044e1872005c701109a1c5c85888d106ba01bc8cd940104be4d0416c87f2800b11dc27b918b29ca0a24141938526c215540058005232246d48a790b1008e0d740378701109a1c5c986825f23660b649f09028800b12348ca914122e2426c440835d00de074441580052801002e8ac848d22c900263d48009001615f407e91648afb15f4240862b2a0e0a0c8ad462b8616126c9c08f7c8afb457407ec2832702541a005c00900164432019c1d10721002e3d4911700161204880400b80121e8c3d48b47001600cc78e8f251da6126c1448e2080671ea43d18009168e002c23b936101fa539c35f8695061615f47cf914f039a08ec9d7852907220cc4019906c8afb1ea43d18009168e002c23b936101fa539c35f869503a215f424d90bb04764ebc294839106624194019c46d087e00ca2bec30b0f521e8c0048b47001611dc9b080fd087e539c35f86951ef608ec9d7852907220cc47ab846d00671e242be80330cad0e461ae839111021c8c38b862a968f46d48d4849b06163ea2005d4e70f52002423b936101fa0d7435f832f0cce0c2c005845b0a521c8c1c881d11db91c8e441888112161c5ca7040fda15642c424d830b1ec500ce26b92da801700cc02c9505280100265a3800b268211dc9b084e729ce03f47498e6327023b9c3918e2100f60022391c0351c6d03f623b800b0e46002c23b869501f92d1e00584e7168e4e047e84b4789ce1ea47ef94e708ee002c9b08fb703a2390c3d18fe306ba1c8c019805b28023f3a391c3790d7e1e8c34a845b09b64b6ca7743798afa1a82005c4e70d8611dca7386bf0f561e8c3d4800b06f2013c14484e508b60b2c29487231fc63f5c7e78fe11fa20cbc333869105720934426885110a61c5c47e890d1c1e08043b18fb10c6604cc36b84331c0a0bf45a3487d807e0adca7c836d1036188c42a92ee8fe740a40e88fee8e470de41448723007e431a391c6bf08ee0de4027845b0f46539c391912b0a525362391c289218d0de61bc8f78884b18bc3b143798f52445c244910086db0804a7c881910b9003e93993248017139c23b828304fa451ca85800b00b2116c2728529001e3de40ec9116801f003c01c870110a2215440c92fb06da12240338fdf024e023a1b6c0391fae049c15b8315a50a023a007c32f0cce3d047d2824f056e00fc4288853280223f440c890d06a653e43b18f450c664fc436b87231f4d002ea82906f062a002c7ab8f41007a0994a008853001e44ca005c03900161c0218acf9f233641b47ef80672a11003e1fd8853121a20a4426866704ba1dec0058e1f1c463d5c7a084250a620de415b8763001e051418a86331ec60db4962887d05a61fcc3fd400b90aa4bec42988291c62417c7eb8379024e002c71d550ba36a3ea4244919eaa13049c71d5507aa0e) (q (ReplayFast.packedGroup 6 0x2b242c785c307da402c30688dd2386000c326864713ca391c1d58715204d0eae2c785c307da402c30688dd2386237c41c89e51c8e254c4dd858f0c1a237c41c88dd2386170c561921914a60e9c51883ab031646dc54349538b8626bc53792191d8629021f6c5e70bca26fa015c02b07da108430185c90006181c28a8441087e08b40f48ad312a62ab427f8f251f3211f4510c48b1f150fb63d487508057095c564802b2016000c2e1858f13ca2b4c5438953158613fc20a94670bca26ec30688dd11be470c41c8e471c9e4864a548a6b146a294c5098f1f0bb60fb2015c00315a60c144a940038056095c5108003159128867d78a20800717b40158faf203227941ff90110006165c2e18953158613ec2f2860d11ba470c7ed8e470e16409e9238a6aa0231d042e48aac9e4b110421f917d1de6465a015cfaf2032404483589e5202200ac012810f1e4a00bc0dd898f12a6409c7f480f5146a1c2c2f092470f5a29ac1c69072a0d73c947d79011005e00940dd89e5131e2b242cc93c083bf3bfc0af81de8aa300bc00e843f088a1dc42a850298eb61f2212bc5bb04ad409e5648191131d4096385948691a3107c4685023a4c210a2720cfaf0c6e3902810c3f50f99407e4648efea03b1084a3d5019a5862a1a808c02f004a00ac3018a2d08424de49724a2180562882805c5f113c93fbe0b0800a9fbf183446485249fbb10249504fdb844a03d451a4a218c0628827ebc6eb28a13ede1fb8eae8aa349c40bf85508f930fd437587c89f5f143c3194f45a43250d429c4f25a8f61084220802f004a11143cf85ff0f1e06e42c642d585aa221a77bc0e509dd3bbe2e48fb69d630c6475848d18e160bb2384c6eb0e110f961f288d09d931084a524eb18ee60fc41a54a318632106c5184e6b88fe3dc254fc26728ea1ea41494a21945a10847354907887e11142a648f384064762432c865041d234618c83970695228e22091011dee11f488f488381de088242fc40b2849208e0c5877b0b111d060018fb7155908ce0018741088210fc307861109ee1324a308441087e13dc7eb82328e832adca3093c88e4717bc2be46d5820e1c52305d2510c1518ce221843f28ed131e22184450c65001600286c7098e0012319c2050e81131e21f84410a0a131a19fcf7d20f100165568003887e000c002847b090e43b419f863287cf104c9e84005800a2a1c1f3833f867e10ca319c005150d0f9e39180030926110487c4395920e208c07d4393876e02e219fc28b1fbd0b8621390d4800b000c7ef844105c20a2c19f847b00090cfe220843f21da121c87342e185c2000c2209101087e11ec87942e18006110421390d7087e11ec86a4005892643e2001c43f21d63fbc00184792205000e7f78fdf087e000c758828905060a2c002916b1dde454c8bc9137067e228c039884d203e1c5c099930d05c245ea002cfdf1d620a2c1448003000a452c8a78731084e0e52002cfef0c6601cc7ef8eb10506000c21f8005232246bc792833f11462134814871702664c348d982e18e7e0b82002cfdf1d620a2c1448003084e001415c87310d862a7c1f38a20800b109c7f7863300e600147ef8eb1000611dc012801d087e46343d1912101320d7c42d885f245e2214a0183931fb6071447946339fbe3ac4141800322be4594398842705160e5621986c3153d00167ef8eb105160a0c1448003087e00148ab91532262457c8b191650cc20cbc1ca873110a61b5448686330ebd00167ef8eb105160a0c0018fef00e61a44441885b261a00147a2873f236202648bd488385160a2421f922f072a453c3618882872b402c1ca866705720cfc126832f22d5220e8a591370e62109ca668a9e872b4634a6d9178800b3fbc348820100e64c347ef8eb105160a0c3618005072a3bbc80f917b02660b821cacfef0d220804039930d1fbe3ac414582830512000c23b8025003a10fc21388d11f5e02e41ca8ec920220b848a64395838a3f741ca8883245e402c3338701049a011c15c918ca017463c19f91ac9fbb0cb4197906b03c242ba7d7c133086640943988a9e867f0ae419f4f458c9a191c986826305a63d1404c871527553d1632686470e2a46c2451c2b9114523ce09a80b890fb0b9408847418bfa178a328c41d2949000e274865100061d0488740038ca21b4c0018fdf08ee0094221843f088a00ac2f188f310fa3d1477c91ab1fba0a24141914d2016409c08785fd0a2921f6328910f1fbe04cc4798fef087e0a24141887d1f5d402e01f82b729f2206c42a9283067e188c1b6915690fb3f04865887d21793ebe81090271f5e404480e8d1928060b4c95c48f38ca23fbc7ef843f0dea402c099910f05120a0c175901920423ebc808901d280601cc47950198dea458451a500b8886111436980030bc611dc28a8fc1005600942fe810f1ffa04744a94eb1a21e194621f8fef08fa43aa170c6550c9a191c31f802f004a0074328802b0222043c38882e11d613fbe22090f6954b2a9454f87ed15f12a963f78aa493d7063c0c989ea8e47110421f90e68dab198402382b90daa1c8a7f1c7710ecd2a963f48aa484af17fc12b4fdf887e3f7c7f1847b09123da27f1c4411ed63f7c21f8441092a439a7f0cad315ae1fac5434fdf888210fc87590f708fe3dba7ebc6c1098d3f460c8902a9d7b10748e448fb91f6) (ReplayFast.packedGroup 6 0x7024f8c061157123ee0e388fa93d70204910482da6e64aa49ff43578d961a7432b4317a21640140918f76828f051c1ab8317105a066a4f2d41b250e0f0c1e092550fc21c1c4b249df8f2249224e6c5e50c1d272621091da937f143430f49bba82616f492549b5833e06a406f49ab8fde4f524d0c48527f5000e00191ca933b000c6b54995800639ea056c003015905be001816e8637000c18d498f80064e720d7c003035d26260018e869307000c786497f8006394a4bdc0031ced1aa600186a88b53000c2d44975800654521d4c00307511c1600187048f2b000c3ca4971800652d24b5c003241d259600194ac8d6f000c35b495d8006484206cc00301b12566001904a9287000c956493d8006498a0c4c0030311195e00186568063000c0184579a44215fc2bc846692731a147cf49338bfe1e3c3ef47f580f61fd2212c65b084a44fa498c123253124be39b812d2789241e2a3923e91f700e4a74436582960784025836491e70e2490a48ad83b22412451c38d210921b60e48bdd176606645f1483380ca53aa411c6831f3d1de62428fa48ecf1cbc33080470572531a3a2cdf51ab61bec6f947419da6354a36cd30f11b519d609a8ee48c6704741294551878246ea270c3ff07ba179ca1e821088970e3c4f5444587ee4e9c27087ce84a70adc43640df8006036c9f240d78006037c06b4233a0e63d9c0e39036800b373400240eb800619d4a8a402b8076112c049401d80324bca002cdcf1baa16545fd4003800a2b34001802b003900be1c38e88803b000c777801d155900962af90f6803b0014566901915ae1fb445140059592000e961801d000a2b340018aa51f6e3902002c005003a4b0c11980250c2e18cc7f04025a3b20f1c9fe87cc803b007456688fb155a2a1c00ec25301d6163c00e89710b3e15444df401d81d6163c00e8767004a40647db83050e810096012892f0b3e256200ec01d01d61dd44c7401d805e0074222818528d9111653580eba032094c01280eb000625ac4e68fb7060a2be2075c6d9004a094c498892f0bde11144798fb712ca0bec180893d127203ac8f885cd128623748e1892124d229ec499860112b91b6636c82ff14251b6618282f9080217bc12984450db21de446e91c31242208c3a289c8904711147eb88f3133a47c453b8a7b24d22bb430089f08ef328ec2e685e509f603ac4df8f2d136903ae27b80ea8db3094c4d585ef1fae28e427f85cd11ba248451a87d88aa300bc00e89070ece1de40bf44418bce28ec9308ada84a74b0c105802f003a15440c0825313064d4c54742538aa2263c105802f003a15440c0800304a61104824465589fe1732129c20b005e00742a881810bce00942f78a3b11be239c41c889b132a2b6c1c38655125e25eca4f8773069a094c4ba4655870e0f7477f838d14b23ac4537464d915a237a2a8c20b0aa10bb615182ec8c8f0f64323457da38624848db88230af9191e1c784288c7f1074a08460b8f2e16322dbd3a905ba5092263c4f90c163892221c60113ed10fe0458296804b10fc5668003258600947d78aa4804b228c01244419342057c572443f804a23ec11992c31f5e3f82119c4450caa1934323863f088617ec3f287df079a4a3a012d2c3088a00bc0128233159a00142e285b30b7a163c53f8989156e2ac428c84c713be06ec1ff8191106641f43bd90830fa62af41f6c5fb0fbd08ce80c843f155a3cb41f6800312fe294c11985b7137623748e1892108821b624ddc3ed0c1e263e561859f131d1106220857d0ef616240c591b713c908ce001897f0c0e181411988f31375294e0018a52887f000c7c485eb0c022ab421f8ad68db3000c7968ae51342237c41c86d91e02273221fcf8b0fda3cb421f89bb0467183c2c782328db300bc36c4f8b9e5a0fb621f83ec9f1308148ec49bb91be20e44c789bb1e022b0a796c5bf1fc510fe284843e95b70f7456d4f25929a1664a4c425f8fd2097a1cbc40f072d3be62f78e2484bf102c12f4ef782ae083a75ec3e31dfd0e5e1cb9344932b149490c89949cf310344a64e719e5a237a447c40b111d393e0ff87c3081a39c2570c72922192b4e241849d1f1128d637d8a349593171c0024a87959a17140024a73820e3c4a36cc6d9264d29ae2c78fe294c302c49684a538fda2b5a222c44514a61cf4a288e4094a718cc2224a31857207b24fbc1071d7926be064813c887f110c21f8ef6888b3be422289f7159a17ec4d749f780063be24ecc7e9081a50924ccc3e3057608424bfc5ef0be227da075c443087e03ac27744458c9a191c388800500062b320dcc10711a9000e001842128f6000c76780030842180c015802f004a39e2001c025005600bc52981b9088a3b0c961800313ca402c4bf899d14ee2984576859900160574518497f950e1fbc4ec897f12f626641c483d92642391a4ecc7ef004a00bc0dc89d92105294e01580030c9a191c017802508361e44a3d87e10376163438a4a418bce3f7a518c9c902c20fdca0d8ae093d751248e294ce8b1b0e94a3a4445888211142ff878f0b1927664f58a73032227623a0c99d0b3e2b82015c02b0e81228e21f88a321e526be8ec83cd078e1f8c4a9c7a50f951b5620a8e1c84af1054a33402b800600aca3786d50b92095c4a984f91559254e0018ad28dab193432383ab91aa1b54936425784ae)))) (q (q (ReplayFast.packedGroup 6 0x16543d043778ee2153c1bb91508687003c4b6802d003605fc5278343137a058481f8595283a27021bbd2870ee213942a9410f803600a431b80ec801f194ca038a831f0e003c32983a70f42008ca0e86490c3a48342ed823f048200a486d90d70ab6156483990e306ee1c4c1ea810f07ea52ec49d47a1a83a2b12329d41d1f0e51041db8652801f0e1c0078713047e0904a0e94410c3a176c1ea83f50ca603344a746538c92006c011802d0ca6070c3d081f523ee061a389c50d0c41003e1c3801b004600b41e0941b030e50740fa81fb038602c431b83c1285251043e5875b001e25140118029021e0f043e683870e260384324823d0ca624ec20b82eb0f421cec3df4713804600a4087864f0c9208f438882eb0c6e24ea362d3e714c91aa64d89219151506b60d6934a8687006c0168771291205fc4dd43278ee23c62178c2b704c10af61f092f8842b17fc43c411b803600b4120823b06920d1c3ba8180819b090411d83a5001e1d6c06683f106910336527811b001e1d6c1d280cd0232006c016823b064a0bc405b8327042a0af435483c10686061422994228d5308f4120879706f90af611e801b005a09042d6818506860f041be857506f5085608c801b005208ec06683a5001e0c9c076802d0046046c17880b7057a06ec20c8214857b04641d2800f047608f4120837b25ae106415e43279f720cbc7dd42f182360e9408c823d0036008c120802901721c4c08783a5048208f4007811b0232006c01180b90e260bc411f823d082e0b9a178c23b02320af677e82bd13c203d451942bd9fea0cbc7f8411b874a3efa007c3a5047a08ec14683a5023608f400783810f465442007c3270232006c01180b9038a0d4c06683a5057a106420b83c10c92090411d81e1035a0d1c23982f106863eec7d98fbd1f720cb40074343803600a48dd80ec85e3046477e823d047643248598ff305e240d2193c3a50d8e5442178c32d05e10af608d83a5019a046411e801b047e0904014835306fa0dec10a80ed1c560f547dd823b1f72006c3d287a31f824e1c7e182bd1f660d0c0f092e2857b0cb493b81d724790856120823f04060fdc1ea411b874a033408c801b047e008c120823b00523f1475990e1218603b408d831b057a0f5410a9045065a27fc17f8a44857b08f48678419082e3bf415e900285e3274407a8a26857b24ec16c8a2a84c327fc4b9815d134d046e1018e86821b046c7bc40cd819a033c06491f5136d03361d280cd023204344fd82610832273c77e80f51fe9098608689fb047a0334864823b216a09041a9837d06f60984426922f0e2e23c499290d726c20af417e8a1e857b11dc38e86c512724372130c03f250622e433390dd0f464382086c23b019a42d401f823d21923a6c32486410ca609041a982d3082e2aa4354837d021a216c917824f2506437c33387c521c10436992826121ae1a14093936121ba12d47b340cd9422033408680cf057a08fc12083d507e20fdc1f589ad1cf60e3c4d842bd840626da086c119023a106420b8efd04760adc7f840cd819e0e1c11e8241269e03340868ef125ae0f044d482fd1d5e271a086c24104760fc41a381e11f7d03369a780cf070e08f412087131346046411d89ad019a04340c581e1035a27042fa82bd06fa1dec19382f10f22272a178c9a303fe08f411f87c3081a088c422884912521f6c37a933313523ac4178432786520c9c81942bd821a062c1ef89a303fe04641fc841b082e088c4e58efd135221143e180f505361fec1948fe4821b0f7c4d18387023208f4120823b06f64b5c20d8efd1352272c07a829b1fe20c9c72740cda69e0e1c00d802d26c603349a780cf135a043411e838707be090438989a3003600b40c581ad138217d448282bd056a0c9c1968e491eea3d1c3b881869c93268c08c811b044221144d181ff1d62392c72490031ffe1fec1fc87c523cd3ac6011936a920b0464011823b00523ac2086c23b047a0e1c14982410e26071408c802300520cbc19890b31eca40cc08d81291fe242ec086934105a62aa485c81e5120a42f2758cf650236043c7f84e9187820dea743c40f07d2479a73dc96d019e25ca1b5c30f06d539de3c6878712ca4a1a729c389238d1b4636e8e530fca17643e683c50da1394e1e087cc8f3b1e745434e4187124cfa6eac69726e12e0e5c18dcf89f613e45c74ce599ca3d7c84881d3206133966728f51039a4132672c1c9038e3e0a1cdc4ff19ad0d2e672822286330c641cd834a87e71bcc1f94d6b8bfa26fa5eec41d22852ece15594a095f310041fe8db903723502576c4fb0b992b960c8859927a92b5e20e810704512b362fc861c95931a6c3f14ac38bda273255ec3b328ad148e29181b10b0d2ae63ce87990cad2ade2cc8a2e95633b6400c9302955b0fdc0bd949494ef1fb432342ed8fda29da163d3890a7103ae15182ed05ce478c07582c6872b0e5437e486587ba219456d4aa58a9e3a442a5422f8bfa08ba547d1c3236d2a1e2ff87de94ff3b8c7f64a778802229a161c5e902ce3d12160c2c105860f52537c5fb022921b6196886c94d71e5c0d68ef494b319cc952846690fb01fc43e4a538076124403294ec94730aec06a4051818601440014a35a3920f0410d4a13949205744d947b187ea1ec49b387cd0dc6195a34dc69b0f9a1b2c0c441c18f22) (ReplayFast.packedGroup 6 0x50c47792f11f8d18968e990050c4a3f1c978884d113e384487884c109d6448414586631ef60ae48718043049a411c19793a72251189649191250d2201cc2b882b721e213044d687cf109a214438b88fd04c60b4c68c862522411f3e01f8f7b22421cec14587ce935b1ce489641438e6e050a454c691026a04cc7e39005056e00fc1b643419152411c1a0914922521ebc88a48a98d2201cc1b2885b11524dfc78e92b083cf4d743ff8077260602e488a828b03c2079c87147ffa1fe0a2c84087ff21c5079e8a4904680df01ec121825d061612a488e80b90cbe23ac14781e700de42024d4c12d134f20cc95494de93474a249584991a08e0d94478498b83aa073c823805121011f3e871912d0866109c6df453d8ee24a1c37386dd0f961edc1e186b52576195a228c3f70f9d0b9e22d84db0a7a178a166c019002a06fa075c4510a49036620b82a305ce09cc1fa80eb01b2081c90f40eb87ea105c15182cd248603aa4c2c38910c925de73b877113c925ce1ee8893112a470c41c91b70396083a4b0c6e90a1e53d24a7c603139110462088abc88970f64225493b891e3bca1bac3c906e924de032936c920b0e2c91b471f8cfe1c7a43cc7e91df106b61d381ac8a47180429146e583c6390a315c4830c550a9e37282a690e712bc9cb480587c6494a3acceed1ce50fbe2f9941882df0fbc0b7436787b20d9a384c03f27ed1b6e1fa88728d8b17fc9278bb315711aa62ff8ab90fc5193e8fa87710b5e192692f85db89d6152a1eac3eb082a0f5220dc3210eb10f56564925c87570fdc72e9450870b1054a3d434fa046183a1a4c3f50de650b208dc11b299d0b7e71982dd28c50ad601f8937250508fe8668960811b01bc986912525fe446a011c649011a043c11e82410c9e0eac11f82df07820f5c1fa83f107ee51ec5048a451362179c01187910709008e54889db03fe008c016823b14ca070c3628405061e06644228e7f20e220e43fd82b504210b7e0468649021e0eac11f83d513b617c400d802d048208eca0d834f23ce0fe420f841b145629941a489b1151607fc11e801b005a29140c383e10d520c3c0b38837100a39a481a91c3077e0b7c11243d593b60f342ed8203078e3b0ca3d8f1f1362506c5228a9114ca4e8c545423f847e09041f58e0d082a1f2c1ea87a70db5193e32492c312091926046800f25862a52046c08d159d0eae327864907550236087864f0c921fbc3f5800f15e20eac4f6808d0e120fd41808a1c8e1351ec57391e70f96176c3b98f1f0fc6297453a877b1ca502364f6824104760f0420d941b14ea2b741a789c307ba17a40468ae71c8e4e8c4228a5d10721dcc76b820e811b17fc046434fa772043e4a7810f107e0464961810f1f6e21e219cc389061e0ce2087c1192586043c49d43498ee60d241a783af0301156e11e823f0ab50b3e1fa8708821f046408792c3059e2a0c17f8a10859f08fc11d83f50dd60b3a4b0cff305b64002482c961120a2a6a4b0c7ef0fd22a824a5c40107fa28f249dc7c510f1189e53284031455003e761800e8ab7107c49d4385870a0e9c1be44519072237c55b436b8f22258218dc597145d02363c7808c85e31464161426183fa224c44a888710720ad4a3f411b9126470c490894a808b4b0c02283b70ab654443618878808b006c014831b008a0dac07683ad005a006c0bf823b218e41241788fc8808b0c6c11e801b005a08ec08c811b02fe431c869904904c211cc02182b7057214a47e4912309d213ac88690f30cd2294c02284511ef2439444f828b025e1c5c88f9373200d0996199862704c90d0e41c852482370c6c1d683f102350c6e00d802300520d0c1d68773063525b615d896c927f0fec1fe893f0fb628a24b6c2b91f71258611e82410836376a4aac5f124d1252e7198fcd28c524fe1ff83fb13a924ee38582e88fb708f411f841d0fb524e649089358bde1f62482c7ed15e91e862cf89cc8ec32014919447388e61e844c8447388e61d8452a487990f2194c49a830112c121e64a28a9b06062822408c921110e0b5c3ec47df8be23a0a3edc10705cd1f1637983f528151e864bb816712d91d860ae89bc811b193c32487e3011a1f7a329c2ff060a287a320c3b70ab702c47df45599c9a44e21bbc3fb07fa28a21b5c23d0036008c11d93132a2107b63bf836a83bf0ffc20089f2811b107c38a400f801e171c4c5800f0b8e16f42d985c506ee02342c781df0c82006c22d802d030a4c9c0f6847382be05844d641ed804619242399039207611e4286903c83bf046400d802d030a08ec52489851566058428c932703da26cc1f082c320660cbc0ef41ed956614644c28a4900461924239801b005a061499389b307c2058411e823b058640cc81a903b065e20cc032869110221232046c00f0b7a190400d85c508b600b42e3818504764c9c087808d130a284c4a589b320723ecc81980cf03d9023600785c7005a16f499385c50036008c05c83770c9216cc239864108b6061411d808d12ee25b40b38558811b08ec04681610ab3156481d847f207115667a78f4d1e9211f47a987b50f5e3d2c1978f54811b24fc4d6808d0ec10dde00785bd157d003e00783f728a2396c3104343a91200b4993400f949e006c016800f02fe0ddc1a1855913220574389810f12aa3ecc0678637142d15660b3898b207e)) (q (ReplayFast.packedGroup 6 0x4940c68f77006e12146ff90d104961ed48718ee7011e202c311922f0221092e04084f7027e3ddc82384b52229063623b84c1097a3ddc88a80371bfe075486880911016202491792892566188c088c28104fa438c91c90c4811f12144984081a08e044403e8075010201fc8408f7721fe434401b805f031a445425e9317225212b401b83311c4e023c8854111a08e092c862827d21a248d487f825300e6445425e93af0a8a44a414482871eee438c01b81110662023c88583151341023e08884e71f8e049c0478315901e22149e7912c84a748d487f824b218a0a247bb827d21a2411c0ea803709124cc2125d04700de4344125910b09ce4d047e390ff056e010c1418f77024e019c14090e30222385a125d04700de4344021866f04a60d0488a84bd05063ddc096828121c60444196846f0a8a116c02a8fc7056e092c428885510324bec18a446fa08e438c1968f77048644a41a68e3b1606019c0f884b121fd0d06823806f21a2094c2378341096b163c045812d09360754584828103f511be2c7904704a6010c23b84c1094e3ddc87f812d03aa019c4d08e010012202c8929121245e0b9439d82810c2a438c5808b1105ee38521a0c2831eed094e08c84f705063ddc0a084eb2702448487f866305721de20f3d2b521fd04460ec81d3222a4c8c82340f9895216c44f5406f822243fc07c8f7703ce43c4185911d0682442c39b84b5200a282c89282db00de046409782531f8d01be0f390f101f23ddc08890ff096a401450591250682442c185911d009e12a403d824304ba11bc0378499222912d607c8f77022243fc0f390f1061644741a0910b0e6e0b649b98633024a21747e3886f09d60c1c1c9c2b922410d0607c8f77022243fc0f390f106164474342865f10e6449439383410cca40121a0c0f91eee044487f81e721e20c2c02784a900f6090c12e813307260a3a0f3c1e7098a442a0f3c341200a03e47bb811121fe079c89293e108ee12d488e86850e6e42220f3c341200a03e47bb811121fe1a2c39587090ae23f1c024812f2112447425a81e68e13044487f80f91eee01ec23b848f24564472262c341200a011c07c8f77022243fc9a08873223a449426288b9109a48bc38b88f1011a4dbc8408493168e4452262c2b9056e44842748fc6868303e47bb8047022243fc03d8341221638b49a6911c868303e47bb83411f8e01ac08890ff10e64494986885b245e3dec2749120868319a415ac2b7023a02f415a426590e6449207cc11121fe00e413290f1098a447434b8709092a124488a910b24524d0484090050682048407c8fc68e13131488e826521e219a401c8065022243fc3848fc7068240149a0910b025a294a1a0c1210681131613290f10cd200e4032811121fe1a1424b8767098a23ac71c912105a6449472f910a84cb00e4032811121fe099488e865f10664c349b99125200a4f8423b84a31c72442a419c03910b648bc3ffd3c71ef618967e384eb2241099601c8065022243fc25382650c4a401416c89f11016202491787171ef6098c890862309d64bbc7e34625822243fc9a093e1221626a48924265822243fc253866f0d2e0194132900526824f848859125025a126c986911510c2380ca1f92fb208e386c84042658c4a445424d82652215189608890ff094e1a5c01c943f210238dc256c7b521c50d0608890ff0cd20d047bd84ad224113160328685092e0dcc38b89ac895b13a4529910a86830b640328eb9109a215438b92fb04c627c433e8477092a124488a910b09be15a423640f9808e0b64a0180bd01f22132132c11121fe4d0480284ad0d2e0c2c33784e71eee3f1c09b8039056e0994892922d0e7e005428a846d0b56116a132c68b06d904461218111068209947bb8489222a1ed47854265868211dc088869100e60994878804708f211ec885911511520a2c87184c510b615be91787010f5e44a2262c263040248c41699005210201d49c5930284cb0d0423b8111009e19bc22d8529098a22a48858481222a4c04991912904ca411a262c1110cde0d0423b804f08b614a4262910b09024454981828b26024c8c84090e32252411c0218145039242da262c1110d2201cc12184e509ce44847e3896d049e00fc1b6884d200a1c5c9868263224a0b4c39f81130ea204521a0c1110d2201cc121856f1eee189488588a9098a0d0487884e509ce44841658fc712da093c5a4884d0e2e4c34131912505fa1cfc68e4341822215bc7bb845d0ffe0d0414590e28adf04443488073007220cc885856f1f8e1c240938f410cc6269c16991211a324492419c03902221a440398923025a449441986931016202491787171ef6098c89082d3266915be08884e721e215bc44f8e108adf1a440398717261a098c100912505a6401439f81150262030c089901700fa4c72088c073223a197c458856f1eee00e471c87090222442a2b7d11d11621894885856f278e246c42648b1a23a1a44121825d08ee122c241847d090e3ddc88590f1222a22a42b7804f08de4f1c03a884d200a1c5c100456fa23a3f1c088847d09ce43c2088cfc70d2201cc4588f77007226b438b827106e6401416981310186044403e90811f4e15bc04a49ad8072197c404884d11de024c94183030d5922c632f88b10f9f1c5c97893732009189634891d3200a189488e865f1c5e) (q (ReplayFast.packedGroup 6 0x4e9c00483870d4e4ebc2a387bc807f020401f813384f6431201fc133222a02040048037274e44a432d81e3006e4e9c894832f0e02093401f8fc709d60e4a0f1d22f11e2236c16c4133806e4e9c89480090cb601642a393af288e4314890872f05720cbc1268851245e23f447894cb0dad020601b808121a2151c9d7813180de4312040c009070e1a9c01b93a70f79002601b93a72252196c8718009218a08ec9d785290a8e0a1413c91151eee434424f806527be23ac47788f511ee449438b88cf25f64dcc49b90051f8e4f84028898b1efa169a004d0e3006e4e9c894865b00b2020403790d104fe3ddc01c80090a8e511c8908f7b0e5e0ae4428922f11fa23c436b862d0d59002613f8f770072020401b91150262420403181cf27da00243124131847a01640a58e0903c6020c1b881bf0062180409885432616160a098c05901f3242493740818102022603790d0810309fc7bb848b05b101b6252930a80c31ccc896405ba616434201bc06d223a00dc04090ff0d0602242aa805b222a121c03084bb22161cdc23088af23dd018604090ff00da447402d9115090e02242aa80370262431482393af0a520a1487181d70b4e09ec46689a321a1016e0448555010243fc0309005006e04c4862805b00da447482384bf260244a432d813304f6442c86884831c5e4c3c9584089810243fc01b8131218a016c030900500da447482380f9097e4c04894813322161cdc2418088826704cc142827b2606438c8688e1321010226036911d006e03e498091290cb6020487f86830d5a23bc38b806d223a00dc07c93012252196c09890c50cf64a4c294808121fe1a0c0309005208e3ae4142827b21c6434419880890f9e4c948408fc706a607a43b181bd2242089c52c40f9810243fc01b8131218a0184802806d223a445424380f90976442c39b828504f6438c86888e30d62420447780b504f602dc0cb90d081f304c486293af2a0204c486293af00da00dc2a092bc810300dc09890c50cf60184802806d223a411c75c8a0b0952162c8928081221603e488a8499274a44542948555050a438c0eb9223249903e63fa86a521a212a433e89eb0aaa15cc142908125da438a040c67b0b1612a403a805b0266136c14280b9274a03e40fa857f0a3649142a7403780c24014036911d208e3ae47bb80370102094c87f824b08ee127424f910b222a136c2b489ea849743447bb911d0576092c15a869d22490aee7bb90d100ca0aec88e42539eee0204868806500da447482380370916094c15dd10b0e6e04b49e1425380da4474823803709ca4484969812704a50ad6342806505b623ac7a080978cb21892040c06d223a411c01b80812242025c87f92d3025a049c885825389ce3f1a04bc06d223a094c892867f010244843978659026243140309005208e1a9415d824b0d5a442c47b92fb012d094e040912100da447409890c500c24014823869f04f2438c0e982b521fe0aec1258252856b122c34188e51dcd092e2518350810304c48628061200a01b488e904701024494172869f0d9609e487181d3149a442c24e892e810301b488e872701024bec47b84e527b2442a040c06d223a04c486290470102025e24e812d012e074c13c90e282630184802806d223a411c021824b062a4484339813111e248bc9e384eb1f8d04c67bb806f21a2447419690ff09163d5c03382b522164fb43938fc7224a030c098887c865b01bc868911d04861a9415d832d0d4a01fc11e93f105ca1b2c14b836f241a1aa438d43159eee01bc868911d0086090c3978f7b10aa48bc97d88f1056a43fc35282bb1f3e23ec33f9081224a54649f842bb88ee0d4215ac48b1045092e03790d1223a1ffc91788f10496448439782b5062a43fa15ac07f23f1092e03790d10cbe13948858e2f21fe1a943fa406180da447412590c50cbe0ad40308f77095212ec87f910b0c564c3c7174061856a11dc12590c500da4474030812127da0aec312432da24a19fc3938f9e862b197c34186aa857701b488e824b218a411c0218f7b10aa4bec397806f21a227c470d92f7093e420487f8d5522290ad612590c500da4474823804300de434415a8fc705760b6698590fe856b197c15a42bb8d06197c27591210e5e53147bd424b81de01b488e9047049600f401b8fc71eee09ec86882d926e6218438b88af11de0aec87f862b09ce442a125c24b1eee09ec1258f7701de01b488e90d105b24dcc42d88610e2e205c45788ef057643fc315910b09ca139c8908fc7023a02f451c42bb80da447475c87f500f612a434e912505d60a1415d871f0af2448215dd0e321a201b488e904721020e040e4835d1c262f54894930103e9092e33d805b00da44748238eb9024206340e981c703aa438c840911504f243449b9886125f63ea4807910b08ee122c17390ff0ada50220c6c24b08ee063487f84a304a724bc885418da7fe202494481210319092e9ff8809251220b48688121261643fc0c6d2d30c564484040c4e5221501b68238081200a01b487f830b1eee00dc9c090d100de431491a8085210238dc14390e280db0204802904700da442c2738fc7007a063486884e71f8e02f408e84e5224228e440d885504fa093c862418d89ce3f1c34884e522420aec1b6406d80da049614190d1022301bc14490c480db411c040900500da) (ReplayFast.packedGroup 6 0x1ae004911d0d0a000c878865d1c5e1cdc4778f350f9e3f1a033c06b00ce4012035c00321e2002488e865d1c5a01ac88588eb04c9019e004911d0d0a000c878865d27c2449447587270002406a01ac035218a013411d8009223a1a1400190f10cba019c35688f111de481438b8f2b1f8e0a14871937307324014840812f00a24c0c823889d2229019e004872f223900d6004911d006a23c4033407da40a22aa033c00321e219749ef4039800643c4004911d1c42002488e807326f900de0f48ab0801300240928f76801300dc8718009050e4312004c009011100de00490d100ca000c878803b007200dc43092fb115e38d404a9115039a420425881e68073000c878803b0012434423f8495092243fc88a910b09624d040339080806f00248688065000643c401d8037113e229494488131c6a02540499115038a073408c8039210212c487f92b10aaa065a01bc00921a2019400190f1007601f4311866104c600dc890407d8006113487840679c6e401201cc121200900de169800921a234647754035a40a000c70890f08013000c878828304fa0a047bb90c521c600ec004847f092a124487f9115221612c49a09081200a07349ff856f1015002600190f104fa4314004880b240a3842004c009208e000c87882831eee00ec14090e304fa431411e89f11f22401484080510ae23f1a004c00321e20a0c7bb803b0502438c13e90c503a6208442a92fb27fe401401a90ff2682442c004849111b100d623f8ee68013442c0968f768007000c7bb8009223a00d414190d0806b002488e800302223dda004c039218a000c7bb80090976442c25f911508ee00d487f8683006e019c4779289201a18ac840900500de434411e805102863f1a033c039218a197c0048477006a018696f90fe807300240018f77006e00e4894854905a20d1441f80b7030500e60048477006a43fc34180031eee12fc88a803921021b64806403980063ddc01c803f84f6434201cc0031eee002401b814b03c200e4894865b00ee11dc01a885921fd00e62a48856806b000c7bb830b0952002488e4003807e44740309081000643fc0429234800700dc01f911d0072431414390e31d720164030908104fa4344032823502964c8c88a81d90476055c75b8ebb08721224033900500fa01440018fc70176031401a93e91e1e22b4a02880b101215542ab88170e2e4c941a9835b06aa070c0a4822725b64ebc25c910b0252034c06a83e305360efa033c039218a00fc88e803704fa4344991911509120a1c87181d904e204849fa886080c300dc01f911d2646445401c90c5050e438c03090ff04aa09f48684061806e00fc88e932300724314143808b031607e488a90e303b219bc02c84a7246a4e049d3845b00424344894852907220c945ad883f02fd00e601f911d007243fc9c08088807300dc01f911d26464454244806708ba00e403090811efa073c9ab809480c301bc868823d006e00fc88e9323222a12240338039011601640a582810106438c0188e3100c202ec4058809101a44a440b922f103a22349d384b9221601fc8028317011e03ec280862305ee4a0a03fc23d00a23f1c79f939a80c3199c01c8e31065e4f4a01fc06121a200fc87f800908ee022c04b910b01f24314040827900fe020c8719005062e42043159297202503e603090d1007e234c87f4097801211dc01b84b709ce139488a8fc72242025c86294f1038a049a04bc4e7001212dc229806121a2022c01b8059010209e4010808303f223b40c04061801211dc01b8685012e03e44058809245e4a242298061096e128c27384e5222a43fc7e39121201a093c84086e521890186004845301f2202438b837305a6025c045803700b20184862833d16b620fca219373030e4e849c7900480c3442c07c92fb11ee1a14004847700c23e7a07cc0f90261049e0e790810296016422984e711da49ba07cc097001211dc01b867b067a24dc7e3845309ce38f488581c527f5025e87186a70116025c7e38295006a002423b803f21fe019c9f690c5010201fc0419005210207340c6409781f2025c01fc087007d03e6353808b0529025e87f90e3012e02040419081039a078c0f29114812f1a9c21f4081807e43fc0338683047a002423b80371d7219ec13c90e30102449404b8fc7006a049c969809322424bec4ba88f7227e44a416887550ea6119c16086ed0fba0b8c08a4097a1fe022c00486a701f242040e6809703cb1a0c0048477096e13ac885912111ca268207cc03700b2052c01881e3222a151c0f280f883c7022c00486a70b1e025e27384ce81031a0c0048477006e025c88a81d9249a23bc47b928925f6403499c93e921020204802409780ce002425b910b08ca10ac04b408180a23f1a01fc0090946442c01f84a5222a1a9423b892f047a00dc02c81d9039e438c840814b1c120dc40188277242e25eca57403f8012128c88584a5222a1a9423b8037007e438c49781cf210238241b88e0b04ee4fc48e4403f8012128c88584a5222a11dc0ec892e801300dc02c93a72252196c0048081007e3ddc0f190c500721c0491788f10496511c890871f224a093496f90ff010e4e52126c49f0916127488a90ff1d26442a125c1e3218a002401b93a7225200fc7bb80390e0248bc4788853121a0cbc2948547084a127c88a41e3806e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7a413c427d8332391c21a856284f71d243b4808084f32aac2cd8ac684cb099403082790b6609e42e38ac70b1e278c11d898c84f3099413bc50b0c4109c62ae8b3484cb25441828ad084ab08ec563425389fa2aaa128d2e70b0a1e4c1a8424d82de4f32125d2250a6d0906a278ac080f7013c03d80b8847b3b0c52d423b8bea070c21a9448846b1e5c4eb4227886e10f42f4815f1f623c020f7c16f118a158a0f5c5fd0c3d07a628292e083cf522456041e5887a10e43bf856683c702d405741dfa272088c1ff8aa2823f07fc21e843b0baa212c4208225023e08420ecc0b303ed070e21e84390322158a0d7cd5d01ea335a0cbc0890461063620b826705d2046c1e783871d3106268e1892105bd06060408e8a82df10ec21e88668297105ca3941498ee245142a584ed0a3a050e370802282671b0428384d08263033435980c6825f103c554947504ce0f3c3bd87d505d104b60d294a703e203fc081807082530f248f54127820e0baa092c4ff293900fe199876504a1003e007803e8073003c01c4121801e14f2088c00f12ed036600780d8821f003c1ea410d801e1aa207cc00f0d890146007805081bf003c4da40d7801e0d5a06ac00f0d35034e00787b0819b003c06b40c5801e037a05dc00f133902b600789948147003c0564097801e263a04ac00f035d024e0078988811f003c4c1408d801e25fa044c00f12f5021e0078ec0810b003c2d44081801e1c1203fc00f0f2901f6007897080e3003c4b5406f801e2592035c00f0d6d0116007895c8063003c4ac402d801e24f2014c00f0311008e0078656803700c4007c06b258626dc00787c50089003e0118a8300de01c4007801b005a090411d802907e249c40c092a28053006c016817f00524a6c23940298f8a0f740fe823d047639a4819903500523ecc15b8a1d13fe1fb48dc8a23106e0dac2ad8a0513f60c3c16a40298f8a006c01480ed00eb1ba42878f0880e31904087406f8f8a4b0c037807500e20fec200893f14f225042ad865280e34b0c03a8a65080a101c4ed8071154101d61bb862680df4b0c066836b00dd01c60dc810e80df01bc20081df12961f6c4b3406f928a2a84206840b13b61f6c515406ba8de043a033c7711f25016e49091c30bee016c1114065819e3f22031d2a70bc501862fe850b0c3d016ea228b348083401c0868fc8807f0fac4c1403b8e961b2c3a640398216042401881af063d00d636187f3052900260a280690fe1000e03480bd0ff10006004911d000643c400084971eee123c885847d21fe21cc892847700ce197439388f90012447400190f10002125c7bb848f221611f487f8035218a21cc2499115007215cc840808d007d00e6004911d000643c400084971eee11f487f8477274900d601c90e3000211dc00190f10012447423e90ff00ce124c88a84971eee00d40f481eb2102411c93b884d0e2e48c402d4035800211dc00190f100124474247910b08fa43fc24b8f7700f619d47e38009223a000c8788001092e3ddc247910b08fa43fc439912508ee197439380348073002488e800321e2000424b8f77091e442c23e90ff10e6449403d8493222a11dc32e81ef0cea3f1c3938285218a00d6977806f056e2144868886f0d4a53741a89004800300047bb800321e200ec03e803921a2002488e800321e24dbc892869f00c2448436580630e3a00d41728714806b002488e8041222a00d40318737221612ac87f8683000643c40008f7700764f2c802406380121ac488e40618082445401c90d10012447400190f126de449434f80011eee00ec01a865d0e5e1ab434190ff0956021c8858e63025a2294409809300c648342b990808083002488e800321e24dbc892804122421cbc35840418012000c00080350b1e1344266803921a21a7c043920d0e7a397c14882e305dd00e600190f10012447432e93df00023ddc00190f10076002488e865d1c72442c01a803921fe12ac88a806f218a08ec03288ef11ee1c5c97d93731c4624dc802898b1f8d000601a8009223a000c878806121a2000488584c3222a4f7401a8001221612bc87f8009223a01848688685000643c447780810f9e01047e340018002448403090d100de4314026823b00124474342800321e21cdc79a806b1c5a3f1c87f9005025e030c28182c500f605bc96c40018012447403090d10d0a00d400190f10cba1cbc356862f11e223bc802920500ea3cac7e392f1025e030c87f84af221649f4000933d0145018600190f100c24484518813280c3002488e803500c21a0c87f84af22161cdc25991150cfe449400190f10d6223c4902827b218a011c94891290ed20ea2030c00321e2002488e865d00fe01c43938737224a442c439808100c101c603f80708103000c8788009223a19744789205089e14a44779289006a130c257911521fe0c245c2900d2252411c84081e106ca052c42b90c480ff000c8788047026501c600190f10012447432e901a806b01c400190f1006a3ddc01d807d8012447403e88f080e3000c8788009223a197496f86af21fe019e004911d0d0a016a01ac009223a019c87f8683006a434400190f104f609fc86290e300e214b4897899080e342040388009223a000c71490f080cf016c01ac0352242002488e800321e2197403390ff00d6442c34284e91f8e010480d87352259) (ReplayFast.packedGroup 6 0x3b0c3e3875b0586298a13fc1ef0fde1fb413f81ef0fde0444568423b844e0dcc1bb823b04ff4a6c57b423b83de01ac21e8439022249c45758a5f0b3208ec29289ef106e09fc3a84377844e2b021b9c37128f60f04a0d8ac086e32b8c57b836fa50e16bc09086e70dba0db63c987890045089e0f7806b0b3e089a1b5c2a901290d961078157064d021e3f2852f0782021c2f186cd0f990d7e38186d086bb01ac21b843d02ce14ea050c0ab24b6028400d42318a12487203ec60100fa08c2035c03300d62b2a1adc77b01f90d163b88ec3154901ae03589b885ab0d142cf82d4868b264c2cc8ad880d70d14035435793ce16744ee43558fda1fa454e4351951a167c4c04345a3ea5144275843721e61824a3590e885df10dc21e85e50a75095e1fb8257292e0bbc10b4341835647d419ec0dd01d2006a196c4530a124514277431f863e167c2cc8ae3070a2b6218fc99f13260e1416ac591132d0ad6577859115c509065638591158108a6a3480e5265a05ac11441c392b616444ab417d93d216444f341759526164454640ad815a08ac0b9816b057102b62a894a480d7070c56392c302ea02b40f785ef13720fdc1208157150a1fb40be82d527722b044a882b509f601ac555417d8fda0c7c0be85cd11ce226c528840114ee263218fc7ed0b9a055c46f88bd15820c5e21b843d0bca14da12bc059274e511c2284241a8da26e20bac9b902ea090405681ef0fd2095c7db8a9c84af090405681ef0bde095c4dc4241937202b40f785ef04823ca416a4241848226e20bac0ad03de26e4a3687ed0bde055c0ba8ac105ab10dc21e82d4862b1d6ca4242ef89d61142172c60107ce104c8fa946d00a208b216cc2d926390b8e5608f93155502b64dc81c301590b7e21e843b03fe17c47f542c18a361dc492f85af259502b61fb8033086e10f4a28948528361d6c16f8af315de2b8c2f286e90a6a2bdc45e88df05822a8ca29896909fe02b417189f4815b2d5c48494b701590b060198af3058251bc4b442df87ee0b9416f86371d5e286c1808aea85bf5214a2883f705be13ac8fa42e587ee506c0198309062a0b942f28ae9070a2a5a172c2e9290a1d6c21e843707ee506c1848535117a237c797803315d20bbc1724315862a3edc575431587ee0e147578a9c86132b641c28a8c85df13fc1748a9328a6256a174c38515090b964f482e38be2183216fc7690ce218d421b800d0c6210e43c7893301ae0ea48c1917f22aa1e0498a891722ce218c1af937e85b71c1c49942d98ea215d42c0919a8387070c4dc42c18fde1952143c0b103e1070ea3781c28453086c1e082b9045228d40d1828701250ae608182b883cf529c0f382b981fe006a10cc17504324cb415c427d887a10e413e42b9a8f20f0c06e8e850126006c1e085c31d5608a20f2c41d011208a20e1c1c300660b040f294850eb63edc21b843d0bda095ca2782b90bca14d445e88df05b2251c54e84ff0c190b66a42875b04ae3edca2782b9087a10dc2f28535117a237c3f78963056a183215cc2b91519095e7db9451086e2dfca3691f502ae13ac74e8ea104962b7c3f4825715c50b0696182c0849710dc21e843b0bca092a16ac5e50a6e22f494642c180660b0456542d1874e0b16133805a85832a1416282d10bda10dc21e8fb705822b7a168d44f03850b160e1944f0bda10dc21e830512ae0b062f289cd290a237c3ad93d68387070c4c641e78206528a0e1c9b90386079a15dc437087a10ec7838f031fd50ae63f78fb715bd0ad627f8ad08523011410b42878bb204c2140c095055d070e0f781c3050e14a42aa8033086e10e47548ea305023a72143c5e5086e10f415a88bb0a6a1d6ca4289b883d31fb421441c3838607a44dc4281894a172a13fc8c30ef6398212ac4752201094e21e84391cc2480c56141ef80662b2a0f4cad51e5e278a0e1c033087a10ec0ff823b0bea06440e188cb1006212c11183bd111617944e28a9728a6079654c895e806700cc56a943304a900ce12a8281086e10f43e182870be6094c0fe85e9056a22ec0f781e50b2609fc12685370a6a062c3bf815702ce1d6c01989d707ca274a0f2c5f30f8605bc4628255050207a44ee8033031609fc0f2859514d250ac4c341ef850e17cc3e1828104a617a40fe816f108a0ad441b825503d210344a681ef130e391c90c8a6928b2292a0f7c253081a0a1c2f987c3050217a40fe816f108a253415a88bb1166082c0f78255086e10f421c8593094209fc12685370116062c0cc877b02ae0ae41da81f084a70a040f782550a5207a421b89b907d62204a35949721d107be0f782810bd226e412a83eb03d251bc757895104a62b420f7c4f726b22b5427b82870f86187c2fe85eb0c42163c12a8281086e10f421c943103de0a4455383e902ae50a429b88bb11860ad42b081ff0efe275a148c9a512de07fc14841ef8f86095414081fd057609340f7840f074250a43bd818b25390aee3e18437087a10ec0fe888b049a22fc3bf853702be25f215cc255050225bc4be8167072e25e215ac43d08761f0c2f98888852306440f7424d887a10e41264287a83a2b1a140c25526762b0213fc7c30be607ba12ac255150907be21e843903dd0996038801b08b2153212ac26504aa09e62e3871284ab09944c682791ad6143430d825513c509e6286858f25d2)) (q (ReplayFast.packedGroup 6 0x2c409d400780da001c008806b03de179c07082df0776021e2f8860f11be20e41b2401180da001c28d858f002217fc08694bf01221f2c3b6811f150e1e74043411f81aa035c2c140918bfe0242086c5ff0a361f1c3e6877701230f041e3810d297a1f92008c235000e14a4036933b06e2506c55183f506022892003c1ef01c201ac2f380071d7e0b7a003c0e108724404070843721e607bc2f880e100d6179c0fe824d02de237c30884f7087610f42ea884b00da051c254800707720f7411280ef1ef2048c09f81d8801b08d418f81ee800f051c25481ef0be2038403585e703fa09340b788df0c2213dc21d843d0baa210444d884b0422083c064800707fe047c0e1400780d607bc2f385f1087610f40fe824d0baa210410880c9041e051c254847701c205bc46f861109ee212c0368555000e07bc2f880e100d6179c0fe824d02de237c308806d1cb20762003c119027207bc2f880e10022003400380ef044a08847bc8405039620bc04841d982ea0e144a341c382ae163c0f785f101c20ffc21491b7044a0e1c0eb818b01de07dc09d892c828f01ac0f785e70be210ec21e81fd049a1754420889b109621c4036855501c218d4006863703860f8c10781d928fe0ffc21491b703ae0acc1df8329028d07662aa823503de07642ce830915c5076611a8abb070a29f20e1c1ef143216745064175846a2b52036c0e11d7e0b8c15a806d03de076416a858f0be2038403585e703fa10f421d85d502de212c44d88df0c2205d41ff91b70852047c0c583870386077e05881f682eb07bc03681d903be05d416a42e380da07bc0ec81df05aa0b8c03542b580da07bc0ec81df05aa01ac15a82e387ba05d636a8174856b055c0f785f101c201ac2f381fd087a10ec10788371d7e22220efc235056a07ba0ecc06d0b1e07bc2f8823501c201ac2f381fd087a10ec99d824d0baa05bc425889b1082237c308827d15462bbc0ef83dd07fe512421491b90b2e062c08f899f070e055c55d81d912d109f63b8806b03de179ca0d928707820f5c10781570aa6153c33985d70fc61f943658084849b038475f406d83de17c4070806b0bce0b7c30788df107201b4126823d0a4a3c9c2e18996849b01b4294806b03de179c07082df0be2183c46e88c3046a18d421e86310c5210e413e8e610f062444485875d1d6901b603581ef0bce038416f83bb0be2183c46f8839041e0ef49ea818b117a237446182350c6a10f4318843906ba2b9413e8e610ef61e0c48888271216093490c899314da0e9c15d8f151e4e01b41c0424d80d607bc2f38635086e0044003843d0c5205a43af853483b317040ec424b81c210dc4408f070a8a3c9a11ac0e1087a10ec0f7806b296624942f7824b1082179c11a8157041e0ee43eb877b291e0c6412682e3076a1f0c0fe8feb0b1e222445d87bb0eb61dcc1778a56846b0c6412682e3076a07bc2f780e100d6179c21e843b29661f0c0fe8feb0b1e211434682350ab20d5a11ac24d05c61a3418e8319087a10ec0f7806b296624942f380e10f8607f42f78feb0ef62cd43eb817d080e08d218ec24d05c60ed403581ef0bce10f421d80e10f8607f42f78feb0b1e1efc35c800e85c70b8c4c64319a6760932171c43d087607bc03580e10bde179c3e181fd1fd60934171933b05a90b8e03581ef0bce07f4070843d0876092c4208e190f8617bc7f5859f0b460b8c560877514a109361268a8503de17bc070806b0bce10f421d94b311be184427b87c303fa3fac2c7824b1082225449283dd08021c8c21491b90fb21dec1c381d70e561bd44cd82e98f761efc3a487690d6a01ba126c24d03de17bc070806b0bce10f421d94b311be18441258841150a50340958950849b07bc2f780e100d6179c21e843b2966237c30884f704962104542940d0192520a125c06b03de179c0fe843d08761f0c2f785d481c34b0c17480e100d607bc2f381fd15461f0c2f78355063a2a4c94d8a8d02ea092c126877f14cd092e03581ef0bce10ec21e81fd111222ec41b84370496486429a815702be291c3ad898107e20c6218ec06b03de179c21d843d03fa222441b8351151a0c84125921902be291c18e898086a301ac0f785e724e20c9c5238157291d0c860f7806b151a0d4490c831d148d0ba607082e906410d767618398864303840f78a85082a0c8499d8e1d05a90c865428317a6762b0418b839684ff1e4478f85d70476491c383870300de4024011423b86423cc2070c1ef0fde1fb403585e7047603841b9827f15ee267c18e8a63062e48642ce883b157622fc1c9431d8b760c743478773075e01bc3c987ba84ff03840f787ed0fde0dcc568878f00d607bc2f38ec314a20c5c90c858f0b3a20ec55588bf0d824cdc1ae40e184fe07bc3f780e115d62b7c2c883171d86297a070c27f03de1fb43f7823b06ee0e440708241848207ba070cec307420c5c0708a008743038450c439995b20c5c52d439187220e5e7618a50872301ac0f785e707222b644cb9219062e20ec2ce88bf156a0e4e1ae875b1d4d0e460f783910b1e0b542cb8591155e1b044ef8a6d072620dc8e18e4702fa0bcc5168a3687271b040f7806b2952255c28480b31d5e44ec95586e91cde0f143b487430d3a1b7c011439195820c5e0f7806b2432059c41d88bf062d0dde0f7806b087a2b8c57785910dd2) (q (ReplayFast.packedGroup 6 0x230c40043a982ba3c8a01dc6c3074a1d2c3a6803b0dce01fc3dc876907524902090d2870b7e04822b8c6eb1e1115be37a814a8adb0c146d74569851e2d7a2b3cca9060232422b2c2fb187d15861fe86468abb28b4732455783260644598425984b2023218cc3190aae485417f8d068ab70bbc6d844a7894e191a2accd0705e6350a2abc3db07b233ea2a8cca105e632aa1b5c387029500d61d28267006a00e43f3836b24c914fe29f91028a9b1dfc2b2427384ce09cc9c6454994f6317a2a2ca7b1b3d150e2068ae48a834a1c090c1210dce1b7403f453d8bda37d229dc40915c914d627c85cc821b0ffc08644b587ba179c2f883ff03a2183c1a784b527a9128625084288a5f39c42e6452d8fda37e2250c3010941141e1ed83d91685140e0db860a873b17bc6e5412f873a04ba270c5211e61133e2678d150fde34d2267c7ed0fd2344a1bac26728ea0df40c5888306e913366d78301192902d61d28267016a49ea230c7ed0fde37e20ebc301186907461ee81d708c2533c41b81d1151d075e8dc83dd08c2075ca6744c598660c0462c44c38be2167c7f744bf88161f0c9cc44bd8bde336225dc5030e8d12e65df85a319a112d60e4864c86ef1fb41bb41e9880207a2230c5e712e50a3e2308119051d0dce1b98b82886b0f8421a4253882e094a254c3b7240d0d062c88ac2834306841a041ed880e07b2220c7ed08810fae1ff83ea84771e2c11d407b895201ea130c3e304c10d2e1ff834a896317bc2be44ad874a2a7a0f6c19303d912ae1ff89aa894f0ff420083ff195512961fe83ff195112861fd8af88933062446e44778b3e31da23ac5e707ba0d3a009c829002511ce2f88cc288df0bcc5e84469988a0bbc621446782be35ea232cb8f16b21bec5c844619a160bd41818d4e88bb1bec6e4444fa8423542147c3051c0a0bfc675405384b6015c0298216809b0a3c14a804d0171113637d885e887f05845d042cb89ce0b2a21ec1cd1e8d10ee90492c70b1110e65eb80f517710c7618e87b6886f2de43f68b90886b0c3c0ae932888570b6c1af8022884b372420ac7e91b950e4e1c9911e832f18040d3819687e70fcc6e1440f89f636ea1f9c59f17e90fc627f8dc887230e4466143eb88020fec65f43e787f60ff469c43e5a91e055c7e543d5811a03e21dec3fb057904e609c8814877717bc5c840fd8bce03f21dcccc5195e486461143af8bce179463343ab8bce0e862f28c76873331941cbd2191af10e4e23e9100872303d46a341ab8b0e160c0d59394805b16bc9af85af0f2600b21c2cdd31b02486463743778bde4efa128c1a70c0209421b9cdcf09fe37921b8c18306ba41221b2cb1f24322d921b1c36306ca11f47354365a1f2125c7b54363a1ce43b42458f6886bb1a045918b0d02ba2da21abc5f1108506b6535930b03590d5620088dd11ce0d8444d81e886a33a245ac4345880229da190cf99127628848be431f86322fc41c48be6863b1ae435e8022832f10740cb4319871a0e3c6bb402d8a3600b41b6831788ae152a184c46900450bbe1ec88f285c737f42ce8dea85bf167c6f842d9871e167c1a742d58c0210748e4822d0362022215dc46b09910ad649082a790f2303213ec5f1100e1f7a139c77b0faa0baa135d2c30011061601080150309095660b859f1bf5094e13383a32631093694391f704971b8403f424784e644d2122c6eb0f924d9c0c0c7690301002631b8dc500122e2a040d1df059e19e41518205083a4c7c135875501020a9c0114241810a532211ecc8b243237ea11ac4ff0755047e1228247023d089e9368751255607ba110c3f7290a4aac0478769011a1e34a64421583364bac00941ef8f0e0232019c51f006502567f3809483b31d5c0a9852683871fbc6f9417d8de21b8c0114175a5c640da0b7c3e1042104ae0d287910b19047e08f812a828f17c466a400985fe348a003c0070011000e00380028027001c0094139800e1fc2095c0070c71048e00388e8823f001c3fe411d800e1fda087c5050b8a50ea086c38d1cd903f6270811d02564ed2070cecb24d10246a36816b23ea52dc0f280dd012501b620687c303fe470c4908363110d01ae15183f2806705c47d6400d87963a32003c23515aa01b4560800d044e26340038ec9006500360068a84806701b400680e103de024407e877b00d600cc546810d152501ae07081ef14da0434538403380d60f7407e877b00da00cc07081ef242a0e2411e810d1d86295a086c59104a503f63a8800681233b3c003406d8176001a019c033131a225441c806b03de02448dc815700da226444880e10bce2adc70c83270479024603680331132224400680e103de01ac1058981156e2a4c10a851b0b5e0d12036c03311322244003901d001a03840f7806b05aa28bc56c8a93044e265a019c8991122225441c800701c201ac0f78033203a01b41208a2e80db001c80e806b15b2486411e4033912a20e42e1827c800f001c4f1400d862e001c019800d03de0e1499d817c8067003420a8603045a038421c825501f9003611a800d000e1a344fa400d81c201ac0f785e703fa10f421d800d02ea00cc125810f0bd63faa019c175001a01b40ba800d01c201ac0f785e703fa00cc21e843908763fac15d8f271e2a12941c285ca80db001c4f181ef0bda038421c82d9158d003699d800c8023) (ReplayFast.packedGroup 6 0x17bca5283f90792069c11585e710ca11d40ab858f02aa0ae40f947378c4a1c3e6e1870f1a561cce1798d608e1f37c46d4865b94f646f417744bf820631da21dcd7314f63652081c1730e1e1a3431292191072237c44a883712420f842f2865b295608ac0818733087612fa399d4a507f2069c11594ab0c4a0bbc2148559070e17bc4638a3b0ef6163c29181f90573029415c465b8c4a486441c88df068222542f281b50c1e163c32d83d50e4f0bbc69e82f31a011c3e34681730e1d1c7e7618c548a93152438dc68d18c915262a48c3a8e1f30ec632854985e6312226ac4d50a9231bc386c301191d1c2e7618b668e13164470e80088e0f1dec382c3a728e90f560d283d486b70d6c400443b834e16ec21d8a608cb701d46a38d0b05ee372225fc39d0c4a07f46a3865b294a0fe46e5845d097e1f6232dcdcb1a8e07f432d84bf924a342c25f82f71b49196e1ce865b1c4a37ca381cb5b28951bc62b286968ddb195c624452b924214aa373ca7b1b8919ae2f38c768a8b168c2cb8bf88a5715146e244d58b6230f2254cb5109fe2d2a224c4a91691092627c8c70846f0bfc1808b3c82470ffc1ed85f10c1e0d3c091802f805e2372091c3db0be2183c1aa83011b5d00a63858029299104764908b350f8601a40ff806d032a1df414e80fb103e135408e81230baa1124124852b0cd508562f380fd07fe085411b806c800744e40018e328adb15b458e419983320d2a372d1730abe45da1a4c5f1097905ce56b81a302e50a8e15183488dbf509445394e3257e4f5212ac65504a91b766178b3f291a328236cc4f90c211b5e42288390d9a3192154c2a90202136406d80c68dab142493541478bda051a369c6130e211af630385150d7914f68f488de8583378427c8df2836b17bc29e40af89ee02bc1b941b1840a0b02062c7af069901f6083841d1e2e06d40d8807d018a1ada21ec1c908791b462078b768d9b0f8c2f3820e8d8b0d045178c768d7b0dcc88146b7855247b235acdf90d6713fc5c8443988722c2a353ccc9198a1a9c665428790723bdc14346b1a8ca37ba357c2a7181d1ab666c86fb19ad1aae1798c988d53179c2f28c288d4f179422641af835e2e3a352ccd70d4713e4666469f8d3e0bec1798c9e8d3f332417b8c9687370e6c59b469b8316055c1c381de819701a40654139827253e210ac5f123860d848db8225141e21940ca869a81970f8ca3f80cb041e00f410a469b807a000a006c40d00191a5e6188301189d1a2e2f28d588d0b0e445aa46838abe0002314c603040a18a2055c5c9015647f2340d49f19e519fe37d8d8e8cfb4b340c28ee88cf7364412f8d8e8cf313fc6c74295909e0a5233acf3329e50a061408ee1123d18963128ec31af20ecc7618625086635e227dcb6709f6360a338c8df068119b65bc86679b920c0c685466589f236ea331d01f0f4119865d5949f17a1197e63b949f1a4119762c88dc28cb721e453d8da48cb31644a4f465790f231f232ac5990b22304a329c2f319f119363748f088c8f17bc63f45358b3a14d2321c5a30a69159617985648c830bcc69344718a1e11c231cc4ff18f918d62af91008c4b18dc2898ec305e633ca2d8cc4114f630d2289cec31a6d0db67618d8e85571e846f741e78b462bb20b9c1070c4902361338417074a1e443cd938d28ea052c6ed808d020204140a886bf0036029c14a416b816206940f8816b02e6079a152c70b0e9509b628990c0839f0db4422419f8b624b5209ec19f25b9045e1e18914815340fc81581cf1e8d027e054809f0035039e31b82aa813b0fd4a1782a50a1e039c37991e3028204f404e811680b7001c982400da386003402d8e3304da03bc06291ed003500a601486a305d50aae03a82aa86bf1ba43e387691d5e0f04955835f010a3c14011463387863a4214bc4d116b60a5a1b6c3df10ea51743fd406f8dba1b9c037836d09c118c676391c1067109ee374850f255609ec3e342bf8da60afa317c4bf12490f5605891d0835716bc28d8aa481f316c428d83170bfe03e41ea87990eda06aa316c5090b823912155d2c30556371a160c601058118ae15988868c531d44936878724ea188c76d42ab9bee0c046924127820e099c3f3938d024e0aac8f946279a321ee2312c19d018a04da311d2ab2836170c3b8928707860f0492a86e1010a008c3f086930f6d09361d392ab049906ae7c981aa862f1ddc18b421582b60852120c41f2556090404783c30bc202345d980228bc31da492a42418c861c3c120405387ee5154029425184a208aa014c35f00521782146c0b10d865302096c0b1074604b212cc173042d00361e7800c84a70e9c3c8939301624e34133925b051a094c0a5810104b2006a06bc58901ae1f3209bc0b1026d183604d94368c130e8c932423b9e3e1e4492383a70bae1c3c386823b00461dbc33687c6847308dc11c88868be706645f545cf8fd62fd2237c5cf08de2ff22e7c2fb05ee2f122d4cc0f17d61dfc60445a78bfa504a2c5c41704ce0e9403f93188313062441b4587a6ee53ca2c1c77f1ca516061c48ba28aff0c041828afe86eb0e941ba429385262f5a2becba517ee059c5ef457989a21a5c26442938df6303a041c083052515d61d98e0c87530e2c1d48e18807f199c01f454d8b3217bc203877f0a9a173c453454d94f6064c2a64573906e)))) (q (q (ReplayFast.packedGroup 6 0x2263738da080af0e9c9c98417027a006a028c111012100b62f184d904c9005e028801700ae03042e182050c02069c28d8585261200b426b857680930f7c3e18401273e07a200bc0512536014410c868d009202242f68057002e2dc46d7812519fd0126346808918be005e0d2805700a2181c2e183a7002e01242b440898d1a01443b880888127526c107408980ae15a402880a50b860d4c2aa80cd015a01442aa83530b860294066841d012e179c2f68057033a024c04486b7239203242eb80af0a9e152c0ab84eb24be0f5ca4d8212812f015c04b868d0ad1025e20e8e1d015501260f2816d03e9005e2e18017002a05dc22c80a3012e1454024923a815701443b880510b860d4c2aa80a50156033606681e502da147c2a740cd883a067415780890a9e175c8e440ab80a202942e180ab015b07940b681f281570144052841d00ae1c7c2e18ec3033a024c04486b723920edc05785d70a962d6c22984e7217643641c4832f18c6165c8d040a582ee11647b14091a4da3954365928680af015c98e88d501fe024c05284210c063bb402883b7012d015e028812d00a2170c02b862504524cec3b8929b0142024405587451ab602b46db82fb1b4102b60da830f015a37646878c691bae0f7c0fe888e815b06d41ec83891ca237d2055c51b04a102460288057022a18941148091015602b42f38c5e815b17b46d88da70b2e131c6d740ab8156174c2f3856518de06e43178c36815717b405580ad1a2a344c6848597098d02b605680c38b2e36ea056c29b07be372c22e8f2107dd02ae20185ed07b20e24179834f0b2e0bec68e409180a2015c69c805100ae08a404885e70d2e311a048c05100ae18941148d470122196c67640a18ee2170c059862d08a614242bc86ef02910246a4083890122165c6248a0f0cb603241968d56812352041ef85ed069d015e4fb8ad70552175c0d1819d04c901460288f2f00a2015c048868d1f6e15a202bc05701421a346e140a180ae014405080ad0d1a3712050c05700a202840558d9f07d21a22055c5190b221794a36868d02ae372c53d8925117a0c5429c405780a202ac6908057015a1ccc05080570c4a0bcca408d671a7629ec3bf830f0712249c180887f1aca0da412e8a6081570144055805719ce3b0c02982fb2896349a055c05101560bcc02b80ad1ab502ae17985190b22179405080570c4a51b4a4281570eb614e4460887b067234e2050c3a702d5015e4fb8ad7020e17640d1819d019a04c412c801a80a3015c08180510bda40740604051814202ac028868d1a1901460818057014202ac0aa84210c060424067949f0b1e370c1da822d23923f2406180ed00a201240fd4109814202ac084415587622dea055c0ab014208aa084c68d18cd02ae11380568143015c80e80570842180c08180a1021203042f6834111ba237c4618839243202ac0aa41098d1a3194050c0a100ae040c21180090bda16441a088df1072042490c949f0c4a3b0c516812b860a33e2084c103084600241a088e71136028402b81090c4a0bbc17c8ecf18890426081842300120d04473889b02120bbc02b812b18bd04260508ec305fe30ca050c0570842180c0818ec317160d0446e88df118620e40508365015708b40c5835a8143040c5c5834111be20e4055862524320282055c10317160d04473889b11be20e402b8ec3015648645a18301145a2db2055cb1b05de08ec58e40578156015c1d88dc28157015c05582ff1a4102ae02b81031711015e08185e500ae02ac08485ef032e486441c88df06822734308859d09ee03045ab86d116f20fc437486c10e99065e08481971d862d5c6bc41979d862d9c6c585ef1d86164434041559d8600245b2865919e104260848b571b95042676181091072237c1a080c18d1a0022055c05703fa1794081842307ba02ac312921902ce20dc41d8839124221dc44a88df05de0d0400481a702aa1f0c2f7840110ca1c8c51d8611126a0e1c3bd86870b1e1cac973851711121b240cb841906fe0c3444380c105ae1bf44808903054222d415887850e9e0cea0cbcb7105fe0be4670415582aa0be46af415588462d82055c057020602ac0d28155073e486441b89210e0e1c8a0aac4231d86042441c88df0682140c00440ab884617940aa8009050e17bc200839f2432059c41b883910ca248446f83870e4624d451d86110ef61bd42c7859d09ee148c174819723aa1154055439f9d861c2c1acc2ff19e50ae620087c307ba07f446e88df11ce248441c889b0e46084456d83590c550a1e7618109107222542ad8ec31b210556761834111ba237c49088392432042453d8b6305fe33ba084d21916de28fc67d405780ae1c6a050cb1705e62c6202bc0570846040c9fc8b2080af194463c85e50ca206d4081841d0e12183c473889b11ba24840aa94a70212069492d80a1074607940f881f900ae12b20aacec30b62055470e81b998de29ec62e417998b629ec629415598aa0bbc17f8b1c82070ec40aa81031b8606e41af8d5905f605ce1798d2c82ab040c0aa868d0372189490c8839112a05e476488df06821c9c6e24155820606e42a4410382e6189425f85e707c205548e781a50bd6040c1cf83d50b1e183c14388de820705cc0818dc3045735641798d2082ab040c0b984bf0d1a1cdc6e186251be205541c48da882ab) (ReplayFast.packedGroup 6 0x225446f82ef0c2213dc761803b04fe33fa01dc03b1a0d00a67618cf2802302c400882f3019604b4014827b0a1e3b0c01d8d3a825b0bcc081c3dd05de085444940cb80520d7c6f8402987ba179c38e83ff0be204640e28ec3243220dc41c91c3112a237c17991b7044a0bbc308834109ee01b401480cb04fe34e2065c03b0ab100a6014828d1b6100460588ec31b120bcc09b85910b3a143c1ee85e70e3a17c408c81c50a2600a409680cb0c22040c41b821101920042081c3dd2386085408140cb8f860f742f383ff0be207fc46e88df0572470c11c8839236e032c112412d9d8604b46c3413787ba179c1ff85f108ea4f5430783870316237c41c820f02ae077a099c389033102fe01d846880db248403481ff0f861f643eb8687017e221c07d806d062620c205fc29d053e0e52058cc3b074231dc2f880b10c22183c38f871d07fe04640e28ec30682167428088b711fe4adc05f889305e60bbc1af81330206212449487d90fae1a1c9ad410387fe17c48db816b044902fe2f880b10c1e167438e81190c22140445b882b06821c7c1ed83ff038a3b0c8e191b7044a01a405f829b01f60d7c63f40fb83fe1f0c03688870622066a05fc0690e3a046428088b711fe20741ed81c502d603ec08180bf00da1bfa081c92128c6040c1af8c508207143c081813398ea04b6a2580b316b604ca058c71f0a1e0ffc2f88ec311ba239c1af892111360bbc058812d027604dc3ec41038d860a92060c0a3011203040818149029634841ee85e70be23b0c90c859d106e20e48e18921112a237c8db94cf05de18440c5838709ee05dc68e80b1028d05de2f8861105f61caca3181770482339a0bbcd070c1233b20a5c089014603040a4810302960c046f7414b87ba48642c88837107222541798301299e0bbc1c3814b048235043cf8d6882d701a428088b702ab2074415931a829735740a58e891b5d052e17180b51b7105267618cf306020db20a3c6c7052d04f61ee85e711ba237c47391c31072226c8db820f0d36533a081c3dd0bce0ffc2f8847527aa183c1c3818b11be20e4487820e8183030461d40d783161e3c49992ab28f64d541e080d681bf3124066c2fb18f903061808c7c8157237447391c3113646dc177818b0155028e04480a306be033400b86a9012e040c6698401002e12f4287921902ce20dc4328921070e1c8c3ec877b0dea0ba2051c017014603fc00b80c1012e037c6698591026b51f466a40df99a6486441b88391242326444a82ef097a0c0466f82731979028e00b80c10146037a07fc69f0acd037e00b86ab1949028e00b809704821aa425e860f11be20e490c8cd2812f005c613402991a20f14014408981120ebc2c78017198617c430788df1072028c04b80ae81473194044c0890b1e028c06f835f07fe17c409a85e708ea4ea430793d50712237c03488392372503490c816302b202f407f8a15027103fe18082f31b6608ec6b240df8112028c00b86a901be309c64c858f027a237c47388391136486417782f31976409465340df802e1aa42c780df01fe04f630785bb028d03fe46f88e71072226c90c82ef1976326c1798253194d037e00b8c29185a037c1a08535185616e461240df802e306c473889b05de0bcc610823b1839028e2c780cd08e20ffc2f88ec301be179c9d4860f27aa237c0348839237250340a2803d017a028c4fe813881470bcc05140cd802e03067618cb08147090428940898b1e005c04483af230e183c46f8839014602be7618d78811303fc04484f70b1e02bc06085f1019a163c04484f701fe02bc06083a107fe17c41ec8ec3069e0e24058813b025a509409bc6f528961b0c25d412d80763182060c0171d861aa406081031476110446f83891072486401d8cba820709ec2a840c187b2005c60d8c2f0bde10041a782f3071230741468c20815f163c00b80af0be203042f3810281830ffc2f88ec318ae30cc62d85e5139a0f6c1aa85b7069e030446e40af9d86307c3548c93196e28ec20082f3057202bca1240ff8112163c08c80171d8603fc09683af230e183c46e88df238620e41c280ad0f8607fc2068c6507c24864a47816f0472374401e8159089a000a096c4f70b1e04b42f88137019b179c30788df1072033209bc58f026b0e84098c3ff0be20f649ea834f03160e24055412d8b1e005c3548109025a1004176942508821a7c3bd86f50e560e1c1c48ca9029632f2096ccdf09f21724668410998360c0461640ff9d86022427b8d790b1e005c06f85e701fe17c4081c60f11be20e44d7940c81ff3b0c65a83011925037e76184c4819b26bc0b7408988e20222060c513070e3a2462940af8a2632b437a9486815b308c90c8cc48113022488640ab8de218240eb8dae8147319404bd2191b850246064816e8113181c00b85bb0c0a163c761808901220e9c09b80e3026a137c06f80ab03e102462e688dd11be248441c8091012e135463c4097a4321c3a048c5cd11ba248476185131b1610ec2f2867a8113181c00b85bb0c0a163c76182a9026e0324071813509be02ac044809100ad022600b8ec3076e173446e88df11ce470c4908839113607c40c580971b1608f405180888157061c1039382812f24848e180171d86025c051852b0709028e17791b70999025e761843b02f21794a068d7881231e94955824b0f8d)) (q (ReplayFast.packedGroup 6 0xbfc1808b268053001c04b80290a1e17c407783ff044a470c449827b18763b0c17980be805317c400380ef07fe089442489292386224c76184c507b20bbc378802900760c041298c348077094c6d740298de2317c008870d18810046a3186f50319001e003835f0021001e0088017000e00a42398c650bce330c5bc8d0b1b965274a4684f7081e20dc49094630dea1b0437487428053005c00380290076326407e8b4a807700a400880071d8600ec07e8b9116ce03f40968b71074e00f494d8b88807b03f490c883703120d4201dc2ff002e001c59b402998760bfc0038b208023001c008803b1a16005c239802880773194008c011000e00f401d801719320e6c59b82f3293a32942f68134807b2c8417c82411891004600b8007002211cc6328d0b005337240928b788023001c008803b0bce07f400b8ec3073632c425e861111be239c41c889b0dba46e4a068049005100ee07e8b8f01fa0c045a5401196420bfc61d400780224a6c0038dc9000e342c01e803b000e0044044862301420f8c2f385f10cca184446f88390d9a08440ab80c900b60c9c6e2405b8be2199430888dd015602c201ec0a50076001c08c8089007a02f46e4403d8be2179c30788df10723b0c5038cf119c605bca478409007a538c9ea80f700b502f60088623023200ec044809b000e372a04dc5f10bce183c226809a8157170c3b880ab074e02342a994390a3a031c22b83cf07960ab403f80230d321ef2052c0071b92001c68580a5011200ec00380110c460b4c2f8811901421dc406580c30179032e2f38f190cca055c30888c90d9902f62f385f11bb236f404d86d88163165c6e08edf1b39029605286230021026e46e91c32272237c41c85e707c61b34a3f80d101350296008800700760294044409b828a026a055c5c32a0102962f385f10c1e237c41c88dd05a604647618d79014a0f840b7948f02c6056404d8d14814b179c15485f10c1e237c41c88dd0d9a055c046409ba38607fc001c7c3081a08e4001408d9242470c2e18771064e02942a7851f0036026c0468d9f0dce391c6ec408d874e06a40fb4089800e319202bc017198500ee00b8cc3000f02346938011000e00ec02b808d18fa188c2c780b1017a02ac04484530a12036c26c84ee815702c405540bd85e635a2055c2f30a26356c6b781ad02063502046c057060201a2016c0b30a12114c264851b0bfe3f2c044846b02da0824016406985f6339a02bc0ab011a00ec00380110c460284058836d0b1e179c15482d31d861dc40528df9020601a416080571b6d02c605085971bc902ae63e808d8076001c00880ab0119015e02b877b06ed02ae16982a90c46163c1808ec3015634a46798d23020602240d68cfe8157165c0508d16811b0c0461d40898166114c2848fcb099211ac03840698a360c9c18b807104b6183201dc01701fe001c00880171d8600ec65a8c2d00d233742f380f919be028419381ad02ae261465e40698b2e02c2009c6f50ef60daa003c011000e022400980fb0022001c044801307fe17c430793d511be02340c5883907b204c41a791b9070e055c2e181de802714a400985e700d202ac2e685e7019501a629480130bce1c7a009c5f1038a4ea4255860f00d2237c41c8301002604c48dc940d05f6058c0ac80bd13f204e2044c01701fe001e0088089000e035c07dc5e718f9035e00385e70e3e02ac2e680cb81420922003c5f10a52183c003808d0262170c09b408d9d8631642e1813c800f17c430788e71136237c41c83ff27aa062c9d481c50602004c09882ef237250340b180bd29f2205400386091405004e0348ec3098a27f48dc940d007a05140b480bd00250226008808d002e0224058c0a1199d022600b808901421a8a051c0c90b8208c2046c017011213e466b4089802e02242f3810881131734473889b11be00ec41c80171d8632d464f8c2d05de07f48dc940d197a01240468cde80770c04014c017193100460088dc30146004401d8089075e16742c880290be204640e28ec30a1e09ec6bc83e1243220dc41c88df0c2224848e1871d0162102411182251a161404034829b06be22dc6e5882b01f502c63748d450d820d7c6a881b30e85028e0088dc3002200ec04485f1075e028a044c0171d8633141dc883911be11cc4e6859d198202cc360870304d900ee01d80110112005c6e180b10b2231946618dc91d8603062f88d79243220dc8e189211b8a351c20488790446035c6e540b1875e330c6e185f10147183c46f88391d860e6201dc0110076370a036d1c3124209c489c403b838a046400883af0076005c6328cc3014617c42c882d31d8635fc68983df243220dc8e182411bbe1034719806d2271028e2f882d302323b0c0518925108a237c3088d791502342c1ef9219106e21041208dcb1c6644e4a31818b0df21bdc3928721023a18246cf40a390720e5a01dc01101463b0c1d78017198617c430788df107200a46bd816f05a6523c0ac8a8911ba470c08c8d0d01a200ea051c011075e3b0c00b8cc30be2183c46f883911ba470c01482d3023248646788a430d9a51fc0ad81650077000c120838480533194008c0890232071405180c10e3a02c40088029007634841ee83ff0be2486441b88390312470c10a88df236e08941a0830700d20554435403b9a42179c2f892191072) (q (ReplayFast.packedGroup 6 0xf847ee8637106e20f441d884101ee13dc6648d1310d222fc6d2829b1d9e377c95587c30816221c0448dd10ee24a1c370801b00fe16fc48e831c81130f840fe815d0a32022429b85d50eb60cac22384d30f8e0afc2774101820a01d42308100820b04043f7807528de041492383a70f223b0c8fb81090eb604746f78d8f023f164417841058c4604043f7807528de041408e80f38c6e3b0c07f8daf01e6363a08ec7ef18f904163128751263a1b6c3bd818b0de204740b98d64820304143f48dcb28de047c92383a70f223b0c8fb81090eb6319432e8100823f01d407d811f0c46330c7618d9f1b864e8c6bc411f8aaa4c740ce8628823b15cc90c41098c4e1f1a082c0751b91040e2be80f908cd04066e18519058635e207dd46f18c903e60ae816118cd03de0c983a881e74e8c11540e38de6482a06dc05301963b0c5f040d985524ee40728269052103460298ba68197032c301820500ea155412080bb1caa49b432584d7297a253c29340cba8de4b0c192805301a22ffc5d680d90b1e165c32a80cb1809036603a8053145e237c4738839113648641778c1317e24bf45e982f3024e2f6a068c3250aaa014c068858f0b2e03646e68bf301971dc406540d98cb601d402980db020e038c5f580d901e30c045e440e380a6049c5f740db80ea014c60680d785f62f5a068c05317ea10041ec87c300ea014c0688ba703fa179c5178441284a237c44886f5107218fca47829906520efa068c0d1145e237415a8bd681a32eac17d8ba081970cb42298e3f01c64fbc2a540c98a12078a060c0eb018216642f6860f11ce226c0758543068a308a063c34518c9030e1c78028818331bc2258c2e817f014c5fa40bd80a62f5a059c6e924cd02c6a0d81832092059c60340aba6762eea052c2f31791028e0298bb880b7016c46f40a18652102c3e18810812f1fa4226408da83e113a044c5e91df501c631e858a80d31e242704043896e0b9a01fc043007d014e31b8006807b0f842f28167005b17c429e860e800f4b0c00340298bde00f200bc2750dbd001e0038fb700e2005c120828e802f00a468580071f6e01c400b8029230e001c0168dc9289e13fc30885e51b8500b60148dc911ba470c0448071005200b400380171d86181c27f808d0012372c71980f101e60e442dd81a111ba248459a877b0b12518c37b8687238644e446f8875289e014c0348dc31af22a046cf83df061e06541b0877d023e0cd419b90bb0a6614c428a84a3227902360388089005223748e18e471b9623748e18e330052005c6cf80690721022600b8029198501c6014802d16f101a620682d0805300a4a278006805300a400380691f6e0c146934069805200b40038017165601c45a98fb700d101c65a685e50be201c43088fb7095101c61ff85f11d86141c46e88e706aa470c490889b168a089449a94cf070e0b741628b40805301c417f802880e3001c7db802d00d309042b44029800e513c0168b89000e00b47db8ec300a600a42f283010ad22e6c09183b70b3a2e1c3638e7480af1acc5cd403d88020d3a01dc3c3043900a600b8029005b51bc003401b8cca3722008c6ad1949001e02b8017000e00b494a93771d86061c96c8011003602bc5bc8d0b1b86033c960402d805a4a6c01d8011002e11cc016801b000e03bc761827b06be00f4112884500b720e41cb8dc280af4a6c016403d881a10246a8402d805a001c00b803d0482044a016c0111b9200f401d801b0022001c761805709ee1994059805b1b86114c2e084c909a200b46ea405b9af2486441c82410b92237ca6a80c080af00f4311803b0036179c00380ef06ae004400b84730c22237c41c8409007a3b0c6bc92190482352201ec0110cda00446e4803b0036179c008800701de3b0c6bc803d0cca342c6e58e33108a1b5c41c815702ce51fc0518dc2807b00ec008801708e6006c2f3800701de3b0c1ab8611081a102446e88df1aa220e40808105070a01c4046403b8022015a00dcc65002300f4008803b0be2001c07783ff044a470c449928b070e211441c91b902ae237407e801b1d862d0c90c82ef169a2d140cf805b089100f601d8017003600442f385f1000e03bc1ff82252386224c9458845107246e4a0683dd2752163c9da81fd1d86266415982b7070e03240ab84f726ee01a419487fb007a4dec74b40698c2a13ea01dc0170076326202dc31b001100ee00d801700530bfc59b401b8022001c01485f101de0ffc11288450bce470c4498849276a13dc00d803b0c9a006c0348d2680930bec289403b8bce20e4a0680c907fe0f7494591b903fa3b0c18082f30566266415b851324320ca41df87c3007a1ba46b286231add006e2f880ef07fe089442288392372055c2f393a90b1e470c449928b070e4ef49da81010076179c41c940d019246e40ab84f71d8633cc90c8d212476116400d851f2a0100ee1ff85f101de08948e18893108a20e4424827b007500f627a8b5b1d9900ee2f3940d07fe0f741598301251646e40fe836d06520efc3e182411bf100a600b8c990052005c1798ca4805309ec00b8c99002e0c0466b4011800e03bc7618029012e17c41ff8225238621244498929007600f458b8c3307b20bbc61a93f900225134620403d87b60bfc17994cf16362c641c48b1d00225134594403b80762c5c1828c3e8077) (ReplayFast.packedGroup 6 0x2f8412f84f9124a300441c83e48293179c002853b00a605a499d8bf481a300140298ec30bce03440a48d8902ca363a0a4c5e7000a0f84292815d005a20dc2cf89210d6103461538be1180e3c4490c40bf801a02fc00280530092052425a933b1b9502fe761814b009200146f88d910b3e00f2006c00d1d8602fc94d800500a62e9c20485f125860eac63b8c55027a319205fc0bf001a056c06880051d86012432b8c551256226c253933b18c9056e0688137875631f40b28c7681a3001406840bf8162003604f815b028e056c09b809f1d8602fc0b5816d02e600cc00680051b1e360c43c85a309f252e2006c09f000a039410b8171155a01241ec84a705f6228c4498daf074a00320b9c2fb1be505b60028ec30896064433f8e8e817f0014a2980bf02da05cc019845d003636eca3185a3297105cea298dc482db02fc002945303221174747415b826e056c04f413d87b204f20adcfb702b605ac00285f105f61264155416b800a014c0b4c2fb1819056ea29815b017d05962cf809682b7370c22e8dc90bca167c4ec40bf800a514c05f41478a1e03943748961042e3a0422284f0826f3edc04f94531d8601240a38137015e052c6c8809f000a01242538899112205546fc80330c86379a019c0e50a1200ca0aac0491be904de04f8ec3009204dc0a58d91000a17c402484a7113222443d08df08297001402981498092303a0a3c049026e364400280530092112c6074137a8a602be0248dca813f027c65292c3026e027c05780d71d86102c0a3863719860bfc64c4147800a52c458a8afd165e4b0c15e8b32828b1aac6614137825a027e09b929b013d04f600282d8826f001496180af026e18dc76180070306412409e8513028a312c07e8d48828b059c21f413d800a3b0c003818320920be409dc10318c904e602485e70bca321a09bc0af000a18dc761800706e102be7db809f813e335c31b80af013e04dc1818c90826f0bf4057412d80923362057c04928b6027c59e8b2d000a2cfc7128929112218dc0038b2b15fa08dc3d08b3326762ce204fc09f1aba02bc04f8305025a04d699d8d46825b02bc096809f0d16001427f840d06ae0c140028637000e144c2f88391087235642cf8fef281e34e2096c09f01bf01246af409f815e1f7c424892901be001476a812d013e518c17c933b08b904b605787df109224a400280df275a09f409680d7026a04dc0338372826f4cec004413580921664357412d800a1f7c42489291daa470c46e85f101ae0aac02486ae81bf037c0248df881bf0bf405740b1809231fa057cb59171e18dc17b8b4a80930d7c024408587fe0014792404984823b0c05780851b1e021402440af810a15d4057408586be09040588085000a179c06f82bd096a0ff41f38ecf1949037e04280b1000a03ac06f8575203a371206fc0850162149441b91c3000a03ac0428575198637144aa879f1b3d02c6120812d01be02c206bc00500a502c62ba812d18c902161af812d000a014c09a8325048202145d38c0928f60f040584085800a014c0968575174e0214002805301ad04ce2f683d9000a04cc5d180fd160904d62ba811e825b51bc09641318bca00141a085190b220b1a096cfb70aea0884037411f800a02fa08ec005107e001a084c8390ce1038e6f084530602038c6914105820a2e5417f8d2c820b0c141808b4c820315fc58882ff17a100ce36a84d90065027e2f28dee811f00140038bae808b00140038bc5293e2e92019cfcb0b5a114c019809f05760112046cec31605001600287e90fde4b0c0478dca800b02343f68005011e4b0c212408d800a023c6fc4005800a1ba489d92ab0301001631b808f000a02343f6941e811b4b0c6a3808d0fda4b0c68582f500090236002808f2586023207fd48d243234ba07dc83902dd03de1d3807f0f7d0016002808f258610da047c2410aea0d7c002806f8c6e15a2028c07703750016961806f00ea118403787ef00ea3b0c6c7800528f60f04a0d879f00de1fbc03a87cb0eb601446f78e411b5d01be03780ae811337040338dd280df01d42128325000a1e7c80e947b0782506c04487cb0eb651bc1d7808f0206523c41d887700de2edc21a8cb8811f2e946118c5d0986319a044c00528f60f043c789330b76023c34983b70f7d0016002807503860222079d1d7291d02ee44a88390a4a31fa037cbf51b3e130c6e1406985b651ec1e483c100d201bc9b2842a81133714002d2c3000a02243f78414811301d4002852d1b910016120800480a301443f780fa800b4b0c002405180ea51bc63e400581121fbc3f48dcb28de040404487ef18ca3b0c0028d4717ea35e42f38fdd19850016a37810101121fbc63280750aaa1d443c6926d0fde3b0c3038051265e00140c181030f8e1e943d190690e5a419a044c10100ea51bc04487ed01be02146b7863705e6133a042cec3010a3b3c6c784a50bce02ec5ec92a1195102ee2f3863701fe3f7460640859d8603cc05d80850bce2f646a080f70a25021697e86530aaa06f4a0d83c107861784943877125fa179c2f692ab0dc2021401187e10d3a1a4c7be87b70b7e04147ee846e820b2ef43528a4081e703cc312875124da1e34082811f0eb64cbc3e341058bce30446d980f78b3203da044c1011d8601d4a3785ed17fa35fc6368d4f0b3214940fe85e71482))))) (q (q (q (ReplayFast.packedGroup 6 0x5546d885af006603943cb93472616045c10d413d800a0044052838f07b217c41a5818b021a112c024826b1b62182c006413780921ad2096c005014a00441c783d9299e224c49085f1025a231c3bd83ff113222443d093b101de0434006938d1b5104b600280110be202941c783d9299e226444887a10696062c086844b009200346da860b1bf5031e43a811c814b0294063411d9f964cac7c940c79f6e031a074c1b104d5031e06386370ccd00ee13583f70a36193a01cc41704ce00e46ed80e902f600ea085d3150701037e1fb8049002216642aa82030c0e47d4a36925f09d2138c1f886050a7d0376789810b036e181c1fb879728ea4c5444b93470a46524c290833d042e48fc27984ef0dde1b841848514819b1bbc370807f0b19031ea378b788187099c36f40bd87ee2ab4a48925f0dc201fc01c40a58822003204ac41706e900467db811d012a0034008811900d6040204acfb701290286a13800c812b0fdc08e800d012a505c5fe4095800a08d40084039874a00e404a947480bf2edc76f8be8802351bc0084057800a01d4029858f0b2e015c1968c0280af0014029858f0b2e0cb41808bc680230474585400d802210bc006401180220284312805700be0d1444a88390a4a029400285ef113222443d08c4b1126248494d86ec814b3edc05240af87b2030a052d46f00dd028600880bc80bf00446a3405781be004696180108057001430785cd0bce18e2008c0110142189401580572536017a02bcfb7005700440508625025a00ac0668c648057003431280110bde001401580a100ae1e840578119018e166405240c78c4a00442f780050056028402b87a1015e173427f83f125fa1902057cdef05f6370a02bc8dd11ce248444d8879068a3722015d2c3005601d402b405f800a17bc02f87a1081602bc6e182bd18ed02be00285ef00be1e84335405f91be239c41c889b0a4a031a02bc0570142004431280052962102c5bc82bd1641015e7db802b815e00ac99d8049022a02840e280110bde18941928005030604dc292815d1072410c46f86fb055500ae00680af0092045405081c50022102c3128325000a0b94a2983e9154e48045c5805708ca30e496480dd0b3214a449a833d0502444c494805f1ee6241c44890ef0b9a373c01540af8142004431280af025a195c49581359136031a098c06718c504b620580050bce149415e883708ba24e2057d46f00920284008840b0c4a001423289351256226c1a28b78814b02bc13540a1a586047c06b80a105f64a6c60640a1823e035c09680a50bce001400885ef0c4a028430884f705f604c44928839243215c460841318ae20a9a096c12d174d02860fe83d90816237446f88e71072226ca4780a10851025e0028096825b0034218811d17ea3edc0b44011a586004205dc2df0b99015e20983e924022a9c61c867c8023015c94d8010815f0fdc0d8405780ae0124057809f860a37e2008c0bb0022071431283250306012404f816102ba321a084c049000a03ac6378305191d02ee7db80ba81a3058409840bb80ae004431280491be2167c6fc8049000a13fc2e688e7113615846e5405780ae4cec0028011017607143128325030603440ae904881a302c405dc0570862003202bc049002218940028057015e02ec2b04057a8de0344024800d17020fdc02b81b11715015e00286250022158444c88910092235c94d805681a301240088625000a034408485251072225446f85611ba60e743d04109827201240088625190e31bc1fe864702790346a378049002218941dd804917022e5c1fe80a38bca04f2008c04901ae00440518bff25fa0bcc5e940bf864e305a051d33b0023012400880d7175a18941928c130306059c04fc005209102760248005172e2ca404bc1092431016e99d8bfe8023012408e8c0e801b01240028053001a016c2898cab176217bc0088c1d0a4a20e444a88df094e1e84651933b194d0046006804900b632ac2f78005013e014c5d8851328a6328c1ec84a7071e226472888910f42329c0a380490021016e04b800d1d86016c99d8caf05f64a6c65a405b80b6028c0068049000a4b0c66184a7112a0d0c613405b801a3b0c65880970146016c2f7800d000a027c024809d28a6330a04ec3d9071e39440a38010812f028c02d800d013e3b0c05f86a901a204b4659859f012e32d4961809d028904b620585ef000a149415e883911be1e849618cc481a31aa420585ef183e30a409e92c3184502fe051805b001a027c76180bf196617942cf80971f6e32d205fd453081617bc002804919a617942cf813d1f6e1a9a051c00d000a028a02dc12d001b00342898005017e016c2f383e1096a0574016859f026a356202dc05b001a312202dc09f001a016c05f80d10a2617c4002804928a605240ad803302ca0f64253838f113239444488147009200143a085a30b9a13e46ae4165a8a6351a0add4530a2600140248d4b028e0f641c787451ca1052628980050896351a068c68b189210346ac85f128a6144c09e8d46817f003405ec0050179016e06f800d801a02fc068929b001a02fc76181492586001425a85f11b86016c3d04149800a014c6038be103124862068cec301a2052400284b502b64cec6bc415b800a12d429288371242519499d8dc88293052400285e700a63b0c6048c0d054e) (ReplayFast.packedGroup 6 0x17bc8e18094802f00a4006804900ea049c00b8085801e309a00bc00500b6003c2258c648027503c042805b005e17bc014800f001a004c5398c690802021a009c00f00b600bc2f78013006a0f6400b8c76802700bc00786a90026308a043c00f1902028c6344085a81e001402d802f001e1b14035c13511cd016e0028053008900be01983e10bce0014014800d009200bc292815d107200b446f860f010a29cc66c402f80b600a4019802f001a00141f085e700a6012460b8a73010e2efa02dc029006600bc002800d0546014c024807501d630645e9830100b500be002800d0bce014c024802f00d6149441c88df0c1e02145398348810b01240da406b800a014c0248c13182e00f45398bbe808b003c5d34039801e317a018c00f014a07a2015c031052900a6014933b005600e42f7800f000a035c03585e70c1e237c473883911361494042949f0c6e01141778bc2810b2c1c1778b0480d700a494d8039005200ac06b806b0c6e025c04280090ee216bc7c986bc810b00144828084812f003c2b68c5c810b17bc00780051746196c022406b801e0014a588afb015e2c7a015c029267601ac01c85ef0052003c00280970056179c30788df107214940428045060a4a6c33040858bce17bc002860f11be20e4a47816f0a4a22441f081fd0f862bfc583840108820ca415983be805700a494d803900d6021404b800f0bde00d401588e711360d1417f8b9e812f4bf40144085801e52c40098b1e80d7001400383f500521dc492f83a70b8600ee9b386e300fe24743de86bb02f900e6014933b006600ec06b85e70092001431b803900d60bfc5e983bd1a0d01ae2f38049000a2c4c1de8b74807700cc06b92c30092001431b803900760024a55806b01fa0212035c049000a2c4c25a8b3e8077012400285ed01d62c4ca4f8bd28067003c0584029801e001401985ef0076035c31b809d012e0f64052806b005102961c78580812f003c01980d7030617bc04e80970142001400780f92091025e007800d284e2e9201dc0330bde003c0028637012e00ea04ec63701ae003c00285e70c1e237c41c8525291e48641ae949f179500ee007803b281e0eba01dc03b0066503c2f780050c1e237c41c800f001a0024a5580ad081a030a01dc033007618dc00780050bde025e009806b8bca197ca58401388020f64006800505da00a400994248077001406b803b01d6025ca078bf68077503c01ac00f18c900ce0078049000a04e401d83d9006a035c31b831f00d600cc41c889505de04345f8406b801e01240028c6107f6191c1a740358076108c00781390092001401a8637001252ac03580331072237c30785f128b6021617f8ca080d7012459482ff188100d601d8423001e04e40068049000a027406b802f175a030401a8108805f012400280eb005d00ee31b80a10073003c024800518de2e0468a949f00920e72019c63701ae003c09c80490a4a03fc589402f812e304a008c2450019003ea378fb7005e003c1fb80e9002201ac0198ec3000a15346b8802f001e02f4006402f805e029417f80331d8620fc679402f801e00cc0088ec3005e16642cf826b05ca35ea017c0111d8600cc007800d014a00bc2f781c5000a02ec46e892100720fa4172883f154e30e413592cd0a9a00ec181812f1ae900ee0978cee80733b0c0198d78805f01246cd883f0071003e7db800e802f103400680050bca167c3d0802f069d003e0528011001e005c0198ec307ee47d433c8cb1010a1dc4135925f0b5e146c2ed4017801e005c01d933b01bd005e00780331d864cec5b2400f80663b0c007883f002e00cc0088ec3001a00146c48cb10bca167c0918cf2802f01245b783051b35003e0358005002217bc76180331b121e840088ec3006623748e18d79001e32c400b859f1b11005e01980111d860034002840d12aa36246b885e5002d02ee01980111d8600143d085cd09fe364a052c0330e1501ae0198ec3009200345b78d9b00d600e61818cfa80673edc00680bb01b200e405d83f703620fdc0528011019a0d1444c8891017600e428d800500660e6c8fa85cd0ee2163c3244039800a029413580cd0bda00441a288931242231c3bd89050176003406880dd007236ba06ec30500722dc2068c005014a09ac00880cd068a226444888d700660e6a066c0a50176012497e80cd17360bfc69a40cd860a0c045a940bba8de001400880bb0bde02941a2889911221e8431b81048177033400880a500660344006863707b2012476181c5000a037409b80e51132224405d40e5800a3b1408640d18092337c1828b3e819b02941ec8011071e0714024800504d609542f680e50bca05843d080d1069e2384473875b106a226c1fd81dd03160044006806b08a20334086cec30092001418c8b7481cb01246fe8305172d00ce0028011014a0e3c1ec94cf11260034096813d028a039401985af09624c2c08d40e5800a029400883d90be204342258dab002205140728005014a0e3c1ec94cf112624842f8813d118e1dec72886f507fe04b400693b101de3f9c1a5818b048e0a420a2c005014a00441c783d9299e224c49085f1027a231c3bd8e510dea04b444c889107fe4ec4077834b03160434225800d04d649fc5b881e70ee23e4c6d3413d825a001400880a5071e0f642f8834b031604342258049027a)) (q (ReplayFast.packedGroup 6 0xc0028013004e00a45b48d93024a18dc67a4029800600142cf80d70c6e2f9404681251781009e009801b0c6e179c00280070bde183c46f883900061a045a18ebd16d1006e06b800317c1005e0018d788027003c0018c54800f01246c880038142000c00680050026001c01380530546005c200827b003600a42f382bd00d600b4193815710ca0e2403e8bee805b179c0028401057a0f6402987c300fa2f445f78c11061e0bbc1c4816704c203ca014c0030026001c013801700360014029800f006a2e9c3b885a300663e4c638401b801a001413d82a300a6003c2cc85910cb62e8c5f687710089005e0068005004e014c00380130bde000c00780170bce0f8413d8029007a1dc401683271f26055c00d8092805b00140298545019236f2014c00500a6166406d805e804f001c0098003000a00b420080d7005e18dc00480270bce0af401d836f0201009e0098007005a035c00783d90bde00140528e510dea009c3748e8a804f00b400980070006035c1ec803111262484391877b1132224400285ef001e00bc00486370c0e163c01487710a360c9c7c9854b154a0164983858902fe496403d80270a2a0dcc07686111e6e52c2017c0d7001e003400285990cb604cc5828bb505fe0c145e1808117dd00b600380130bde000c002802d0bce035c01c877100ae18dc004836f1f2600bc2d18d091b7e04945bb4057800a16645f48b07080e1dfc94d83f1114100b600780d7002f2e942cc8016800f004c0068005000e179c01680530546016c20082bd04f601f460640458bce001420082bd00a6036c04785e7000a100415e806d008a015a03ec5e7000a100415e80f080d7179c0028401057a014c604405b801a001401680070bce004c2f78003007a09ec3b8811f01d614942d1883911be184402d8f930035016e05a8dbc808b20dc048403d800a014c1f9402d800e179c00980030b1e001406b802d08020af401d803d0a82040201ec013000e035c01692fd0077179c0028401057a003c0c186370076059c824403b961a0bfc5e5402d81ae001c0068417002617bc001858f001e00e43b88637007600243cb851b005a0c9a01dc5990b2e00bc0908bf28073003c002818302064122017c005160e2f140928bfc800f004c001800f001a00140038053005e00d413d8771002e2e9c2d183451126021c01c8a731f26309201cc00f191231cc28480e2802f005c6344035801e11dc02d402f8006166402d4007801a105c001858f001e001c06b80090f2e00a428d83270ee200b67c9854b154a01649a3817f26160532014c00f08ee011200bcba50b3e168c0988c66800f000c0078599174e000c2c8858f001e001400383a718ee0fd43b8803b24bd004e001800d0092001400b80530546004c01785e707c200a401a85250b3e168c41c802d112a0e3c15e82ef07d609ec2508d06806b00bc2f38049000a2ffc5f88c1705de225441c948f2432055c1938c12805f003c024800518c231bc9f58bad061e0bbc1c483d90b32168c44a8c8b018e31d2009c005001a0a8c00980290296167c2d1802d03a200bc5398154805f0014029800d009202d425c402d8092374c6e080671bb100a600280530092166403a8bff17a60c0460c40178006012400b802907c200b42928637107222540728dca805b012406b8bff162618dc17f8bd28053003c024800518c231bc18783d905de0e2444a887501ae4fac5d685990b46322c08e8c74802f000c02480050026005c0e280eb0b3e168c00494ab005212e40338cda8053012400284b50111005e02480170052035c60b94ab177d00a600b8003009217b42c88597181e000c00985e70b1e00340248005000e0e9c1228029034a04dc30888df1072523c0ab81f725fa02dc6f4402980924bf466d40178006004c06b8049000a2ffc07e8b128027003c02480d727d62eb42cc85a31916019c63a4003802e179c01685ef000a183c46f88392432149446e83e103fa1f0c00180130052014c006802f006a101c1879425110e1bd414c863f015500d699d8bec805f005c2f3802d0bde001430788df1072523c0ab92190a4a239c44d88dd1242004c0148053005e29ec1778bf7064e2fe2017c00d000a0a8c0298be917860c0413d8bee802f00b4001801300520034a1380170bde1f0c002800f001a00bc2e98039080e0c3c2a6838b0066021420e810700fa3c5c0c5803507b20d14728836711261bd412e8e57110d00d61d7851b08b21dc42d7854a8067003c63c402f802e00142f7800f00d6183a016c0050052003402480330bce00b4292883911be183c2f589f7069100b60148003000a014c0068049177e032c2218c16800700a408c802f006a17c40ff800d05a600142f383e1005a183c0b1815911ba237c00180fa806b0034a138013005e016c01a83451126003c8e1895518bd00be00985f1000a014c02480330bce0f8401e802d0c1e055c0ae88dd17e2304c8e18e47017d004e002800d05a600a408c802f0bde004c0fe85e707c2183c46e88df107205bca47816302b2000c29282a304f6503c0028053001a02540658a7317f22f341808c14812b2edc047c08f06022ef2001d1c30005005e0028053001e00345ce80cb08862ea2009c013267600a4006800f002e02545398c78812b016c017800f006a0d144498c27010f2484391877b001a) (q (ReplayFast.packedGroup 6 0x3abc1e183c1078a4d241d2802300fe09ba009c7690f8d002e361800b0dd21d32008c7af0f8d002e38e800b0007142c001400b8a1609fca07913b0ed21dbc3ad873d28a24a1c347873f005a02cc75783c307820f1c1d2800b0f4a0df41bf8943254e1b3c2f1856b0c0a06942e5400b8f7e1e5c0048027003600bc0188016800b1dc42de80c28007000c00680052586024c17f8637015d001601992c31f6e44ec005875b1d86001400b8011005e390400d400b876e1b0c92b40038066000c961802d00260254761802d038a3edc2ae80530f8601ac05280ad07f60e34047830f001600a41b7809d00fa00e2014c02d014a02b41c681c500120b340c9877f005241ca005c02d011e07142ae8053014a0e34024800903261dfc014800b20e50126187802d05aa0dbc055809d05e600e606691be805300043d3913a80274b0c00180331f6e004c02482f9007200a405140399d86091406a402987f61bac1fa8039048600a4122806680730c3c1fd86eb07ea0b3c164803900cd012637583f51d86028404b807b011a0c3c040805f080600a412182c900730a642e89029086900a6187838b07c2209490980ba80273b0c0198029007201241878013012e021403d8a2d07be07f4067815d01b2015a009cec305fe004a024c08d05fe024201cc0a105fe021a006c02d0019000e961802d00060042005c1c5041605740ba4003806601a47db8003048a3b0c005801305fe015c046807b1d8e05741ef80cf259d004e0098090801710140ff80530112023c01c806b0f863b1c187815d039d000e7618fb700d201d41b780dd038a060c0c7821f000640ac78d86c31fca01242fb8ec701c2002c422877b0b1e20e43db809b0eb603d431880a480eb063c20281c5043e00240de894d108e21fc06d8fe927b64dd40bf902b01ba07b40ae807481bb023428982f9011d036e02481ed0a2603d4047404980a603d40244069831e071410f81111d863edc0348183037a40ac001801a8147091405140d9880e02ec3e18761041902c66c7815d0161035e8b4917308fe3e0a06ac51305f2023204dc51300ce486404d40d18dde050a066d0290111032e25993a4818f031c190893b15a503261998d8e815302a406481c703aa41e2064cf6f03963d62063c321018e124423c8f94818f3e342429180808b099c20b9139008a38ca058cd8f02c2321203ec389061e2012030c5c70f810116077818b0e0a0dec1e180d50251004e61d80610026011464f807d01621dc4061d2870c421394a6940b19876004c0308045193e01f40ae8325038a060c696903f243216542d088371a6234748e180b11a0a3b1ca208d348163070469a913903164d1c05484af0c3501f61f0858f0b6616f46988d2d03224e8c2468d05071e503c68940459876011413b858f0b6616f464e8c9b05e21d6c89d4045808a16f413b404598760c940e281831a42057428885e9243220dc41d91c3118620d445f807d01860704063903f0b66032405885f503221464022856281630c9496183a51a1e0e3c05840c99a3e39e468d40c78a22168468b407da43220dc8e185e9031e49a41d485eb00f9030e0e28cfd0b4240fc2d981bd1fa23402030c0130bfa018403ec58f0c39018661d80c3018e01f4217815d038a01841c780c9206d01860308d12819317f430f85b30f660e9498a87c7078213743ac407d818e030c61d815d00fa4b0c042838f206e1ecc89d40c781860c940e281830b7a004a061cc3b02ba0c940e2903f0306169c61d815d207e01f419281c52536060a05dc15d23f602ea060c2331eb2074c81540bfa4361b4a05ec191032632f205dc30f02ba4c4205ac4c1009e116a058c1c504164bd2001c003190502be0018bce815b000c5b940ab80062d72052c00316f9028e0018d3e8143000c6d1409d80062e4a04dc0031ac5025e0018cc6812b000c59d409380062fea048c00319ed023e0018b6a811b000c6be408980062d3a043c0031a0502160018d1080fb000c699407b800631aa03ac003191901ae0018b2480cf000c626405f8006353202dc0031815015e0018ddc80a7000c5cc4049800635b2022c53708fe076a01dc03b007b107c9f1403b83de51c201cc00316fa2dcc1c48b6a806b09e40164033800637da018c59305e100be0018c7a805b000c07340259efa00940004029800633a2013c0031bc5006e0018d8c802f000c6f6401380063492008c0031b59003e0018a98800f001c0018a99001b000c5c64007a8d650c2002cdc700073b0c00880752586001c2f7801b0022003400b8107083a004c00280530006003c0138d7f07ba00a46c98771005a365c0d58f16805b000c013800d000a004400b801b000e01242a681271ae9009e00680110546009c00183011af100a60028662804f000c679401b802e001400880530006003406d844317c5005e0018cb10006363c00d80170006009c2cf933b1b11009e0038027000a004c00881190006026c679402780220a8c00640178006006c6588013000a000c25a8d78802302840018011005a0d6400b40118022009c99d8013004e000c01480d7006200b401785ef000a0bfc0928d7e806301245f385a30b32361c0338d988053004c0138003000a00a42f7802d293e00be97e812b19e100b60018b668053179c024800516de366c27f852f25fa33ea013c0070bde) (ReplayFast.packedGroup 6 0x7a05ac0ed00ce02d206cc0ed024902d6a2391cd0f8d014602880f1129203b403393af021208140de83c707a20d1c73e8e671d2a21b474d40838206002473e86831d490146103820501da019c9d7810901e202d400e805103764fcc04140b5878e0f341e8895306fd028e084806701da02d204ecf4d013a3d4a046c08d212a03647af408d81d6023c0509092807f028c04690a72062425485d90a90e9e14cc01f408d811a01fc81640a3a13a40bc046c0b101460d72043d0392076021c7a34075a0ca1cd4830403d807a01d467281c703a6023c8474075807a03a467281c91ec202347ae403d807a01d482c808f20c101ce2f1891300e61ee203ac03d027a01d482b40a7814e04aa06dc12f01b602ac03a909481d703ac7ad4095812a04e407c808f1f4502568d39199012a3e7207cc08d027103a67c18f81011a3e12062d0d500fe435a019c13b01620c0401940bb818a0d72021c10d00b2151c27384db0086178c31e80bb029e042c29340e18fd603569618bf4817701640a788ed282902d6910846d0c7602ea059d22108da008432240a7814e023404e904e814f416403f9052807b03847a84039807a1c42013c02d0206042405a812500b61ea400087b501aa009c07c81230282442486c87d31db9009e081802d021202d409a8039014e03a40598027026100e6081802d021202d402d80f9027e00e20a0cdc9020600b408480b50282049406a805b0f6a0b82092c103005a04d405380b3024a116a0a0c02d0206111c03f80d500b6109c3da90d6827f040c0168109016a1ce406a41258206049427686770f8d04f604a808d1ea104e68ce80751f2d02969c2802480f7410481d80852071006e052801b015601ec875403d824200f49aa41379ee2443c04990f8826b019c07f4133a0a601d47a64131a232441c04690fa825704ac830412f9ebe3d6c04e8f60825b0074940401b814a443c00d90ec8123024403d809521ed04ae82b808520a1018610491e0801b018400640b381660032094cacd00190126024800c80af015c0064005800a0032093c1eb001904966c2800c807700ec006403d807a0032091d359001904861f6800c823f0704006411d845e003208dcbdd001904667c3800c822f51040064111a8560032087c5f90019043630b800c821716d400641098b660032083c5fb001904162fe800c8207143400641018a0a003207fc621001903f630f800c81f7187400640f38c320032078c5c7001900ae606802b01e6509c31b80f117e903e60069359017d03d63498d190c261c5205fc693017d03ce00682930e3a045428691090e72449a077c0ef01e63e6c04e8fa081e702ac05091a481df464c7c78075231103b62e2800c810302047b790f7010e43aa074d3f3014f029c07440eb80fe3d72074c0550281039e216935081cb41dc83d808520e90206040801b0126439a071cf69013a3dc2070cf53011a3d3a06fd03d208201d47a340dd81be0374050809d1f09037e8b48f83015645d206ecf7f00ea45b206dd0a501424262062c7b501890366043909c805b1c4c01640d79ef243cc0439100806700cc61d40919ede02447b540a59ee202947b740d5a1e6443403f910080b7016c06a90ed00fe43e206ac09d011a439a066d0d721aa021486e406ba4f21ee202dd0f521d20214882402b8fa2007e607801f00b609042fd89bf00d201ac0e0802b0be62ee2015c43900d207040de876a803f303c02d84210c063bb411688d500d20704087944124da06fc3ac801f1ad64f8c43e815302a2135c3d6802a818f06f401240c38dc21f1a029c05302022c1c1818bc4814b02947b440819ed602047b440c1812e445a05dc01508b502d69d289eb027d02be88690f3013a01fc057911e816716f42e29446815f530c88040ad815a43e4887808121d902b60568091014a439a056d0f7010a43aa00dc495003502ae24b801a814b124c00d40a389fa006a050c49100350276247801a8137126c00d40998b36006a04bc59300350256245801a8127122400d4091890e006a047c48500350236241801a8113120400d408788fe006a042c47d0035020623d801a80ff11e400d407d88be006a03dc49f003501d624e801a80e3192c03840738af60762035d433001101a6a0e800c80bf003403587b51fea0a247f887af200601a47fb801b0b664e147fc84791ff601cc02382830e023fcc38c805e80e701ac3d48001200e003480083ed0fa60a0c175823f0e5235ba035c0691fee006c7fe847b092a3fe485f8f4280d3006c337806905120a0c18580b51fe23fcc7fc80670d2201cc7fe84811ff613942738fff1f56093c4268717261a098c80082d3001a29bc30e406980363d0c0348ffd09123fe4035800d0b5611b2035c66f08c6116a034c7af26461ed403390031fca3fd49d7800d03a60cc41a685c717c1019e2de800c80bf006c4398ff900e611ec04c8ffd0f520002012c025067d015e2de8617276d014e0808bfc809301dc76c929f037500e65709108806300c400d400f80360e4c879400d801e0032019c15d02be33d2018c0d729163dfc2429166805f0d8c00d40298996031c00dd2c3003636ea013c7310e5e447a00dc01b23ca009c00d8d1705f60a8c6a940278602006e6f2800b8c9a000e38e800b0005005e119843d0181004e08b810a80171ba4009800b2556)))) (q (q (ReplayFast.packedGroup 6 0x44005802b050a00bc0168568805f00540148018805b1394165402b802a00a4000801280374a1c22d4015803601a4014800108da4884350863b002a1edc3b8845a803701a40148001274a006a014c3b700d200441d283b30f56000400494c3018e0414013c00101f5008ea61810f01e5007e00f8019051610ca00fc01f005a18dc029401f805a04b400c82830516007c1c0863300b9007e0168009013200641418289037a007c84f9097210e422c03f807d008e19a4851802310b648bc7bd92ef215a13a47da4023805a383c10082d314fd007e016801f00110086000802d0012006401184e5004e00840278059003a02a2013c02d0012303407d8107181e03840608c06804700040168009003203ec22c84e509ce041c0108c0d0c6e303ca2880d5174e2c2c5e487eb00c9008604c802d221e445c88880910e5a335c05c819100ee41e200fc191032632e405e83050aad006600080ac802f0784002400d800a0edc00081f8800b005c00281051f9d001605b8001003201a49d28035000e005c00580fb020e0edc761800503ea012c00681870506496c94a8b0f05d5006601a83b1000201a49d280250011005e01a8069000200641d181f50762002405b801f070600341d8800900320e8c000801f023e04441418016803300041d88009076e006400fc0a50f7d006605b8001076e07d408b838300f2046400b800d815a4e9c00640178016045408980b707621a5402f823f035e1a141828b588027024409b4011800200b2007c00f00223f4c0498f3a8023026c0448f38801f3f647ea808f1e79000e07f80018016000c00787b30f6a03b403380010f8e014400880130ce64a4c06f4013801e1ecca4291df1d86220407880670065004600787b3290a01448ef8ec31102000400187b501da042407880670022004c0658033014d004e00980330139004e04580a1006604ca008c001001e1ecca42805123be3b0c44080030f6a03c40338127002200cc03a40118022003c3d9948500a23b0c00187ad0f6a03b408480670162029c8188919002602f2008c00f021203c42d2400181e2007c01581092586002400787ad00021dfc1d28bea8007003c3d987c700ce0424076810d0006003c910801508da18ec22d80b30f6a137401885e28007040c00787b501da03c40018011005e25240214011801e03b40788067075a016a001c00f0f5a000408187b30f6a04240088017075a0ecc1428009012a000c010855f21f240ec87e80192171008683d902b20fe41c400cc7350191005e00787b30f6a03b401784e50f8d0046081800f0f6a03b408480f100ce00440178017021a0b340de845b040a018a00bc3a5001d004600780ed02120e9401b400f81da042407880110046040c0108017005e003c03b803726060064024867504ce0132007c06701e203b40148023020600840088017005e039c0074017804604240768011004200c401384df00524b0c0818009000603c403389190196387c91089eb0d4210b41c08001002e015400f8c0d0b9e0102018cead1d3e02140558ea50196381a013c02100460434076810900ce178c03980270166003e76180290042008c0018011258603b40788067019a003c03d813b014600f2014d46b0045009e011810d0bc60084084806700d5008696180230042040c001806e80431ea4013810901da008ca6187af021a040c00880f100420c8c03880291f9e00c406b80f101da008c08180270006008408681090f5e1ea4191807100523f3c01894c3258600440338ec300a252140438017007a04ea018c2830b0e0baa014c1bd023a06fa010c7a9004e0424076802329861ebc96180f1004200a426e87c68043042407680232986000c0818011258603c403385dd0bbe4a9c29380570032008405c8017003e30342e780d68053043408185e300c208141e6820707a6020c8ee90150375009e34987a90f5e008c00187c7018600e40684023a58603c40118bf5021203c4011801101da02bc005803c8047042401380f10046049c0de402380521ea43d786bf0d76008c20d85d701f9008e01487af0186008a013c10901da00a4a6187a900224b0c01380090062036406286e480630044014803101da03c401386c30f521afc01d80bf00ce3b0c02d828307020a2496181090012530c3d7808d007e07240c980b50176415c2af9062817701fc6d8905b20be1f4c82e408d817600a201dc03b01ea048202dc18526a1009e01480ed2586009a018c10901da00a4a61801100b600c404681cd039233947a7807f1e99016e01487af00a100a600880ed00b600a470f80db01ba03b4084801100b603c400f87d10052246435080ef070216a202dc01101da0424065805a81bb03740e680e31ed902f605e8db7031e3372035c057029e517c03540d9a122423c03f908c81771ebca4240b5816a157c8b381c9209d02d68b781c920a9028e0e480e480e70434084806700e5009e361802680a303c40338ec3290a060a01ec01f0fd63032008c03d09ca004402840958c6a420a028c03d021a0144084806709b6178c05a80190a4e517c3a987b880c718f426d8062807b049c01e4055803e1dfc582403d80ce03b412b800b01e24b0c06c80a301da019c9d78109016a01540278059003a4ddc79b8b8f16f200f405d903b1e8e023c81e403d81da03c404a803d0fd6) (ReplayFast.packedGroup 4 0x88c0c5800c801f0044007810f00123b7c6cf80171b860044001800718ca0e9c7618d790026486200bc00f0022043c0048edf1b3e093400140158016372400780150022043c00480030016005c17f8ec31a4e363c8ef92190eb620dc03682f0802f0044003800b18f90056008810f0012003c76f8003001636bc0058016801f00440878003000e002c004800f18fa37247618d8f0b0636bc00a9219002f09346f740158022000c007800b021e00246e48ec31b1e160c6d783a7002720dc8e18044801f1fac00792870032370a007c0110006001c3f58c650026342c06780010bae00646e187710a9e152c00b801b002a139401184eb001d006e3b88ea700050066008810f0006001c3f58c650026342c7618d79001228fc9d188371b3e470c1d38044802700447618d79021e000c0038c650002002406992fd23be4d9c81086e31b861d6c17893a3012e367c35c80f6800b062c00281f88007000408781050006002c08080130032007c04040198006043c08281010016004c01084e500321e8c3e340198022000c272810f020a04040058013004219bc0008009004a007400d401380260004087837929861efa00ac7c10027000407f8001002a00a400980010052005401583b707660064094800b0041006608d801129e6013c00c402b8766)) (q (ReplayFast.packedGroup 2 0xc040008c3b1da22c72000c0110026224c0078b790006002c5c787eb081a00042f58adb070e003459a892910920014111400d8022003c5bc800b171e1fac009889315b60e1c08780091dbe1dec00688491252518c2b78b70801b000c20685eb0019004e001840d0bd6004a007c015060a003a009d1c3001b) (q (ReplayFast.packedGroup 1 0xc14082800b19ae000631b80110002002c2b440018022041c0008b91020e0004005809f1b950006008810f0006001c0058009001e2de45c787eb1dbe) (ReplayFast.packedGroup 0 0x4e4b0c0088001020a2cdc00081051986)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33594 : (runProg 6 (evenMask 217) (s33594,get4 s33594 0) p33594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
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
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h39 h80 h84 h102 h103 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s33594 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3328,(R (R Z7078 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4319,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1557 29),(R (R Z5013 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2421 109),Z5958,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z127 65),Z3581,(R (R Z7305 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u84 Z1024 84),(R (R Z4521 u39 39) u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1823,Z5172,Z1823,Z1823⟩,⟨(R u49 Z2577 49),Z6238,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z329,Z3820,(R (R (R Z7460 u16 16) u80 80) u128 128),Z329⟩,⟨(R u24 Z1216 24),Z4737,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R (R Z2053 u38 38) u39 39),Z5448,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R Z2812 u39 39),Z6562,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z507,Z4079,Z7735,Z507⟩,⟨Z1410,Z4858,Z1410,Z1410⟩,⟨Z2235,Z5607,Z2235,Z2235⟩,⟨(R Z3020 u60 60),Z6830,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3385,Z7130,(R u65 Z25 65)⟩,⟨(R Z746 u16 16),Z4356,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1595 93),Z5061,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R Z2487 u80 80) u110 110) u128 128),(R Z6026 u128 128),(R (R (R Z2487 u80 80) u110 110) u128 128),(R (R (R Z2487 u80 80) u110 110) u128 128)⟩⟩,⟨⟨(R u84 Z175 84),Z3633,(R Z7369 u128 128),(R u84 Z175 84)⟩,⟨Z1065,Z4550,Z1065,Z1065⟩,⟨Z1840,Z5221,Z1840,Z1840⟩,⟨(R u113 Z2615 113),(R (R Z6311 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3880,(R (R Z7481 u16 16) u80 80),(R u24 Z359 24)⟩,⟨(R u93 Z1293 93),(R (R Z4760 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),(R (R Z5481 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2843,Z6637,Z2843,Z2843⟩⟩,⟨⟨Z542,Z4120,Z7800,Z542⟩,⟨(R u124 Z1446 124),Z4907,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2257,Z5657,Z2257,Z2257⟩,⟨Z3051,Z6872,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3458,(R (R Z7196 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4424,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5101,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2510 113),Z6094,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3715,(R (R Z7406 u16 16) u80 80),(R u1 Z213 1)⟩,⟨Z1128,(R (R Z4623 u39 39) u103 103),Z1128,Z1128⟩,⟨Z1860,Z5258,Z1860,Z1860⟩,⟨(R u124 Z2671 124),Z6350,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4002,(R Z7530 u128 128),(R (R Z405 u80 80) u88 88)⟩,⟨Z1349,Z4799,Z1349,Z1349⟩,⟨Z2170,Z5528,Z2170,Z2170⟩,⟨Z2878,(R Z6730 u128 128),Z2878,Z2878⟩⟩,⟨⟨Z563,Z4166,Z563,Z563⟩,⟨(R u93 Z1484 93),Z4953,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2283,Z5716,Z2283,Z2283⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z6939 u16 16) u80 80),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3505,Z7266,(R u1 Z89 1)⟩,⟨(R Z958 u20 20),Z4456,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1786 u39 39),Z5137,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2528 49),Z6162,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z285,Z3760,(R (R Z7441 u16 16) u80 80),Z285⟩,⟨Z1190,Z4660,Z1190,Z1190⟩,⟨(R u102 Z1956 102),Z5419,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u126 (R u102 Z2768 102) 126),Z6434,(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨Z475,Z4034,Z7614,Z475⟩,⟨Z1370,Z4825,Z1370,Z1370⟩,⟨Z2210,Z5566,Z2210,Z2210⟩,⟨(R (R Z2969 u60 60) u62 62),Z6773,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z593,(R (R Z4222 u39 39) u103 103),Z593,Z593⟩,⟨(R u29 Z1506 29),(R (R Z4983 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),(R (R Z5762 u39 39) u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7030 u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3351,Z7082,(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4326,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1567 29),(R (R Z5030 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2452,Z5974,Z2452,Z2452⟩⟩,⟨⟨Z139,Z3591,Z7314,Z139⟩,⟨(R u84 Z1031 84),Z4525,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1827,Z5179,Z1827,Z1827⟩,⟨(R u49 Z2587 49),Z6262,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z340,Z3830,(R (R Z7464 u16 16) u80 80),Z340⟩,⟨(R u24 (R Z1226 u20 20) 24),Z4741,(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,⟨(R u102 Z2069 102),Z5454,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z2820,Z6570,Z2820,Z2820⟩⟩,⟨⟨Z511,Z4084,Z7746,Z511⟩,⟨Z1414,(R (R Z4876 u39 39) u103 103),Z1414,Z1414⟩,⟨Z2239,(R (R Z5625 u39 39) u103 103),Z2239,Z2239⟩,⟨(R u124 Z3028 124),Z6839,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3417,(R Z7157 u128 128),(R u65 Z29 65)⟩,⟨(R Z771 u80 80),Z4374,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1629 u16 16),Z5066,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2493 49),Z6038,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z180,Z3644,Z7375,Z180⟩,⟨(R u93 Z1082 93),(R (R Z4558 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,Z5231,Z1848,Z1848⟩,⟨(R Z2649 u60 60),(R (R Z6321 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z366,Z3885,(R (R Z7486 u16 16) u80 80),Z366⟩,⟨Z1310,Z4767,Z1310,Z1310⟩,⟨Z2136,(R (R Z5487 u39 39) u103 103),Z2136,Z2136⟩,⟨(R u24 Z2849 24),Z6658,(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨Z546,Z4134,(R Z7816 u128 128),Z546⟩,⟨(R u84 Z1450 84),Z4915,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2268 u60 60),(R (R Z5680 u39 39) u103 103),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3086 124),(R Z6882 u128 128),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3465,(R (R (R Z7201 u16 16) u80 80) u128 128),(R u65 Z62 65)⟩,⟨Z902,Z4430,Z902,Z902⟩,⟨Z1732,(R (R Z5107 u39 39) u103 103),Z1732,Z1732⟩,⟨(R u113 Z2514 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z3722,(R (R Z7412 u16 16) u80 80),Z247⟩,⟨(R Z1143 u88 88),(R (R Z4628 u39 39) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1866,Z5264,Z1866,Z1866⟩,⟨(R u49 Z2693 49),Z6374,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z429,Z4008,Z7546,Z429⟩,⟨Z1355,Z4803,Z1355,Z1355⟩,⟨Z2182,Z5535,Z2182,Z2182⟩,⟨(R (R Z2890 u88 88) u128 128),Z6750,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z568,Z4176,Z568,Z568⟩,⟨(R u93 Z1489 93),(R (R Z4958 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 Z2288 124),(R (R Z5728 u39 39) u103 103),(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R (R Z6945 u16 16) u80 80) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3531,Z7273,(R u1 Z99 1)⟩,⟨(R u84 Z968 84),Z4475,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1799,Z5142,Z1799,Z1799⟩,⟨(R u49 Z2532 49),(R (R Z6175 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3767,(R (R Z7445 u16 16) u80 80),(R u102 Z291 102)⟩,⟨(R Z1196 u88 88),Z4675,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u102 Z1966 102),Z5426,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u126 (R u102 Z2774 102) 126),Z6494,(R u126 (R u102 Z2774 102) 126),(R u126 (R u102 Z2774 102) 126)⟩⟩,⟨⟨Z483,Z4047,Z7689,Z483⟩,⟨Z1382,Z4831,Z1382,Z1382⟩,⟨Z2217,Z5573,Z2217,Z2217⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R Z6783 u16 16) u80 80),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z600,Z4231,Z600,Z600⟩,⟨(R u93 Z1529 93),Z4991,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2336 45),Z5773,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3272,(R (R Z7053 u16 16) u80 80),Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3357,Z7088,(R u1 Z16 1)⟩,⟨(R Z695 u16 16),(R (R Z4338 u39 39) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1581 93),Z5038,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2459 u16 16),Z5994,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z163,Z3613,Z7345,Z163⟩,⟨(R (R u84 Z1038 84) u88 88),Z4530,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1831,Z5208,Z1831,Z1831⟩,⟨(R u49 Z2591 49),Z6282,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3852,(R (R Z7469 u16 16) u80 80),(R Z349 u103 103)⟩,⟨(R u29 Z1260 29),Z4747,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2073,Z5459,Z2073,Z2073⟩,⟨(R Z2834 u103 103),Z6594,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z519,Z4094,(R Z7753 u128 128),Z519⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z4882 u39 39) u103 103),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2243,(R (R Z5631 u39 39) u103 103),Z2243,Z2243⟩,⟨(R u124 Z3032 124),(R Z6847 u128 128),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3430,Z7180,(R u65 Z34 65)⟩,⟨Z776,Z4383,Z776,Z776⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5088,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2497 49),Z6058,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3651,(R Z7382 u128 128),(R u84 Z184 84)⟩,⟨(R u24 Z1096 24),Z4564,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1852,(R (R Z5239 u39 39) u103 103),Z1852,Z1852⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z6334 u16 16) u80 80),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z383,Z3980,Z7494,Z383⟩,⟨Z1323,Z4772,Z1323,Z1323⟩,⟨Z2152,Z5495,Z2152,Z2152⟩,⟨(R u24 Z2855 24),(R Z6698 u128 128),(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨Z551,Z4146,Z7828,Z551⟩,⟨(R u84 Z1456 84),Z4923,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2272,(R (R Z5686 u39 39) u103 103),Z2272,Z2272⟩,⟨(R u124 Z3093 124),(R Z6900 u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3491,Z7249,(R u65 Z66 65)⟩,⟨(R Z907 u20 20),(R (R Z4439 u39 39) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1737 u38 38),Z5114,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2518 113),Z6126,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z264,Z3733,(R (R Z7421 u16 16) u80 80),Z264⟩,⟨(R Z1147 u88 88),(R (R Z4635 u39 39) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1870,Z5276,Z1870,Z1870⟩,⟨(R Z2731 u125 125),Z6394,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4019 u39 39) u103 103),(R Z7556 u128 128),(R u65 Z446 65)⟩,⟨Z1359,Z4809,Z1359,Z1359⟩,⟨(R Z2187 u110 110),Z5541,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u113 Z2921 113),Z6756,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z575,Z4202,Z575,Z575⟩,⟨(R u93 Z1494 93),Z4962,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2300 45),Z5734,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3211,(R Z6970 u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3555,(R (R Z7293 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u84 Z972 84),Z4491,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1814 u103 103),(R (R Z5149 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2553 113),Z6194,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z302,Z3794,(R (R Z7451 u16 16) u80 80),Z302⟩,⟨Z1200,Z4706,Z1200,Z1200⟩,⟨(R (R u102 Z1974 102) u110 110),Z5432,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u126 Z2778 126),Z6518,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z492,Z4052,(R Z7696 u128 128),Z492⟩,⟨Z1394,(R (R Z4841 u39 39) u103 103),Z1394,Z1394⟩,⟨Z2223,(R (R Z5590 u39 39) u103 103),Z2223,Z2223⟩,⟨(R u126 (R u124 Z2984 124) 126),(R (R Z6787 u16 16) u80 80),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨(R Z612 u80 80),Z4240,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5001,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2386 45),(R (R Z5822 u39 39) u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3317,(R (R Z7068 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,Z7093,(R u65 Z21 65)⟩,⟨(R (R Z720 u80 80) u110 110),Z4343,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u93 Z1591 93),Z5053,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2482 u110 110) u128 128),Z6014,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩⟩,⟨⟨(R Z167 u20 20),Z3618,Z7356,(R Z167 u20 20)⟩,⟨Z1042,Z4536,Z1042,Z1042⟩,⟨Z1835,(R (R Z5214 u39 39) u103 103),Z1835,Z1835⟩,⟨(R u113 Z2605 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z353,Z3861,(R (R Z7474 u16 16) u80 80),Z353⟩,⟨(R u93 Z1281 93),Z4754,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z5466,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2838 u103 103),Z6606,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z531,Z4100,(R Z7775 u128 128),Z531⟩,⟨(R u84 Z1441 84),Z4897,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2249,Z5642,Z2249,Z2249⟩,⟨Z3037,Z6857,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3452,(R (R Z7192 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4408,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5092,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),Z6074,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z189,Z3691,(R (R Z7402 u16 16) u80 80),Z189⟩,⟨(R u24 Z1108 24),Z4576,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1856,Z5247,Z1856,Z1856⟩,⟨(R u124 Z2662 124),(R (R Z6342 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z401 u80 80),Z3992,Z7516,(R Z401 u80 80)⟩,⟨Z1330,Z4777,Z1330,Z1330⟩,⟨Z2159,(R (R Z5524 u39 39) u103 103),Z2159,Z2159⟩,⟨(R u24 Z2860 24),Z6722,(R u24 Z2860 24),(R u24 Z2860 24)⟩⟩,⟨⟨Z559,(R (R Z4159 u39 39) u103 103),Z559,Z559⟩,⟨(R u29 Z1468 29),(R (R Z4929 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2277,Z5704,Z2277,Z2277⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z6932 u16 16) u80 80),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3498,Z7259,(R u65 Z70 65)⟩,⟨(R u84 Z925 84),Z4444,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u102 Z1756 102),Z5123,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2523 49),Z6142,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z276,Z3741,(R (R Z7436 u16 16) u80 80),Z276⟩,⟨(R u24 Z1154 24),Z4651,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R Z5291 u39 39) u103 103),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R (R Z2758 u38 38) u62 62),Z6414,(R (R Z2758 u38 38) u62 62),(R (R Z2758 u38 38) u62 62)⟩⟩,⟨⟨Z465,Z4024,(R Z7596 u128 128),Z465⟩,⟨Z1364,(R (R Z4818 u39 39) u103 103),Z1364,Z1364⟩,⟨Z2197,(R (R Z5559 u39 39) u103 103),Z2197,Z2197⟩,⟨(R Z2942 u125 125),(R (R Z6764 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z585,Z4208,Z585,Z585⟩,⟨(R u29 Z1501 29),Z4975,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),Z5742,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3235,Z7009,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3569,(R (R Z7300 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u84 Z1017 84),Z4510,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1819,(R (R Z5166 u39 39) u103 103),Z1819,Z1819⟩,⟨(R u113 Z2557 113),Z6210,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z321,Z3800,(R (R Z7455 u16 16) u80 80),Z321⟩,⟨(R u24 Z1209 24),Z4720,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2047,Z5439,Z2047,Z2047⟩,⟨Z2792,Z6542,Z2792,Z2792⟩⟩,⟨⟨Z502,Z4071,Z7713,Z502⟩,⟨Z1406,(R (R Z4851 u39 39) u103 103),Z1406,Z1406⟩,⟨Z2230,(R (R Z5600 u39 39) u103 103),Z2230,Z2230⟩,⟨(R u126 Z2991 126),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R Z616 u80 80),Z4313,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1553,Z5006,Z1553,Z1553⟩,⟨(R u109 Z2409 109),(R (R Z5834 u39 39) u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3321,(R (R Z7073 u16 16) u80 80),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3333,(R (R Z7079 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4321,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1564 29),Z5017,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2424 109),Z5962,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u65 Z128 65),Z3582,(R (R (R Z7306 u16 16) u80 80) u128 128),(R u65 Z128 65)⟩,⟨(R u84 Z1025 84),(R (R Z4522 u39 39) u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1824,Z5173,Z1824,Z1824⟩,⟨(R u49 Z2578 49),Z6242,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z331,Z3822,(R (R Z7461 u16 16) u80 80),Z331⟩,⟨(R u24 Z1217 24),Z4738,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R Z2055 u39 39),Z5449,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2815,(R Z6565 u128 128),Z2815,Z2815⟩⟩,⟨⟨Z508,Z4080,Z7739,Z508⟩,⟨Z1411,(R (R Z4860 u39 39) u103 103),Z1411,Z1411⟩,⟨Z2236,(R (R Z5609 u39 39) u103 103),Z2236,Z2236⟩,⟨(R Z3021 u60 60),Z6831,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3390,(R Z7136 u128 128),(R u65 Z26 65)⟩,⟨(R Z747 u16 16),Z4366,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1606,Z5062,Z1606,Z1606⟩,⟨(R u49 Z2490 49),(R Z6027 u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3639,Z7370,(R u84 Z177 84)⟩,⟨(R u93 Z1070 93),Z4551,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1845,Z5224,Z1845,Z1845⟩,⟨(R u113 Z2616 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z360,Z3881,(R (R (R Z7482 u16 16) u80 80) u128 128),Z360⟩,⟨(R u93 Z1299 93),Z4761,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),(R (R Z5482 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u24 Z2844 24),Z6638,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z543,Z4122,(R Z7802 u128 128),Z543⟩,⟨(R u84 Z1447 84),Z4909,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2260,Z5658,Z2260,Z2260⟩,⟨(R u124 Z3080 124),(R Z6873 u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,(R (R Z7198 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z883,Z4425,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5102,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),(R Z6098 u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3716,(R (R Z7408 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1139,(R (R Z4624 u39 39) u103 103),Z1139,Z1139⟩,⟨Z1862,(R (R Z5260 u39 39) u103 103),Z1862,Z1862⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6358,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z406,Z4004,Z7532,Z406⟩,⟨Z1352,Z4800,Z1352,Z1352⟩,⟨Z2171,Z5531,Z2171,Z2171⟩,⟨(R Z2887 u128 128),(R (R Z6733 u16 16) u80 80),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z564,Z4170,Z564,Z564⟩,⟨(R u93 Z1485 93),Z4954,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2284 124),(R (R Z5725 u39 39) u103 103),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6940 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3506,Z7270,(R u1 Z90 1)⟩,⟨(R Z959 u20 20),Z4467,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1787 u39 39),Z5138,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2529 49),(R Z6166 u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3762,(R (R Z7442 u16 16) u80 80),(R u102 Z286 102)⟩,⟨Z1192,Z4671,Z1192,Z1192⟩,⟨(R u102 Z1960 102),Z5420,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u126 Z2769 126),Z6438,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z476,Z4035,Z7615,Z476⟩,⟨Z1376,Z4826,Z1376,Z1376⟩,⟨Z2211,Z5567,Z2211,Z2211⟩,⟨(R Z2970 u60 60),(R Z6778 u128 128),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z594,(R (R Z4223 u39 39) u103 103),Z594,Z594⟩,⟨(R u29 Z1508 29),Z4985,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R Z5763 u39 39) u103 103),(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R (R u109 Z2328 109) u110 110) u125 125)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7035 u128 128),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3352,Z7084,(R u1 Z9 1)⟩,⟨Z671,Z4330,Z671,Z671⟩,⟨(R u29 Z1568 29),(R (R Z5031 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2456,Z5978,Z2456,Z2456⟩⟩,⟨⟨Z141,Z3593,Z7325,Z141⟩,⟨(R u84 Z1035 84),Z4526,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1828,Z5182,Z1828,Z1828⟩,⟨(R u49 Z2588 49),Z6266,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z343,Z3843,(R (R Z7466 u16 16) u80 80),Z343⟩,⟨(R u24 (R Z1227 u20 20) 24),(R (R Z4743 u39 39) u103 103),(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨(R u102 Z2070 102),(R (R Z5456 u39 39) u103 103),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2822,Z6574,Z2822,Z2822⟩⟩,⟨⟨Z512,(R (R Z4090 u39 39) u103 103),(R Z7747 u128 128),Z512⟩,⟨Z1416,(R (R Z4877 u39 39) u103 103),Z1416,Z1416⟩,⟨Z2240,(R (R Z5626 u39 39) u103 103),Z2240,Z2240⟩,⟨(R u124 Z3029 124),Z6840,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3422,(R (R Z7173 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z772 u80 80),Z4378,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5067,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2494 49),(R (R Z6042 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3645,(R Z7376 u128 128),(R u84 Z181 84)⟩,⟨(R u93 Z1083 93),(R (R Z4559 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1849,Z5234,Z1849,Z1849⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z6322 u16 16) u80 80),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u24 Z369 24),Z3886,(R (R (R Z7487 u16 16) u80 80) u128 128),(R u24 Z369 24)⟩,⟨Z1316,Z4769,Z1316,Z1316⟩,⟨Z2139,Z5488,Z2139,Z2139⟩,⟨(R u24 Z2850 24),Z6662,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z547,Z4136,Z7819,Z547⟩,⟨Z1451,Z4917,Z1451,Z1451⟩,⟨Z2269,(R (R Z5681 u39 39) u103 103),Z2269,Z2269⟩,⟨(R u124 Z3087 124),(R (R Z6886 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,Z7206,(R u65 Z63 65)⟩,⟨(R Z904 u20 20),Z4431,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1734 u38 38),Z5108,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2515 113),(R (R Z6111 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z255,Z3724,(R (R Z7416 u16 16) u80 80),Z255⟩,⟨(R Z1144 u88 88),(R (R Z4631 u39 39) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1867,Z5267,Z1867,Z1867⟩,⟨(R u113 Z2708 113),Z6378,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4010,Z7547,(R u65 Z434 65)⟩,⟨Z1356,(R (R Z4805 u39 39) u103 103),Z1356,Z1356⟩,⟨(R Z2183 u110 110),Z5536,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z2891 u88 88) u128 128),Z6753,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z569,Z4186,Z569,Z569⟩,⟨(R u93 Z1490 93),Z4959,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2290,(R (R Z5731 u39 39) u103 103),Z2290,Z2290⟩,⟨(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128),Z6950,(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3545,Z7275,(R u1 Z100 1)⟩,⟨(R u84 Z969 84),(R (R Z4484 u39 39) u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1800,Z5143,Z1800,Z1800⟩,⟨Z2548,Z6178,Z2548,Z2548⟩⟩,⟨⟨(R u102 Z293 102),Z3773,(R (R Z7446 u16 16) u80 80),(R u102 Z293 102)⟩,⟨(R Z1197 u88 88),Z4679,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u102 Z1969 102),Z5427,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u126 Z2775 126),Z6498,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z486,Z4048,Z7690,Z486⟩,⟨Z1383,Z4833,Z1383,Z1383⟩,⟨Z2219,Z5577,Z2219,Z2219⟩,⟨(R u124 Z2976 124),(R (R Z6784 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z606,Z4232,Z606,Z606⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z4994 u39 39) u103 103),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2382,Z5785,Z2382,Z2382⟩,⟨Z3273,Z7054,Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,Z7089,(R u1 Z18 1)⟩,⟨Z696,(R (R Z4340 u39 39) u103 103),Z696,Z696⟩,⟨(R u93 Z1582 93),Z5041,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2460 u16 16),Z5998,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R Z164 u20 20),Z3614,Z7353,(R Z164 u20 20)⟩,⟨(R u84 Z1039 84),Z4531,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1832,Z5209,Z1832,Z1832⟩,⟨(R u113 Z2602 113),(R Z6290 u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3854,(R (R Z7470 u16 16) u80 80),(R Z350 u103 103)⟩,⟨(R u29 Z1261 29),Z4750,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2075,Z5460,Z2075,Z2075⟩,⟨Z2835,(R Z6598 u128 128),Z2835,Z2835⟩⟩,⟨⟨Z522,Z4095,Z7757,Z522⟩,⟨(R (R Z1438 u20 20) u60 60),Z4884,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2244,Z5634,Z2244,Z2244⟩,⟨(R u124 Z3033 124),Z6848,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨Z35,Z3433,(R (R Z7188 u16 16) u80 80),Z35⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4390 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5089,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2499 49),Z6062,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z185,Z3652,(R (R Z7398 u16 16) u80 80),Z185⟩,⟨(R u24 Z1098 24),Z4566,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1853,Z5240,Z1853,Z1853⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R Z6338 u16 16) u80 80),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z386,Z3984,Z7495,Z386⟩,⟨Z1327,Z4773,Z1327,Z1327⟩,⟨Z2156,Z5499,Z2156,Z2156⟩,⟨Z2857,(R Z6706 u128 128),Z2857,Z2857⟩⟩,⟨⟨Z555,Z4150,(R Z7829 u128 128),Z555⟩,⟨(R u124 (R u84 Z1457 84) 124),Z4924,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u124 Z2274 124),Z5689,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3094 124),(R (R Z6902 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3493,Z7251,(R u65 Z67 65)⟩,⟨(R u84 Z920 84),(R (R Z4440 u39 39) u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u102 Z1749 102),Z5115,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2519 113),Z6130,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3735,(R (R (R Z7422 u16 16) u80 80) u128 128),(R Z269 u38 38)⟩,⟨Z1148,(R (R Z4636 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1871,(R (R Z5285 u39 39) u103 103),Z1871,Z1871⟩,⟨Z2734,(R Z6398 u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4020 u39 39) u103 103),Z7581,(R u65 Z447 65)⟩,⟨Z1360,Z4812,Z1360,Z1360⟩,⟨(R Z2188 u110 110),(R (R Z5543 u39 39) u103 103),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u113 Z2927 113),Z6758,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z579,Z4203,Z579,Z579⟩,⟨(R u93 Z1496 93),Z4965,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2301 45),Z5737,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3216,Z7001,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3563,(R (R Z7296 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z979,Z4492,Z979,Z979⟩,⟨Z1815,Z5151,Z1815,Z1815⟩,⟨(R u113 Z2554 113),Z6198,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z305,Z3795,(R (R (R Z7452 u16 16) u80 80) u128 128),Z305⟩,⟨(R u24 Z1203 24),Z4707,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z5435 u39 39) u103 103),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u126 (R u102 Z2780 102) 126),(R Z6530 u128 128),(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨Z496,Z4062,Z7697,Z496⟩,⟨Z1395,Z4844,Z1395,Z1395⟩,⟨Z2224,Z5591,Z2224,Z2224⟩,⟨(R u126 (R u124 Z2985 124) 126),(R (R Z6789 u16 16) u80 80),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨(R Z613 u80 80),Z4250,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1534 93),Z5002,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2394 45),(R (R Z5824 u39 39) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3318,(R (R Z7069 u16 16) u80 80),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R Z7094 u128 128),(R u65 Z22 65)⟩,⟨(R (R Z721 u80 80) u110 110),Z4347,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u93 Z1592 93),Z5058,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6018,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨Z172,Z3619,(R Z7361 u128 128),Z172⟩,⟨(R u29 Z1044 29),Z4538,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1836,Z5215,Z1836,Z1836⟩,⟨(R u113 Z2612 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z354,Z3866,(R (R Z7475 u16 16) u80 80),Z354⟩,⟨(R u93 Z1286 93),Z4755,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),Z5467,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2839 u103 103),Z6614,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z536,Z4107,(R Z7781 u128 128),Z536⟩,⟨Z1442,Z4900,Z1442,Z1442⟩,⟨Z2251,Z5649,Z2251,Z2251⟩,⟨Z3038,Z6861,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3454,(R (R Z7193 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4417,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5094 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),Z6078,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z194,Z3707,(R (R Z7403 u16 16) u80 80),Z194⟩,⟨(R u24 Z1111 24),Z4587,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1857,Z5251,Z1857,Z1857⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z6343 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R Z402 u88 88),Z3994,Z7522,(R Z402 u88 88)⟩,⟨Z1332,Z4779,Z1332,Z1332⟩,⟨Z2161,Z5525,Z2161,Z2161⟩,⟨Z2867,Z6723,Z2867,Z2867⟩⟩,⟨⟨Z560,(R (R Z4160 u39 39) u103 103),Z560,Z560⟩,⟨(R u29 Z1472 29),Z4930,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u124 Z2278 124),(R (R Z5709 u39 39) u103 103),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z6935 u16 16) u80 80),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,Z7261,(R u65 Z71 65)⟩,⟨Z934,Z4447,Z934,Z934⟩,⟨Z1762,Z5126,Z1762,Z1762⟩,⟨(R u49 Z2524 49),Z6146,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3756,(R (R Z7437 u16 16) u80 80),(R u102 Z277 102)⟩,⟨(R u24 Z1155 24),Z4652,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u102 Z1951 102),Z5297,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R Z2760 u38 38) u62 62),Z6418,(R (R Z2760 u38 38) u62 62),(R (R Z2760 u38 38) u62 62)⟩⟩,⟨⟨Z466,Z4027,(R Z7604 u128 128),Z466⟩,⟨Z1365,Z4820,Z1365,Z1365⟩,⟨Z2198,(R (R Z5560 u39 39) u103 103),Z2198,Z2198⟩,⟨Z2946,Z6769,Z2946,Z2946⟩⟩,⟨⟨(R Z587 u16 16),Z4210,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1502 29),Z4978,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2321 109),Z5743,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3237,Z7017,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3570,(R (R Z7301 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u84 Z1018 84),Z4514,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1820,(R (R Z5167 u39 39) u103 103),Z1820,Z1820⟩,⟨(R u113 Z2558 113),Z6218,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3811,(R (R Z7456 u16 16) u80 80),(R Z323 u39 39)⟩,⟨(R u24 Z1210 24),Z4733,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2048,Z5442,Z2048,Z2048⟩,⟨Z2796,Z6546,Z2796,Z2796⟩⟩,⟨⟨Z503,Z4072,Z7714,Z503⟩,⟨Z1407,Z4852,Z1407,Z1407⟩,⟨Z2231,Z5601,Z2231,Z2231⟩,⟨Z2999,(R Z6805 u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z617 u80 80),Z4314,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1554 29),Z5007,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2411 109),Z5842,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3323,(R (R Z7074 u16 16) u80 80),Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,(R (R Z7080 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4322,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1565 29),Z5020,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2433 u103 103),Z5966,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨(R u65 Z129 65),Z3585,Z7311,(R u65 Z129 65)⟩,⟨(R u84 Z1029 84),(R (R Z4523 u39 39) u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1825,Z5174,Z1825,Z1825⟩,⟨(R u49 Z2579 49),Z6254,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z332,Z3823,(R (R Z7462 u16 16) u80 80),Z332⟩,⟨(R u24 Z1221 24),Z4739,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u102 Z2067 102),Z5450,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2817,(R Z6566 u128 128),Z2817,Z2817⟩⟩,⟨⟨Z509,Z4082,(R Z7740 u128 128),Z509⟩,⟨Z1412,Z4862,Z1412,Z1412⟩,⟨Z2237,Z5610,Z2237,Z2237⟩,⟨(R Z3023 u60 60),Z6833,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3408,Z7153,(R u65 Z27 65)⟩,⟨(R Z748 u16 16),Z4367,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u24 Z1617 24),Z5063,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2491 49),Z6030,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z178,Z3641,Z7371,Z178⟩,⟨(R u93 Z1076 93),Z4552,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1846,(R (R Z5227 u39 39) u103 103),Z1846,Z1846⟩,⟨(R u113 Z2617 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u24 Z363 24),Z3882,(R (R Z7484 u16 16) u80 80),(R u24 Z363 24)⟩,⟨Z1307,Z4763,Z1307,Z1307⟩,⟨(R u109 Z2128 109),(R (R Z5483 u39 39) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2846,(R Z6650 u128 128),Z2846,Z2846⟩⟩,⟨⟨Z544,Z4123,Z7806,Z544⟩,⟨(R u124 (R u84 Z1448 84) 124),Z4910,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R Z2263 u60 60),Z5659,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z3081 124),(R Z6877 u128 128),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3462,(R (R Z7199 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z900,Z4426,Z900,Z900⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5103,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),Z6102,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3718,(R (R Z7409 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1140,(R (R Z4626 u39 39) u103 103),Z1140,Z1140⟩,⟨Z1863,Z5261,Z1863,Z1863⟩,⟨(R u84 Z2673 84),Z6362,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u1 Z408 1),Z4006,Z7533,(R u1 Z408 1)⟩,⟨Z1353,Z4801,Z1353,Z1353⟩,⟨Z2176,Z5532,Z2176,Z2176⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z6747 u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z565,Z4171,Z565,Z565⟩,⟨(R u93 Z1486 93),Z4955,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2285 124),(R (R Z5726 u39 39) u103 103),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u126 Z3202 126),(R (R Z6943 u16 16) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3517,(R Z7271 u128 128),(R u1 Z91 1)⟩,⟨(R Z960 u20 20),Z4470,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1788 u39 39),(R (R Z5140 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2530 49),Z6170,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3763,(R (R (R Z7443 u16 16) u80 80) u128 128),(R u102 Z288 102)⟩,⟨Z1193,Z4672,Z1193,Z1193⟩,⟨(R u102 Z1962 102),Z5421,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u102 Z2770 102),Z6442,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z477,Z4036,(R Z7617 u128 128),Z477⟩,⟨Z1380,Z4827,Z1380,Z1380⟩,⟨Z2212,Z5568,Z2212,Z2212⟩,⟨(R Z2971 u62 62),(R (R Z6779 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z595,(R (R Z4224 u39 39) u103 103),Z595,Z595⟩,⟨(R u93 Z1527 93),Z4987,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),(R (R Z5764 u39 39) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7038 u16 16) u80 80),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3353,Z7085,(R u1 Z11 1)⟩,⟨(R Z692 u16 16),Z4331,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1569 29),(R (R Z5032 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2457 u16 16),Z5986,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z159,Z3595,Z7343,Z159⟩,⟨(R (R u84 Z1036 84) u88 88),Z4527,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1829,Z5186,Z1829,Z1829⟩,⟨(R u49 Z2589 49),Z6270,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z347,Z3847,(R (R (R Z7467 u16 16) u80 80) u128 128),Z347⟩,⟨Z1254,Z4744,Z1254,Z1254⟩,⟨(R u102 Z2071 102),Z5457,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2828,Z6578,Z2828,Z2828⟩⟩,⟨⟨Z513,(R (R Z4091 u39 39) u103 103),Z7749,Z513⟩,⟨Z1419,(R (R Z4878 u39 39) u103 103),Z1419,Z1419⟩,⟨Z2241,(R (R Z5627 u39 39) u103 103),Z2241,Z2241⟩,⟨(R u124 Z3030 124),Z6842,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3424,Z7178,(R u65 Z31 65)⟩,⟨(R Z773 u80 80),Z4381,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5069,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2495 49),Z6046,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z182,Z3647,Z7378,Z182⟩,⟨(R u93 Z1088 93),(R (R Z4560 u39 39) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1850,Z5235,Z1850,Z1850⟩,⟨(R Z2651 u20 20),(R (R Z6326 u16 16) u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u24 Z372 24),Z3975,(R (R (R Z7488 u16 16) u80 80) u128 128),(R u24 Z372 24)⟩,⟨Z1321,Z4770,Z1321,Z1321⟩,⟨Z2150,Z5490,Z2150,Z2150⟩,⟨Z2851,Z6666,Z2851,Z2851⟩⟩,⟨⟨Z548,Z4138,Z7824,Z548⟩,⟨(R u124 (R u84 Z1454 84) 124),Z4920,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2270,(R (R Z5682 u39 39) u103 103),Z2270,Z2270⟩,⟨(R u124 Z3088 124),Z6887,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3488,Z7240,(R u65 Z64 65)⟩,⟨(R Z905 u20 20),Z4432,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1735 u38 38),Z5110,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2516 113),Z6114,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z259,Z3725,(R (R Z7419 u16 16) u80 80),Z259⟩,⟨(R Z1145 u88 88),(R (R Z4632 u39 39) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1868,(R (R Z5269 u39 39) u103 103),Z1868,Z1868⟩,⟨(R u113 Z2713 113),Z6383,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4012,Z7548,(R u65 Z440 65)⟩,⟨Z1357,Z4806,Z1357,Z1357⟩,⟨(R Z2184 u110 110),Z5537,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R (R Z2892 u88 88) u128 128),Z6754,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z573,Z4188,Z573,Z573⟩,⟨(R u93 Z1491 93),Z4960,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2297 45),Z5732,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u126 (R (R Z3208 u110 110) u125 125) 126) u128 128),Z6951,(R (R u126 (R (R Z3208 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3208 u110 110) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3546,(R Z7277 u128 128),(R u1 Z101 1)⟩,⟨(R u84 Z970 84),Z4487,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1812 u103 103),Z5144,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2549 113),Z6182,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z294,Z3783,(R (R Z7447 u16 16) u80 80),Z294⟩,⟨(R Z1198 u88 88),Z4680,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5430,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u102 Z2776 102),Z6502,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z489,Z4050,Z7691,Z489⟩,⟨Z1386,Z4834,Z1386,Z1386⟩,⟨Z2220,Z5580,Z2220,Z2220⟩,⟨(R u126 Z2978 126),(R (R Z6785 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z607,Z4234,Z607,Z607⟩,⟨(R u93 Z1531 93),Z4995,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),(R (R Z5818 u39 39) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3274,Z7061,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,Z7091,(R u65 Z19 65)⟩,⟨Z714,Z4341,Z714,Z714⟩,⟨(R u93 Z1583 93),Z5043,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2461 u16 16),Z6002,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R Z165 u20 20),Z3615,Z7354,(R Z165 u20 20)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4534,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1833,Z5210,Z1833,Z1833⟩,⟨(R u113 Z2603 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3855,(R (R Z7472 u16 16) u80 80),(R Z351 u103 103)⟩,⟨(R u29 Z1266 29),Z4751,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2081 u103 103),Z5463,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R Z2836 u103 103),(R Z6599 u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z524,Z4096,(R Z7767 u128 128),Z524⟩,⟨(R (R Z1439 u20 20) u60 60),Z4885,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2246,Z5637,Z2246,Z2246⟩,⟨(R u124 Z3034 124),Z6850,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3434,(R (R Z7189 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4392 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5090,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2502 49),Z6066,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3663,(R (R Z7400 u16 16) u80 80),(R u84 Z186 84)⟩,⟨Z1101,Z4567,Z1101,Z1101⟩,⟨Z1854,Z5243,Z1854,Z1854⟩,⟨(R u124 Z2659 124),(R (R Z6339 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z392,Z3990,Z7513,Z392⟩,⟨Z1328,Z4774,Z1328,Z1328⟩,⟨Z2157,Z5505,Z2157,Z2157⟩,⟨(R u24 Z2858 24),(R Z6710 u128 128),(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨Z556,Z4152,(R Z7831 u128 128),Z556⟩,⟨(R u124 Z1458 124),Z4925,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2275,Z5692,Z2275,Z2275⟩,⟨(R u124 Z3098 124),Z6925,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,Z7255,(R u65 Z68 65)⟩,⟨(R u84 Z921 84),Z4442,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u102 Z1751 102),(R (R Z5119 u39 39) u103 103),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2520 113),Z6134,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3737,(R (R Z7434 u16 16) u80 80),(R Z270 u38 38)⟩,⟨(R u24 Z1149 24),(R (R Z4647 u39 39) u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z5286 u39 39) u103 103),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R Z2756 u62 62),Z6406,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z455,Z4022,Z7588,Z455⟩,⟨Z1362,Z4815,Z1362,Z1362⟩,⟨Z2189,Z5547,Z2189,Z2189⟩,⟨(R u113 Z2928 113),Z6761,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z580,Z4206,Z580,Z580⟩,⟨(R (R u93 Z1499 93) u125 125),Z4967,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2312 45),Z5738,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3232,Z7002,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3564,(R (R Z7297 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z980,Z4494,Z980,Z980⟩,⟨(R Z1817 u103 103),Z5156,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2555 113),Z6202,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z308,Z3797,(R (R Z7453 u16 16) u80 80),Z308⟩,⟨(R u24 Z1204 24),Z4718,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5436,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2787,Z6534,Z2787,Z2787⟩⟩,⟨⟨Z498,Z4064,Z7706,Z498⟩,⟨Z1400,Z4848,Z1400,Z1400⟩,⟨Z2225,Z5594,Z2225,Z2225⟩,⟨(R u124 Z2988 124),(R (R Z6790 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z614 u80 80),Z4251,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5004 u39 39) u103 103),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2395 45),(R (R Z5827 u39 39) u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3319,(R (R Z7071 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,Z7100,(R u65 Z23 65)⟩,⟨(R Z722 u110 110),Z4350,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1593 93),Z5059,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2484 u80 80) u110 110) u128 128),Z6022,(R (R (R Z2484 u80 80) u110 110) u128 128),(R (R (R Z2484 u80 80) u110 110) u128 128)⟩⟩,⟨⟨(R u84 Z173 84),Z3620,Z7362,(R u84 Z173 84)⟩,⟨(R u29 Z1050 29),Z4539,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1837,Z5216,Z1837,Z1837⟩,⟨(R u113 Z2613 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3868,(R (R Z7477 u16 16) u80 80),(R u24 Z356 24)⟩,⟨(R u93 Z1287 93),Z4756,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),Z5469,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2840,(R Z6626 u128 128),Z2840,Z2840⟩⟩,⟨⟨Z539,Z4108,(R Z7786 u128 128),Z539⟩,⟨(R u84 Z1444 84),Z4904,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2253,Z5653,Z2253,Z2253⟩,⟨Z3042,(R Z6862 u128 128),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3455,(R (R Z7194 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4418,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5096,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),Z6086,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3708,(R (R Z7404 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1114,Z4588,Z1114,Z1114⟩,⟨Z1858,Z5254,Z1858,Z1858⟩,⟨(R u124 Z2668 124),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3996,Z7524,(R (R Z403 u80 80) u88 88)⟩,⟨Z1347,Z4780,Z1347,Z1347⟩,⟨Z2164,Z5526,Z2164,Z2164⟩,⟨Z2869,Z6724,Z2869,Z2869⟩⟩,⟨⟨Z561,Z4162,Z561,Z561⟩,⟨(R u29 Z1476 29),Z4933,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u124 Z2280 124),Z5711,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3102 124),(R (R Z6937 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨Z87,Z3501,Z7263,Z87⟩,⟨Z936,Z4450,Z936,Z936⟩,⟨Z1765,Z5127,Z1765,Z1765⟩,⟨(R u49 Z2525 49),Z6154,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3758,(R (R Z7438 u16 16) u80 80),(R u102 Z282 102)⟩,⟨(R u24 Z1158 24),Z4654,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u102 Z1953 102),Z5299,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u126 Z2762 126),Z6422,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z471,Z4028,(R Z7611 u128 128),Z471⟩,⟨Z1368,Z4821,Z1368,Z1368⟩,⟨Z2199,(R (R Z5562 u39 39) u103 103),Z2199,Z2199⟩,⟨(R (R Z2967 u60 60) u62 62),Z6770,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R Z588 u16 16),Z4215,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1503 29),Z4979,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2322 109),Z5746,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3257,Z7018,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3574,(R (R Z7303 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u84 Z1019 84),Z4515,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1821,(R (R Z5168 u39 39) u103 103),Z1821,Z1821⟩,⟨Z2575,(R (R Z6234 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z325 u39 39),Z3813,(R (R Z7458 u16 16) u80 80),(R Z325 u39 39)⟩,⟨(R u24 Z1211 24),Z4734,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2049,Z5444,Z2049,Z2049⟩,⟨(R Z2810 u39 39),Z6554,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z504,Z4075,Z7733,Z504⟩,⟨Z1408,Z4854,Z1408,Z1408⟩,⟨Z2232,Z5603,Z2232,Z2232⟩,⟨Z3012,(R Z6817 u128 128),Z3012,Z3012⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4317,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),Z5008,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2412 109),Z5849,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3325,(R (R Z7075 u16 16) u80 80),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3339,(R (R (R Z7081 u16 16) u80 80) u128 128),(R u1 Z7 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4325,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1566 29),(R (R Z5029 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,(R (R Z5970 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z130 65),Z3589,Z7313,(R u65 Z130 65)⟩,⟨(R u84 Z1030 84),(R (R Z4524 u39 39) u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1826,Z5177,Z1826,Z1826⟩,⟨(R u49 Z2586 49),Z6258,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z334,Z3825,(R (R Z7463 u16 16) u80 80),Z334⟩,⟨(R u24 (R Z1224 u20 20) 24),Z4740,(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨(R u102 Z2068 102),Z5453,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2818,(R Z6567 u128 128),Z2818,Z2818⟩⟩,⟨⟨Z510,Z4083,Z7742,Z510⟩,⟨Z1413,Z4864,Z1413,Z1413⟩,⟨Z2238,Z5616,Z2238,Z2238⟩,⟨(R u124 Z3026 124),(R Z6838 u128 128),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3413,Z7154,(R u65 Z28 65)⟩,⟨Z768,Z4370,Z768,Z768⟩,⟨(R u24 Z1624 24),(R (R Z5065 u39 39) u103 103),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2492 49),Z6034,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3642,Z7374,(R u84 Z179 84)⟩,⟨(R u93 Z1077 93),(R (R Z4557 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,Z5228,Z1847,Z1847⟩,⟨Z2628,(R (R Z6318 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u24 Z365 24),Z3883,(R (R (R Z7485 u16 16) u80 80) u128 128),(R u24 Z365 24)⟩,⟨Z1309,Z4764,Z1309,Z1309⟩,⟨Z2133,(R (R Z5484 u39 39) u103 103),Z2133,Z2133⟩,⟨(R u24 Z2847 24),(R Z6651 u128 128),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z545,Z4130,(R Z7807 u128 128),Z545⟩,⟨(R u124 Z1449 124),(R (R Z4913 u39 39) u103 103),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2266 u60 60),(R (R Z5664 u39 39) u103 103),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3082 124),(R Z6880 u128 128),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,(R (R Z7200 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z901,Z4427,Z901,Z901⟩,⟨Z1712,Z5104,Z1712,Z1712⟩,⟨(R u113 Z2513 113),Z6106,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z244,Z3719,(R (R (R Z7410 u16 16) u80 80) u128 128),Z244⟩,⟨(R Z1142 u88 88),(R (R Z4627 u39 39) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1865,Z5263,Z1865,Z1865⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6366,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u1 Z420 1),Z4007,(R Z7538 u128 128),(R u1 Z420 1)⟩,⟨Z1354,Z4802,Z1354,Z1354⟩,⟨Z2177,(R (R Z5534 u39 39) u103 103),Z2177,Z2177⟩,⟨(R Z2889 u88 88),(R (R Z6749 u16 16) u80 80),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z567,Z4174,Z567,Z567⟩,⟨(R u93 Z1487 93),Z4956,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 Z2287 124),(R (R Z5727 u39 39) u103 103),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R (R u126 (R (R Z3205 u110 110) u125 125) 126) u128 128),(R (R Z6944 u16 16) u80 80),(R (R u126 (R (R Z3205 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3205 u110 110) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3519,Z7272,(R u1 Z92 1)⟩,⟨(R u84 Z967 84),Z4471,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1789,Z5141,Z1789,Z1789⟩,⟨(R u49 Z2531 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3764,(R (R Z7444 u16 16) u80 80),(R u102 Z289 102)⟩,⟨(R Z1195 u88 88),Z4674,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u102 Z1963 102),(R (R Z5423 u39 39) u103 103),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u126 Z2771 126),(R Z6446 u128 128),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z478,Z4046,Z7688,Z478⟩,⟨Z1381,(R (R Z4830 u39 39) u103 103),Z1381,Z1381⟩,⟨Z2215,Z5571,Z2215,Z2215⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z6782 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z599,Z4227,Z599,Z599⟩,⟨(R u93 Z1528 93),Z4990,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2333 45),(R (R Z5767 u39 39) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3263 u125 125),Z7039,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3355,Z7086,(R u1 Z12 1)⟩,⟨(R Z694 u16 16),Z4332,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z5035 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2458 u16 16),Z5990,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R Z162 u20 20),Z3596,Z7344,(R Z162 u20 20)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4528,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1830,Z5189,Z1830,Z1830⟩,⟨(R u49 Z2590 49),Z6278,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3850,(R (R Z7468 u16 16) u80 80),(R Z348 u103 103)⟩,⟨(R u29 Z1255 29),Z4745,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u102 Z2072 102),Z5458,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2831,Z6586,Z2831,Z2831⟩⟩,⟨⟨Z518,(R (R Z4092 u39 39) u103 103),Z7751,Z518⟩,⟨Z1425,(R (R Z4879 u39 39) u103 103),Z1425,Z1425⟩,⟨Z2242,(R (R Z5628 u39 39) u103 103),Z2242,Z2242⟩,⟨(R u124 Z3031 124),Z6846,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3427,Z7179,(R u65 Z32 65)⟩,⟨(R Z774 u80 80),Z4382,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5072,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2496 49),Z6050,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3649,Z7380,(R u84 Z183 84)⟩,⟨Z1095,Z4563,Z1095,Z1095⟩,⟨Z1851,Z5236,Z1851,Z1851⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6330 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z380,Z3976,Z7492,Z380⟩,⟨Z1322,Z4771,Z1322,Z1322⟩,⟨Z2151,Z5493,Z2151,Z2151⟩,⟨(R u24 Z2853 24),Z6694,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z550,Z4144,(R Z7826 u128 128),Z550⟩,⟨(R u124 Z1455 124),Z4922,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 Z2271 124),(R (R Z5683 u39 39) u103 103),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3092 124),Z6894,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3489,Z7248,(R u65 Z65 65)⟩,⟨(R Z906 u20 20),(R (R Z4438 u39 39) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1736,Z5111,Z1736,Z1736⟩,⟨(R u113 Z2517 113),Z6118,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z261,Z3729,(R (R Z7420 u16 16) u80 80),Z261⟩,⟨Z1146,(R (R Z4634 u39 39) u103 103),Z1146,Z1146⟩,⟨Z1869,Z5273,Z1869,Z1869⟩,⟨(R u113 Z2719 113),Z6386,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4018 u39 39) u103 103),(R Z7551 u128 128),(R u65 Z441 65)⟩,⟨Z1358,Z4808,Z1358,Z1358⟩,⟨(R Z2185 u110 110),Z5538,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u49 Z2895 49),Z6755,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z574,Z4194,Z574,Z574⟩,⟨(R u93 Z1493 93),Z4961,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2298 45),Z5733,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),(R Z6958 u128 128),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3547,(R Z7291 u128 128),(R u1 Z102 1)⟩,⟨(R u84 Z971 84),Z4488,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1813 u103 103),Z5147,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2551 113),Z6190,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3793,(R (R Z7449 u16 16) u80 80),Z300⟩,⟨(R Z1199 u88 88),Z4691,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5431,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u126 (R u102 Z2777 102) 126),Z6506,(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨Z491,Z4051,Z7695,Z491⟩,⟨Z1391,Z4837,Z1391,Z1391⟩,⟨Z2222,Z5583,Z2222,Z2222⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R Z6786 u16 16) u80 80),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z611,Z4239,Z611,Z611⟩,⟨(R u93 Z1532 93),Z4998,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2385 45),(R (R Z5819 u39 39) u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3284,(R Z7067 u128 128),Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3373,Z7092,(R u65 Z20 65)⟩,⟨(R (R Z719 u80 80) u110 110),Z4342,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u93 Z1590 93),Z5046,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2466,Z6006,Z2466,Z2466⟩⟩,⟨⟨(R Z166 u20 20),Z3616,Z7355,(R Z166 u20 20)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4535,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1834,Z5211,Z1834,Z1834⟩,⟨(R u113 Z2604 113),(R (R Z6295 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3857,(R (R (R Z7473 u16 16) u80 80) u128 128),(R Z352 u103 103)⟩,⟨Z1278,Z4753,Z1278,Z1278⟩,⟨Z2083,(R (R Z5465 u39 39) u103 103),Z2083,Z2083⟩,⟨(R Z2837 u103 103),Z6602,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z525,Z4099,Z7770,Z525⟩,⟨Z1440,Z4888,Z1440,Z1440⟩,⟨Z2247,Z5639,Z2247,Z2247⟩,⟨(R u124 Z3035 124),(R Z6855 u128 128),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3451,(R (R Z7191 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4395,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5091,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2503 49),Z6070,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3689,(R (R Z7401 u16 16) u80 80),(R u84 Z187 84)⟩,⟨(R u24 Z1107 24),Z4568,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1855,Z5246,Z1855,Z1855⟩,⟨Z2660,(R (R Z6341 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3991,Z7515,(R (R Z400 u80 80) u88 88)⟩,⟨Z1329,(R (R Z4776 u39 39) u103 103),Z1329,Z1329⟩,⟨Z2158,(R (R Z5513 u39 39) u103 103),Z2158,Z2158⟩,⟨(R u24 Z2859 24),(R (R Z6716 u16 16) u80 80),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z557,(R (R Z4158 u39 39) u103 103),Z557,Z557⟩,⟨(R u124 (R u84 Z1459 84) 124),Z4926,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u124 Z2276 124),Z5694,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z6931 u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3496,Z7257,(R u65 Z69 65)⟩,⟨(R u84 Z922 84),Z4443,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u102 Z1755 102),Z5120,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2521 113),Z6138,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z275,Z3739,(R (R Z7435 u16 16) u80 80),Z275⟩,⟨(R u24 Z1152 24),(R (R Z4648 u39 39) u103 103),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z5288 u39 39) u103 103),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R Z2757 u38 38),Z6410,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z459,Z4023,Z7590,Z459⟩,⟨Z1363,Z4816,Z1363,Z1363⟩,⟨Z2191,Z5550,Z2191,Z2191⟩,⟨(R u113 Z2933 113),(R Z6763 u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z581,Z4207,Z581,Z581⟩,⟨Z1500,(R (R Z4971 u39 39) u103 103),Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z5739,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3234,(R Z7008 u128 128),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3566,(R (R Z7298 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z988,Z4500,Z988,Z988⟩,⟨Z1818,(R (R Z5165 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2556 113),Z6206,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z314,Z3799,(R (R Z7454 u16 16) u80 80),Z314⟩,⟨(R u24 Z1205 24),Z4719,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2030,Z5438,Z2030,Z2030⟩,⟨Z2789,Z6538,Z2789,Z2789⟩⟩,⟨⟨Z500,Z4070,Z7710,Z500⟩,⟨Z1405,Z4849,Z1405,Z1405⟩,⟨Z2229,Z5597,Z2229,Z2229⟩,⟨(R u126 Z2989 126),(R (R Z6791 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z615,Z4252,Z615,Z615⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5005,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 Z2398 45),(R (R Z5828 u39 39) u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3320,(R (R Z7072 u16 16) u80 80),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3384,Z7121,(R u65 Z24 65)⟩,⟨Z724,Z4354,Z724,Z724⟩,⟨(R u93 Z1594 93),Z5060,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2485 u80 80) u110 110) u128 128),(R Z6025 u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128)⟩⟩,⟨⟨Z174,Z3632,Z7363,Z174⟩,⟨(R u29 Z1051 29),Z4540,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1838,Z5218,Z1838,Z1838⟩,⟨(R u113 Z2614 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z357,Z3875,(R (R (R Z7478 u16 16) u80 80) u128 128),Z357⟩,⟨(R u93 Z1292 93),Z4757,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),Z5472,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2841,Z6630,Z2841,Z2841⟩⟩,⟨⟨Z541,Z4119,(R Z7795 u128 128),Z541⟩,⟨Z1445,Z4906,Z1445,Z1445⟩,⟨Z2255,(R (R Z5655 u39 39) u103 103),Z2255,Z2255⟩,⟨Z3044,(R Z6868 u128 128),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3456,(R (R Z7195 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4419,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5098,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2509 113),Z6090,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3710,(R (R Z7405 u16 16) u80 80),(R u1 Z206 1)⟩,⟨Z1120,(R (R Z4622 u39 39) u103 103),Z1120,Z1120⟩,⟨Z1859,Z5257,Z1859,Z1859⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R (R Z6347 u16 16) u80 80) u128 128),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3998,Z7525,(R (R Z404 u80 80) u88 88)⟩,⟨Z1348,Z4783,Z1348,Z1348⟩,⟨Z2166,Z5527,Z2166,Z2166⟩,⟨Z2872,Z6729,Z2872,Z2872⟩⟩,⟨⟨Z562,Z4164,Z562,Z562⟩,⟨(R u29 Z1483 29),Z4936,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u124 Z2282 124),Z5713,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z6938 u16 16) u80 80),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3503,(R Z7264 u128 128),Z88⟩,⟨(R Z957 u20 20),Z4455,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1773,(R (R Z5130 u39 39) u103 103),Z1773,Z1773⟩,⟨(R u49 Z2526 49),Z6158,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z284,Z3759,(R (R Z7439 u16 16) u80 80),Z284⟩,⟨Z1160,Z4659,Z1160,Z1160⟩,⟨(R u102 Z1954 102),Z5309,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u102 Z2763 102),Z6426,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z472,Z4031,Z7613,Z472⟩,⟨Z1369,Z4822,Z1369,Z1369⟩,⟨Z2209,(R (R Z5565 u39 39) u103 103),Z2209,Z2209⟩,⟨(R (R Z2968 u60 60) u62 62),Z6771,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R Z591 u16 16),Z4216,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1505 29),Z4980,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2324 109),Z5749,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7021 u128 128),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,(R (R Z7304 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u84 Z1023 84),Z4516,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1822,(R (R Z5171 u39 39) u103 103),Z1822,Z1822⟩,⟨(R u49 Z2576 49),(R (R Z6235 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z328,Z3818,(R (R Z7459 u16 16) u80 80),Z328⟩,⟨(R u24 Z1215 24),Z4736,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2050,(R (R Z5446 u39 39) u103 103),Z2050,Z2050⟩,⟨(R Z2811 u39 39),Z6558,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z506,Z4076,Z7734,Z506⟩,⟨Z1409,Z4855,Z1409,Z1409⟩,⟨Z2233,Z5604,Z2233,Z2233⟩,⟨Z3018,Z6829,Z3018,Z3018⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4318,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),Z5011,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2420 109),Z5954,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3327,(R (R Z7077 u16 16) u80 80),Z3327,Z3327⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33594 ok33594)
