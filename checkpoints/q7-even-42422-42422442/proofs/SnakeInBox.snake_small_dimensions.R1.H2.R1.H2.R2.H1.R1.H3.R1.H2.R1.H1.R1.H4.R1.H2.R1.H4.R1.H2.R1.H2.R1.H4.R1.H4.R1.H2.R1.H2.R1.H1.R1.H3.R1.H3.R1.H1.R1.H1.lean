import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s43513 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140204310421719) (lf 57349) (lf 57349)) (node (lf 84122707067016) (lf 98965710602256) (lf 84122707067016) (lf 84122707067016)) (node (lf 9076626847213796245654) (lf 123156845821996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999917328870719638) (lf 108861181181966) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 9731907717) (lf 3547567) (lf 9731907717) (lf 9731907717)) (node (lf 11208532105) (lf 9371729699350954491928) (lf 11208532105) (lf 11208532105)) (node (lf 8523341879) (lf 105565330604086) (lf 8523341879) (lf 8523341879)) (node (lf 1925349) (lf 108863462883376) (lf 1925349) (lf 1925349))) (node (node (lf 96217938927759) (lf 3350935) (lf 96217938927759) (lf 96217938927759)) (node (lf 1433647) (lf 100066027552796) (lf 1433647) (lf 1433647)) (node (lf 57729796874311) (lf 139651667968076) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908965) (lf 9445615768031868780592) (lf 1908965) (lf 1908965))) (node (node (lf 117108525670547) (lf 3449251) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282405043) (lf 109961766567966) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 107761266884616) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084153393) (lf 8781713142954398154832) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 4630618117) (lf 17248886969) (lf 4630618117) (lf 4630618117)) (node (lf 120958896808076) (lf 109960827043856) (lf 120958896808076) (lf 120958896808076)) (node (lf 12416639129) (lf 105564793733166) (lf 12416639129) (lf 12416639129)) (node (lf 122060556353738) (lf 96766955749396) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 13624254603) (lf 3490073) (lf 13624254603) (lf 13624254603)) (node (lf 15637880969) (lf 109961363914776) (lf 15637880969) (lf 15637880969)) (node (lf 70922862534705) (lf 116560447045686) (lf 70922862534705) (lf 70922862534705)) (node (lf 16443580645) (lf 1605700) (lf 16443580645) (lf 16443580645))) (node (node (lf 26939175837705) (lf 3342667) (lf 26939175837705) (lf 26939175837705)) (node (lf 96218744414351) (lf 117658213859356) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035209) (lf 1835104) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129722466349) (lf 8707908134668730171440) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7822230220957683957892) (lf 7084234350616960499728) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93091568025198314593337364) (lf 9371909846634584522782) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085524113) (lf 8707538819708075819020) (lf 123709085524113) (lf 123709085524113)) (lf 132507057856689))) (node (node (node (lf 2617319431) (lf 1153061708850118846) (lf 2617319431) (lf 2617319431)) (node (lf 29140078338053) (lf 9371900831738748370960) (lf 29140078338053) (lf 29140078338053)) (node (lf 516147) (lf 117659421818926) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 90170020102166) (lf 6510338135) (lf 6510338135))) (node (node (lf 112709673787531) (lf 3162407) (lf 112709673787531) (lf 112709673787531)) (node (lf 15772016811) (lf 139648178307096) (lf 15772016811) (lf 15772016811)) (node (lf 55531042086981) (lf 9371864829330008408128) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927751) (lf 1933420) (lf 7449927751) (lf 7449927751))) (node (node (lf 114908697043081) (lf 3375457) (lf 114908697043081) (lf 114908697043081)) (node (lf 62126769446959) (lf 7527046288075924013086) (lf 62126769446959) (lf 62126769446959)) (node (lf 42336231399437) (lf 6493884492663606050824) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574823) (lf 8781587028970692018232) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 100615985504407) (lf 9371648630159615164432) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424759972) (lf 98967589650476) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 8781478918390379118604) (lf 14430134419) (lf 14430134419)) (lf 16577896691))) (node (node (node (lf 13355901063) (lf 17248952513) (lf 13355901063) (lf 13355901063)) (node (lf 1368103) (lf 7084261376612771282968) (lf 1368103) (lf 1368103)) (node (lf 4094074909) (lf 112162266251316) (lf 4094074909) (lf 4094074909)) (node (lf 12987084341976450695248) (lf 129752439291926) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 7527046280383705464964) (lf 3244337) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 94568469331996) (lf 97318390292621) (lf 97318390292621)) (node (lf 1630279) (lf 112163608428616) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 6789194543922755797030) (lf 1908841) (lf 1908841))) (node (node (lf 14161436819) (lf 3342697) (lf 14161436819) (lf 14161436819)) (node (lf 132503030849681) (lf 98966650126366) (lf 132503030849681) (lf 132503030849681)) (node (lf 130306155323589) (lf 108860778528776) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144045712696983726) (lf 127556637229126) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7896026205551489900678) (lf 8855211853688846254096) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104730989123407855638) (lf 9371810775139363586092) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098995421161226388) (lf 96766553096206) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2023543)))) (node (node (node (node (lf 1138821) (lf 140204310323383) (lf 1138821) (lf 1138821)) (node (lf 101165338624136) (lf 100065222246416) (lf 101165338624136) (lf 101165338624136)) (node (lf 35737953558581) (lf 98967723868206) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 130851414065166) (lf 778333) (lf 778333))) (node (node (lf 13490004101) (lf 3293449) (lf 13490004101) (lf 13490004101)) (node (lf 15637815463) (lf 7527091320773662916632) (lf 15637815463) (lf 15637815463)) (node (lf 12953575607) (lf 109963377180726) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 129754184122416) (lf 1990891) (lf 1990891))) (node (node (lf 711647915559436422) (lf 3473729) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 61026184060943) (lf 7896071240443822080028) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535120437257) (lf 9371909871923351961676) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908937) (lf 8781541988576371720240) (lf 1908937) (lf 1908937))) (node (node (lf 117108525703317) (lf 3359103) (lf 117108525703317) (lf 117108525703317)) (node (lf 16308953267) (lf 8855355976573503766558) (lf 16308953267) (lf 16308953267)) (node (lf 53331750363153) (lf 129751499767816) (lf 53331750363153) (lf 53331750363153)) (node (lf 111225898279995991730552880) (lf 130857453863016) (lf 111225898279995991730552880) (lf 111225898279995991730552880)))) (node (node (node (lf 10000343173) (lf 135256306679992) (lf 10000343173) (lf 10000343173)) (node (lf 1288081172555022350) (lf 8265060158517142978576) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 106115288703129) (lf 7896125293534955274286) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321693) (lf 114359142055956) (lf 6510321693) (lf 6510321693))) (node (node (lf 909820592747806859) (lf 3473693) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1044936279761125512) (lf 112160387203096) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 11806492703664705601584) (lf 9371909859828724056118) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15906676933) (lf 114362497499206) (lf 15906676933) (lf 15906676933))) (node (node (lf 10035244958226898321416) (lf 3178833) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 131403384938639) (lf 7896161312436369653788) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044949476249747592) (lf 117661971955796) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132507057873101) (lf 9445804919216218685488) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 17044108140551) (lf 8855121781696298680336) (lf 17044108140551) (lf 17044108140551)) (node (lf 99517816152213) (lf 139648580960286) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008921229187940496) (lf 114358605185036) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 141303419314385))) (node (node (node (lf 4764852231) (lf 2105473) (lf 4764852231) (lf 4764852231)) (node (lf 1315106070263537668) (lf 139647641436176) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1564861) (lf 100067638165556) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 7674638250666331865110) (lf 6376054815) (lf 6376054815))) (node (node (lf 86321394720901) (lf 3326247) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941055131685) (lf 86871887822876) (lf 26941055131685) (lf 26941055131685)) (node (lf 117111747322053) (lf 131954281152576) (lf 117111747322053) (lf 117111747322053)) (node (lf 6912794663) (lf 2097280) (lf 6912794663) (lf 6912794663))) (node (node (lf 936828446616682632) (lf 3490145) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 62125695672337) (lf 94568603549726) (lf 62125695672337) (lf 62125695672337)) (node (lf 59928551661581) (lf 7674485120582419595272) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503521126143666995246) (lf 8781695115361749106744) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118209782161559) (lf 7084261372214724771856) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424645268) (lf 100067101294636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 8707754992490189996044) (lf 64327135043605) (lf 64327135043605)) (lf 16577880243))) (node (node (node (lf 13745036271623) (lf 3162371) (lf 13745036271623) (lf 13745036271623)) (node (lf 10847144912193109417990) (lf 8855148807692109463576) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12953559197) (lf 1474612) (lf 12953559197) (lf 12953559197)) (node (lf 141302345474257) (lf 114360215797796) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1171471) (lf 3359031) (lf 1171471) (lf 1171471)) (node (lf 103915728511117) (lf 95667980976156) (lf 103915728511117) (lf 103915728511117)) (node (lf 127008023060679) (lf 116561655005256) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282160193960349040712) (lf 8560181054193896308774) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 46731190509587) (lf 3260783) (lf 46731190509587) (lf 46731190509587)) (node (lf 106114751766673) (lf 7084369466302363254814) (lf 106114751766673) (lf 106114751766673)) (node (lf 121509793800333) (lf 129751499767816) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856946257) (lf 8707908146763358076998) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 31337759301653) (lf 7084333429808762830864) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107957911) (lf 112161729380396) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426781003799) (lf 1163278) (lf 65426781003799) (lf 65426781003799)) (lf 69826975031351)))) (node (node (node (node (lf 1204363) (lf 16577896681) (lf 1204363) (lf 1204363)) (node (lf 1279072875734867988) (lf 105562780467216) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1405154423445291032) (lf 7896026214343152943150) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 680011) (lf 90169885884436) (lf 680011) (lf 680011))) (node (node (lf 13490135177) (lf 3326223) (lf 13490135177) (lf 13490135177)) (node (lf 12416589989) (lf 100065759117336) (lf 12416589989) (lf 12416589989)) (node (lf 12819292335) (lf 9371864823832450269238) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 108863999754296) (lf 7852597349) (lf 7852597349))) (node (node (lf 783713206178758790) (lf 3195205) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 91277957943850287122169894) (lf 109961632350236) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595147973) (lf 117661971955796) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 8707800048277673082928) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626117) (lf 3473791) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339638579237) (lf 117658348077086) (lf 31339638579237) (lf 31339638579237)) (node (lf 101553901350691461164236816) (lf 9003074032256896827400) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507192107217) (lf 140753327095916) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 11074117765) (lf 14093889002893308969054) (lf 11074117765) (lf 11074117765)) (node (lf 105014031999119) (lf 116557896908816) (lf 105014031999119) (lf 105014031999119)) (node (lf 12416622745) (lf 116559910174766) (lf 12416622745) (lf 12416622745)) (node (lf 15101305045) (lf 96767089967126) (lf 15101305045) (lf 15101305045))) (node (node (lf 42333143965709) (lf 3440927) (lf 42333143965709) (lf 42333143965709)) (node (lf 3154485291) (lf 1245208) (lf 3154485291) (lf 3154485291)) (node (lf 141300197695665) (lf 139650191573046) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369543845) (lf 140750776959046) (lf 15369543845) (lf 15369543845))) (node (node (lf 10035389090457605734408) (lf 3424597) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8781505959783715651726) (lf 117658213859356) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5167996939) (lf 131955757547606) (lf 5167996939) (lf 5167996939)) (node (lf 132507057823917) (lf 7674737348549831868472) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 30238650327059) (lf 6346382602065745772560) (lf 30238650327059) (lf 30238650327059)) (node (lf 103916265447573) (lf 8855220876281263800364) (lf 103916265447573) (lf 103916265447573)) (node (lf 8855446076609772716176) (lf 130851279847436) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 9445818464107210014896))) (node (node (node (lf 9597689991) (lf 70926084087873) (lf 9597689991) (lf 9597689991)) (node (lf 12148056197) (lf 7084252369413516525592) (lf 12148056197) (lf 12148056197)) (node (lf 1564843) (lf 7896071253637961613364) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 107762206408726) (lf 15101321375) (lf 15101321375))) (node (node (lf 112710479126669) (lf 3391789) (lf 112710479126669) (lf 112710479126669)) (node (lf 59926672416805) (lf 6420241642551826022428) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111478853765) (lf 9371900858127027437632) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 130857722298476) (lf 15638257831) (lf 15638257831))) (node (node (lf 936845489248239752) (lf 3195235) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106114751783085) (lf 95668115193886) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114897932) (lf 6493929528659879837704) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507192058031) (lf 127556503011396) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 100615985488007) (lf 8855148803294062952464) (lf 100615985488007) (lf 100615985488007)) (node (lf 65424767508531) (lf 9371765739143089799212) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704470319301) (lf 127552744914956) (lf 134704470319301) (lf 134704470319301)) (lf 64328208916533))) (node (node (node (lf 9740205143286557491204) (lf 3227907) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12282290311) (lf 7084324427007554584600) (lf 12282290311) (lf 12282290311)) (node (lf 864795044384964764) (lf 9371909858729212428340) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1153045214564942032) (lf 130852890460196) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 25840603750411) (lf 3522871) (lf 25840603750411) (lf 25840603750411)) (node (lf 130303739076749) (lf 7527082315773431414812) (lf 130303739076749) (lf 130303739076749)) (node (lf 117661167575174) (lf 139651399532616) (lf 117661167575174) (lf 117661167575174)) (node (lf 16175145191) (lf 130853024677926) (lf 16175145191) (lf 16175145191))) (node (node (lf 46732801155093) (lf 3375473) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174817457) (lf 8855256897381701435422) (lf 16174817457) (lf 16174817457)) (node (lf 8707800064226900869260) (lf 91268592222216) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856913457) (lf 127557308317776) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1261038683667218452) (lf 95667175669776) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 135802102669463) (lf 131952938975276) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164807) (lf 140747018862606) (lf 135804116164807) (lf 135804116164807)) (lf 16577880279)))) (node (node (node (node (lf 1409359877) (lf 16577798329) (lf 1409359877) (lf 1409359877)) (node (lf 121508719730829) (lf 9371810759746200797200) (lf 121508719730829) (lf 121508719730829)) (node (lf 12416639157) (lf 105564793733166) (lf 12416639157) (lf 12416639157)) (node (lf 1810635) (lf 1212436) (lf 1810635) (lf 1810635))) (node (node (lf 5033287691) (lf 3522833) (lf 5033287691) (lf 5033287691)) (node (lf 15637880997) (lf 105563317338136) (lf 15637880997) (lf 15637880997)) (node (lf 17114325167) (lf 1490998) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 130854232637496) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361898509) (lf 3260743) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318524510375) (lf 7822338307344378200092) (lf 97318524510375) (lf 97318524510375)) (node (lf 128106595147913) (lf 131955757547606) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 129754184122416) (lf 16040943787) (lf 16040943787))) (node (node (lf 6641530511650192507012) (lf 5829855753602429288464) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64325524299797) (lf 8855392005370522796062) (lf 64325524299797) (lf 64325524299797)) (node (lf 132506252353741) (lf 78074720927756) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074417) (lf 9445795942803289505896) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 13221798021) (lf 141304358953199) (lf 13221798021) (lf 13221798021)) (node (lf 122058542669974) (lf 1179664) (lf 122058542669974) (lf 122058542669974)) (node (lf 1515673) (lf 1425454) (lf 1515673) (lf 1515673)) (node (lf 14832803997) (lf 1228822) (lf 14832803997) (lf 14832803997))) (node (node (lf 42334217805837) (lf 3178789) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745468587) (lf 117657945423896) (lf 11745468587) (lf 11745468587)) (node (lf 1153027620231151792) (lf 112163071557696) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7986815079) (lf 130855843250256) (lf 7986815079) (lf 7986815079))) (node (node (lf 97316511015049) (lf 3539287) (lf 97316511015049) (lf 97316511015049)) (node (lf 35737416622125) (lf 139648446742556) (lf 35737416622125) (lf 35737416622125)) (node (lf 15772246155) (lf 139653010145376) (lf 15772246155) (lf 15772246155)) (node (lf 1080994218402152620) (lf 8781541992974418231352) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 87421443301523) (lf 7084252365015470014480) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702859460773) (lf 7527082324569524437036) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430150867) (lf 7674638245168773726220) (lf 14430150867) (lf 14430150867)) (lf 9445818463007429755056))) (node (node (node (lf 10134610055) (lf 141304358904033) (lf 10134610055) (lf 10134610055)) (node (lf 125906229502117) (lf 7895909108658213191704) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575925) (lf 109963242962996) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 8707754997987748134934) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835717) (lf 3408175) (lf 112711552835717) (lf 112711552835717)) (node (lf 90673421238059478307651620) (lf 7527046286976412385308) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 954875284611965060) (lf 123158187999296) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16577781959) (lf 7305703376888051138596) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013707411) (lf 3211625) (lf 12013707411) (lf 12013707411)) (node (lf 11879702673) (lf 9371729702649489375262) (lf 11879702673) (lf 11879702673)) (node (lf 130305886871749) (lf 91268592222216) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144046262788374758) (lf 140750642741316) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 6715326495144419672198) (lf 6641602564839673528336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424633258007) (lf 7896071249239915102252) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470204565) (lf 81373390077966) (lf 134704470204565) (lf 134704470204565)) (lf 16443547829))) (node (node (node (lf 10268778631) (lf 3391749) (lf 10268778631) (lf 10268778631)) (node (lf 127005875364007) (lf 8855211858086892765208) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362592287) (lf 7527136373262611120182) (lf 4362592287) (lf 4362592287)) (node (lf 876645) (lf 1359910) (lf 876645) (lf 876645))) (node (node (lf 87420906365067) (lf 3391803) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707655931444491223180) (lf 9371756723147742019612) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1646665) (lf 116561923440716) (lf 1646665) (lf 1646665)) (node (lf 16175145189) (lf 101166881374256) (lf 16175145189) (lf 16175145189))) (node (node (lf 86321931657363) (lf 3162487) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466419) (lf 105563719991326) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 8781442887394336833544) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 140751448047696) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 101715094462613) (lf 7527082309176361648144) (lf 101715094462613) (lf 101715094462613)) (node (lf 135801968320663) (lf 8855392013067104190508) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976533143) (lf 7674638246268285353998) (lf 122609976533143) (lf 122609976533143)) (lf 17114783927))))) (node (node (node (node (node (lf 90119) (lf 140204310421687) (lf 90119) (lf 90119)) (node (lf 101165338640532) (lf 9371756716550672252944) (lf 101165338640532) (lf 101165338640532)) (node (lf 9076653869361651826838) (lf 131952938975276) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951382) (lf 114358739402766) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 110510650499205) (lf 3383707) (lf 110510650499205) (lf 110510650499205)) (node (lf 15637733541) (lf 98966247473176) (lf 15637733541) (lf 15637733541)) (node (lf 4228243487) (lf 9371810780636921724982) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 114361021104176) (lf 1990885) (lf 1990885))) (node (node (lf 96217938911371) (lf 3375425) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026184060971) (lf 9371765730346996776988) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535120453641) (lf 7896161338824648720460) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175145161) (lf 7674737344151785357360) (lf 16175145161) (lf 16175145161))) (node (node (lf 117110136283283) (lf 3187075) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 8265042151815214858270) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395921) (lf 108860778528776) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129454063665) (lf 9445795929609149972560) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 4630814725) (lf 140753999134952) (lf 4630814725) (lf 4630814725)) (node (lf 990895282651824268) (lf 9371846788543219826704) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1515703) (lf 9371810776238875213870) (lf 1515703) (lf 1515703)) (node (lf 1810525) (lf 7674674278363839266836) (lf 1810525) (lf 1810525))) (node (node (lf 11476787339) (lf 3375389) (lf 11476787339) (lf 11476787339)) (node (lf 828759099600830600) (lf 112160387203096) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 11806208975238779568176) (lf 9371900852629469298742) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 127556503011396) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361882121) (lf 3391821) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403384971407) (lf 131951865233436) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044949476249747652) (lf 1966192) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13429734148749316948012) (lf 8781695110963702595632) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 7822230220957885309060) (lf 7526956208386795044880) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93091568025196665124454420) (lf 123155906297886) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 132505178546321) (lf 90169349013516) (lf 132505178546321) (lf 132505178546321)) (lf 141303419347153))) (node (node (node (lf 4764803079) (lf 1153061708849987774) (lf 4764803079) (lf 4764803079)) (node (lf 55528894341157) (lf 123154966773776) (lf 55528894341157) (lf 55528894341157)) (node (lf 516139) (lf 131953073193006) (lf 516139) (lf 516139)) (node (lf 8523620447) (lf 6494001593950499291158) (lf 8523620447) (lf 8523620447))) (node (node (lf 95118293049483) (lf 3211559) (lf 95118293049483) (lf 95118293049483)) (node (lf 15771984011) (lf 6346391615862070296604) (lf 15771984011) (lf 15771984011)) (node (lf 46734412128261) (lf 116561118134336) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927719) (lf 1949806) (lf 7449927719) (lf 7449927719))) (node (node (lf 114910844559501) (lf 3408225) (lf 114910844559501) (lf 114910844559501)) (node (lf 62125695688721) (lf 94568603549726) (lf 62125695688721) (lf 62125695688721)) (node (lf 59928820162629) (lf 7674476113383164837896) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826572574767) (lf 127555697705016) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118208171548823) (lf 6346391609265000529936) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424759956) (lf 9371756731943835041836) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309182611) (lf 9445561705045130936332) (lf 16309182611) (lf 16309182611)) (lf 16443662547))) (node (node (node (lf 13356032135) (lf 17248821441) (lf 13356032135) (lf 13356032135)) (node (lf 1324087980348203014) (lf 7526983234382605828120) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 4094009373) (lf 9371864822732938641460) (lf 4094009373) (lf 4094009373)) (node (lf 1585337444088922192) (lf 134150485868566) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 7527046286980976582794) (lf 3277107) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739125925) (lf 9371720694350722990108) (lf 130303739125925) (lf 130303739125925)) (node (lf 56630687899719) (lf 8855355999663247949896) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243913) (lf 96768163708966) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 945853788350218387) (lf 3195245) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12953460909) (lf 8855247890182446678046) (lf 12953460909) (lf 12953460909)) (node (lf 114912724033677) (lf 114358336749576) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974385) (lf 129755660517446) (lf 1974385) (lf 1974385))) (node (node (lf 7896026205551422750854) (lf 94567664025616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104703966975552176150) (lf 109962706092076) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002017000365523092) (lf 107761669537806) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 69826975260759)))) (node (node (node (node (lf 1204357) (lf 140204310192311) (lf 1204357) (lf 1204357)) (node (lf 1286173) (lf 7822239221555506102288) (lf 1286173) (lf 1286173)) (node (lf 31339772813337) (lf 7084369475098456277038) (lf 31339772813337) (lf 31339772813337)) (node (lf 761939) (lf 135249460641806) (lf 761939) (lf 761939))) (node (node (lf 10268844169) (lf 3178765) (lf 10268844169) (lf 10268844169)) (node (lf 12416508041) (lf 100065759117336) (lf 12416508041) (lf 12416508041)) (node (lf 12953575599) (lf 112162400469046) (lf 12953575599) (lf 12953575599)) (node (lf 133056612319460) (lf 130853695766576) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 783705509597364358) (lf 3506497) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 61026049810447) (lf 8855301932278463594524) (lf 61026049810447) (lf 61026049810447)) (node (lf 57729259970569) (lf 131955086458956) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 9445624775231123537968) (lf 1925227) (lf 1925227))) (node (node (lf 99516071190661) (lf 3383707) (lf 99516071190661) (lf 99516071190661)) (node (lf 16308920467) (lf 112160789856286) (lf 16308920467) (lf 16308920467)) (node (lf 62127843385361) (lf 130851011411976) (lf 62127843385361) (lf 62127843385361)) (node (lf 111225898279994892218925104) (lf 135255500439656) (lf 111225898279994892218925104) (lf 111225898279994892218925104)))) (node (node (node (lf 11074084997) (lf 140753999036600) (lf 11074084997) (lf 11074084997)) (node (lf 1288081174635470870) (lf 8855355968876922372112) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12953526453) (lf 8855355985369596788782) (lf 12953526453) (lf 12953526453)) (node (lf 6241820749) (lf 8707800032884510294036) (lf 6241820749) (lf 6241820749))) (node (node (lf 1155085) (lf 3490077) (lf 1155085) (lf 1155085)) (node (lf 1044936280432230536) (lf 9371864807339775852568) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 11806492703664705568816) (lf 123157516910646) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15906676901) (lf 1622086) (lf 15906676901) (lf 15906676901))) (node (node (lf 10035389073414974177288) (lf 3244369) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7010555477762724118670) (lf 8855392004271011168284) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1044949476249731208) (lf 131955623329876) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132507057873069) (lf 7674728341350577111096) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 30238650343447) (lf 83572547584016) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702322573477) (lf 6715398563727063498796) (lf 134702322573477) (lf 134702322573477)) (node (lf 1080978823225868432) (lf 1146892) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 132506789224625))) (node (node (node (lf 2617434119) (lf 70927023743073) (lf 2617434119) (lf 2617434119)) (node (lf 12148121765) (lf 5829873772398985314328) (lf 12148121765) (lf 12148121765)) (node (lf 1548467) (lf 100067638165556) (lf 1548467) (lf 1548467)) (node (lf 8523603999) (lf 96767089967126) (lf 8523603999) (lf 8523603999))) (node (node (lf 95117487743109) (lf 3195179) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055131661) (lf 8855148809891132719132) (lf 26941055131661) (lf 26941055131661)) (node (lf 125907840344261) (lf 1572928) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040927463) (lf 129757942218856) (lf 16040927463) (lf 16040927463))) (node (node (lf 7674638247921714299016) (lf 3514795) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 62126769446929) (lf 9371720695450234617886) (lf 62126769446929) (lf 62126769446929)) (node (lf 100344237589254090412032012) (lf 78074452492296) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203907735787) (lf 8781713129760258621496) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 100615985488019) (lf 7526983229984559317008) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499191) (lf 7822239236948668891180) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509879364) (lf 114358605185036) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16309182643))) (node (node (node (lf 13745036271621) (lf 3187075) (lf 13745036271621) (lf 13745036271621)) (node (lf 12282355879) (lf 86871619387416) (lf 12282355879) (lf 12282355879)) (node (lf 12685058221) (lf 139650057355316) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942032) (lf 1343524) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 17043571204107) (lf 3408183) (lf 17043571204107) (lf 17043571204107)) (node (lf 130304007577741) (lf 95667980976156) (lf 130304007577741) (lf 130304007577741)) (node (lf 118210990497927) (lf 123158724870216) (lf 118210990497927) (lf 118210990497927)) (node (lf 1621353597059760200) (lf 8707755006783841157158) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 29139004497941) (lf 3285391) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607917) (lf 7379517371482252951582) (lf 132504104607917) (lf 132504104607917)) (node (lf 130305886822541) (lf 130851011411976) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946225) (lf 8781695123058330501190) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 31337759301641) (lf 95667175669776) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015777091735) (lf 9371864818334892130348) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426780905495) (lf 127552879132686) (lf 65426780905495) (lf 65426780905495)) (lf 13798732086116386390070)))) (node (node (node (node (lf 80273610948740) (lf 16577896633) (lf 80273610948740) (lf 80273610948740)) (node (lf 1279072875734867980) (lf 7822284257551779889168) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 106115288719541) (lf 8855256906177794457646) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558297154291384394) (lf 96766955749396) (lf 1558297154291384394) (lf 1558297154291384394))) (node (node (lf 7379382255801213173892) (lf 3408145) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879620745) (lf 105563317338136) (lf 11879620745) (lf 11879620745)) (node (lf 12819292319) (lf 116560447045686) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 114361557975096) (lf 7047258181) (lf 7047258181))) (node (node (lf 1187857) (lf 3227973) (lf 1187857) (lf 1187857)) (node (lf 91277957880799342247591950) (lf 109961632350236) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 110514274869385) (lf 131955623329876) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 8781587024572645507120) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108525670533) (lf 3506559) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339638579221) (lf 131951999451166) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085556937) (lf 78074720927756) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107185) (lf 140753461313646) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 13221601413) (lf 14093889002893308837950) (lf 13221601413) (lf 13221601413)) (node (lf 122606218043535) (lf 117657408552976) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953526425) (lf 117659421818926) (lf 12953526425) (lf 12953526425)) (node (lf 15101305037) (lf 101165136543766) (lf 15101305037) (lf 15101305037))) (node (node (lf 42334217707533) (lf 3473695) (lf 42334217707533) (lf 42334217707533)) (node (lf 3020251147) (lf 139648178307096) (lf 3020251147) (lf 3020251147)) (node (lf 869299194305118384) (lf 7527172407557188288576) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9003074085041038983332) (lf 1704016) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 79724190736521) (lf 3359063) (lf 79724190736521) (lf 79724190736521)) (node (lf 8781505959783715618958) (lf 9371909845535072895004) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1486246156249423882) (lf 9372026971011221946454) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 132507057627309) (lf 108863999754296) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47830836371475) (lf 6420169578360718196752) (lf 47830836371475) (lf 47830836371475)) (node (lf 101716973625493) (lf 95669054717996) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 140746884644876) (lf 1728595) (lf 1728595)) (lf 8892402629997261095088))) (node (node (node (lf 10134560903) (lf 17249067249) (lf 10134560903) (lf 10134560903)) (node (lf 15369412773) (lf 7379400274593406222360) (lf 15369412773) (lf 15369412773)) (node (lf 1466539) (lf 8855301945472603127860) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 8707745990788493377558) (lf 17114587351) (lf 17114587351))) (node (node (lf 112711552868493) (lf 3457325) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926672416781) (lf 6641602571436743295004) (lf 59926672416781) (lf 59926672416781)) (node (lf 125908377247941) (lf 8855401031261475225664) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 134156257230956) (lf 16577847527) (lf 16577847527))) (node (node (lf 1543675923) (lf 3309923) (lf 1543675923) (lf 1543675923)) (node (lf 97318524526737) (lf 7895990176750040891422) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912724082885) (lf 82472499068936) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203907735727) (lf 129755526299716) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118208171532423) (lf 86871082516496) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772698647) (lf 7527136367765052981292) (lf 31339772698647) (lf 31339772698647)) (node (lf 117112149942421) (lf 129751768203276) (lf 117112149942421) (lf 117112149942421)) (lf 16443662549))) (node (node (node (lf 84122371432583) (lf 3260675) (lf 84122371432583) (lf 84122371432583)) (node (lf 15503646887) (lf 7527046284777389129752) (lf 15503646887) (lf 15503646887)) (node (lf 1564735) (lf 131953475846196) (lf 1564735) (lf 1564735)) (node (lf 140752589668560) (lf 96768163708966) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 25840603750407) (lf 3178809) (lf 25840603750407) (lf 25840603750407)) (node (lf 130304812884109) (lf 98966515908636) (lf 130304812884109) (lf 130304812884109)) (node (lf 126457260597382) (lf 9371954905720602493000) (lf 126457260597382) (lf 126457260597382)) (node (lf 132506789404873) (lf 140748629475366) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 46731190509573) (lf 3457393) (lf 46731190509573) (lf 46731190509573)) (node (lf 16174686353) (lf 100066161770526) (lf 16174686353) (lf 16174686353)) (node (lf 8707854109071898132620) (lf 8707610875103090622472) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 70926084202545) (lf 129756331606096) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1261038683667218440) (lf 9371729694952907980816) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 100617327796375) (lf 1409068) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 91268994875406) (lf 118211661586583) (lf 118211661586583)) (lf 16577880247)))) (node (node (node (node (lf 2483101701) (lf 17248985321) (lf 2483101701) (lf 2483101701)) (node (lf 103364630315148) (lf 7527172381168909221904) (lf 103364630315148) (lf 103364630315148)) (node (lf 12953526455) (lf 7822284274044454305838) (lf 12953526455) (lf 12953526455)) (node (lf 1827027) (lf 127553281785876) (lf 1827027) (lf 1827027))) (node (node (lf 5033517067) (lf 3522835) (lf 5033517067) (lf 5033517067)) (node (lf 15637717129) (lf 9371810764144247308312) (lf 15637717129) (lf 15637717129)) (node (lf 17114325151) (lf 139650191573046) (lf 17114325151) (lf 17114325151)) (node (lf 7852564517) (lf 140749837434936) (lf 7852564517) (lf 7852564517))) (node (node (lf 26939175854089) (lf 3293511) (lf 26939175854089) (lf 26939175854089)) (node (lf 97318524510351) (lf 8855355975473992138780) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035269) (lf 1753174) (lf 128107132035269) (lf 128107132035269)) (node (lf 15772246187) (lf 130853695766576) (lf 15772246187) (lf 15772246187))) (node (node (lf 7822122132367603810436) (lf 6346364587667236257808) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 64324987297813) (lf 116558836432926) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085556881) (lf 81373255860236) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419363537) (lf 9445804950002544263272) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 7231862348606289805445) (lf 141304358887647) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 122058542669966) (lf 139647641436176) (lf 122058542669966) (lf 122058542669966)) (node (lf 516157) (lf 139649654702126) (lf 516157) (lf 516157)) (node (lf 14832738461) (lf 127553416003606) (lf 14832738461) (lf 14832738461))) (node (node (lf 81000834017446539126980612) (lf 3195173) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611234443) (lf 9371909843336049639448) (lf 11611234443) (lf 11611234443)) (node (lf 1153027620231119024) (lf 7822338327135587500096) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047274567) (lf 134154378182736) (lf 7047274567) (lf 7047274567))) (node (node (lf 114908697059465) (lf 3359067) (lf 114908697059465) (lf 114908697059465)) (node (lf 26941189365777) (lf 6420241643651337650206) (lf 26941189365777) (lf 26941189365777)) (node (lf 128656552321162) (lf 139654083887216) (lf 128656552321162) (lf 128656552321162)) (node (lf 1080994218401956012) (lf 114361557975096) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 100615582834835) (lf 85771570872336) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702859460757) (lf 98967589650476) (lf 134702859460757) (lf 134702859460757)) (node (lf 16309199059) (lf 96766418878476) (lf 16309199059) (lf 16309199059)) (lf 1990771))) (node (node (node (lf 11208351879) (lf 141304358904001) (lf 11208351879) (lf 11208351879)) (node (lf 125905692565637) (lf 85772107743256) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362575917) (lf 112162266251316) (lf 4362575917) (lf 4362575917)) (node (lf 12987084341976450695248) (lf 8781541974282720559126) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 112711552966797) (lf 3457327) (lf 112711552966797) (lf 112711552966797)) (node (lf 90673421184014633310388236) (lf 94568469331996) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1026932878649892996) (lf 131954281152576) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16577781927) (lf 8707755005684329529380) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161191059) (lf 3228009) (lf 14161191059) (lf 14161191059)) (node (lf 16174686383) (lf 6715425577628246376478) (lf 16174686383) (lf 16174686383)) (node (lf 112713566560397) (lf 96766150443016) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317913796782) (lf 8781695121958818873412) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7895918115861830975622) (lf 7084324422609508073488) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 65424633159703) (lf 8265006130714777223212) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364932) (lf 82472901722126) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16443416757))) (node (node (node (lf 110511187370119) (lf 3449251) (lf 110511187370119) (lf 110511187370119)) (node (lf 1035927981531652230) (lf 94568200896536) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8523358271) (lf 105565330604086) (lf 8523358271) (lf 8523358271)) (node (lf 942181) (lf 129753513033766) (lf 942181) (lf 942181))) (node (node (lf 96216999387275) (lf 3473723) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707709976289488486540) (lf 7084369465202851627036) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535120453701) (lf 117661435084876) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789388489) (lf 9076626843361478115376) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421747) (lf 8855301933377975222302) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 101164197019656) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695729) (lf 8707908152260916215888) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101715094462601) (lf 98965710602256) (lf 101715094462601) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 116559775957036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068439) (lf 96766553096206) (lf 135804653068439) (lf 135804653068439)) (lf 16577781975))))) (node (node (node (node (node (lf 1161938600137375748) (lf 135805995245751) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 828746454143238280) (lf 7379517363785671557136) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653868811560468630) (lf 9372026947921477763116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108003719927611542) (lf 127552879132686) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 10268778629) (lf 3178761) (lf 10268778629) (lf 10268778629)) (node (lf 12416589991) (lf 98966247473176) (lf 12416589991) (lf 12416589991)) (node (lf 8523341871) (lf 109963377180726) (lf 8523341871) (lf 8523341871)) (node (lf 1925351) (lf 1441840) (lf 1925351) (lf 1925351))) (node (node (lf 96217938911367) (lf 3408193) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189316623) (lf 7527136358968959959068) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259986953) (lf 116561923440716) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974505) (lf 108863462883376) (lf 1974505) (lf 1974505))) (node (node (lf 86321931657349) (lf 3219847) (lf 86321931657349) (lf 86321931657349)) (node (lf 16308936883) (lf 109961766567966) (lf 16308936883) (lf 16308936883)) (node (lf 62127843418129) (lf 114358336749576) (lf 62127843418129) (lf 62127843418129)) (node (lf 111225898279995991999184944) (lf 9445804936808404729936) (lf 111225898279995991999184944) (lf 111225898279995991999184944)))) (node (node (node (lf 78582687194285503361908741) (lf 1153056760913526968) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1302559) (lf 112159850332176) (lf 1302559) (lf 1302559)) (node (lf 12416639129) (lf 112161863598126) (lf 12416639129) (lf 12416639129)) (node (lf 6510321749) (lf 107762072190996) (lf 6510321749) (lf 6510321749))) (node (node (lf 13624270987) (lf 3391773) (lf 13624270987) (lf 13624270987)) (node (lf 1044936280432230564) (lf 7896125281440327368728) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 96718788228421268288241712) (lf 8855401025763917086774) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15638241445) (lf 130855037943876) (lf 15638241445) (lf 15638241445))) (node (node (lf 44533509398541) (lf 3457357) (lf 44533509398541) (lf 44533509398541)) (node (lf 105015105872015) (lf 1277980) (lf 105015105872015) (lf 105015105872015)) (node (lf 936859236700815496) (lf 139654083887216) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13429720636300764741676) (lf 8781713125362212110384) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1237015) (lf 83572547584016) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 131951999451166) (lf 101716973740197) (lf 101716973740197)) (node (lf 132506252353681) (lf 96766418878476) (lf 132506252353681) (lf 132506252353681)) (lf 141303419347121))) (node (node (node (lf 1543626759) (lf 1153061708313116862) (lf 1543626759) (lf 1543626759)) (node (lf 55528894275589) (lf 131951059927056) (lf 55528894275589) (lf 55528894275589)) (node (lf 417835) (lf 9372026949020989390894) (lf 417835) (lf 417835)) (node (lf 6510338079) (lf 91269531746326) (lf 6510338079) (lf 6510338079))) (node (node (lf 112710479093899) (lf 3227943) (lf 112710479093899) (lf 112710479093899)) (node (lf 1053937981860438154) (lf 7379409283991684235292) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 55530505150469) (lf 117660629778496) (lf 55530505150469) (lf 55530505150469)) (node (lf 7986798663) (lf 1998964) (lf 7986798663) (lf 7986798663))) (node (node (lf 114910844559497) (lf 3440993) (lf 114910844559497) (lf 114910844559497)) (node (lf 35737416605713) (lf 7822194193255813709854) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535388872717) (lf 76974940848136) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324271) (lf 140749837434936) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 100615582834823) (lf 6420178585559972954128) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002839869819446395028) (lf 7084369473998944649260) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1089988771796639890) (lf 107761535320076) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16443662515))) (node (node (node (lf 7305658333200028598407) (lf 141303419248833) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1324114368627269638) (lf 86871619387416) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12953559221) (lf 117659824472116) (lf 12953559221) (lf 12953559221)) (node (lf 1585337444088905808) (lf 140747555733526) (lf 1585337444088905808) (lf 1585337444088905808))) (node (node (lf 7527046286980775231620) (lf 3391797) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 7084333436405832597532) (lf 97318390243469) (lf 97318390243469)) (node (lf 1468229558448218118) (lf 112163608428616) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 13282160193960349040712) (lf 9076590809066900946982) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1220629) (lf 3244397) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 98966650126366) (lf 11879686289) (lf 11879686289)) (node (lf 130306155323533) (lf 1114120) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856946281) (lf 130855172161606) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1253401) (lf 9371720687753653223440) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 112161729380396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653250196) (lf 108861181181966) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 69826975260727)))) (node (node (node (node (lf 1138823) (lf 9372058511608756486326) (lf 1138823) (lf 1138823)) (node (lf 1279055281468375052) (lf 100065222246416) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 35737953558553) (lf 100067235512366) (lf 35737953558553) (lf 35737953558553)) (node (lf 761931) (lf 8781695092272004923406) (lf 761931) (lf 761931))) (node (node (lf 110511187435657) (lf 3244301) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637880999) (lf 7896026202248525037592) (lf 15637880999) (lf 15637880999)) (node (lf 12953575583) (lf 7896125297933001785398) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 134152230699056) (lf 1876069) (lf 1876069))) (node (node (lf 783713206245908618) (lf 3522881) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 61026049777679) (lf 105563585773596) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874249) (lf 9372026965513663807564) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 114361021104176) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108257235077) (lf 3408255) (lf 117108257235077) (lf 117108257235077)) (node (lf 1089971177462849682) (lf 9371864810638310735902) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 62128917192721) (lf 135249057988616) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192107241) (lf 140753058660456) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 13221568645) (lf 140753864818872) (lf 13221568645) (lf 13221568645)) (node (lf 1288081174635470862) (lf 112159850332176) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12416622745) (lf 112161863598126) (lf 12416622745) (lf 12416622745)) (node (lf 6241820701) (lf 127553281785876) (lf 6241820701) (lf 6241820701))) (node (node (lf 24740957888523) (lf 3359007) (lf 24740957888523) (lf 24740957888523)) (node (lf 1044936280432214152) (lf 117657945423896) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 11806492703664571351088) (lf 131953610063926) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 16443547845) (lf 127556637229126) (lf 16443547845) (lf 16443547845))) (node (node (lf 10035389090457605750796) (lf 3293521) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8781505959783715651750) (lf 116558702215196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1663051) (lf 9372026969911710318676) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 107764488110136) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47830836387863) (lf 9371630615761105649680) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322573461) (lf 7527055302971760164908) (lf 134702322573461) (lf 134702322573461)) (node (lf 1080987069898653840) (lf 127552744914956) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 141303419117745))) (node (node (node (lf 4764917767) (lf 70927023743041) (lf 4764917767) (lf 4764917767)) (node (lf 11611185285) (lf 6346382606463792283672) (lf 11611185285) (lf 11611185285)) (node (lf 1548459) (lf 9371765743541136310324) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 9076590800270807924758) (lf 15101321431) (lf 15101321431))) (node (node (lf 112709673787525) (lf 3309867) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926403964941) (lf 86871887822876) (lf 59926403964941) (lf 59926403964941)) (node (lf 112713432342661) (lf 139650862661696) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577798375) (lf 130857453863016) (lf 16577798375) (lf 16577798375))) (node (node (lf 936845489248256140) (lf 3539297) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11216124826914795126800) (lf 6715398556030482104350) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 100344827885064449117683724) (lf 81372987424776) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507192090799) (lf 108864805060676) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118208171532435) (lf 86871082516496) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772796967) (lf 7896026213243641315372) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544200348022960848916) (lf 8707800028486463782924) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1108019665060905138))) (node (node (node (lf 40133852274697) (lf 3195139) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745419399) (lf 9371657641756916432920) (lf 11745419399) (lf 11745419399)) (node (lf 12685058205) (lf 116560312827956) (lf 12685058205) (lf 12685058205)) (node (lf 123709958095056) (lf 127554355527716) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 17043571204103) (lf 3424567) (lf 17043571204103) (lf 17043571204103)) (node (lf 103915460010125) (lf 9371729701549977747484) (lf 103915460010125) (lf 103915460010125)) (node (lf 127008023044231) (lf 131954818023496) (lf 127008023044231) (lf 127008023044231)) (node (lf 1621357445551800392) (lf 8781541983078813581350) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 46731190542357) (lf 3309935) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030833297) (lf 100066161770526) (lf 132503030833297) (lf 132503030833297)) (node (lf 8707854109071898132676) (lf 90169080578056) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 70926084202601) (lf 8781713137456840015942) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 31337759285257) (lf 7822203192758487072784) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107859607) (lf 116559775957036) (lf 101717107859607) (lf 101717107859607)) (node (lf 12617996332616565440534) (lf 129751902421006) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 13798700558169410289718)))) (node (node (node (node (lf 1089541) (lf 17249001705) (lf 1089541) (lf 1089541)) (node (lf 10478164998020038557708) (lf 8855301925681393827856) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12416639157) (lf 100067235512366) (lf 12416639157) (lf 12416639157)) (node (lf 1827037) (lf 101165002326036) (lf 1827037) (lf 1827037))) (node (node (lf 1138699) (lf 3457297) (lf 1138699) (lf 1138699)) (node (lf 15637815461) (lf 7896071238244798824472) (lf 15637815461) (lf 15637815461)) (node (lf 17114325175) (lf 117659958689846) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 1507384) (lf 7047258149) (lf 7047258149))) (node (node (lf 9346855575561) (lf 3293509) (lf 9346855575561) (lf 9346855575561)) (node (lf 91277957943850287122169870) (lf 9371846795140289593372) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107132035271) (lf 1736788) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726059) (lf 9076734929752535203888) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136348821) (lf 3539327) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339638464533) (lf 1294366) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178579145) (lf 6493893502061884063756) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363561) (lf 140753863966836) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 11074183301) (lf 14093889002892771967038) (lf 11074183301) (lf 11074183301)) (node (lf 104464276177038) (lf 123154966773776) (lf 104464276177038) (lf 104464276177038)) (node (lf 1581241) (lf 123156980039726) (lf 1581241) (lf 1581241)) (node (lf 15101304989) (lf 108861718052886) (lf 15101304989) (lf 15101304989))) (node (node (lf 24740957888517) (lf 3490079) (lf 24740957888517) (lf 24740957888517)) (node (lf 7181017131) (lf 116558433779736) (lf 7181017131) (lf 7181017131)) (node (lf 9445602264933595545776) (lf 109964048269376) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892455) (lf 127557308317776) (lf 1892455) (lf 1892455))) (node (node (lf 97316511015053) (lf 3424599) (lf 97316511015053) (lf 97316511015053)) (node (lf 8781505959233624260750) (lf 131951865233436) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15772262603) (lf 139652339056726) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 8560181064089500958776) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47832447049751) (lf 6641530507245635469328) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025301) (lf 6715425585324827770924) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839167571) (lf 7305649320498383061004) (lf 5839167571) (lf 5839167571)) (lf 9445818464107209818288))) (node (node (node (lf 11208302727) (lf 17249067233) (lf 11208302727) (lf 11208302727)) (node (lf 15369281669) (lf 7526974227183351070744) (lf 15369281669) (lf 15369281669)) (node (lf 104466222563498) (lf 105565196386356) (lf 104466222563498) (lf 104466222563498)) (node (lf 14967038111) (lf 108861718052886) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293049477) (lf 3522861) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926403915789) (lf 6715389547731715719196) (lf 59926403915789) (lf 59926403915789)) (node (lf 117111747289221) (lf 117660629778496) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 135255768875116) (lf 16040911047) (lf 16040911047))) (node (node (lf 10109185075051545919507) (lf 3342691) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 132503030849709) (lf 8855220868584682405918) (lf 132503030849709) (lf 132503030849709)) (node (lf 130306155323595) (lf 8559964864919107715080) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773485231) (lf 130855037943876) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118209782210711) (lf 9371657637358869921808) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424767508519) (lf 105564659515436) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206597) (lf 130851279847436) (lf 134705007206597) (lf 134705007206597)) (lf 16443662517))) (node (node (node (lf 9731907719) (lf 3293443) (lf 9731907719) (lf 9731907719)) (node (lf 15503515783) (lf 94568200896536) (lf 15503515783) (lf 15503515783)) (node (lf 4362592311) (lf 9372026952319524274228) (lf 4362592311) (lf 4362592311)) (node (lf 140752589652176) (lf 108862791794726) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 9961448974183116652550) (lf 3277113) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 6936768500368374268044) (lf 8855247889082935050268) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1035945575462789254) (lf 131954818023496) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15638257865) (lf 8781695105466144456742) (lf 15638257865) (lf 15638257865))) (node (node (lf 46732801187861) (lf 3482023) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607889) (lf 9371765731446508404766) (lf 132504104607889) (lf 132504104607889)) (node (lf 8707854107422429315212) (lf 7674638242969750470664) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856716849) (lf 130855843250256) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1261038683667202056) (lf 6715425569931664982032) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 135801968418967) (lf 139649520484396) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164759) (lf 7231916388498450808846) (lf 135804116164759) (lf 135804116164759)) (lf 17114783975)))) (node (node (node (node (lf 4630585349) (lf 17248985273) (lf 4630585349) (lf 4630585349)) (node (lf 120956816359564) (lf 109960827043856) (lf 120956816359564) (lf 120956816359564)) (node (lf 106115288719513) (lf 7896071250339426730030) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827019) (lf 140747421515796) (lf 1827019) (lf 1827019))) (node (node (lf 9597722763) (lf 3277079) (lf 9597722763) (lf 9597722763)) (node (lf 12416589961) (lf 109961363914776) (lf 12416589961) (lf 12416589961)) (node (lf 9371810785588483047582) (lf 7896161326730020814902) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6778560549) (lf 108864805060676) (lf 6778560549) (lf 6778560549))) (node (node (lf 44531361898505) (lf 3342663) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403519221927) (lf 112160655638556) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912455598217) (lf 139652339056726) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071986469458493610) (lf 135251742343216) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7822230220957885309074) (lf 6641512492847125954576) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93089501971846011145191444) (lf 8855401012569777553438) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132505178579089) (lf 81373255860236) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507191877809) (lf 9445804952201567518828) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1105927) (lf 141304358887615) (lf 1105927) (lf 1105927)) (node (lf 999903581552427150) (lf 8855391997673941401616) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 499763) (lf 8855392014166615818286) (lf 499763) (lf 499763)) (node (lf 1008927826794610844) (lf 129752439291926) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 86321394720907) (lf 3227941) (lf 86321394720907) (lf 86321394720907)) (node (lf 15772000427) (lf 131951596797976) (lf 15772000427) (lf 15772000427)) (node (lf 1153027620096901296) (lf 8855355995265201438784) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047274535) (lf 140751448047696) (lf 7047274535) (lf 7047274535))) (node (node (lf 114910844559503) (lf 3391835) (lf 114910844559503) (lf 114910844559503)) (node (lf 62125695688749) (lf 6641602572536254922782) (lf 62125695688749) (lf 62125695688749)) (node (lf 1679437) (lf 5239505895649074839560) (lf 1679437) (lf 1679437)) (node (lf 1080994217999302828) (lf 8560226100085774745656) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 118207768879251) (lf 7822122127965194256400) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702322458773) (lf 7822230229749414133804) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 9445525676248111906828) (lf 14295916691) (lf 14295916691)) (lf 7986913395))) (node (node (node (lf 13355835527) (lf 141304358772929) (lf 13355835527) (lf 13355835527)) (node (lf 125906229436549) (lf 9371648634557661675544) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362575901) (lf 7896125296833490157620) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457348688) (lf 114359276273686) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 6346382602072256233604) (lf 3506479) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90673421238059478307651596) (lf 7895981168451274506268) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1026937276696404100) (lf 9372026958916594040896) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15503777959) (lf 129753378816036) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013723795) (lf 3260777) (lf 12013723795) (lf 12013723795)) (node (lf 106114751783057) (lf 7084360459103108497438) (lf 106114751783057) (lf 106114751783057)) (node (lf 130305886871693) (lf 101164197019656) (lf 130305886871693) (lf 130305886871693)) (node (lf 1144046262788374702) (lf 9445804930211334963268) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 7896026205551489900690) (lf 94567664025616) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93694038668630720082395158) (lf 8855301941074556616748) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 990909030104334484) (lf 82472901722126) (lf 990909030104334484) (lf 990909030104334484)) (lf 134705544077493))) (node (node (node (lf 13490004103) (lf 3482023) (lf 13490004103) (lf 13490004103)) (node (lf 11879637157) (lf 95667712540696) (lf 11879637157) (lf 11879637157)) (node (lf 4228309039) (lf 7822284278442500816950) (lf 4228309039) (lf 4228309039)) (node (lf 1594336947366314084) (lf 130853024677926) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 87420906365063) (lf 3506491) (lf 87420906365063) (lf 87420906365063)) (node (lf 8707709974640019669132) (lf 7379517370382741323804) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259987013) (lf 131955086458956) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145189) (lf 107763951239216) (lf 16175145189) (lf 16175145189))) (node (node (lf 117108257235091) (lf 3277175) (lf 117108257235091) (lf 117108257235091)) (node (lf 7717953587) (lf 105563719991326) (lf 7717953587) (lf 7717953587)) (node (lf 62127843418185) (lf 8707691939896383438856) (lf 62127843418185) (lf 62127843418185)) (node (lf 70926084186161) (lf 8781695128555888640080) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 101715094446217) (lf 7822230214356251344912) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651925158) (lf 117659287601196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 101164599672846) (lf 135804116066455) (lf 135804116066455)) (lf 16577781943))))) (node (node (node (node (node (lf 1106053) (lf 140204310323415) (lf 1106053) (lf 1106053)) (node (lf 101165338640520) (lf 7527091316375616405520) (lf 101165338640520) (lf 101165338640520)) (node (lf 1515577) (lf 139649520484396) (lf 1515577) (lf 1515577)) (node (lf 1108007568553853078) (lf 129751902421006) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 110511187370117) (lf 3211529) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879637129) (lf 7084369463003828371480) (lf 11879637129) (lf 11879637129)) (node (lf 8523341855) (lf 8265042165009354391606) (lf 8523341855) (lf 8523341855)) (node (lf 1990887) (lf 127555160834096) (lf 1990887) (lf 1990887))) (node (node (lf 6420178585566483398790) (lf 3440961) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61026184060967) (lf 105563585773596) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874309) (lf 117661435084876) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145161) (lf 8707755012281399296048) (lf 16175145161) (lf 16175145161))) (node (node (lf 99516339658901) (lf 3416479) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388627) (lf 112160789856286) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192777) (lf 127552476479496) (lf 62128917192777) (lf 62128917192777)) (node (lf 111225898279995991998988336) (lf 129757942218856) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))) (node (node (node (lf 9463472261) (lf 140753999134904) (lf 9463472261) (lf 9463472261)) (node (lf 1288063580368977934) (lf 7822338300747308433424) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953526453) (lf 7822338317239982850094) (lf 12953526453) (lf 12953526453)) (node (lf 6510321741) (lf 108861583835156) (lf 6510321741) (lf 6510321741))) (node (node (lf 13624500363) (lf 3440925) (lf 13624500363) (lf 13624500363)) (node (lf 1044931881714614408) (lf 8855355973274968883224) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 11806492703664705601592) (lf 117659958689846) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443613413) (lf 140750642741316) (lf 16443613413) (lf 16443613413))) (node (node (lf 44533509398537) (lf 3539277) (lf 44533509398537) (lf 44533509398537)) (node (lf 131404458746023) (lf 139648446742556) (lf 131404458746023) (lf 131404458746023)) (node (lf 1044945627757707400) (lf 2080894) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429734148748914294828) (lf 9445795912016963928112) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 17044108140563) (lf 7822104113566684741648) (lf 17044108140563) (lf 17044108140563)) (node (lf 101716973740181) (lf 9372026940224896368670) (lf 101716973740181) (lf 101716973740181)) (node (lf 1080987069898653896) (lf 101164465455116) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 132507057660081))) (node (node (node (lf 2617368583) (lf 1148553160883421374) (lf 2617368583) (lf 2617368583)) (node (lf 1315106069726666756) (lf 9372026932528314974224) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1414164371881738282) (lf 139649654702126) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 8523604055) (lf 6789194535126662774806) (lf 8523604055) (lf 8523604055))) (node (node (lf 112711552835723) (lf 3309863) (lf 112711552835723) (lf 112711552835723)) (node (lf 1417261) (lf 7526983236581629083676) (lf 1417261) (lf 1417261)) (node (lf 11953940561512800755716) (lf 123158187999296) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7986798631) (lf 2015350) (lf 7986798631) (lf 7986798631))) (node (node (lf 792713258540826760) (lf 3473761) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 62126769446957) (lf 8855211861385427648542) (lf 62126769446957) (lf 62126769446957)) (node (lf 59928820162573) (lf 6493893499862860808200) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438291503) (lf 8707908139066776682552) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118207768879239) (lf 6715326490739862650896) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857884217955877012) (lf 7527091331768779194412) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 108861046964236) (lf 1744981) (lf 1744981)) (lf 16577880275))) (node (node (node (lf 1122313) (lf 1157564758318907584) (lf 1122313) (lf 1122313)) (node (lf 1324114369164140550) (lf 7895918115857467949080) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 12953559213) (lf 131953475846196) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490641) (lf 96768029491236) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 7527046286980976582788) (lf 3424565) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 130304007577765) (lf 7527055294175667142684) (lf 130304007577765) (lf 130304007577765)) (node (lf 1468229559387742214) (lf 9371864833728054919240) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1621357445551800420) (lf 107763280150566) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 46730922074131) (lf 3211631) (lf 46730922074131) (lf 46730922074131)) (node (lf 16174686381) (lf 9371756724247253647390) (lf 16174686381) (lf 16174686381)) (node (lf 130306960629957) (lf 127552476479496) (lf 130306960629957) (lf 130306960629957)) (node (lf 70926084202605) (lf 140750776959046) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 13745439023113) (lf 6715398548333900709904) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730988573316399126) (lf 8855355984270085161004) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761367) (lf 114358739402766) (lf 1761367) (lf 1761367)) (lf 69826975162455)))) (node (node (node (node (lf 1204359) (lf 17249001717) (lf 1204359) (lf 1204359)) (node (lf 1279072873654419468) (lf 9371765723749927010320) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 35737953542169) (lf 7822239238048180518958) (lf 35737953542169) (lf 35737953542169)) (node (lf 778315) (lf 82473304375316) (lf 778315) (lf 778315))) (node (node (lf 13490069641) (lf 3244303) (lf 13490069641) (lf 13490069641)) (node (lf 15637733513) (lf 8855256894083166552088) (lf 15637733513) (lf 15637733513)) (node (lf 17114341567) (lf 112162400469046) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 140749300564016) (lf 7315726437) (lf 7315726437))) (node (node (lf 783713206245908614) (lf 3547567) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 91276186993368266130636814) (lf 9371810766343270563868) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912455614661) (lf 139651667968076) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449960523) (lf 8560226095687728234544) (lf 7449960523) (lf 7449960523))) (node (node (lf 117110136316053) (lf 3441023) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482805) (lf 116558836432926) (lf 1482805) (lf 1482805)) (node (lf 12396716473473078722576) (lf 140746616209416) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303419363565) (lf 130857722298476) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 10000375941) (lf 2089087) (lf 10000375941) (lf 10000375941)) (node (lf 10551960982613777367054) (lf 9371864802941729341456) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1515701) (lf 9371864819434403758126) (lf 1515701) (lf 1515701)) (node (lf 6241755165) (lf 140747421515796) (lf 6241755165) (lf 6241755165))) (node (node (lf 24740957921293) (lf 3408159) (lf 24740957921293) (lf 24740957921293)) (node (lf 1400875) (lf 131951596797976) (lf 1400875) (lf 1400875)) (node (lf 141300197728433) (lf 9372026953419035902006) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443547813) (lf 130855172161606) (lf 16443547813) (lf 16443547813))) (node (node (lf 10035389090457605750792) (lf 3391829) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8781442908838841073806) (lf 8855401011470265925660) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7181279307) (lf 139652204838996) (lf 7181279307) (lf 7181279307)) (node (lf 132507057823949) (lf 8707746009480191049784) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 47832447000599) (lf 5829873768000938803216) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916265447589) (lf 7822203208151649861676) (lf 103916265447589) (lf 103916265447589)) (node (lf 1080987069898621072) (lf 129751768203276) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 9445818464107210014928))) (node (node (node (lf 4765048839) (lf 70927023611969) (lf 4765048839) (lf 4765048839)) (node (lf 15369347237) (lf 6715317487938654404632) (lf 15369347237) (lf 15369347237)) (node (lf 1564851) (lf 105565196386356) (lf 1564851) (lf 1564851)) (node (lf 17114603743) (lf 101165136543766) (lf 17114603743) (lf 17114603743))) (node (node (lf 95118293082253) (lf 3375405) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 9371657643955939688476) (lf 26941055082509) (lf 26941055082509)) (node (lf 125908377215173) (lf 116561118134336) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 140753058660456) (lf 15638257863) (lf 15638257863))) (node (node (lf 936845489248256136) (lf 3162467) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11879702701) (lf 7084333437505344225310) (lf 11879702701) (lf 11879702701)) (node (lf 100344827939109294114947084) (lf 82472499068936) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735783) (lf 114362363281476) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 118209782145171) (lf 7822131135164449013776) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772796951) (lf 100067101294636) (lf 31339772796951) (lf 31339772796951)) (node (lf 12544308438262509879316) (lf 9445669791436188024844) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2007157))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503581351) (lf 6641602569237720039448) (lf 15503581351) (lf 15503581351)) (node (lf 12684992669) (lf 117659824472116) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668572) (lf 129753378816036) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 25840603766799) (lf 3506487) (lf 25840603766799) (lf 25840603766799)) (node (lf 130304812884133) (lf 6715425576528734748700) (lf 130304812884133) (lf 130304812884133)) (node (lf 126458200129735) (lf 1638472) (lf 126458200129735) (lf 126458200129735)) (node (lf 1621357445551784008) (lf 129753513033766) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 46730922074117) (lf 3342703) (lf 46730922074117) (lf 46730922074117)) (node (lf 12953460881) (lf 7896026205547059920926) (lf 12953460881) (lf 12953460881)) (node (lf 8117504253868195217548) (lf 8707601867903835865096) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856913489) (lf 9445804931310846591046) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1261021641035644936) (lf 8855220860888101011472) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 135802102669479) (lf 117659287601196) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104422856248672278) (lf 130851414065166) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17114783987)))) (node (node (node (node (lf 872488965) (lf 17249001657) (lf 872488965) (lf 872488965)) (node (lf 103914386137229) (lf 105562780467216) (lf 103914386137229) (lf 103914386137229)) (node (lf 101717107974297) (lf 9371765740242601426990) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810643) (lf 114359142055956) (lf 1810643) (lf 1810643))) (node (node (lf 1006739467) (lf 3490065) (lf 1006739467) (lf 1006739467)) (node (lf 12416491657) (lf 8855301930079440338968) (lf 12416491657) (lf 12416491657)) (node (lf 12819226783) (lf 131953610063926) (lf 12819226783) (lf 12819226783)) (node (lf 7315693637) (lf 129754720993336) (lf 7315693637) (lf 7315693637))) (node (node (lf 26939175854093) (lf 3162439) (lf 26939175854093) (lf 26939175854093)) (node (lf 91277957943850287122137102) (lf 112160655638556) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912455614601) (lf 139652204838996) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 127555160834096) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136283269) (lf 5756068777307456864272) (lf 117110136283269) (lf 117110136283269)) (node (lf 64325255864357) (lf 139648580960286) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912724066449) (lf 7674485122781442850828) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192074449) (lf 8781713156148537688168) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 13221666949) (lf 14093884494345342271550) (lf 13221666949) (lf 13221666949)) (node (lf 122056462221454) (lf 131951059927056) (lf 122056462221454) (lf 122056462221454)) (node (lf 12953526425) (lf 131953073193006) (lf 12953526425) (lf 12953526425)) (node (lf 14832804045) (lf 114359276273686) (lf 14832804045) (lf 14832804045))) (node (node (lf 42333143932933) (lf 3522847) (lf 42333143932933) (lf 42333143932933)) (node (lf 10994736874783114616842) (lf 8855401009271242670104) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1153027620231151800) (lf 109964048269376) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 129756331606096) (lf 7449944167) (lf 7449944167))) (node (node (lf 114908697059469) (lf 3490135) (lf 114908697059469) (lf 114908697059469)) (node (lf 1450033) (lf 9372026939125384740892) (lf 1450033) (lf 1450033)) (node (lf 13758980235) (lf 131956428636256) (lf 13758980235) (lf 13758980235)) (node (lf 1080994218402152652) (lf 8707755016679445807160) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 84023517546404981246148614) (lf 6715317483540607893520) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103915996881045) (lf 7084360466799689891884) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839151123) (lf 7305703363693911605260) (lf 5839151123) (lf 5839151123)) (lf 9445818464106941382832))) (node (node (node (lf 13355786375) (lf 17249067201) (lf 13355786375) (lf 13355786375)) (node (lf 99517413499013) (lf 85772107743256) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548349) (lf 109963242962996) (lf 1548349) (lf 1548349)) (node (lf 17114587295) (lf 8560181045397803286550) (lf 17114587295) (lf 17114587295))) (node (node (lf 112710479093893) (lf 3359023) (lf 112710479093893) (lf 112710479093893)) (node (lf 90671650296583557193433100) (lf 7084324429206577840156) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1026937276964864197) (lf 9371909865326282195008) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16040911015) (lf 140753461313646) (lf 16040911015) (lf 16040911015))) (node (node (lf 10134659219) (lf 3178857) (lf 10134659219) (lf 10134659219)) (node (lf 12953460911) (lf 95668115193886) (lf 12953460911) (lf 12953460911)) (node (lf 114912724082829) (lf 8707538817509052563464) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773452463) (lf 135253084520516) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118209782145159) (lf 6420241635954756255760) (lf 118209782145159) (lf 118209782145159)) (node (lf 65424767508503) (lf 7822284272944942678060) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510330671253) (lf 8781695091172493295628) (lf 121510330671253) (lf 121510330671253)) (lf 16443547861))) (node (node (node (lf 110510650499207) (lf 3326211) (lf 110510650499207) (lf 110510650499207)) (node (lf 100617059360903) (lf 7822194189957278826520) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592303) (lf 139650057355316) (lf 4362592303) (lf 4362592303)) (node (lf 843877) (lf 114360350015526) (lf 843877) (lf 843877))) (node (node (lf 9961448981879698046982) (lf 3359035) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8707709976289488486564) (lf 98966515908636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 126458200121478) (lf 139651399532616) (lf 126458200121478) (lf 126458200121478)) (node (lf 1908967) (lf 7674674293757002055728) (lf 1908967) (lf 1908967))) (node (node (lf 46732801122309) (lf 3539315) (lf 46732801122309) (lf 46732801122309)) (node (lf 8855301943827497320592) (lf 7527136360068471586846) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8707854109071898083468) (lf 96766150443016) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 70926084186217) (lf 135253889826896) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 84122774184073) (lf 7084360451406527102992) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642742935) (lf 7896161321232462676012) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 7305703364793423233038) (lf 135804653068487) (lf 135804653068487)) (lf 17114783959)))) (node (node (node (node (lf 2483134469) (lf 16443580601) (lf 2483134469) (lf 2483134469)) (node (lf 120958896808084) (lf 8855337954478412857360) (lf 120958896808084) (lf 120958896808084)) (node (lf 12953526455) (lf 8855301942174068244526) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 7674638249566820237332) (lf 1728715) (lf 1728715))) (node (node (lf 11476770955) (lf 3424537) (lf 11476770955) (lf 11476770955)) (node (lf 15637815433) (lf 8265042148516679974936) (lf 15637815433) (lf 15637815433)) (node (lf 1581121) (lf 8855392018564662329398) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 114362363281476) (lf 15906709733) (lf 15906709733))) (node (node (lf 44533509398543) (lf 3293515) (lf 44533509398543) (lf 44533509398543)) (node (lf 131403519221903) (lf 116558702215196) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595131529) (lf 131956428636256) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 140749300564016) (lf 1941613) (lf 1941613))) (node (node (lf 7822230218758660702340) (lf 6715299469142098378768) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025198314593337380) (lf 117658348077086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353737) (lf 82472767504396) (lf 132506252353737) (lf 132506252353737)) (lf 132507057856721))) (node (node (node (lf 1543577607) (lf 1153061708850118878) (lf 1543577607) (lf 1543577607)) (node (lf 1351717) (lf 116557896908816) (lf 1351717) (lf 1351717)) (node (lf 499755) (lf 116559910174766) (lf 499755) (lf 499755)) (node (lf 1826911) (lf 140747555733526) (lf 1826911) (lf 1826911))) (node (node (lf 95117487743115) (lf 3309861) (lf 95117487743115) (lf 95117487743115)) (node (lf 11745452171) (lf 9372026936926361485336) (lf 11745452171) (lf 11745452171)) (node (lf 46734412161093) (lf 112163071557696) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986864231) (lf 1900648) (lf 7986864231) (lf 7986864231))) (node (node (lf 97316510998665) (lf 3318163) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737416622097) (lf 7084324430306089467934) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535388921925) (lf 76974940848136) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 8707800052675719594040) (lf 1957999) (lf 1957999))) (node (node (lf 87421443301511) (lf 85771570872336) (lf 87421443301511) (lf 87421443301511)) (node (lf 6936804533563976614036) (lf 8855247897879028072492) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 7674674273965792755724) (lf 16309215443) (lf 16309215443)) (lf 13651122103080490516530))) (node (node (node (lf 11208417415) (lf 17248952545) (lf 11208417415) (lf 11208417415)) (node (lf 1026919682631049348) (lf 6715326495137909162008) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 4094074925) (lf 8855355988668131672116) (lf 4094074925) (lf 4094074925)) (node (lf 1585337444088922204) (lf 127553416003606) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 7526974222789667537028) (lf 3211569) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90673421238059478307602444) (lf 8855211860285916020764) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1026937276964839556) (lf 139650862661696) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9076870068535266164902) (lf 140748495257636) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161207443) (lf 3309929) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607919) (lf 7527082316872943042590) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510062301381) (lf 107761266884616) (lf 121510062301381) (lf 121510062301381)) (node (lf 1144046262788341934) (lf 114362497499206) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7896026202252887867526) (lf 7822194185559232315408) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855654) (lf 105564659515436) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653364884) (lf 9445408583757311688718) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1103514964915290292))) (node (node (node (lf 84122371432581) (lf 3514795) (lf 84122371432581) (lf 84122371432581)) (node (lf 12416508069) (lf 95667712540696) (lf 12416508069) (lf 12416508069)) (node (lf 4228309023) (lf 8855301946572114755638) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 101166881374256) (lf 1892581) (lf 1892581))) (node (node (lf 96216999387271) (lf 3522875) (lf 96216999387271) (lf 96216999387271)) (node (lf 8707709976289488437388) (lf 100066027552796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 40136939708425) (lf 1671244) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241481) (lf 8781532981377116962864) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516339626131) (lf 3342711) (lf 99516339626131) (lf 99516339626131)) (node (lf 11289920813158069854226) (lf 7527172388865490616350) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 44535388905489) (lf 8781478916191355863048) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722499121) (lf 9445777915210640457808) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 828746454143238280) (lf 8855247882485865283600) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651925142) (lf 9371909854331165917228) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951430) (lf 107761669537806) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16577650871))))))
set_option maxRecDepth 524288 in
private def p43513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x210a447c97b111d4506005800703b144fe00381da913b25ac44e513d80ba13ca89dc7f70ff207721e4c251032e0f161e4844b078944e631891378c9a19b289ac1c30caa180a899c1890c72177a898c593224544be62a912d88b2116c5e041e19d2a07b470c41dd83c2003c0ee507f8ff241fa895c4790c8a42b2894ce191d2a07a471c512782ae0662892c59f2211448e318866c8e7b00440628fe08e771cf4340873a91a725d44695121843a055c7f048d5921e235288fc6bb0dd5447640785dea2370ac418a51198d62097a88bc5d30c41445604e80dca2271d843d951118892443e328823aa21b124c24b827aa21712441fd510990be19ca883c15703b5441679e8f410eca3cfa881cf751ee21d947b950bda17a1baa880c01f05aa091a87fc157033d43f60ca83c2a1f7027408550f9813a038287bc4550f931f241c64f0f9e223c4c3b28f0ea1cf060487350f58db609ea879c8630ce515462458550a1e3042c15d809d05f943be318863309bd43b61b18675886a12ea339c6750c2a19ca47fc995088e243c47f50eb87c243a64c788ed930223b2873c639043d41b6358906d0302137a872c2f705fe0aec06f50bd92ae42f427250e3886a12ca870c6510cd9437e04e80dea1bb16ec3e650db813a042286cc8390eb1435e15d8012922f010c48b50d587aa099a869c48b0965434636484e4a19f0e0422a50cd806e066a4adc6d70d1522163ae888491770a5c17a48879176261444348e192b625ec47050cb8dd2432613290c78eba255a496c93f125924a685e8928922f1394037891713062212862c00f00220422861c2b9065524c64c08930a18300b426e50bf88ee129285ec983122d42ee0298092a1731a4c28384c6a16f1d6c15c84548f871f0c31048f380960f4c13288c1882223044c188f29b27364c09281171bcd364e6c9811f1b5142d60ab819aa167070c858c6550479039e32b849b1089038e071800901cd42be2c1812c9fb3124c7ec50ada13e197a855c637099215ba854c6531016210a1f7c84107de0cca853c47f035608aa852c48f0fde428e42b8842a143198484fc4a9213b25244a5890a9a73193c69c455185720d44198454d8a9a18342a84d3990ba34de247884499b319240d68229097b17bc43d88b08347336469b884d1a7106760ce800b034512ee25e84490975426e01b84d8a133170400786030c021b64279486f8022003c32a810890db0014437886ca12f1c5c29d50958142155c070508980c24222849c7ef1086186c3e650918cc2423e41a908d9f7e2502807c351201d422e4a2889f9302227a844c5fd206d421e24c8846a10b1a8c26b50838ee21adc3765081884a20aa83fc495108117563ce810e8ba317442ea86208cf71fb433d86eaa0fb0e2422a507b8c6e15ca83cc7db105141de36784f4a0eb0e041fe5073806e067a838c01103b541be0ab81de91eb25ac47a506d8072004a835c5b90c4141a6354856709bd419e8318958a0cb1ac401c84daa0c7261445d50618a2a417e36784f2a0bb056422a505b8152004a82cc0a50211415e4258c02a0870eac35787c50fbd22de1268012910322dc3308881129922b682188aca0ab1cfc19850538e221d62828c27b0dae1b6c423504f8dba13ca826c15d03b1412e0ab81d8a093164c33650478c6a3eb2822c46f0959410e4c58940a083064c0c08012a07f05f40c68012a07b0ae419844ad8c7212b281dc6370bb940e60c28012a06f1b6427b50358dba13da819c6dd04f540c623484b8a05f18cc2c9856ea05b16e42f1488d92f622324b2c97b12c940ae319856e9267262c4994937914a250a468c98711a124d64a5893690f721ec49a50298c7624562348220917f245449f88bea04f1c242954faf8c763eba812c1c3040d408e15c8ff6a04310d480fc70910552446488898512b140763888738a0370d5c806501992e21e1a80bcecb0ed63b3280ac2b90659404e15c8735049e0bda808c6870d121d624c4c67f0d021d624b8c989131625c24b9c19709aa179243ec87d12e5403e23384b2a01b10cc259500b88523eda804c43d07c1401e20284530669401606b8220a0070ae417d50018a6e1882441c88311d20f827efc4751fbd3ffe43e889502593ff648288a5930e22927fdc0e9112f242c096887f90fe225a7fcc46b05720d3c1258ff70aca0bda7fbc24b08d60bd27fac10504750e861d08ff3920a23964c388e49fe316d42f74fef869612a27f6c6d51fd701842794fe987023f9e15c846b08a93f960b281f09fc711b40c3821e9fc3088410e846d033d3f7e1bd83e09fbb10841034fdb831e08227ecc1c104713f5e35684dc8ebf22e43aec9831181043e3ae86850ebd0436086800d021d253e4ca84a5121b2204486486b90d6253c33e4fd588423f4e03c8fd1838a081a46dc97511b5235e4c588d69f9f055c0094fcd8b72177a7e5c05102113f261a5847909523f1e1168fc592063f0e4c588ac9f83264c45ac94b11693efe4c589889f7b12cc7ddc44b07f93ee62138fb788ca12ca7dac46b05ed3ece2548fb19312262c4814faf81b63eb623782209f5711dc22e8339095202bc48582131f5321fc4554fa7815e084c7d2c12d114a261c44944ad8312087a255c4ad087612aa7d1c62908ba08427d0c64508f208aa332c0910411198e33286090cc53e7e20684750955) (q (ReplayFast.packedGroup 6 0x42be05980ef067608b4857925b912a22ca92cc69d2455468e0fb91068a3314648d14fcf80b23f3a92bc6c904c949560ac838ca423016c908525382b60662928d211065207540884447862a236c223524f8c9e210a4afc05d22d1100e201895f0d7a1baa926c02f12fa0682925c8f7119e0b728bdc68722f548e63589238a493195411d524788aa1f163e2838ca48b23d4208524380661362920c695245548fe358803909bd48f60509096a4771c641624071803a01c2372c6950d6e1dc4372922aa47300e426e51478806451a91bc6a30a3646fa8e4c037239146fe01991be8d370e5c34d523580c2417a916c6cf24591a6e34d8248a46714d438e523187020ffa917c06f110a0992916c515227948ae00f82cf048d488e01184fd24460922470c38109220ffa33bc34d11c219da914c6150c05489e2359002a44b06f40b146e5a0c61b92911d06312b2447a910c61b0cd9487e3ed85e0a43b00ac17c521b88ce12cc22882faa2ef015c8bb5219880e080a90bc187242b11b431d821ea4270c7c08550058d7a40122bbc8eb07c115c62b886190aed4846194920f8dae09ea841c157236a441a4c2d0831309483624983fea41710742595209891212d2903c8d3088d48161c083bea4070e2486e520185821a2a372c9590dc947fe1848748a3fb176426f51fb861227aa8fcc6850e6d027e38c809f058947de40a8672a3eb123425c51f38fb6176a8f8c61b0bb947be24a8454a3db2e440d58c94a3d7404440651e9914a3e8a8f3c44d0441099e0258266a3cb122c25b51e38daa13da8f0c6310bb941b621181dca00b40143c1906ca3bf126c8eec6570475476e319856ca3b3060c0b14985804226124b0c89112c121c643880f4a3af00b48eac6a309b5474e234821ea3a3123411a51cf8706058a447c38702c521c64478870a39b18dc489c5dd0c3e15ba471c61d0cd91bbe47189128ddb109420046778dde19dc37651cb8ca208da8e4c5d91fad471e02b84f0a347015c83b518f8cae08f28bcc5370151401e2489006a173114c202508392223fd2836d0c71fe9404e7e1822aa00b011c8c7492d925a257a7fac6930dd13f7e35d878309ca24a42c74949808e25227d3d0d11317453c8ab49879f7612d24c2c54521711f0641687c11055260e35484da9303218425d497d817a004a4bdc865097525de249910e92eb218c25d49738c6a11b4110496b90aa19ca4aac6350439254e32788550c6619c2444c50511110fbe24a83ee9297118c7d349498d7a420a460c041118124fe01c906c927b017c8d1493b809e45e2495c63712e5249631d9004924710247ef4921892e3fd2487c34f20250556487815491e3243c4784899921e2262480c94b129122864a588a090ef240443b48919202224244dc93f113521d649f8874923724fc48d491f92ea249244ac9751129239e4c088e69197261c4654879930e21e2012c987004923ee4c389228c27262c30948e9931623a21bfc96b06fd23e64b5897c91c725ec4954873930a21ca434c98310d11efe4bb87be8cfb255433e48cd92a619f2309c93b0c25232e49e86128a672484299489b923e14ca223c8fb088d21e647c844686ff238c1bf42b7919a0ada439c8cb056d055644d8154804b21e4012400590e60012438c871000921a6434800490eb21d4002487790ee00128e2c6890e71470e36a84eea38318d48705157809e455a880c6992201434602790d0a01f122c80751858db24612854c495215140ce0319032a37f158c26d51bd88a611441fe51bb84d607728dcc5b90bfd46de0dc8012a36b03e400951b38f82203217fc3ad08a90be617c844d05fd46c60b28202a35f144c27951ad80ae13da8d5c7650dc946a600880dca34f015c8b4c6d509e53fa6354916891fb12447f448ab9156111c4a588fca347055c8d148c9920223228d2c6170bfd468e1fc81dea19314dc2b95083a1060c1c86451a183be0044085519f8ca6421a8cec6d30e221a2a848c643212142f634986bb21791cf631d873ca337172c4a1892f930e24ba8cccffd0945465e0af85c4a06b018c81a519582b6188288bc5d7222d19ee35c867a84cf1af4133519380be0fe487a467b92c225fc33d51918dba462a8c7c6bd22a946360508620a317017427b50d98e2243628c4c7130c41461e3888736a2cf17dc8b3518580c217f427a51838c6e177a8c0c05709e5258e4c2896291830f5446090d491ef262c47b8446a2ff123c42d84b8a2fb1c643ad517b8d121d6a8bcc3d322ad45de367851909e517963ff84008bc3178430b85e4a2eb1ffc30251738c7208728b8c6810eb545be30f861d0bfd45b6226832a84cf0f4c1335169806645a21d8c3b1074e11528b5c3e908a941c68388108a29f453c48d51698ad6136a2adc5690ab618828b3c5f10c4145963f7868a92a326144a8867c92f3260c4bc5163813a04d408550d58d8e43528b0c7110eb541be0fc906ea2bf1e34365875aa2bb2294457515b858211528acc6c707b6099a8abc6c904cd45561828264a2a7126c8a8c6570471451e4af86ea85d3451c46442e185d20b8422a514f927e231a8a6c61d0ad9452e38485288c0f144c86046058c0a186c303504f80c6413a8a4c5b90c05451e48089610dcd222688f804312be01c4201c93f11111006200844f08054516013813321f1450e3ad876110a6) (ReplayFast.packedGroup 6 0x45963fa9164a81b126c32b80e710861d3c8b2540b819e11bc125842f1fee0ab4229807501020efca04c17f21ad463e24d918ea80f00c4178825e888315642b3862087cb1a9c4ad43e387ca11041f154058dba13dc32a910da21a08e2a01c1590f8947f601b91fca3571a3c8d5540180a6055c0fb81dea7ff1c4436a8758a7fb001c27953fb899214aa9fcc05902214fde011869d048d4fd60138012a7e7017400953f1a7e226740b689b4a7e305d40b88996a7df00c400944c78d26131a9f6c56120c94fae20c843103b92216369875a80df13e40374263910a098a9f4c7ab028a16aa4fcc9d9017227e24c2c50713094f9e325822ca7cb001c08846ef8dde131a9f1cfc5094d4f8648284a2a483234c4844fdf93ba02e451248df8a023f7a1a6d24111be0d329efc56105f549662a08612917f008c34e88bf24b1231e354802d0a3a231a45fc8bf098d457e21281c90ffe0ffa50ac71122bd27be34f87110f1a1ce24f4c70920bd275e4eb89e113b60cf450a49e186720d044f049d793ae27bc1a389e8a7bb10641e153b9806a4ee29edc0b913ad43663c786d321b14f6601b912692b71c444ad491b84ae0bd2463c56109b5139e463891b09cd4f5e3b286e68177025c08b80baa0cf419c88048dfa0c6237a9eac64527254f4e23c84a6a28f451c03753d1835a08a29e7c26d04de13da9e6c0b904254f2e135842105554f260c7842d04091cbe394872f0d154f1e35486a70bb54f1632a87ff03aa180a9e1c8ed120d4f0638b8620a77f18a4950521f832e487a9dec595099a14aa9ddc1cd03a6004a465c6430c52232a9dcc3bd270d4ede15f8330a76b124c32a81d504714ece320864319ad4ec629585250d9e13da9d7c62927214eb624981c104694eae32a81c3046d4ea632a81c304714e9e24981d104694e963149391274724dc32f53a18c524e449cfc9370cc14e764568662a737198c0968899913225329ccc6f309d2148a9cbc0d704454e5630f861d0c054e4e11682df915a197a16dc2df087e0b6a9c8c463015e084a9c7c7130a754e361ac814e8b9f16d42e7532581160dcc992537f88b60ce49bf52e1889a112413692e0a717022c1b98150a7131a243ef53878d5e097a9c2c7051055184613682a28a7f184429f85cca7071264199c7f70ca6210a197c33308a20cba9c0c18922e54d2e236934aa6ff0ac416e537d84d610029bdc85926db1d4c9b6535390164d4a9bcc1890bb94dde1359375a37a0cb29b9c1c7040d4dc6352825ea6df193c42a936d893221129b5c6351fc54da6068821ca6cf0d6409b833092f70dc44bd4981886626029b2c5c102c54d8e430928093030dc44c0501b8916406a9b0c86325114d7e245846926bb10dc43184b6a66b10dc99a535b86ae12ca9acc33726254cc62459330845f192c24387e9045d4d5e2328429096d4d563a19350a6a707241ff5351890e192c41a534f8c9e19ba9a6c48b06ba12ca9a5c187043540662c09018a65b122c996534982b64d1e3e385c4a5830cf4960534588ca12da874d0e9106d08be0da88371f8208ba82ac0e920a94d0e2459341885612da99fc43d07b949fe21a927ea67b1fe442148dd916a237299dc86125514ce63189288a66f09ac196533588d212da999c0d120514cc61ab84b8a65f122c1af84b8a65b0d74805532b85620cf416e53298c9e21543375039811610e410381470412055c02c80fb20714c9e429875320fd4c9621c93238e0a0ab2990c08b263f10b4104531d834a17ba98dc27722154c664018809262f1cc4395868aa62b11ec419520b8912482a989c43712e94a5e4309296a62324d42f7517f86d645fa987c061040d4c362cd86330cd94c1e0659306a617092c1df53098e8620d2983c0bf00254c161b2824b05454c0e1c083c2a60318742b952ff8a6e15cc97ec56f25f71aa426e52f98fc2069420052f784e20fea97ac61f0ae54bce8748832a5bf217c96f52f1831e177a977c635208e087c01780c302f2004a976c8ed11614bae35684daa5d318d410f52e78ea61264196805b06614b7623792dca5cb193c33652e38b7a058a970c0ff06554b7e2d28672a5bb18d493a52db886601e410352d9886e12da96bc24b07814a4e233835125254b562dc8600a5a7033c10d52d186d64b3e43092bca59b169469152cb886e4b261b184baa58f238c2b952c5831e0f0a961c05b00254b063a19018a57f1a0c93752bd886e12ea95dc5ab0ce54ae643084b8a56f10d44c052b58e66034c17d52b3909219d2958c48f10ae12e2957c0612095406680c8834a3d71b4c8f552ad8912107c25952ab8ca23f6247fc7e906f623fa954c489083e12da942c49725094a9e2438833254b3f0411652a38db213ba950c16b04214a7e1e3929d88a60bda94dc64f25054a660ca821ea52f10ac25d48ff91fe20da94ac35d2527122c25c529189160cc2947c7e910654a364319282a5170dec47b52898c9a19ba315c45f0c5602e4943c17504294a16080910ea50718c43375281886649fe1b784baa4fb0dbc4318674a4f704041984935926a264a93cc6d9230149de48f854ea4eb033c110527385ea0af439b5271806e260a937c6890e6d3ede24484131f6d49b620f84baa4d7121c117883324d30694933c7e107fd4996135832aa4c718d448a52618c6a088292fc06109e14976244841d096d))) (q (ReplayFast.packedGroup 6 0x56063a194cb1f833f049a852f783a24bdaa20c499288155fe3fc9420aafb191c984557b892e3f9aa3ac73128e955e606a82f4aaef1ffc0ea83feaaeb06ac1f0557381b65572a59c639296555c632590a6aadf11d420684a6aadb10342178e9aaad755a40ef50518cae126c82855698706055c1df472788a60f1a391c80b108d19e639386790e45559e0e182028e531ca491955658fb6063c1e255638da62032ab0c7e10e7e20daaafc0ab2abb092c1b382f8aab71c0c29454418eae1d54a2055598fb2094c1e255578e660be2a06c0e70e965032aaad50728214c763f0931caaa709441df4fa581623e92aa8c45105f9553e22e9410aa9b185c300554b80661772aa4c05100b20802aa3c7091059529ea538994aa8b071c2758604aa87516caa0cfc1045549a6a2d9269045554fe30b861f0ae954f645283452a7154ee38287b0aa73241425455378ea6039a82ad35120aa4f9aa9ac1a507fd4c0630a9300aa67188c7f15531857a1152a97c46b04b21f641e054cb8c96532a43fc87f025d54b63818828a36f06fc8db54ab81b652aaa95c2590fb20f12a94c85320fd3ffe7ff88b2aa4f06e497155258e0a0d9c12582a4aa4716e48995521890608b2a8fc3831fcd53e608294f8aa3b095c0c583c4a72f06449cb551b854a0154156551981de120ca52551791a622a2a8ac25721bd544e11d809d29895446235873104b20bf2a87c6571fb1543622a823b2a17028ca62550982fe064400954798c2a088a383c70728f1541e7fe84a8aa0b18dca5d55039f8a12a2a80c4c90ae143f623690fca9ff14dca6251dda326081a828d05100b647728b8c67f22e14686a1087f9234153f626591aca9f7114c22683c0a9f3040c00954f782f6004aa7ac5290ac2149aa79c38129dd53c61c287cca9df09ac1fe54ed8e1220a2450c8a1121553ae1c287d5212553a612583c4a33f1fdc8cf54e7869e0bdaa72c3830025524631b84c92922176aa55c63b0445202640494aaa9c709b4082832ea53318ec2369299124a087c490873d29c305fc009487f90fe242a162c5350a6e0b12a6fc0330a55535e10f94d7044153769008454a9b700c488a54d980ba149aa6bc02f01c15356110821f005e43e2a69cffd0955534697683e29b27364c6d28e8302323782a67c1231b4940f624c903ca99b0e1422a54cb81de08b2113c1b5044d5206a4083c6a96f11aca5b54c984b20be2a63d3e3214d531611c823b00b2042aa61cfc50945530601984dea343195c24d9421047208ec3fb8059234152fe00881dea97b16b475e51ad8a5646b429154bb899215b2a5cd421110a039aa5bc2f7074b0e9422a54b58cae126c42354b3832a088aa58c46b0c76036c11183b305f152be3ab868aa95b0e9417e54ab90061a2aa30c63928c152a615e9232a94f243425354a58c9208b2a51c8a52821528623780db05f5527e3aa9232a93b1d4c1aa87b0a937124c22a541b86ce092ca0d83bea9330694101549788da4a62a4ac1b52927192411554918c3e15b2a47c46b032a036c111548d831e1782a45c1952909522612982aca53b0d9c94e548786b64b043d8548589921782a41c68b28fa09e41fe548188a60bf2a3fc3a905f951f63f987fd0d1548361c0920ca8f30d9ca3c547b88da087aa3cc09128ef092c156547588d60d5412c82b905ed4b063a687510d1542be24190ae91bf1214960478d86b61e32306c11f11bd14fe306853ea4a3017c92852238d3a488a802c507200942f627e90bc8e7b002439e53dd8fb64f72984c4852611511631c9444a87b0d54a1e54738c823fc2a02c063280946ae35b91aa93c30cfc4f05353892a4d4a9e8c5b926f14b5e32493d0a54f192c95352a188c24a8295ac36d2569484e23592d6a2ab04f49094047808e4552a35c34f28d551c623193cca8b7192ca2d528f89024a3a92bc04f24ad4b861ac92e0a347014c8d1527588de49d294cc6392531501e246910ea80711a425651fd8d56501a8ebc3ad2805467635691fca233147c8eb4d3780724462421c48f1a6e4674421546d890e3f0c7df946ca8df12349d4546d8c96516c11587e1034a180aa35c4990eae09bc80a54698c4e160433053cd8c5e4f32a33c62f23324f32a32c6510cdd518e31784a71ffa4f327f4d0651fd20bd2a30c21f04420274820545f84e20144153545d8326088a9eec381032a4f72a2dc487106551660d29012a8af09ac885528f8c8e4a3aa2ac7f30ffa1cbaa29c64f092a210aa28c6330b3219aaa27c45b068a128aa26c62d2721512e3258fc31f7e08ac1eb8832a82318bca085449909e511e321865ea88b06543ed85dea5df11bc977478d84da0a94151878d00a20cbaa21d43d28831a2c1c28fe6a87f033c9a5543d84de1d4480a543b9282197aa1cc0d12701502e1b68705281550de0d58fa0a86b1fe41ff54338c8218a432f54318ea650be42980e6897b12f4115542d845a496c097542b8c9206b41155429a012128a4a5c3491295509e322884b0cc242444a0873f1f861544074822ca84b197ca11d08d106549962489264a843195c24d8842a83f185430d92f18fb64bc2a0ec1c109260feaa0dc4530896092c17b52c3865a0cc404e92c2a53b11ac217824b253a4b5aa0cc45108920d9c39982faa82f1fdc4135415806e445c97d54138c760882a08c0b10425503e24c87531081) (q (ReplayFast.packedGroup 6 0x5072b6bc24f05f159ae204966aad8718dc2ba96c30ae55b563b68e86ada7093c15256d188721c1415556cf85ea1c443558736ad9b182410856cb8022003c08556c98fee4522b63c7f9108d5b169e08884ad8713242d752b188ce0d4495856c188160f82b5fc46706c64ac2945c47d25155af606c82f4ad771f2c2e0838cad7321249495637890e58dab5bc38907f95ad61a7826b09223f02b59c34f04d65ac62489014a94f11eca5356af8a2e024ab56c5c30f9943a624090e907cd46ce41591b310595aae2ee85df0fae136ab54c5af1d795a9e1c58454ad4b004400580dead47004406f56a19f863efc82a569f8e7e20c2871c48b08ce0d3c87148378c8e20daaaac45d2aa90e7e1bd8409073d5a7600384dead37103caec92a0ad33093404282acad2f1ffc4155695849a036417c5693804e037a806c48d20195a460d790eaad1f0e1c1ff5671ace2240ab46c7e912455a2e0d681f0ad0f3f0c7df93e726a203a4b434897912e12aab44c42307f959d6152967505555a1e39f8334ad0b039c18f91dead070d5c1974723892a1c8aa8bc489279b106c25a520788960ffa16bc3950726481c16b444588be1112995d32b2a2e4f32b3ecfc5292955861359006a6eb121c3258357091609ac20d967d26ea22d44248993096a112c22683fd2ac20cb2b40c371256559fe38482aaa6eb12441358357083659f445a899328b64d443f0873f26e959f620d8357090e192c9f3822b01d20694b3dd67b24c94ade1b892b6acf7114ca2b5603ac06229ab3cc8532afd59de1c39456a89f0c7c1bb4d418b7a16ec1c648ff88ea513a191c3231a81234e23e87430c8e23fa222c8a3115223dc46984449f7b09ac1ab848d1f7959d60159386862309841884445888a0e4416b50eb89021fa4875928eace70d5c25d50dd8fa6437218cc319237959c67e193e6862f3f0c7df926908a64152189c31708860c4a352c6a505f154062ca9500acdf58b430f90aaacd759ac491566d8fae1f4ca57566ba786128ab34c7d71059599e230862d02ea0842b32c475094d41562439054acc700a40cc549588fe5252b30c5b92269597e0dc838c8d9b1b34406565d914a0842b2dc8a711ce0e72976c1b50c920f84976822a9fe70d7c24584b4873f128c7f9839eacb3239c458565780a2042ab2ac48b06a212d2b29c7d70d15594628b8600ac9f18742b7411d823a356a16cc45b05b152be3aa94aeac9b001c0cd564b9c06372c08a8d84ac930f0c01a83c0ac8f0cc4196805b21b55916006800701c1590e32584870455512e243944aa7cf121c9f3563da3be125cb1e84b8ac8313540cb903aac7f18dc2ba861f0bc558f618f80e6ac770d6c4335639a096087ab1bc4a71f8a55c29adc46509164d6ab1ac4e90a5158ce15f80c522f11a8635286a1078958c639f80e9065d58be2dc962d899240eab15c1d1263558a63538738ac4f064412ec25d0789589602f832ea94f529c41a478590fa1e12952d351090e192c952562380a2436ab10c6ab0e71587e137832e906f1fa441b4fa99f5220d2b0ec3810fb21f54a41561b8b72586631b84c90bb5585e3428738ac2b3efcb0a873f26a1585623f8fc31f7e4f9c1ec80e911ee0abc198561383a2072c0095611a3460a8ab07c6371f990f66240864b28b60f64115560d805e00c41e2506b8c6e41aa91dc49b2a2536e6003810a9a83028c91d41239a82048c08a811d1b714e5e31d846d272d582e2e08620aaa711b40c89552ac130f5c0f7560788b612a2b02c8b12c07227c0f854e1a92e11b431d9217124a1cf4a70947aac031f3c0b285ceaaef124cabb55ff8fb643f2afdc7db0c7257ea934c64b090e3f0c7df9268a67b125499e55fd877e1abc1e152f789264bdaa4dc381293557ee0ca8fccabf30a94156805504f50b1616284548253496c09455f78052066aafac47b095157cea8b82dcabe301640ec55ef85620b5aaf6c6d104f557ae247885726ad57a6381882c862b12143a18314abcf123411d55e58c6e15b2af1c58b02615786453889f03dd3ea67d48992abbf3efcabe55dd8e0a1ee2aedc74f10811ca63a58728aa37030c175951b002557667fe84a6abaf00bc87255d58b6a12f632484bca9cf0ae4a7355cf8c5a573aae9c6f30f655746316845d2b9f05b410855cd80a2015419555cb838a4c6aae4c4df247e00cc17a55c788d6095cabc559388d6095cac955c5891a12daaa1c7e1034a550aae1c0b1041d570630e80c3015153c62df87f10faa53c2adfc0e7102e52d2adec4870c9655049a84fc1890e3f02addc38107f556e611c8059047556de235819101aa086aadac61b047143ee1868e8a9b2b43ec11a4d758e6e4392091cd471b2a048c6fc4d419a8e350408c8d74ab67014c0ec55b1804e024aa47c639291d56be4c6928eab5b002408355ab80a243eaad4c0ef035a377aad3c5c50c41569645a899328b5568e3248487251e06d4aa0558189065602ad0cec11d861d9475f43a987521152acfc16504095676235825703220efaacdce6503d6363aaccc3810ff20ff2acbc7090551565602981deab27009c17a4fc185720cac80a80e90e7e3f049f35591891a12caa86c6572a19563e24583631f71563697683e69b7736ec6bb81151bf5562e78d8f170eca3c62ac4c4f90dd5561e15682a52b0b015487a520f80aa483aac1c0290789) (ReplayFast.packedGroup 6 0x5f8e2308210afc31214a124fbd88363ef2accc4192b31570e31795c2aa4b10e4aa3548b885e54929bcc63926f118363ed948a8093012430657d588ba5f52113c47f044d59de2109676ab8b11a4ae2552782fa549aa4fc2c1293d4f7623693dcad5b18c4a3253bf88c24efa1c5c38b2d59509e2439426a4d7192c935508380b2420aa33c46328cd5f7e236950929ca0f1abeec4d123b2004abedc48118155f4622e97d0afb31ffc2ff508f8c86423c32f50fb88f611dc23a8c169de336042838d869bf73bc46f98e09060e37ea778cef121f63b8abebc46304255f562318bdeaacb10c4ab257d3801a001c0724bc5a8e22f12be8d5d9042548960bd9224af9f190c322864117415f3635684deae9303bcba457cb88f250aabe4c05f220d548607795209a87048c08d8117023e350a69ec127024a34f2be3c06109e95f16006800701b95dee5638660a983191445188a51f86250c116811f0cc136ee01984da9a7f36ec69f8d4b024236625a7c56b2981047608e977b169d0b0e161871c969f2d3c0938d4aaf871f6412c86b2969f2d3c70157c18c864282bdfc061046d5ef630f86190bbd5eee8c28236af73118c1085751aea2264aa11d4230cc15ede227844907815ed60c38208af67198c84e84aaaf63004400580e0af5f056c0cd551588d60bdca8a82faaf5b11ec84857abac1a437a869c46521a55ea60518454af4f18a458954b388da52cabd2c5d90add47662de91d8af4716f40f157a18a163d3aa31c46328c55e7ea84821eaf3b190c330579b81563fd622e82129977189c3128cba945f48e42b84a23945e15ec5114911ac1a43e2263cff51222131a912c5c124492b965728ad7067e2b42572c34506762b92513c6270c4a289abccd06509ae426c35683c4af2f1b0c47957958d461372bc9c625199d4bce22d8b4887cf120497983e6af233f14b034a1993ca27cc19c8a18aec312242459032963318a431386251631272601c89c8a84b190ca1254cfaec2533aad3c383070a569abc7c46d29ca54241e1578da32617fabc5c48305bd5e26216818f0cc95e16bc289c2af0f1b6c8c9910caf0b26bca3889ca958702c456157838c8a22041145781819a004a8ecc38323b15dfe0c185e2a44b0e0c912577d88f212a2bbdcb4f02395de63ee83c0aeef18a43138b1caeeb189c51641078012001c0835773a96a126c8c28238aee318a43128b2ca00b3a147598e791d7e37a48028ea0aedf112442354f7805e53dabb6c8a528e15dae7af8f710a0a361294fc46b253d5da675f86bb1d555d9e35484d6a9831aa4a604803892a200cb5b4d3f8236045c69f576588ba116c5704ac7915a08aa372cec31b563afc3728e84823b378408e8e8285bf191416f822a875f02cc0578ac6874b0ebc1d251ef870247babb1c1f7047127262358033006e52024e2c9c513915d86bb08da90242358abb0c125024e34faa67ce83299e356abafc407040d56ee02c805b2b755d760588ad6aeb7189c5c557598c4e32fababc46d2eab539422a575380ae053aba8c9010cc12d3e08d811f1b09272659f8b4f06762722778c309060a3bc2a09c0d128252cee2c18be8938b271459d833f1385271619c834513895d3e32284792e9b1984456822c87bf11d41ef574ba7c608b2ba4c48327a95d1e23b960716915d1631386251a095d0e30b8162a727191423c9392ae83392c6bb81e71c415cfe22d89e2ae7b21fc25554bf801a52fa925c2b1249541567df8fc305720d4c2489054ae77003c00381a0aca71f4cb295739a8e23ff4b03538d81164e32995c0b90e424caa3c2c78513215cde81f8208acb705d4b2d9666acb30dec230816b2ae259641ce42e185c247d29c4d3890e6d5cd61bd96e8ae67071413b8400a79b11a49e657318312088aabac47f2ae94f4631c93d0ae5f18e411044278836109c1c655ad80a256b4049572d884609ac8de9264ae5701640ed57298d56097ab93c05f04f55c9669b825f0d5615b2b91d71108a957c6b8c95f0ae4311a424796dea1ef0c8c87b5559885e5562abcc24d2af1111e1588446ae3f03540c2821aae3b126cabf833303bd5c461fa9710acd711d4b3542e1a84211a4ae2849b0cae08e41f895b923be039cb88845506460b8410d833320dd36e60048db8ae3700240038108ae3300440078106ae2f1ab43ef57158a4e16bab89c25f006a0822b88c15d0f915c3e2168251010a0a8a1e6c3cd088d5c36b4292bca5db0dec23f92eca50f1184943570b8872081a943c62d250d5c2635387deadf318ec0c296f8acef06ecb3b494f929e4a3ab83c7db2589234e15888d2ae0b06d48755345884e4d12b81c1c700a2081a222c02703fd0b5e22282d7042952ae23794aaa8bb18e423780d528b94b6624692d8906f120441b570181de50b2a65c48529955bfe23392a8adfb19548a4431789220c5ab7dc03505e95be606b821cadef0e1cb7356f58382080ab79c7f10b7e17fab78c7f10ff64c5ab77d6452b6153fe30e94feaddb15fc0985575916223b4aba56eb915e5ba6158845f10f147d623491f4a9431ccca50467586e219d2abac37b081655d2b73c42328ad5b960048011033d550e248826b090e192ca2b954307f95b8e4c49186adc311a424696df886a12daa69c40f29a64a82b5ec24d2d795b7620494c2adb71cfcb5956d9849e0bd2a0ec26b0842)))) (q (q (ReplayFast.packedGroup 6 0x651693c8600b28731845e0872118e558de2069636b28324ec34d593f812600a4111593d80ae10e4c9a593badd22412917c307002e48ba283c50719dd64e604e802f1f9d64de68e8c330e863462c9ac1412b6164ce08b834caa7300a402981f70125530623c845d0c52084c45294c12a71634e20798d2b0bb16e42ed585982da083abc0c34b0b1a428245bc2fb05ee027445b513f88a611341df434d859e0d3270ac0c12f0125f6064897c9b9738cc6ae81e71c291aae355895a99db002c89f4ce3b0b2617467145458a7a15ecc2e8cec8a871514c998dcb0a863712c99c5470a923d3a2a2cf731ba615147a9593182ca3e8ac97c41711c164b619b8407062d64ae2f58eaab2530d14b035927857249eac92c1012759648e1c09268af6716341a597b2a13b18a4a24909d30c964862c68662a3d347a44a1591f85720d4c198588f88b2647ac1ccfc31f7e3e84c479838b23f103c253591d883249a293dc49724f5646e3ff98d0b2334e4c8958309211d5d462c397512611645e32a9872b22b193c41f586588ba6192c15c84b3055644e1b1900cb217212cc85591186a20bd2c80c4893201643e2099074b21b190c984590b890a60aac84c4672035641e06782f4b20b168cc7b588d8c86623244cc8990cb9640e23195ceb203104c91858ff86ae63629adc42b26b563f6243942ab1f72184381882ab1f3123c42058f78e061edab41c26b2d0563d6234920ab1e71c8446f58f190c247d2c42d8850e6d63be430932eb1db022cb6858eb883a403abd6c84f2f593cf6424927e9e63530cbe54f2b9e7a3cac27e8f30a413119490448318c8620c2c74c48121216256c4a93beb00f601ca3858e784be0ab2c39c10130e5639623c97f4b1c73ebc2d658e18e6e539ac6fc47709515fbebf78662b1bb212c243908eb1b70594055820ea657118c9954fff9ffe08b24b7c35112dd636623484b2b1af02342d34fef88f211747f74e0f83da383ac6ac10123bd62de31498b6b1a75f2c7e293d2b1a3108c9be58cf88ba60b2c66c60b0979632e314845d304d621ec4380e6b193601cb3358c7836a5752c62c48f3189287e42b92809437287c2c08a1ab18b215c99a58b5b16a5f2ac55c4993155630e84e84a6b1835db44a158bf8c2a178ac5ec49b066562ee40f85e0b17305c4c1158b78cba24dc9df58b5915a1972c59c4832fed62c6232885b091e0dd421584b4ae03120cb8058af89260704918548d8fb6523294bc375252d62b62d68eb6b1571d4c19858a98c76034411158a78e12149a904c41324116276232989cb14b126c9d453698c764da2a1ac381092a50d2c51c4ff1acd628624d94c4b13f02341044ffd9ffa0842c4ec38108260f0ac4dc381082612241fd5899891a4d02c4bc7030f7153a621794e8b12b24dc3315893890a423ac48c79d01cd623e0d287e10c09566624a9598b11b160c330588b8fc262263219838b01305b4c045887902a52d2c42cfaf0e7149263ef882c9e3b3c747824f078c9a180276cc48d249136de7838ed905aa36da861c42921a525be24590c2912325bc07ac89101e9620e32898818c6a19bac3fc80f01cd61f624b93a8b0f7185410f587990ce3b228bfc46722fd61de77e84ff1e0961d67508eab09fe3592bbdc64508fe5deac39c497047561c616798468ebf1d7c34d586f870211ac985522786aa489ac1bc465306d61b624b8238b0d70d9412582f8b0d30d2c3c4586788ca12e2c32c47b094d537e01394de9e3b3c742f58e4a8f3f1e7c17c58638e221c54198532f88d24cbac30ce851aca046c6f4585f9d7e3acc2808eaab0bb160467042478d32091ac2dc425040561662bd858719f9615e28991c6b0ab106483c585382a228dac28c54319f948be0908041245d613e8fe8150b09b4ee44145245826a43e24aed24512b901c62858070a7af1a3c9eb46798eca19e2c25c7431959612636987608ddf48e42c9923e8d2f150c34b86ef0b21611e36480470ebe4fda865c04f219561162d2859901c636aac21c02b0549091e1688246b083003429d583f8d5a5ffa886c3ed221960f6a5f94c4b077066c9ab81a0b073213c98a583790c210ac7f95835948a1c84516511f8d2613f488f583388d2086ac18c6cb0dae0a9a865c6bd219560be4279449213a5992c16c16d2c06573ac15c743212160a62ce87330f69609e23c86452141428e24790a2b04b19442468238b04706ac853840b2c0960862358fe72a621d6a2fbc5f72545231640a8ec8911b011c05d888d1189607e068857092771d7c49d581d8eba455ac0dc0510125111e23e84469c47205440c8e9a87370e6c7115819aa0e3e8ac0bc63325116056ba89314b027187c30c85dab023193496a580f8c3619aa50fd80f143e15ec515580f8b12160c67154238c86508ac06c6370bb5286e2c3858d14355936007964cb0171194bdb84b6b00b18c4c025809841e601e49b865cb00b176c30d866eb00706ac23f82deb00318d411157ff8c623f32a40c46b04965202a56c46b08a652b2bfec43710c257a2bfdc009000e021cb9b5189a78e462439b57f9a2ba08aabfbd2a122ba50aab48c37b2d2159c6b3884aaafeb0d1cb0352c58702105c96257f3892e195c8ef97f1847206e4a7c57ef8f0e21f44a344a5868e1292bf6c40909495fae24c8840afd31b3c27757e7a11a198abf2c6291375) (q (ReplayFast.packedGroup 6 0xcb2d2fc1c1275a07fc07c80fd207d541ea838212b4bb0cfc8505a5b8c4e6232d2cc45b2f81695e15f80a8ae5f004c0cc819f01865cbad2ac101065d694e42b98f8b4a32154c8a522fac8633c28acc58d2741012e02591588d871b0c91752fd8c6619b430e943901a24bf4cfe5a4fa976187cb165a4d843608742249a4b8c2a08e2d24c7f72969691e74787a31d0569162cb8150b48718d489b5763af6e5d8c1e25a4188da504ad1fd0a71f8a3e7a18ac2b106293f1e22c8fc6b47b1934ce6582b890a60aa97ccfbf1f86192c11592f928b568ee12794e6b47307ac6b25a37aca63f32d1ad03f20953f3631c90411f9968ce4278a488e231edc38887b8b463217c9445a2f84ae5392b7bc1050206004cb0996f6b0871c141ad83f7b0860aaa1f9c3f707e61152438c045012e21c2c3dd87b04715ea61c3936484630164af8810b04625ea23f9c7f307120ffab34c7012cd1231641388c5105968b62cc9108b4570d5480155e58b265792cb5c237046a1854cb55a298016001c0ef5a27909e2a62d12da01277d688e22e90acb4431d3c83f5a1f881265fad0ec8532a5210943fc874b0e9e594c41359618b3a607a1cfc459073d587620c961ca97718dca5d58f790be63dac7fc63b32c1634e24598fe99c71164c6945458a8a338ac9ec517327961663169858b1331194c4c582986da60a2b48c40b2d214f5e35b93d6a15f19148575a0f86da683a723c6311c8d675e425990cb38b1094ceb59918caa6642b2ac4672ca9663e24c99c4b2ab002ccc7590f8912643ac2ec63130b950d620c9434a8a72154a29455d8aba6552a54c72d2951469e28b91a685af118c16b551b81aa546aa21d47528854a6690b9298a9071244a41503986b240e2469c45f11a50e7e23a839eac3b1244b0e579f88da5e7ab2cc40b2cb159ae22c966aaee7195cbb953cd89124f32b83c4312e0d686e1b892b8a81b214ca065a1987121f32d0bc1892955685623c9928b32f123c42b8332a2a34544ccb91deb427544c9c05a118b7a1772a50c2b92941630ec61865eb41f034caab434d824a0d32d06c49908a9641e2379906b4174f9c1849350b4130decb824fc788f25b74a4a411988ba11e432298cb095204647e35a0788ba6062be0c47b2f8168162309410af83213cbe052778e4249da7d2cfa52a9d1e463c887a7065d60ae2c6982ab407117431782108f0b1e149a85a01914a250ca1959ff90aa0ccaa79c41529e567f62cd92c6b3f70594b2e537b8c9e4deace6c85f28a1672e45293be9b4b67346d78da3b396368c1688da4ac63191485355d98672128a77dc45d2bb25742770d3e72c624d42717cd8f1cca079c7174e4d8672519a723c64d0cd5390e321883487b702bc10643d39c9a0f4c7218e4687a70f6c1e98ee09c9b3bec1e98e4cb3f33efc47b8303106967de430927eb3eb1914a9059f3915618aaa5dc595297567c621584b2b3df168489158e98e7e63a2cf6c4352a8d67ae2d090f2b3d3425431052c78c664b1acf3c1a521d565c621c9970b1ef167cc7b59e590aa62f2cf1c42329d96786318866ab3bf19240d69974b3bb01b40fa59db8b2619aacecc1a52c85675e0e485e4a7c321e49f0569b88c25a6aceac5130bfd5b2632996c8b3a7164c33959d18b264702ce7c4f30c09565e0489596b39b672c73782cf1d11672e16a82d31ccd0fee22483faad830decb6059c988124bb2ce3c085049a0a8ace2c753108d3526a7c91de9a871b3c8c54a1d943a34f62c48587146d048e0918d431a7a35240908d96b38702cc0588ae2b06b60d44f159c1955e16344d259bf955e160455159bd8662256c19559bb8b1a2e4acdcd4f9066166de006800701bd66d63ff972ca7c74f8c11559b3a91a4194ab259b18c8a62dacccc00d000e6662cd7c381082e0f0acd6c47706725ce2a81c479067e540ca9059ab892e443acd4c47b08ee32bcc6a8c12b34f162433159a58c4e160cc1359a3835a0b7acd0c497020208d2ccfc157043d628632b98a0b33b1fd43ab97eab2ef125ccbb50bf867242faccdc855269d666632891b701fa08daccbc0f91f9d6626234863524c2662410f5995847656e4a3059938c82658ac7fc43531fd66462e081cd0c05663e008800f2f1d66360d68e4ab31718a4a245989b04a64e4a035987815e57cc9d7553d88ba02bca9e97d6b30b103ccba5983909e623acb7c84f32dd1aae15c832b20061aac17a59818862080a448c8910e9165fe22e8ffd30c94f662ef93d90bb565f60fa88a1094d65ee0d28fc31f4165e6329883eb2ef19448878fcf047165d623c9605ac0a08aacb9d5ad1bb965c60458208b2df11eca12534f8c6a4d3a4bcc1ad2ba90b8e17182ef08a91a6e34d87bd117225e43f64ee58c9e043a1e9c3d707a63b92721ce4d07aa390a043c08700f6004a201c7ff03921812038c6930082100c038596d847665ae2248220b2d311949a659678d0a10641c086870cfe520aa29c7f928a5659602e84f08f871f0c2e887dea1031fe484059638c4a197acb0c4cd01ae15bacafc5b50c8217b2caec64d237119c6319859b0ce1656e0dd81c51c292b1e3228ac70cb9656642882deb2af00c417683b9270d655638980a10a75654e27986850a75654632987f7107d653e1b0832ea35f015c8d7594d883241d2ca5c02d09b158ee1ab963ab2932434ca3c4092cc9) (ReplayFast.packedGroup 6 0x2cc39082dc8f8f1f1c8cb594988322382a04c05f36ad4bde20a824b0702526c89f92f72b3a5022a4ec459329151aea35875309321c14429949d10821fbc98b497b886625ea99bc491266d6e3e36d880cada309b403c96d0b71b1c1421c9698b7171d2c3d85b89acd24592ae0c497057211bcb8f987b35aa53e48db95c1047561ee0dc817930f54cd64309334b70f189c6835b8588c2084a8e2c68323896e0e31986670c416e060168208b227119cc8949718e8625c2dbfc86328c96df6043970a911f6b5430d8179111d6dee98b964734556de60e087f931a16dde2668570ae3f11bcb8f52cf86be4b3a861c3512185233643a88cca03711a480d4fc1869e3f02dbac7052da2464c4155b738c8a2e42b69c3672da56dc68ae93aeb6df1d6ca5a5b6d88f611d46545b6b88f611e45d04b6f88f22dbacbbc63532ed52b6a569820b6d30aecb095b67881a3252d31c46f34c546a68d481daa2d7122c23382b922d6403adb2c46526616c8e2339b22b373125c399846b05720d54a3a9227299a0364cdc56ed80da5bb2af1c06d2bc56d8e1b19b4082574f9c92d812ab6c3148c36c91acb6bf490c84d8954a9430d54a505b5d88fa5b02dadc355057211bc24b9475299a571ccdcd2c12a3e66e2dacd4f92c65555e06d9556b4b30d14d2c5b57aa3e23f40ef5b558e0a41e2da9c47b2a7963c61af98f0b6a3642c6195b4f90c20dacc335b4d8c522cc2a63c40d298d2dbe23a8b6e8233530408c8117024a5d3ada5c86125254d06247885726816d2680182f50d560e241715b4783562b1ada2c31712810b8642b82e090bb21749a759018fc26404be4990eafe3125cbf899aab4c718d4930821f005e124cd31809d221d6d0e42b92bca7df4c5c9f75b418912106cc6c50e588d61be43ec82590e620be494f97c30f7200bc2b190e4aaeb55d4853552b886254aad9fc47b06823ecc9845b3d90be5192d9dc15d366d6ce61a0847721416cde02f81deb66b4b041985b338df21ebad98c10d1be16cbe2438fc31f7e0f6447b5b2d87021054aa15b2b830258b2c60d8c128d13f06237824b29ce0ae4ae38ff7030e10b41e283bf089e0e0c1c286a71f82256c9615b2988a249a2d93c8af131a516cb2187e1034a6402d92c86325516c8e1b59b2190c2545ac91c4890826648ad8fc4cd27616c7631b8e1509aa244ad86c6d936190f4e1e5905107a56c6e1259324b6330694b645b178d5a135ad8ac7ff32016c4e3ed961ab6231bec3dc5b0f8fb66272d86c4f721126c2e02e918eb433209437c9a190d156c262189b078fb66c16382882cb6071fec3f8868ab6030afcb095affa36a08ead76c1c32d916a2623b9a88b4f7123432a9aed1db1085e0e280d68327085c0c9918d3272518402e9a7ab5fb19549dd823cb4d31324d345afb8fc2428ad7cc61b0b7a0634a7c823ab5a35fd4d68890281af031406b8012b5ef13242cb98130add6bd6256844927515dcebb985feb5b7126c8a85ac7895a4e042258449019202f4d6d53798b2a4de2aa4d36901a218ecb7c8179358d4fd604e82012a924fd2d79c187244a4d2c4be81c700e60802d78c43904115d0eba193ab030a05e48da518d8caa16e431c823732da46349dd5a4da05264e48e952d388de4b4aba1c1c327524eacd26844f089203f410f974312f96bbe1ca8e94b5db64e411c5aeb891e216cd5c5ae9aa2640a2d73c86106d647d2d72c1c3030e66028e7c5c1039a05fc8e75ae38e9e6542c90c85132416b86237821ab5bb6b74d6fc08b03fd6b760dd81c512f96b6ea9391b5236e08d2cb5d1b532d56b1e1108449236a08d4cb681bf358e46da8dac0fd23696b669d69acd23696b5e0c484ad2df24e0422580c52a4e46dc00984492a9208d2d6ac49729f208d2d69c42535a309ac97c5acfb59a124c31c82350476072c30e897d23ce6b22d66c0fd274d6b2ed5891deb59341048b95ac78c3a479ad58c0fd35616656234848d33296b16b099400b5872184c4c5a4b891a692c8e95ac1909e129a170d89905c16afe2349abd891a686ad5dc41924616ae61ba9030a40f06949035ab78b364382d5ac86331016ace29a868aaee7477c4af9772b56303e48209368b55f19348a45aada07e004c26a85dca5fb5be497e5aab89de13c433f800709b56aa642c934eb543216427792a335416a9e36c913cb2ef11bc82380c3043e0354cbb5aa58b564702d51d1350c021fec89e5aa18e9e6452d4fc02d00ae024ad4ec85501cd6a6e22e840f23324a82d4cc34b2aa96a5e2068efaacd706bcb355a958f9e172ad49c3812aed4d4e1c0841726a56a460b280ab2cdd6a3e2d0896ab51b2434c725a8b8c6a19b2d44c33f2aa9676e31999daa09318cc8245a87811a0802d42c165350702341025a818a6e40fad3fc091040d69f642e866eb4f7195496a5a7988ca433ad3bcc3701de2e4ad3ac6d9235d69ce1b3824f0dfa0ab2d38d4f904794f8623d82b108b64f829f7c2b908960e1c17b93ef3455682e7e18fbf341569be2a9919520e569b6d2d9a6b926e68129bbc49126ed4de6264863703124de4d2789130b7a16ec39780c5010e1bcc2955a698e06165429549718f1225c49a843d79d2a0f5c71c51e792fa479c0545a67805e5a8c0cd5a65869e4992d31c6512c2608e2d30c5612ecd129622d84a4ad3f12241ab945726fa09ac22987e12d3e))) (q (q (ReplayFast.packedGroup 6 0x3ebc2d8c5b138196efe2d89bbe861b0c3473c5c0d94363acae05d6c90fee194c2dc85ff00c218e4afd945d08de70240c0972eb81311bc10f574d8c8a5d32e03c5ad37ae3af2e02c3d90435700e0778c30b8033ebc2d45be38fee194c91486030b826f8adffc5a91d656ff67d7819337fa3accdfd9bd6b7db1064df65bfd9f5e19642d69bfb90a63b227d6c6031f5a511adfbdbf50c096f2edfb9bcb22850ec63fb999109361c24295802921ae067c1d88455075a20a2defdbb937be17fadfcd8bd10a6638adfbc6870d12450adfad4b512be463acbac1ab32e96fce052853ab7e30aa491f8526b7df0d2c19f8b54b7db1254405846f2b6e47bc91882bb03ae073c0095beb84960d9c7da5be98c8a2e1a85cc2f905f609fc85c4cbd8b1a160c65e5be7885e20a2201c403209e6712a25c47b12822534a259be5921a6b02d49ca3f145a288425f857b1e9d6a0620c9a928327064c51c4fad8c0a48a42759a811f596f8e1ec8facb7c36f849e852298c2e48a2df0d2eb2a456f7e30b8faca8ff114ca3f473584b253eca88440587021012396c7350e5a1a2ade1dbc300256f763128a3eb7b75284086598388f6660adecc537208150562d7856f282a15cadebc58d0b0633f2deac80f102e0f0ade9c823076a20aabedc47b090a5f6addcc0c33771339e2c4858319cd6f4612d82f8b4e3125cd385bcf8b7e180ade6c40d081e3132de5c38d2a61654eca98620b79319fc3ef5bc78c4a34529e0d3c129516f162dc96533606134cc065bc3a1ae45e2670c5890b063382de0c64334b619842c68cfcb77303549dd55798c3202a2276c2b9069e55e213ac4ed04ea1b7addbc4230545571e2df87ccaaf311bcabc4cbb85720d3c7fb86112b8e32eadd0c1c9325d1846216834f049601e43085a53b4b62e1aca3c459328d401e0e39ba087b3030c1ec4cbb8186004a62dc6271a1d064e6939bb903263ebc2378cbb200e18e4a4b90e728ba087cb978c5b3073189c67f4c5b890e191432c9bb71562316cc1c84eb34a616a44339bbf94363af262dc9031282660cd2d8c5ab4a7196402e84eb00ae16a408e83551871401e0c99bb91976401cadb8faf2e8a33fc32286590b066234ba7894101d26efcc1c50079f5e401aa23c46f0c2e17047d6821f01aa067a803cab137765d1424386450cc22534486998318d132eeddc81931f5e11bc65d8639292e439ca2e821f2e5e5d64a239a53374a590c0d293e701d2121c32290910cc21cfc4a08fbf28b62a4c60c87e10356181463d8063200d511e3229a532a4132eeddc81931f5e32eca2389411f86590ccfa8c21153206acb5a8c80b77f3b2475988670f5a6184b57c0572d5d6ee6ddc8d26b77b160c6805bb983266ee46655bbb8b0633faddccfaf372a33fc7d7846f095a5d14243971f0c8a160cc46974f128225340748fc3307224347d081a518d2116425384073732081c02b90d73676004addbc64501de540cba78459375f160c6305a539f862504d2d8cbeaa37160c5514193b4a62e547d7865903261d8c2c69bb88327349c6658193276a11bca8d80d52b6e086c01a9baf376e6eb46335baf9f5e11bcdd79bb385720d3c17a551b99966ea4dd9951ab76f2a14636864332c625344868c09067e3e7c625551b9f5e064cdd493b52a366edc485890134b633e2ddbcab1376e30faa8dcfaf3752190c9da951b1546658c4a6890d376e30b2a8dcfaf0cb2160ca8d9bb990ce52f2a8dcfaf03265d14c46894d121a6ea49da8655156231a48e79bab376e30547cf8337049610bc382951ab76f0cfcddacf9f19316ece0c98faf375f5d1422c847b0c866ebc5519bb1881e630add7c45908f6160cc4697c1129a0cfc486988f14fd6eb615c835505e96eae22895b921ad6ea632a8497047608e40e694f8b74b160c65c5a539f5e6e54d299ba516fa2e2c5d485830c4e62344a6890d16ca11ec848873f08b26b0420496b316e56e9e2c18b86b74b2df45c585830c4e2d5c19f8ba92f8211645b252f18b7218dc9785b7b8d16043ca5453738026551440b9372900f015c302480186aa0ae432984990ea6663c400880736f56e8e3a9919eb74306f40095b9f97526e764258ba4b73713ac2925b99837a05e41015b95ab6e6e52dcbd0d708a94dce009808726e56e560c392252696030c00981c733016e4e524884b14896e46560884b15796d5ea378655091a08e40e68ed9091a56e4237810b2a260024b979832832711bc31c8fad0326087ad9dc0c3015218647d65a8181865e7aa8dcff72a363ed2d19da33142d694eb8f93ab0386195421c9567040e5c0c0bc8091002602747d686170c0249e430148818c8a2204cfa5a4f84de0a9abf5c00f000e067aa83d1650e9e694aa80d9f501de04a2a5dc26b08425ada4b0d2c10f692276960835b25851f46d9d832a8e835404a5d9a4f2f8a6a02375c45d2a0d19f6a54868a84874594bf5417788b211ec25489031f7e516c7e19643120a23940bb87d104860e7a1ecc0d5002505de7df93510d7e1f940d883d90cfa05dc43b43d988be3efc9a886bf1f861f94a2583d903620e74120c241048623320dbc1b7113a001207bc0f70e8225843755b2b8fde52ba493c5bd3655235622d858d0c4e02cc3909b9128d2183c2a78927121a2354dab5b9188b6250c4a688d1121a6d5e16e84432fe9465e0b881f085bb) (ReplayFast.packedGroup 6 0x637c59c864338021982a3fda810caa1f6c2dc846b35da5b243fb91df093652d42ff86d50462544c8b0947f2901572608c95c912862294ce255c98c520464ae48b86b7fb11ec23a8b74ab9362345cb559388ea2db25c6cb8938162e321d5dbfd0c5204645ca867908d6064c1d59c13057266e4a3a83552b92125c15c846b299a51d49608355065a66e41989515262e1b4436e9ba92b2670769f8852719dd706e23d9c1788ee30eae09c3ab37fa117433c9a8137be43ece099bdf350243ece0b87330c522414452955faabe3fd2e0cc33f1875705e22e9511382712a419f8c38aa232414452954f19fd1c9e3939510b8171634859c34b2f810eae1d59bfd08ba18a433c9c131a2a702c4a18947114a2254ae88d230b1a0d2c85997c11565705623a8c9ab783163469154a388ba18a4e0a864308f66f04bc08943294633f2e0acd011a4a326c23a9a98b82719e4d40846b092e0ae4a6691df233e2004a8f810502060c7ca579211345e53e47da959338231a7c1535c0bb24251246925c0588ea11dc60650f1a776454a1d5dbfd08ba19e4d4083ab21f643c44a6890d380943c633c9a81075643ecdfe845d21e27016254952b869630de19f8c36a1e319e41d59c050cb2219ca789bfd120a22947d18165021e52a4e058431038654acd81868b10561b3c30243ab8cf26ff48ef83ab21e2250c4528fa31a2a05b455850f18cf2477c1d59a8137fa704468a43ab8fee52d424d846b0386269c30295450daa042cc109161013a51fca4083ab21e1704622e9153034a2ac4c169921381b103464b5c0b88ba198c2c699c12b9e344ae02dbfd08ba19e4d409c0521f6702c4a1894d114a2434aa784a906960cfc6155c0b8cf26a04e0290fb37fa18a4e05955537823402e05c34b067e30acc468c44b80b6ff432c819323be6f5c2d68db92d96437cc528da9033602c470b8cf902da2a8a859c4970572489421881c3216653e4074818b040a019cac98337025d70064a08fbf2e2f5c5c59a553587021ffc24884192a696ffe4a08fc333ea2b32c86c9411f861964c6f8ac9164616b4cfa834b1d060d3c57458df8b1a160c58d57179672643457553c58b062c5a33cca390cf2332a9ccc33f31bd19e633c8193278a6ffc5928c690b0616342bc971719fe4e6469157179a2a599c67f8d23114622943819bdf0e663efc4828d273112651cc3287e11932101c20781d515624e54b8b53998e6619542dc9491099218dc9e093992ca54f160c993c537ff2c94314981982322e529e2cc690cf26ff431493c50c8669b43308943114a3e8cb3381651a2a58bc67f53c58c52606469385b9278a6f7cd769bff0696534c5585bff992e2abc23a969ab033349c314845937be3454691817506966064a69847508ee2ac464c9b7918716ff60c98b24911721a444546798cf228e2dfcc62902316fde3148b0cb46b18a459253d78b72194c3fb96c910a665e47f685fe922716e42d78ebd10ce194c3fb96c90bfe48d40308eb522d213cc8cf87231d72211c33f8685021a11446f39a770eca1dc475b8e830e6e0bac31b9179088268d44894679a7ae19e2758c4fd1d6119e6dfb82c737f214f439986791d656fee0778c18b7f31964dff5bf78cb26f0adf6c6030bfe071c8b45bc58a6e4eecb7ed6fd0ff66f12c48c7ad31216f8e63b8d2f2cce2ce2c0ac64330294f5e2c48cee92c701e410246799d923b043d4879b1d7e3b0c33c896312b24f5adefc85331796f0e2d78eb2b547070c32a9aa284b734f412d5b3b8fbe208ad70c58311016a4ebbb8b3902322e34d448b58b05f103c22c982eb41b242c4808662b38b553c5c55717838644d491488290b7e5c5c2b658e3805a260a7bfcf7f0eca3e0abb9c7f72ee516c632c85b0b14726e4b3389f6a7e34fc4c7184fd3145638e756850b1ac14fc674e8ea30a0a357a8a1c7f710cd27f62df872c934f1fdcdfb40c7b786031c00943a7a7e226f44d3816b13f9096e2c68cf4832711bc0c983a704b618e4a2e81890446030c80396c8a16f28dc843c581144920f622c9b388e0f10b438348018572683217ec46f00260f640c2822284b70e9c0c9825b039267141389be284b7064c1d38659210e0bf4e00825a85fb214c3fb846f2a8a1c0cdf1882b037a07e4e02425b8326421c429833308a265443a59ae3074e62942378801021a1fdcdfe865304b66f8c0038faf1079096e23781c7037a0f648b4916f2de602a498b868b200e096c17e5087874e1964dca98e3074e064c3fb98a50ca611bc85b954537c606f41ec8faf2e3e435c8039b3b021a12648438755075a0c7c39b9002a16f3ebc1d39bfd2e3e20f27d6c7df105120f626c9a92874f064ce05883d074e064c32987f710a66b8cca8874b0c0616fca238a278d161be43ec8822907b0e9c0c986530fee3eb4e0643b184360bec17c803521ad0e9e0c99bfb03260e9c1d886591f5e16b4e06883d03226fb482584eb00a61bfe29285290dfe137a41ec15720e6067c01490268763702430b83a708de086c7d79bfd144e064c3fb81a50ca617fc03083d902ba70342748ec90762211c23982df13990ec641e953108aa0ae48a143ad8cfe42da1d3c1930fee52d40e981cd0936194c237865935c27034def9bf907621b54839851130420eb41d38828b5c36ee4d7050b78d061a041c690b6b81f01648255c0d8cb2)) (q (ReplayFast.packedGroup 6 0x8248ce85269ef7148c2948f0f805a5f326c9d4a92ca5342e91a85fe80b7016c02882aa80ab0154871811883c307846b249499db2046202ac055023219644a4946f021a0d8c384843501220ab412782ab28ee5a64430999708ce043c68584eb20665d843ff81c922be678c3f98205070e1f7c2ec80c70b5a409a685c5270a5216b42b194a90ac26c0c17d86052a8a06f486b494982320d8c02a846712924ab408c8d0b011201f42338363086a364c384990d054a092c127810d2d96195424690d72a225aec3014d758af25d32685c46706c610d46c987090556016c956990c92930154384811906c610d44308d0b08ce19649568f0f00fa02244a49585050209ecc8688290d0e19fc3428d75018e55a40ab962f0fbd252608c8861332e043c02a86591a163c3c044807d08ce0d8c9568709086a13e442482a5047e092c1278f7b1efa3e044a485ad29526c0c30288290dbe0694b2997712e5e2204ae449499cee379c75c8e8312923ad27c0c5130a2e40127bec58d337667046338d251646596464b4f7b88ce1954246823d039a544486b924710513dd633f91f89e1f119c1b192ad0e1210d415590330e120d8c43085270a5216b42b18d3e9b2712cc956848d2be1172670c8ec50b923a823e6cd931e1d015608c8435201e01522d8c7c50f9220a202ac1190f9a0154d4c8363086a119cac895ac80ab1f342d88055010a01e406381bd1eea205437b99ce9eeb015408c946f06c62184ccb8659021e16bc12d8f749b27201c7bd87711f01201e3b5877b1ef901563e685b102320d8c23380551036205437b829b1b2603644034d9385f20bd439684532b8d01563e685b102320d8c21a8861332e19646c980d90126015c02a80530c0a0a943fd87f1049e6dea6c9c36310c216bc6c947cd8b620464d4987cd353351bc08647cd86c610d4430999708ce6a6440d88150e021bdcdbd85bf0f9a113c2595a9986c610d423382ab00b612cc956848d2be26432d49c11906c6218432c85af023949ce93982f8b5131c4c39b59c584966446a7d8ff68b63046443085b0b21b40cc87a8604b11b66dcad858338c4e2aa2c0cca7d01de2992685c1191a160dac43094a38976492621a81189bf31f049244d0b9f5e342c4248119294610acae2958f332e1964deb85ad021a37e2710ce211df207a47254df9821e3ae476c8de734ee212c6fc8c469e2738a46c281e71cb9342e7d786590b5a6f5ca5195fb2e8a0464ac79997021e5e0c2158467372a4ab4259848d021a342c789579d902a149abc1c36302313c4e53e8f1316a15dce30b9229255e17faa23c5b9288d528e7d794a2ae5f2ea4de38b572e4f642c5c956ddad4e1cb2a51c11931a6528ab69c27703ae1792b5dd6bb08a9528ea518119332e1964deb85ad021e04346f38eb934ee30e46fcc0ef1bf1575e00983d901515726322866112823f0cb218c3aaabb189c6164f138c8a19844a08fc32ab9342edeb8d0b17260d0c7898df98e862e5a685c0ef110237e431383431a1555768538c0c9eeb3dd47018f0d1ee21dc4d3b5511b6061f24a9848078126014c40346d1a066205436897270c09528e08c84670caa1234a3782392b726ee40e698332e5e00d4a5182b93221528edab8119823228e237ec6fd2da552062308b0ca8ff32e46279a05160d4f0631498c8a53b1c1421c96d2823304646654a2788f24f0208cc119144e488e4278d26944f04649118849144d244eb298912944f65443a5833308e61fdcc5e9ae32152194c9b6929d29e2289a94ecb9518d2326494e8c38a7830cfc9e052238232488c50b88511489488e08c922327af4f5c428884f1a75488e08c8849317a4e0c911941b90a2348a9ebccdf1096336a9e0d4c333e94a7619f99f508b25b72758ceb11d9d489e2c0990aa44704346f4921fb7f62de208cc1191995450e291802d0a51281e329936c940b0e043ff849108326e8491883c32c9242d2267c46b04960d9c20a955d2bae133a4f3c47508ee279a33cc42f36a9046608c8a3889a33afc75092231d55133e235941a875728142bd8a06832716e42ff8061229104661d585b90cf2064c3ed94f109a2133c08c947506aa4b048a18733301a52a4913868b0ac61bc43d951438fb6244cbbb95c9164904661d586790fb6133c08c8b8d8e664a7208cc3ab0cf2133c0c984d12eee2e3408c8b8b35122d5a5c6c7db12265ddca519bff15d5244e3fb885310461c0c9eb44cf832613441d586792286487cbbb84cf11fa244c22e8119171a6ff4a089a99114a2e9c4a1988c92275ddcc6f8b39321a5e72267c6590cf2450ca7887db0b72194cb6487f7233e17fcdeb94af00c2244c12c84cf11fa559482585e0a28719e43ed85b908d619649789183125667140c1914310ce194cb6485ff00c2435c82583f32b31487e2688193243e6a4cdeb97772902117408c9bef2f81487e0c984d107565b24bbb81a530325ddcdeb8acd2f0603bc57544d1875619e423581930caa51fc9e095110572125c1aa9ba90476545490f84d11fd14f0632a87db0b72460c31b980d1256445c9e09bc4aa232c9422e9511273230e2a51cb17311a2c9aa3fc67907561964a3f94a310ce6714e0354a3892e19542dc91df2a3e53e4bb984d1243d51fe0c9867935020eac32c947f10ce6714a519480b38b19e43ed86592c36096cb545481aeee) (ReplayFast.packedGroup 6 0x28eabd4c62908ba630a878c3ad0b0628e431383ad0b02332ce0597a9239e4ed45588d2337be43c2e05c849109e62f469357a995622c942c08d230af2189cdef9c1b2d3611743818c3918d2349ccd694f13502190c5f98c9906da11ac2068efb294e345439f97a90f6613a498b5c0186da1ee2dcbccb90af632d2d05d80319015ea62dc836d37be195496a85ff039a074cb7893072f51247643b891caabb51c45ea45e59992160465c43ad875a17944249a0b1996213caae8a7f16ae311c23c90a9368e3052d05c5e5075a332c4278d2708ee214442490a915622e54ca88d2335c61d2c4899745368e3262cbcc40f08b25762aa2d47117c1179661c9839199611dc55885e5075a55143219815321619843f08941129a3f0c7df890d37f6623ccbc88813416429c11598cb095606942039b9718d260bc08cc11916496e5e64b842718062cd4639923104960d94dcb59798c8619844a6890d311e2e945b0997902322d0acbcc6430cc22534486894316862b2423588a530ca57447d18407081a05945b993030fb62e6aaa2cccb08ee2ac42f283ad2a8a2e5c32286611282250c4a68fc3114a24341159bfb311e233459c8c6b17ea0466a058118aa8b11dc5d486450cc225044a1894d1f86229448690a704566fec4668b3937de623c63b846d0232033c69d8341095632c4203838104960d94a979272919b11747d181e927a5130e26184c111991c8eaa2897c8bcb332ce00864508f21794aae8661128225347e1890d0456069453f9437311e3054a1a8c088bcb33fc6659c0108f219143138661128225347e1890d37f61fdc5589437311e17944299ae3215265e41998bc918921d2c227842f0a72484a2f2c6450c4e19844a6890d08f2623c4a08fc3286e08ac0d2865319321c8ca1a873f0cc2250446b8c7306826ce4211843f06221792e00c3ad17296ffedfd8b48b7cb0aec15e853ab7970694a1a4fb58c8a5d6433089411f862a64405d0a71901075e12c8fb48323125440586530e460e048f7819102fe608486b86d703ae1012907c14f1d72483c73b4e4d881a3932cf9c33914f160263139808b12f0ac4cf94bc5a8e24a845db4afb978a2bea1d6cccb075a213cc4b8d26b72f1144c835897b72e0eb61d68cfe8f130d9493943ad99960eb43c48c390c4e60be6939bff17e51e263c48c38a95b2ecc60a915188b655ba3c4c3ad19962fccdfd890937be692443e8d230e7e625a1d6cccb0f1204641d693b5239e189c55890f19a4e31a4c178c98875b046423780cf04364ed48e786550936454c8ef915137be1fdcd2481cd006a00dc1d69bcb24e61a1409e87370a851e263c48c3915622c9423b862708ba5a6c6938c690c866a043308c99129a1034df247898f1230e45f999ad16491e2661c811921e22ac45929bdf08ee189c22e969b3802241448488a510fa57446349bdf1a46692439f87f737be126c32a83410f0e1e2468a871f0dc216e483c85ff0daa52b2e00c477094e12a42068341192e6a046335bfb88ee6feadffc45b06725f02dfdc3392c0d6fbe5f8990b17e96f16cb189372ba16ee61a08f9eb72f2124c5e50f1819602fc878580981726022c4bc721372d55e62d19896a17f116c85f518d8c7219548c680c932d9473e32a91cf2af2032405e91b5375b4eec11b55798caa473cdd0996b277646d4abc59f388c60deccf95ba188da064410d5b97867a1e1adcaca3713d61d0c51d5b7b97aa0cec1a48c1eb6af1d0c664557984761144abc996cb6ab2074b3a4539a9e21f6434542c38a720b0a4f0c34b13c20d145d85893aeca5204897578dafaa084ab5ecd370a4d4f7e40b8604a6ab205c8b740718a1601c2937c2a5055600ac0495005902e180a13cc2b904f1015608c90e3200a04644308054a4936f244125227805a137a8fdc627244d43b63a198929fd31f24dcb4231a0665e3202ac11921da015408c836308ce10d4259848d0219015608c836308ce4ab47f4823102320d8c23391fb00aa40cc1458281051e12cc22882f505ee15ac2b28522a3f708c47f4811900aa40cc1b18467086a1b4425985290a4e11442b193de80ab04641b1805508ce47ec2479249096547ee0878dfb13d53fa6924811906c6015423384b3091e196450e85af021e27ac75c8de706123a0a213ca4513a64d545244231846204342134949a0ca3fa417b4427a49204641b1805508ce19642d690b70966379c741848f021e47ec75c4231a76a0464246836308ce12cc4a48119091a19541b18467047256e40e68231116e544cb6c845524de109a118c6550232123411c946f1292114c2338230a7df50f415c827f04da6eb4a7383d92d4e4c5a1e3c6a7078d21d607680eb10e90e6e1cb839a921f10cc155427984ee09e422a438985725af415c890f04da52bcb5380c684f30e2413c93eeb5330e9417a5a9383d63972352c69f0d49453630a914cb39f114c0b190d6b377194c39158498ee23ae2bd4c2fb0f660af4c2450e7a1ce0f62bc1d21105555d86125972fa27e3fdab51c5b92b5a564404956599a1e681463b55c9857602a2ad6c02d00521772ac8c05300ae4b52402c8050d1556168c98600aa8b073cbd45511854e60c413d4f81a28266dc7c054a3849e0a9aa3bc56305f1491e0778c38a3f32e5c0778c3aa2bf342c301405580aa401608c978329453e06b5181d89efb))))) (q (q (q (ReplayFast.packedGroup 6 0x70c64a089431f86229485392a1189570b6d9187ff083e6c8422583ff034a590c45788a533974a84a388bc0b353665c08c835d335270b45cb835d385a2b343218ba5389e51a4ac7894333962d92e16d997385a2ce432286271a766304a348c071286563c45292a118ed70b62459c4d3862114c3228b3528d225047e19c2d214e2c02e26c6450916716c7e196a1214e114c15c9c2d3899716e322862711462504950947128d231ccac78c02b3532e54ccb811933522ce4c1b86270c8a665ce2ccc7727464efae2bc9430cbd66a608c8b25306e122ce2b844d34355db64a1976d3351715e1ae848b0c4e5a8445192a118d171564a08fc338a7429c64b5c519282250c7e188a5214e6f5ae27cba531822d22e26cbcf318232b2e20d2a128e22cf2e18c6452d422504a348b22b85b107c9345bef9282250c7e188a5214e31369508c4cb35325044a18fc3114a429c9508bc338622ed2869c41321a5665605599a8adc316045c94137829a053c01380e4823330e4c1c8119332e04da44cc721166904de44c8d01332a015444c813710920464df79b93385a2ea46039c412dc22ce2e20d32b1a7570b68578c06b73b11a499d59eda8e2301ac04c581164557cea3880b92be5226609b884b11326fbc67e48ab91564e4244cc13702326fbccca8055090a190c425882f10922af4dc98c030b0642bc059833b05626e7444c8cf5086a4084cf695c50ffe2cd4656947108c6602445188f71a560dec3ed8c72b85315ec563557193a655c45065c2581de2e5244cc8992dd96fbe08c9681026d665608c8f3d026d6366a388bf2b12b15ec6775735890a5cd2bc3d963126e640a6dec7ff1b79481e2338369255904de09b8cfe8463107ca8b87ff240d04de1188137248b160c51c4dbd883e63ea118d895383e04de61c8231026e04646de92452f0e665c02a8c06af0f02cc19d862711024e6c0748ed9172949166de9997149136f602a8627105e190cc858a4511022e9432a9bef0c4e19844a38895067602cce144231987208c408c99971a4d12d63e18db28463189c2429091026e046451c9a5b10c2015425a848d0caa08c423499952bce47d46dc9245358608e487f821a8463038c1189c2306120dc46de57278cc6250c4528ac3a8e226fa3e1c0b315851b0e51c84b58c4e22045ca4231928e22544a188a5384a708c096833b17e504de08c836f3882046425a823116a2665c0879c2d091a195411c8ed901f24eec04193b509f2310c7648e851d8604dc3b886d11d7d04de7428eb31aca39e476181370d8636aa118c11906de08c2183c43531b108c608c9997096a7104e169727021e123432a82391db203e49dd8083276a56e476483072f0e40cc368823122de149c21a8fb90c2e1f0c4145c4b8cc271263218b96896b12d461c5c478c4e711a182ce8306120c12e23cc9930062ac2e22cbc9300629d2e20c119385a168ce205c43a3fa1ecae20c8611d7970fe1b792acb863122420f9517089649a2e16d8950cb270c225ad895096a0464ccb9c2cb87b033c7fb5c2d8cc625047e186273572642c64b957115796ae6313920eb12b67dc08c578bb85a29b225ac1190ffe4ed425a99972f165c9e313972717515e2e08c836f023212243ff841f0c4e5e2c0d283ff08964ab225ac41f0912189c430837524126ae425a844b07fe0694bc59c3aa9931cc4a64520f9582600c6584a5d9606600c52e430581d20c1474147dd94fe6254604471b8e3614ea186cde9061a3b0a12ec7dd032e0972182c305241d70ee5359c3996ca62545665c37afa6051ae1ac721169170ce3908bce860f3a1473c83071d8570c62d38eb2b85f0dbc7dc5c2d959e62545b35bd7960651c45e85585ab0a17fadbdd90b192e6f5c244841336f51bce37987b6b8572d2ca388aceb85304b407495e6b84f708c6d95c2593764f6ea3889dc95a34f6c05880b315a14f6e9ed89b2b84702c40598adab387670c4e080b913c9532ec8594cb17256f5e633989516456dee3319b7b12811c6e38d8454b6f734945918b93312a49a41c08c6696b3305cc018b58b67f16042c189a8b5ef116c5f451e983d247a28fcdba51421339e8fc8a3a9447339c51155d7a1ae575ac0ac84f30294bde23792f685bb0d2416e5ac188f66b02bd9c8512f65439e4269b3ea16f18dcd7b49e1b6f6044c4f048078efe201a50ec46f21cd244ed4f891284b7096c50e43b7b7ae42da1d4c3b70751541e3429506a9771244a5d5c2188721992b68c35b2da16e361b39b8c862b0cf418a5b0990a66c22d3cc48934f1579626495e4a13b213c84e41a3a7ae068aa40c45929016ff623c9bfcb5c7015468d5a9f90a66b8a9a0c46526816a662899a9eb4cb0ae4d3254f3892253ca869c35121a5659e2489966b353403c15c848b06a2119cd4c47c38d5a1f0a9f1c47927c5510e1ad9442b30f118ccc3595988f26562c5ac64931695446314865ca1e31174c8c50a988ee11ec23c8b58907f11dc23d89f2875b11d4cd4411999fe0eb42bd8cef19fe332c1d685790b06160451c8119109e348c41f8d268233332c87883ad0af22e54e0f883f0c4e11e461c8d273232116c22c845d17e60464634483f8e06194c3fb8853107e208c8549ae30e96244c7bd8373011e13ac813923f2a21707e2c08d22b8372e4ce09d803192d43c68788cfeb817117458e5bbdb77a) (q (ReplayFast.packedGroup 6 0x1a408c8357256503de82b8c0680d301a411880550232196416d80f70b066e8c2d6873b096b3adce1a8ba485b701a411880550c4e191407b85830cc225047e190a705b612d42a68bf30c4e19142c18661129a24344a3887d342a1c841a487870e7e66ec63d454d8c4e19142c18661129a24345f89a15199112d6dd1811885b7665c03440f780d208c408c80f737460eda07bc0690462015408c8659374616b482a4069896a08c42a680690b02160c4e840698a9a12d45d481190462274c31386430cc2251c43e8895128623ec4688301174a21dc059872106920b6c09896ed0a9e04b43c3878b0d2a01a429880f690ef08c402a8b428cf711ecbfa454d896a08c41db8645096a08c402a8627023219844a0894d1f8624342a68a490cf6530432290a717a266a45f0467b8232015452486270c8a2384330454d8c8a189c33089411f86429c4a6890d1f7e12d411880550232590ca2d81a50fc251fc2a6867b2ae26394c688c7a8cf763445e4454d8c4e191433089411f864f9c0758fbf2c86069c0d4945b214e251c43e8895128623ec46885e72d0602ccbb68721069215343c582db2dda19ec0118876aedb4dd4e2a568380aa189c322866112823f0c8539375179155c6c689c54a8ff196411884b50b5a015482ac73b1f6b60d475b4af584d60aa2470c58312823f0c32290a71a4a326c4a3887d112a2fd40598721069204b43c380e90e7e5a0a466cc070e4234ea25ac2310c4e233457a88cd096a08c402a8119129a24344e998ef175223845be847b325123864a6890d167e6d243ff88e0919b08c43138645119a191425a823100aa04644a0894d1f86243485398ef28fe160c82a8fb537fa64a45e75055a0aa301ca60da1519bd41563ff9054a8ff3f0c5248487142e5cfcd6084a9080e0cdc18b9570a19f11a499847238922433a25ac2310c4e1c8c25a8af5b896160c4e949c3935e02e44e144b58e4608c402a80e30232250c57a88a516fa5e1443084b48e4708c431386450e46233692286608e47046411880550e4625044a6890d1286229446699c31492337ca608b38919b19147e190a71f7e0154243945b2c861f84a3f9765119a4f4c2548407066e0c5c506834515a951feb2181a50c8a429c02a8afb142e6524a3f47238c8a25047e190a70c4e0d7cc1b88612eda12ec20f8b0084630464391884927061c8c1188bc48de71d4437952f388de033c1a9900325e61cdada4c94d121a2cf2c83c24b16c94bce23782b9019e5b62770c2b9320d2cf65b9840d25e65992391c723172923865d4998329e62cf2405c0fb01fe004a391c6270c8a1c8c770880b28d2706a405cee10e4619144708119128225347e1890d214e325c405847931ca623c5e4864512823f0c85382b9019e0d4c7fb8c4890173b84118864510162502770c6450c4e197c770811912823f0ccd4d9a91f41647e248846f0572033c1a99b49323d70b6211835904d6023cb3f5055a0aa590a770c23119951c8e47082310232332c3918645385a658c68a864508f257ec6348ee1193170b64a09c299f861914e2647238c8a1ffce1499630e466e8c69347239a2a11e41b095fb0e46240cc478c68b85325047e18fa120ab0694c684ee188b2531a391c4910c723f0c7df96a11dc2113415f827720821c8c11148e191c208c482a5b9f96fa213c5d459a9834a646a82ac11910924e0c5e2d22319952386118811920aa23845ca4b45959a51c45a44af5b746189c4a089431f7e2294e1598890fc22b34ae89471388219e45a248e18c4e19145e29b9f0cbe11e43228941128625347e188a5121a429c7d0988f034a233457a88e138aa639456a48e18ffe66a44705b9f8c8a5514a348cc8aa8b2c1c4a188a52ab92f1632286270cbe6e8c3228941128625347e188a5121a429c5e28fa1119a5512cd4c40708324f4c22d8ad2aa8b5d949e98b01080e0d84cd44bc58c8a25047e190a712862294dd183612a8a2bec18b8419178a2c1ada5d4691725415682a8b94b577051c04785a6a0ab6aec11881190c8a4154da594691a456d2e3fb81190c8a25044a1894d1f86229448690a719963e840d288cd31a22c0282ac6450c4e197c3228941128625347e188a5121a429cda58fa1119a415457f5b4b8c8a25047e190a718f641563ff9054b57704641189ba3172a6aec6659bfd164a191422e94c71931202e7e1880ab577191431387ff0cbe41562488941128625347e19055114a243466f84791f42623c0d288cd35762be257ac479311e2b4cc728af4978b25344868943114a25047e18627178a23347d05545aa8a2c3acd4c6450c4e197c4a089431f860c5c4528b272faa0844a3881e91f422f82118c11931a60464ccb99a936966e7cccb823133632ce44258b3484630d74245884930ce665c1188d3b18ee1604cd842318c8a2124c33884b18e64efc4518fc3214e590c1188cacb6972e5408c99a91092665cda58b390c8a122c1ae9867332e31dc9df88a31f86429c65887ff083e6c8422594eeb6970464cd48849090e6d2ce1458b98c8a62e2e14c64509160d74c33862715ee70b458081ab2aea70a43f08b130b461c0cc82871110461d44b2998b9165970b631387ff083e6c8422583ff034a70a46de8b12b697191408c848b06ba66a442498670c4e70b4da599cb1146713e7e19c4da14e3262da5db4b0231) (ReplayFast.packedGroup 6 0x278a1b5c36b17b216042c18a4497b36d2432186270cb625047df928f06d62f6460e8a0d1602563c5f74c1d8c4e32b4c858c1497b3119c5ec835125592f661b58bd90c86189c32d89411f7e5c5c32186270cb6250c45280b12b8669b4c2c8165183a6c3c695990b187d30763ee982b18e52f663218c1d21a62f644df4c1d8c4e29145ffd90b13e12fbed368c4a97b362dc5004b5385f60be422982bb049a584c1ff436b86d6119c5a9848d25712d4e321862703aa346cb76865f128622945a980e32f0a1f0c6d54b5383aa346c31386430cbe25047df928f2dda2dcc0ea8d1b169a189cb768627174a1604c858b57083e403a5a6c4670c4e190c32f89411f7e4a3cb76836b36422dca09bc1371a4d2c2631396d31751297632d89411f7e66a209bcccb026e11a432199bb0c4e075452e8b4d16121604a34990b128225147df889f16a64a3c606987333424d3430a81a5080e3f948e94b538b02189cc85846918660d74c3999a1269a18548e9906f00be6954c748c9496132c245a6c627169a348c2c0990b18712d361ae810133852976321862703aa2974584858128d2642c4a08fc31f7e2d4cb76928f31a62d325a9c5810c4e642c32181d531a630448538b529613189c64b84811a621fa4a124a5d88d2075452e9bd70b02189cc858b092dda2d5a5d0c36f36812c262c0862736a129760ea86271a625bb45d2496f84966714c6d83c48aa3483c5d44137b37629744b78137199a2c9c31386410cbe250c452855125426304603848d08ce0da4259842b18d515462468b37254251c463a8c0508ca0da4cf8413792de2974cdd8ccb0c82189c0ea86590cbe25047df928f1612325c5d0835d020266842a89a29297e0394d5d81369743189c320865f12823efcceb8b59a51e3032584cb09164a189c320865f128622945ac835d33423edc8b599ca96b3189c320865f318225047df99d7240e2eca584cb230c4e190432f8943114a51c49038bf092df075468e8a5d3376189c0ea864312de334c584858131821984c858bd9128630741a988a5092e0404cd082b925420caca048c5092df2974cdd81d50c86189c68c858128d2642c4a188a5186615445f79471164115460808467201e15444b790111312256c13f94e694bb66ec0ea98f11742337cbe78bff1752189c32f8943114a668cb138a5d38a26fbc21d8b59332a084a5ffc6272f9e197c4a188a517fe2e9ce15858106d23edcbc54bff8c4e197c4a188a52c4e2ffc59c862731824a8463b8c4721a6301a5ffcc45166e0d749508fb718e92e86be786271a66335c5998ba128d263044a0894317fe3f0c4528369214e4a846548fb718e163c60ea99bb0c4e63c4da481d52f9e189cb7696e10cb625047df928f36f6189c32d89411f7e4a3cb768b7316ae0d747db9c38b7af0d749565b4983aa346ad3cc2372802051ace1c493047608d430a9acd359e072c4be8fe1028e00a410e59bbb3ee332acd4d28f18f563c666296ed16f163bea6692c0b1372c9c4a08fbf2e7f4a3c58056ed890e668ab69d627188d5a7e3208d1cac4f120ccd14c9188f611d4648553b8b0e198a959c7ff092211b420c9967070253c4ca496d322b61a2c0e7961d2bfa589c00983c123d30afc1d44dbf88f2531a5f3c84f1a1d29ce22e86290c8a11e432f98c323d20b7a515c47908b6531a2a7ca2b27222f9a0eac06919fd046653989a327422952034c11900d2075432a9873248907560ea884900d2153c6df92b3317a54ec428884b153554ee55f884f152d4ace0ea854f1b7e665cdc84dbf8cb201a40ea854f1b7e47d642498bd034536fe2a78659023201a432a98730b5a0754c6999970caa61ccdc9805501ee02cc39d8849092e038c6e6872106ae5db421a9867195a36fc2058c72a32f17f44114a0786b654ea2a7c11903aa2124503854f1a4d23fe20688fe8a9f07548cb854e8a9b1534603519783aa04648cb8849140e349a8cbd6ed00d2075408c884906be47d459286430c4e601a82ac40b232d07560ea8ab09b871c841a3905483ab0754959924483ab075403499971b864acc665969f23be03a49da8a3901660d1446a9c0d112d370e0ea9bdf00d10756959924503a9183e1a58f9e83ab349c0ea860f0c4e6964b7641d58c1e4acc034811900aa0754524973f0c4e190c330894d121a6b042068a0c83ab0154b9f862703aa28ec32198150cc21f844a6890d3582101c9be460fa566370c1db860eaedb0754c8d5683b4f20c84c4d460f9b864acc02a81190cb21cec30796ed31a6219c66d872124ef16b47c1460f9b864acc02a873b0c4e038cb4196ed01665ce49d094710c1e190c45492771a755ce605988991b5d5bb6959969f80aa2fcab41c9e32d06190c5245683948a63044df561f9b9e02c45704dc3a566491403481191b8663c466554c184a20ab26e1d2b300aa038ca6086270232332c43098372d06370c4a1961f0cc1370e452947115ee26fc580840b016610d46e1568382324acc693983700aa189c321866112862294ce58ae0ac3f190c69355718c863332a60d3b500d151fe20d969ea56701a432a98730231415e4529bd6a0ab116cb9c84432be523ee047815091c312fc7a948778502051a3c5c34508b66692118c45d289501a65588069109204649c18231178a01a22a7c84f199515364278bde85b70d6c3a8961e8463))) (q (ReplayFast.packedGroup 6 0x197c4a6890d13e7311cdfd8c068f13075409b81d1087a133c3138d1d0c82197c4a0894d1f862434be58789148227cc4ea8a0313ca103c25583470a7e291a520ca41175204041ac99c2948330ec3c4c47737f6623c5e144cf8c4e11bc68e86410cbe250c4978789099e525c5208af98702105412583bf2c02484a4e0c0cf08de56dc10d9acd02fe3f923c4cd1d0c4e190432f89411f865f2c3c489c114912bb61c384ed29f269924e0d91f02022ea23c4cd1d0c4e190432f894d121a31ace0b988e899f033c1b2841504963fdc89f82bb2a1201d41389304887b074409b843d0b06198c4a188a52a9e2c9a21ec1d11672074409b81d5087a347431386410cbe250c45281d133d910f63138789099e34d4320865f128225347e188e9121a5f2c21e8af913822b3c5768b030572125c0808353081a11d40d7832b2cca098499f4af988ba705432f894d121a2be221ec6410cbe2534486894111d211dc584843d08ba2c0c20681af1f3e0f741a0826129162cda584c65f129a243423b8af9894e232e2068cb0899f6f3426786410cbe250c45288cb08ea313458148cb8cbe2534486988f3186117457c44cfb6da133a3c4c7891a3a189c32088cb11fa311a465c38108ee2ce432f8943114a11ac22e8fa331860594203930a8f13347459386270c827162267cc712d362cca0e8c1370c4e075458487890b06346cc0a9a590fd2133c0e88bc903aa04dc5848789099e0744313858334b22d4c31388cb30292d4e3138583305d074631385831a3660543f48c991a36189c2c198b516a60e04c0a87e1083223f4a978b57070256742368493241a54c483a81cb03a2435c83e82730d152d4ed2d894d121a189c2c198150fc260ac19f84ab080e2d4c5ff8ba496a70e04ace846d16a53f9686b949a97ff0d9c74244cf826e1e242679a5b12862294aa786270b06696456d44cf826e1e24d2d8943114a553c0ea8d1b0c4e160cc0a87e915fe04dc3c49a5b12862294aa786270b062c2426798150fc22ffa267da5b12862294aa786270b06044cc15833f166a0d9cd2384ce8f132c2409b86270f126d24a248fe517de189ca24894d121a65bc3f089dd37f653cc4f84fe5826e189cda49449129a243423d908f0e7e65bc3f496ed0f122c247f2916b240e6fecb03833716e652b4a718497020261cc9db86152f3d481e313996f0fd22f228b5cb09026e1e24da48fe50c4e51244a6890d32de1f84b76847b22d66fec22d960735820cdc20394f307022d5caa99206a2d71e245f94fe58c4e51244a188a532de1fa47f28bc928e22c02837c453089a0f0a7f2c627289225344868943114a65bc3f08bf337f651c45ffd4f315d5232e3f094f317651e2609b862703aa232c3c48bff1a3665bc3f48a0c97ff11ec3138bff2dda65bc84787e90e7e0d9464b858132162dccc938c1497ff189c869847b0c4e329c69898031f3e1604c85908f173e0cdc620873f324d25bea348d308f13232c58486270f12291447e858117fd1e265848381026e232c235862703aa346cb76996f0fc225bc06784192a5e56743c4846b071e641c5a9d49b36d248324b7c3650c4e51244a6890d1286229423d908f0e7e5bb41c0846b12de45ac203824b2d660efcc988aea92df51244a188a512823efccb787e12dda0e0423599d7166a2e9422e821309261064a9780ab2a621cdc5a948cb961204dc31381d51fca65bc3f4906f141a0db4a0586272892250c452996f0fd22c04465842f12de1f6c650506f9472502c8375207a41a072c8da99c2a2d761945759927159941be1c086272892250c452846b0832092c1df816534062c927f2ca331fca189c83790d392162404a24506fa8166d9cc328b309fcb190ca058fe51286658c4c698890fc219e46884fe5914a0e04235824b082a0efc0b28fa3166134ce19b840726ed2c2609b862728922534486998318d123361c084152aa6584ca2b453f88460d6c13598432dee4994d80967a86d724c429f4137826e332a183c4ed2dee699209bc1370cb20dac1838a490b062c2439d88cd31592c266998469357a34cc0ea8d1b08d2189c5d48b0930060d7cd908cb0860f34cc7f2848d06c60c1a7f2db6335722ea2699c1d51a662ce468d943312862294cf64fb790c236ca699ca490b06189cd7186410cba250c4528d33164e570c0b6842b1a5e0d8c3ed896e9a67250c45296591671335e92c85cc969b1234da7436b826e2d341b54ca988d221849548a0897df25047df928f14192f663f49310969b28e45a698d3357e30e4313982b1a452d365a68a390b06075468d86270c86197c4a08fbf251e5bb42348b7309122f645d2990b083e2d5c5f7838122b65874981964907820ea415f978f04ee0ff460ec25328f92fbe2c186270cbe250c4688b4916ca02cc1a4845f27360b740748357055e49925ecc62703aa346cb7686430cbe25047df928f373a2dca5a6ca390b0619645a69ae70b5a3aca5a6c1d51a36189c321865f12823efc94796ed169a2dcc1a89b40969b075468d8a39169a160c31396ed16ae190c32f89411f86532a5a6c1d5169a346a465c92f114a189c2da816d30b2232c2a085cc86d704dc1b586430c4e197c4a18bd90b0626fc45293da97b304dcda4836b17b22c9431386430cbe25047df928f1286229405899cb2b864e84c2c8165179e6c3c5fd4bd9ae4e) (q (ReplayFast.packedGroup 6 0x20f63138fe50c4e20f473289411f865f2c5ca487796926fec5ab483d907a1d4c5fe952908b655bc653483d97fa6fec62043dd8c4e07547f281d5026e0b741ee896f107a189c68d86410cbe251444f887713920c1c66b8ee1201328e41a58d229dc311bc40082b909363e7c625951f09da0d3ca7c84ce99af103cca384ab192e0d2c50649c99392310c4f8834b2f663e7c2078c1525ee30224e4c477311e31a497b9bb513830d0419f8a4490ef11bc8a980cf16ea069410d89c102ca07c42078c68907b189ca188853284255fc3f08d1b0c82197c4a0894d11d2243441e8877182920f623b8c99081a20f24b7c3dd05ba04dc0ea8cd712de27244f9c6590b5a0edc759496f9206242c7e1890112de1904be59b4a92df6dcc4b749c988de189c68d86410cbe25047e197cb13922d5c400835325e63b843aa903d13e603fc07d9a2f16ca373eca38b729393189c320865f12823f0cbe58943125e11dcc4789c916e66ee45d249f386a612543fc991f01fe211c30a89f299af0f7416e81370c4e0754a358d1b0c82197c4a08fc32f962d5c320865f12823f0cbe5894d121a214c23b8dcf03ba335a7f9c1af16e53f9648589011a363996320865e9b9f190432f8943125e623c4e4c9c916c931c62c08347304d275e4f089d696eb11bc0678b7493e70ae423780cf1dc203ec111803520ba004a4e4c46f082a3f92468c721068e5fba43bc40d08ea20f60d790092add0f761ee8b248f130d0456f43dd87ba075468d94330f12250a3eec26b2b311e2645298d8899f126c3e8918e887b126c15c951f06a6040447e918f366e0caa1eec2dd0c4e075468d86410cbe25044a18945129a3f0c47488a5113e2434be58789087a11ac26782b90fba55eca4d8379107a2cd4580840d08ea06bc1ee97b303e6098421789bf00ce4c1241ec2b908ba553c7fa80ab2ade21dc50647dd85722b34aa78ff513a602ac43b44cf964a189c320865f128624bc452894108ba133c7d181651a461604d9c8885187d10f631386410cbe25047e197cb1286229421e89f318e216043ee8b252a9e4a84500810134c91f763ee8aeb107a2bda3eec45d36721f723c4c62703aa04dc16e8d1b0c82197c42988d12afe31c43c4940d0fb21cc437c97c31392096442990e535b64a7a638c94d121a31c4580994715ed31c64a6890d1286229422e92a12ade312a468c6270c82197c4a08fc32f96250c49788a5159a133c7d192a1173605945b288858fb653a23c4c36d09690b76665813705ba075463887891a36190442b82e111a2044c07185830cb216b439d88852c3d234631385830cba250c452811305c2038c5928857093602c4ce58dcf3122619a442c58327425ce23adc8850eb61b5cc8746c38cae126ca8591de896b214ca1891a087df06bcdae42dd98e2332c73283ef0e76044c0ea8d1b0b0619642d684b50c4e160c320865d12862344cd184430876348c16e8bf287df075468d8e65026e216c84184690d861d4ca07835f1fe641fc89d83ef19af335c5b946c38b06044c89f86c316ad0fbe31385830c8219744a08fc325ae03a41f79c46a27f189c2c186410cba25047e195191871420e08980e3384d3f96125838115f20efc0ca8b9a9ccb044c09b85830cb245fc42b94bc99af06bc7324c75835e06b44e34c71999631c451c425584aa52ba638c137189b215c93f4bffb3962c925bad15323be68a4841821a948f0d4c24c951f057211acc5592e701f64c1c48d975493e731cc9df8b34887b189c320865f1286229421e858138752336b138b7c919703a4d32478999965afc09b44cf8b6a61640b68cd6887b2b2c9508b6283a3215ca8b4137826e074426785830cc625344868789087a232c2558345180d10f609b84cf03aa346c2c18627316a10f40e889f3148e11b45d488cd16a70afc3914a4793e61e2409b84cf03aa346c2c18663129a243431398b503a2291c5a9840f178614fc1a288d518e92d4e09b81d1099e075468d86270b0662d4331894d121a1e2452389f32f6612ac1a2853f1809291e5a58a4716cd27ce3c48137099e160c331894d121a07444f94a47881e0d142554789826e133c0ea8d1b0b06189cc5a843d03a2291c3c48b531752232cdad97b31a752d4e2c18663129a243463b8b33b28e326a3c4c5830cc6253448688cb0f11291e09b84cf03aa346c2c18627316a10f40e88a47060e2e5a523c43d08de133c0ea8d1b0b06198c4a1892f0c4e0744523949715f234ba523c13703a2291c2078c6a948f04dc0e884cf0b06198c4a6890d0f1370642554551a152623a267c43d03a204dc31381d5099e15443c48d1d0c82197c4a08945129a3f0c44f890d2f96291c5998b5313ca45445074b53892e040411a823b034a1854a3d8165119607c2599cb4b22a22dd2523c6410cbe253448690fb161210345234b0997a26fec60b4a478c82630c22d8c068f131e24de686271a3a1904e0a98c294831904c61478988b611645e145518c4e15443c4487786a63fda2a8ca4908de033c2a895b724ea086c30a817f236a0d94d3c478990ee6f343c4487788e611d487d9bfd141e0ae41a98101019e0cac43b8ee08f13189c69a86413186116463b44cf887a074409b862703aa1e242678d1d0c82197c4a08fc32f9629245d4810130e66b34cd086150c3a072c8f3979e899f133c3138d1d0c82) (ReplayFast.packedGroup 6 0x23d60c2821c800b23d4002494f88f6253aa30c37b08125c120e4c1c9040d3ca60878f288dd718bc3754f298e860d04794545788a66ca2a08c701049e0ab28ded38103126b72188c2af062246f2a05d9a1020206e40df930726314f6e1a9826b2cee699421093daa8131254b6353e180e6004a12ac4250ff25ccc04583592e5a09acb3b82a329764ddc07d825500254f6e07f80fb338e004a9cdc7090b4d4cfe4578226a633022c1ac8146a62f05ec0c58012a62341fc3fc84252cda209a80fc439203d4c2e0d2959ea60b1084b3d530386ca092c216972ea5ef59f4c724a8b836a2a2a979c09d02214b9e4249288a5af18d4d1852b984ae004a1bfc37f00094ab632891530936514ccf2983ca53f03940a44f2782863c9a538ca7133e62a5a538c341067a29c294ac85326794a36ccb8d1aa4ff19449465273892209ac211947d2d6d496631885dea41f1be439887b8a40f4a3c68d51a1889a0afca6b517fae36606a53eca7d09dd45ae3f499c8a2bb11dc204837b327607ca423c33908120dec9f048099012211a8a8d1510ee65b528a8ce8b0f023b3289fc35924c943464cb8db2a10718bc7fa499b868e0d2c4cd50318eea3b32770c4f3227a5d4a53ed9651c9929365268a7c9c9b1b54827832e949b1d0c5594997932e02cc0588a4c932f265c05c899a878f49cc22983c698a721549c14c098fee69425ffcab91582568c5484bd986de40c25bac6f9085e094c1b9958695db102c48cd13f2541245e32b849b22a656e4ab5483d88da126c32b8b7522a656e48ef94bf34525394bab95090646039cdea94b48fd7214ca10475ba2a66b348ef81cb12fa6e848da431995da20020e8c41310ae1fe40e8907f06321c643ad47bbaf6259140ed472790a6245a362c7f9296a566436b8381092a6082251c64309021fa41d8860b284912868ae9902887718a4b7643b1a51e06bc5ec4313800633fa09bcbe9272228b2001c43b0006506c09b4259881a65d20b7c40f08b2128a079c3393535010ecf68b26800704dc21d884903aa0964079800301ce5084a9b873f02de491461c84770762477c5f9804301d20ce448188d7223505be42494210fc254dc313957f02de346c320865d129a24340218c3882df41443138b751a36190432e894111d205bc60a8475035e5b04a458c0882df189c320865d129a24344a088e908ee28e464c833f081a06bca144003972a075409b8849087603cc0b780031a365f2c7e18903248a62540218ee11871010e5f981f3081e103463489171931000e68d8b950b0615ec2bc884f109211e4be581ad116622c446d889f10f651ac61c9245312a0db438199050f721c4439f874f0e624c5c8b287bb167a34544bc995f0d8a000c48c88f90fd60f2c2068043107907ce22d84772bb105be68d8627316a2e52079c137244610ea021c16f03e5000e27290d1000603cc02184a10625096609b843b109207549118bff2a6e346cabf940d04b22c9461c8bf3380a393464c42598df21cc4393825916491c9e2bc9c012489096632086270cba62dc4a188a534063fd40b280ab18d21f6412c846b0e4d2ffe91188491a362ffc5928bf3172a51c48ae97ca97ff2c94a35862718722e54c5981ad18d2245c307c1dd1c7110ee665843b0c1e04dc5ff82e120792ffe21d81371092189c0ea908318a61604b5f8d1b0c8219744a188a50c4e62645ff4c538c1e348a21dc43b2106332c09b88492e412d1623496de8bcb11a494a443ba106183c31381d5087633543208b7d0bca33242c095450cb917960ea860f210610ec66a86270c8a06b42f28581158e2c34241847f316e308464088fd18a917960ea860f210610ec66a81ad0c4e2c2c2f28645158e62dc241847f18a6307c47e8c7e887745440ea81371a361904313843b22fe2d1221dcd1b383e06b4320848f1092189c32e8ac7128610ec24188a5164a5044a3899cb13c62ecc1ae9866a2a3075409b8d1b0c82212431396ff268245448b5917f914a250cb70865ca2d72d949df8acca2a3190431381ad22a219042c09c53115e22942c0862730124a846335151958e1974241847f160270c4ac78c14a107183c841513f82d6580a872c4652551420e09b903d9a46212c69343b18936195cadc915306da2dd4067846f03964c641d84fe5aaba2c1a48ecddb02cf03bc51c404383e207cc00c8167008624742724ee18ea60d84c824cd7b5d6332a59ed653104527ce0d781ad16d1245e3fc8419270923fe1ba920891ab313cc598c1891a306bc3f48ff090ef6b34d6780f928c26b24820844b019225f4b0992e282df05bc48b483dad163fcc0f8436b9146229c1b586128c1f04dcb408cca87bb46d4d3c42dd8fb620b209bc62703aa3f940ea813705ba0f7441e88770c1e346a3c3dbfb179d183e32b89f330e61e1c468860f08b60d1cab788d51419183e5e7860f13b923466018c9711fe29123c3c3b70c4e39944a3887d0ff252d439f8d2311a20edc4ee834b2f6653cc3c3840f328527ce4f994ad37f6300cddc8bce93e71fe4a5a873f12de310c5d9858111a125bedfd8bf290ef075409b82dd07ba20f431389f312de39944a089471f8621f4be596e117262cf443b8b49386a1fe41a3878706b2108c4e4c73f26ed25be41e8d3117fa63945cf483d8c4e3f94429883d2afe50c4a56847737f6623c5e7956d1781)))) (q (q (ReplayFast.packedGroup 6 0x160c5535531804e4452a97cdb921f152b6a568bf2926b1fa4947893528e553a68a981b923be629432b863b35ae628405286210b8a1a0c34386890fde5034db752c58fd2508a1e9c629109e6d4a1e6cae3251e2b52188c3cd062231a41e99ae3086239fc51c89170c824b145758c1528fb11d449c52c58c8211dc592893990a218a422e978087a721443b1849f06ee275c49c947d258a27c45d98aeb0b1a0f4c9d052c594721d8c24f837713ae24e4a3e92c507a70f4ca47c6411a3551f6218948ea58b16344289765346a6ce21e9c43126a6070c3fb83d3193124e63b1849f13ae0ddc42886591271446e59c8c07275e29221e6c3cd1871245e235843109260e04c57952f2a6251f21e6cc69122e0f34522473588621f6cb8392c5105a209c1c286cc879b245c18883cd086239fc39a849f34665f94d718477149250943f087e9315e283248bc311079a245c69187352445245e18883cd086239fc48b9ae28e6b195c218940d0fb248ec39a4e7f830e4d2ca3d80d5018618548db82372cae07fa48bc33f0c8211dc46cc90716490f3651c8c69067e11dc188849f0cb210c448b88d906ee446c424971301ce41446568c030e7e116c15891df1cfe39cc07483cca23710c488d948fa42e061c9a591df228b4514104511b91b25d949cc8905114a2fc49d78b2291b310c419f8477281a50bc3ec873f23be03a4a478bf32236236445294ada75e2c92a47d21712224d2aa14d7652ee242b248bc311067e127c32c891727ae3ca61bb893990ce3a3a48bcd270862245c68d89391e5211b42568fe32e8a18547ec9429179e1fa459d9814a853213c321833f08ee116c8564f29909e190c19f84772eca5ddc9cc90a11206160c7df928f31121f84c578c8e9273213c21892172eca4e64481890b1f7e2404947988933261f84c5789390cf22f2a49cd399120a22949d792171649245e427865503866b94bb2939912063efcc4487e12292213cbb88b251f562fca188c311156106563ed819529d123c622d8a7a91af092c48b431198d20c4451c47878fb6583a188c78718721d8c47883110d8a5ecc2068c98862323c432b847706961634428893908da198c4a0894d11ae2434bfa8f9f09562f3c20391ef0ff2502439f8310927316344289765341a4e62478c58d10a20c4c478846d1e526b8ca4786410cc65ecc4a08943081a3efc49793091a5e24e46584f298ec6127c1bb8d2710a219643b1849f10ce3ca2478c6590ec6127c4338477069616344288e8f06ee6b8c3208663120e2504aef8b388f0f2ac451c878711e2348a483c629344523c6478884f2cf2349a478cc693502346c61c890712862534497890d27326fec22b845d11e12be6399957291e323c45f989398c4a2be2483d993286623c668a949716491e1e51c8d2318721e1c25a92228bdf10340d785ef1272243447894288f0f0c4c634833f0f0e241c4a6890d1f3e4e64dfd845d179e092c1b395571601241e3208e653326669ca19860b307a10347cf83b1035e241c44f984303e252b4a06584399ee34bc3068b38b07b2c04644860d19411e1e19f8d1b35c66f7cc1e894d121a3e7c3c3583db34e349c32199631a2a6c4c677572d8b3a1cccaee4f31b3420404045938d263206e470a85a70e123df4414480388f23cc20aec26b0922108c3fc88032e5a4df49bb9689295e03ec07f815d0e02004c04082aaae272124abf81a28f4b126c073942123be1e948a9490f8866243c15187012e2515de1bd847d2dd215dac17c59d01a20532c10c08b038207fc0bc818535b15fbe397907aa8ab167421187052bba515441257c390a61d4c3db578b8b3a03449c557858b4614aababc209277220b2ba9c5a30a515ce631b9aacae5f4c04b93d1610cfe4072b91c4950ff21094b47c1bb2d1d42de26490ab0a6a15c4b1490b6a31b6ac48c6507b8ae241ec2699ab2ae43112c0b157178016001c0f156d5a4aa0624b6a5705aca6678ab6fc13d23bd5b5623884548f4b0c8cb9147938f261e940734ef19de23612b69c03709b55b1e03081daad8345ec8b887dea7cb00249f24077810601dc0094841908a210430d86151026177ab5bc36506e61cea866c157219923460a8814d00ea044241bc8d1126a20dab3ec45d21cd5996d149126acb3001c0cc561fb7ca188212bc2f905f6095c22882bb236e08e411a861b01fa4c5cce754f783763f72905c3692415515e9d5922523694be68db86170c2a08e411b844f01fa46d4a7b8162836f118c1589bfb12066cbc0db462d9f86515c97c93e704e203a470a9179002506de3168463120624147e188a527ce590c7fa8211008a02d405681b691a3191c46856138b46053aaeec3732bb9552ebe9954aac073934279554b81ca40fcaa553b781f64eda1fdc44b07f54b8e1c3817d25c5580632a9bacabb315e40a44fdd81163f72ae1d3b100c21492adbc4250391567e0458148ab3b16e49ec558d836a5634a4a557ba4e61a2aab6c2cb11ed432e34890caaad74224414555d9c2a4c6246ec08b040106de0b481b68743237488d42d985626fec92082d882df103c1d0816eaaa76a8c9d5554588a60e14cde53cb86c2022c38293caaa2f40fc100550b81161084d2f54cb86e663b2a5dc23f264952b60b29558a60b0d64982549b819e46d4cb581bf2bad522e237971f019e086c98c81791015) (q (ReplayFast.packedGroup 6 0x116c89559758c4a2e6abc3cbdf1532333cbc38b0cb2d71d0c3c258558ca61fdcb649b130b721e1c0c985ff2096417cc2a595f8b1a2202c9dc0d305f12e661898a948bdf11742f74b3f967e0d0419c8b46967f2dec19e8b3e939f2e642c689cea107116ca8140b7836a2b1a04bc45d0c5211e432294690b0225044a1894d2e9e3f0c452890d1f42525484184a7008a06cc2088097016e0012c8fc08d3489643e2c4865c9117059444543f38b1a4e720e8d4352b3207441f95907831e10c49788665336563c60c39add269563a604687032ea660b681994caa70b1fe49c241738c5211e4322894112863f0c452982c8177117431484790c8a25044a1894d1f8622944868fa1045a3e8c7fa84a9008a06c40b980bab05b3e84116982d1f45636e3819752a82f10c4d4f941732a21d2c29c582d9fea05cc0b48870b0530594d035809a62e0822445c42904560694d6f40bb8176025c44557798ca64a52b94c44f343518b6243862c9e53275c794539d836a5dea96cd39d2c61095e12b8c38926f24dc9d752d3a2a6477c07c91b700fe06e432b849b2b7255242ce8e1502a20dd496947938b3a1e4a92ac36f201921de43b9ab1030208d4aca8148a477215c96c4fe9ae3e11bcc3d8fd92b7248ecdd58fe904361154a5a92550d0650348bd500b8c52402a3e5c7cb0719409e0429026ad8b02c40578bb8abcf1d0c63355bba74a2f026cad0ff2fd63652ad5c58d18cd569e639884b18ed53f61a1833b177d095e12b8c6889a31344735549b9b72606aa47dac52b5647428a2c2a507ee5ca2846db0d23c652d2805c58d12951bee37d94fc9927094cbbc425799264d0412b463d8b2a6c42209c63d2b4d095e12b949b08252d36ceb928f18fd2a8e19e8aa28827095c2098b4d1926423451d9913211a12349ab946f1a361904424900b0b1a4e84603508d947218a4c159913201712349ab884928de346cd618e7f8c824e945f84b4d99962d345938b4d358612349ab884928de346c8058429137e4514aab96c5211a39fa8a2d56505263f6a73fc6412ee2196a5a6c4291fc6485c0c3934b1cfe18548a295e68827095c5a68413291e2a4c1899a41160d104e5a6825708262124c4c8c9384ae332a209c413199520de3129497199d104e55884650626349cadd9ac3292e595ca708d1b0826324cdca8a09106e28c2649c4a31926325c312982aab7726ec6938465091a686cc049828a74f595c0ea4413891a104cadd93a6b053555c331580992823efcb62d9d71645595e31d91d334f60882a93d903180d2d365a682572937332ca47c48d385d4d569da8cc4969b095c5a6903d3586332a175d50505d642aa98fc58327412d3612b931f1a4e28e432186290cbe250c9aa8b4d19954d56452820b29594c7e69384850c5262bc84753038b124e823c9c0d126d26b6c014803702a21e4ccb052d390a645bc8fac4710f49473e96992752e3e05e430c949aa2df1674069938aa03303f407c9527207e6c748da4b75a6aa0a8a551c6430e861c8480c4a4186262a0a12bc25718d128be0698733145e683a12bc2571871235ec048b168f13190468c46d3810205422f7c64321cd0c463218b2684af0c4412b85ef22a6477c07c91b700fe126c32b95b90d8b4c5c98f45ef96ea17bc36981d50d8a11ac21788d68da717bc5ba8faf164a1b14069849b0f12290442480e7284253ac369872d30d5290623b8a41157a2ae41a08641120d290622e862908ee29041a0948e948332b4698840d14811e2636286570fee69248b78ab10cb2127c8fa84770eb60d04d03816d1a291d6e6569a971a5517be5ba85ef03aa1d6c3c48313107b214455e478986262a8c52b475b8eb620f22f7c65708ee127c32c9a412eca1e24424885123ea5c4c0739421157a32b4698960f166a1f8420681af0c8217bcc1685b31a5618dcb624789b4824c0c8e784770f122cc4320942935962c928e7d303239e2c923c4c3390f114c0e981960f291f523c23b8906ac1f0ce41a08c02abdf165c07e91b51c2a6dda981c6570fee69248b79a8108ee326468a9a9715614be668a9bc5156145be8359b13032645a48b74b75acf250344298b7528412ab63208aaca3b3072c8ec50d388b60ce4af74a75b3ae325c9478b2e84af0c4424f8a7504ae212442793d721a66c6cc5650d386da11ac399859d256a1d86c1487b9057a1bc43b0425794ea0c44b2b8d2704ae4be459292f92eee434cb07898d114a3e8c7fa816501564c0ab07d8890fc2583a12bc49f0cb2095c4338d27021e62ce76b98af8e86348a12bc0d308d61ccc1b68256b15b0c4c5605657acae349ac50c7db30b316f40c19182acaf0c44b2b8b253482610ab2bca750622595cc21c3131561595e321845d21ce034c691873330d529d69118a74a8af10c40458fdaa8ab21242069455196129d61888a7528ae4be67f1934b019202f497c5457acae2fca869d4570316434ab2bc31114ea349cdfd833908ee2c944818fbf31121f84d03816521a6583e68d928f086262bc64c50d3a8ae070c03f820094eb0c44b07846d292e504c1898a7506265d1456090d337f5583e592960f06262a8e53a99ad1545583e5f98ab12c1e6fec4858901286611dc19c9a0702da059468e87871a2d583edfd890b1202662aaefc37713ae3a3aab9d7e5120e42b422d89b0aaaf16345914aa78b1a) (ReplayFast.packedGroup 6 0x3ebc5cd95d115991e66dff854f96f2589c41b9bf68943010c61c82570942153c41e8a930f32212c55e48858e120ab2425c4770c820d044838a5a8f332a4c41e949714d62af455a862532b243b40d281b5158250d4548454f8626153c25e8483285622bc4528ccb10a21e6459a8fa32ba205944428d2a8f33214425e848327ae1e64425454f9116153c4668a73164923363208ba508ee0d044838acc9117153cdfb88cc8a9f3ebc18944a1808630e412b8ab10a9e0c4c2508849097a4f5c24181ad285622bc7e188a51206222c428976518062cd40f9862904261034c5a80ab195a15e499e972f20fd222e25e8313161a6fdcbea8211158e573c0b28ccf0fb65214440ccb70b0e336a250c4a10c522344dfb8ae12c1e120cbc897ca8943589c250454f8a9e222c440949727ae1d82445c88b107b20f454c488b94e2153c2418a991116525c55a488b8c82189447890ac9103153c2418313292e1d843cc8ccb10a2212ea1b8c968f332124236959923de41fc139917c8ec3120ca158fc31282240cb1399932f266fec5fd454f897a1284a4b9974897b2e944288b7c89432cfc732894d121a5d1c5be40bb9512568c555406982ca120c32085e72c4e06b43059605097a101c3f092312f9241d2021cd1b0176128403480428853228c56140f7a74651c2064d31f13a501a629e898100d1010e05d84a10a7a01a42148c390a9e010c424876101ee03249ab848f3362348c425932b180d03deccb9b93215e03da3b0d52d00a9010e61c854f0176128429e8069085211943cc804300aa482c1b48d230a7a01a402a84830c8a189c32c858128d25d344a083051f8608ac0d298d7040d010e29e806908521d8406480431646300c158947108c634ec45188a5365e6c9c65647618a7a189c3b040438c8a47eca348943114a010a3ccd9970175153e05d84a11872095cccb8b9323f62ea2250c4a10176153c4c0884926ae123c81e454f8a9e12844c080ba8a9f02ec25098cb1872153cccb8cff25e2348c21480c92ee2349c3a1990b2b7a161c0d28207011a33ba0ffc943114a25047e1846311160842064d225030e4d2c05e80c912fa401c03981fe8a9f1284c658c390f3223fcbbb8055144a1914a90888132be22bcc6f88a50a9d23fe12b8c39319612843cc92f100aa5dc43d084830c8a23fc97c822d115e229451c93af180523fecaf8a388f4326ecaab88808f3301547f192170c461d8639d8659076e16b44408fb4894302ec0ea98cb0f324ccc3d09923109223fcc58884903aa1d84ce28ab1164a345464c8bf3094258c2a93cd2f2a4e2ce2c91c0bb319607543cc93330f42665cc9199c588562184d8359c3956206ac64c5923aee22ac4322865f1282600c64c99231a4d637611590a7034a6c54656552d86d212ea3d0cc390f42665c81e4de78c8a5dc432f8943114a600c6508bcf32062c023d0d99703aa4ccc6918d272a5a2c923ccc0bb1872095c95b9997207a665c0ea8659021a043c3d087993626096c2d78eb931ba379c07797e4b1bb2204dca47a1abf61e66de384832e924f5497c8ce7372a6372378c6f10f321e84919868ab37701fc9f042bb85762e5acd4d89f0b2e0234c8f814f0f6f64e410347b58f6a1edc378872eb32b05943c3582b974a274cc158ba8aa5b18a487652238c5260aa5f3cba521da2ea215dc743172502ee05d8d1a836f0c4c55240bb857602ec61c82572992332c9118ccb17ce07545ca999533760754cd4952d036d66ee3139ae103aa6bcc51c5995b63601525f3d4c919722f9c65c8b8703aa66eca969995363606daa96c4310fb666cc0c78703011a168cd41952d0bfa14a2cddc645332a702ccdd59958c8a0754d79999535ee66eea818a24b353189cd7089bb335a2772ac2d0332b096656a1f9ae285770aec68d54b18e060234294882b2112081215dc0bb0576332c42788492962349abc1d7830f6d5a5e3129b4692c71064b4b42bd94f629cc57041b783ca532468a8b2517e606dc69342bb81760af46658c393196120c12b82bb332a1e1c0b28b25340e0ce45f942bd81760af4afd8ccb3196665461c42238446031406b900712c56656de3896e857b57ec15e9ae292df191432f894d121a25ba3b0c46b35c6167439992b506da1d82878c6450cbe25344869bfb09062b6c8788bf4a96353c4a58598b88a2112495a9ae2b197095c5ca567d8e5e5772a64d4f110a652c63fb9a9f32a21d2c29c868b145f1be441142bd81a211b4c54859d0e664ad41b694c9145e0be415e94b10e060ef4d818828a82f214ca0b48d18c522b3215dc46b35c64ad4069836d0b3a0aec46840bb817654eea4c8d22a86f191455e840d035650dcb028fc302ca240ca5581f3180552664288cca956f0c4c55b4a678626299a05dc0bb1a3550a6a4c8fa0817702ec69153538c4a34aa97cda77146d02ee61c8257199602ec5ca92f906824d4cc658b24a6a7160467f52f983aa6bccafd8b95076e6f1c4408a38832316045c340bb972a19141a0847703224bc4de3995f017650a4d719af31a4e59f459240bba5e210c429e93531a2a28e4a149af3058e326459280bb08ba54ec97c54298c8a28e4d799428a5f312a44818fc31f4206945928cef350a681a0c8cb950cb261e4c2a8341331619140c892f9164906462358645068252ac0c88ab1347e3262cc5dbc717e6))) (q (q (ReplayFast.packedGroup 6 0x43724bcc4970fb6040412e917d03a63524433897908a60e0c3e8832b047a09b430e80131c2a02a24bcc4970fb6040412e917d03a625e40c183c5078611341958331050626124bcc10121a24b844bc50d1892e456c1e183c107520afc009807521a145f6080838123b258ac4bcd2f10025097631b84d5032e097494b917d0bc616eccde41d392f2074a6a4c42b32d124aec2182510fb60e3c0348659125610bc1e48d48925724ac1c7835700d126168f5882492572614217892a9a9347bc43398591a9124ae1c7806904a2196449591ef10ce62846a451efa1621c2416e4ac38fb6125c32a985929f22b0c835492b8fb624aa8bec4d5032e5834b1f50d1a9c61b943ac4af98fb22be2865c31322f920c633089411f7e20c4c56472b8e56510a128c25130852be657c94af01cd3ee642b9b64930b0e3c03484971f711b9613786f705550ee60ea8d1b0c820c4c8684251871e01a424b825128620ee408083610b3a14fc382842f05b64a640e986e5130a20b4414891d101a13741c290cb24f61e3c99d50cb86c24a64d20844d078642d4cd0498586c21f643ea9201258249ea372c42f06c21c142ce808f26ad13462818f6087730ee41c7806904a20d6c21786e5130a29f426891ef0126003c0299ad489a30d6c2178705071e1f643ea92c129c649bc0498281005a13424c2c35b085e1c1424b865529e26ea411d83f723de0ca4190826f0a721cbc91946e5871e01a412883b906b610bc38282ad055648e482786dfa7e233ba1dcc38f00d209449a5807d29c20e3c034825106b610bc38283b90f8218f21dcc251071e01a49a580890b2a13e41ad870533724ef488a83b905020ca43728e6a87730e3c03482512696022403e8595277a040ca7299b9222a6ea427c835b085e1c143b18301054a094c1dc882936c269d475f8eab1cf2432c76243b9871e01a43b184970faa203c1dc92c129ba1ad436f9a991d663afc6d589851d414ef6dd4835b085e14fccdc849705b608d411d94bf0c2a187406e85730f1e1cbc198832f0faa0a04a7d534b8e0a16549a5835b085e4d5eb3f93cf0a514d2e38193bd37514cf66c68d530bd6360a97ac61725e94cee8a6823aa63f456cb0e425184a23b22858c6590b5e096c75e41d38202125c85881d3039a6bf4978ce1514e14a6604094c0a52f114c226964887176e3c4154251871e01a432c825107021064b1594e10716219c32b91df2b320ca4a04438b88320e0424b846522b65874c4e9649216a5a0c11a4251885e0e3c03492f131aa19641288709167d0946978838f00d22be4c6a915323be040c32c8251063e6924a5a8a7534523f3caac83c522ca0a4ca4f81e129ea6704de14251871e01a457c91df0206195c490929922a6125c8fd825123de35247e794e5078a0f0c140844d065a20e41c594ae84a30e3c03486572532454c8fd98d523be0ab4155825106526ea4a5a8a7522ca4a5ca4f4af98fb21f544078af8a5e30e3c034865926b6219a94bc65929ea2cfe2d78b3ea3f710bcaac9489005242d28f7c2512b05434685780e321a20462379c497057251d423598ef324d18f62ca86f30e5e18f44b0517d81c604644cb8da8a15f546c4d2507588a6324c9004fa788c618a41084f89876e52f269ec65909f234f4b544f57882a59ea560d03515820cba553c943114a25047df862927222f3c9478c0693476cfc55389a2899f114c1c084ce9c67562c719876b0ee23e1a719cf8f0ef63e22707c14f0aca051a5c6cf570bd6394259fc25b1d651f4622987d095f352bca5a4ac38a6e6bf2560c32b2022262436a92009537618cb144a8986a60ae4235891a94eb01848464a71857e45e24bcc5b92c812476341867f101901a60348ab091ff118caf948cdb0322692157c62914b501a6157846500d2212495482af00d223fc94b88cc91ff095c61c8043172a06b42f381dd021a2472466d341207922867078d528e731c5439c406980860abc61c8257119a589c31288a1091201a4d878d149143120cb13942b116a264c3128629268223c447f88a11602128c59c48ff8bce525c53a8b3891e334bcad18ca0919b0abc12b8c3908ca233499d81d111e24f744688be691e30744cba8be683a3119439381d0919b0abc12b804326821e62450c42b08ca5ca4aff479996e6128c5d44761995a163450642af855e2ac2250ca872b462a6a157c4a1008630e412b8313055e332c3b087db171a095c61c804309420abc66587610626525c3ed884f08ee1e64a1588af1f86229448188a10a9a446ca2a81f29143010c0d685e704ae183a3ccc5e7373e1c9c0ee8b73035e10342178e328ec3213c23b85e70ec206b4a1588af114a1e643078b3911175744697460f8e4e183a3ccc4770ec2213c1898849242a0594cef840d0f32212e31285ce8f3334bc3938ca08b9f50ac458889f115e24bc2e7476186266e7c5cd872716e606bc2068761319e2b323b0d2151f5e05945a481f1114207ca2e7c9790a9f1f84b4585cf080e1f3c41342af862619042a784770f3206b4b13942b14e6182c45988b11f86236c43d8903128217b4dfd8761292e0af4399824b37d6683c15789bf067e669c0779a3f106f3e9c1874761ac4e1d8457c97708f33153c1898837292e23447328943129a229448687990e66557c56648378a9e0c4ccba8e6512862534452890d0f32) (ReplayFast.packedGroup 6 0x4f5ca4b9215270605941c78069107a526466d8d311a5611e4cef81ad2baa10343f094f3192d18360e882bd109211b41c7934300d1171e2c68a3888772124236933109790746558843b057a074490a817f292e06dc9cb846d0c1a0d242e39c128c1b0e3c0348491070210648ad961d0e460f0415f801304ee3074ca645c78692600c640891b19410d2632286252f262fec5158ca083a32ac40db82bd0876346c1a49333148a07449a993dd0c1a325c67a9631115a669a0e8d6ed300634ec0e88c9686930af421d8d1b266606dc10586d70b8e52cc9ee860d01561e1c3318941128e3f0c44a9631307a2f3c50683492bc51e1e2c6858714411b5e0d6838f00d21e1c3129bdd0b1a198c4a08fc32c62590c36b81d11a5d1e1e0d6838f00d2122c23681192dda3994c01894112661b5c1c081d122b634bcb0e94733202627236bcfb9196110ee15e81b7071e01a4afd92b3378e600c64c42bd871e01a415e884936ca54ea15ec2bd157a0af421d86d7166a29cc66d46d782322e4a15ecab10dae0af421d8787126e2c34598891115c124de1c78069087618a45398cdf30061f746404787890e24dc3c38b0d12222cc23c3c62914e65bb466a46d788760af408c838f00d22e7c5668b4916fa19041a3890708f611d45d487dd16e50af60db86450dae1e1c15e976514e611e4a6398e516722c04481997b28691e1e21d81192f0e615466f46d7836e191421d838f00d2121c36b8b0d15c25d94a6398e51602240c248838132391b5e0db843b14e6332a21dc6d7155e1b5c08c93410f0e2e946988b35087634ea3c3c6d7268234ec08c86d7174a121c3228b351806637445788a532063e9ccca8d2a8daf4d0455881b70dae1e1c6038487126f2ff4570862933451e1e36b81b70f0e24f459c8d350c523994c0189431962229449b9b0e927b2ce469a9a012a4d1e1e36b81b7071e01a49ba87870c526d342518b008f0f121c3c3493782ca3e9a3c3d9a31a351b5e0db86d7180e0e3c034937515c22f3c31498028daf06dc1c780690dae24dc3228de70f0e2ce40b2862927463e9a36bc38f00d24dd46f387db2c361e1c0b286d70c525e9c580858725b11b5ee1488a30dad24de3ff94f2836f04645ca40bb8626075405d81b68943128454a491b88f21914312996333462534d468bcc92235f2c7e298e490636ff4bfa47d9857e03ec29b80c101511f462cb90aa8f5303fcaa247a39662525458046f38c826dca36bd7b914b6600c580443d8cb22cfa1dcd0c52e55074e23f9696823304641c7806903a60c4c1dc9431306e09421dcc849092e4d1441e41d382320e3c03481d3286260dc5e2423d926e54420e9c38f00d2046442481d32d0a0ee20e9c1d30c6e046442487db071e01a424b865930ce4f5cb8980e729d652bc4c284d323be53e42de977e83a704641c7806903a6352411e843d28621aae1898250887b35241d2c313107908f61c7806903a60464424823d06c216741d2842f36090e963ec87d525821ed211ecd4931aa4f5a0e9c11910920e3c034823d071e01a40e9810529c20464424838f00d210f45e284b52d0a0e9233ccb39109e2c321d2c11910920e3c034849727ae454c07387550eae53ac345870123f508f6c4c83a483a708f41c7806906b604640e9843d823221241c78069092e4d121dcd03d02310e961899a27107a50c4c564251b44e2aca11ec42f023221241c78069092e08f4d8287d90faa4b0419882db240108f6424849730ce074e8ef93d68307659c3ec87d52c3a480439792c1246504661c7806904a204644bc834f03aa125c23582b9299a060c080843d0de6649c19586ab0dae032c05f81d320a652da0e9c2b9092e0cac3ed921304da53920c1c1d511fa11ac15c87db092e060c081810503a60e9417a823d28ba5f7a11ed0df032e68a401982390c3662fa0e9c1050206074ca2e978e83a711ac15c97ab1236074a0c1c42f03aa23f43ed818283a711ac15c84970306040c08297548307125c11a87d12425046621781d3071e01a41ad825103a625e4189983303aa0e3c03494310fb619640c181011222346c12e90af296662b4330811921960ee44a089970b521e8c3d4879b1f7e36bc6d68da709f236c4947895d2355060e0c1838f00d214fc0e9418392f2074c1288a5503aa0e3c03494310fb6125c1e48705030608f430d86150cf2176c48e84db0b46023cb3f90350a51060e1c7806903a60b6c38282510fb60f244bc8a55292e6d24320831330660754a188497297e1f4449e80e506560cc402f873f0e9a077c0c183c52ab20a04345814b21ba15e43f0883094ab074c1c780690a7e0e3c0348497046a0e3c03481d304a225e416d870503aa346c32083130fb6125c3e8893d21fa0cc441690af0f36432a4bcc1d3071e01a41ad842f12f1261631b84d5032e40b42f19a292b6924f63ed844d20ea0f0c86e9401127925e61c7806904a21f6c1e4897930b253e24bcc38f00d2125c11a838f00d209443ed83c91586074c382853f092e08ec30d867930b2460caca893d927a0aaa495c6290c4e29520e9c1d33085133eb2e894283a70e3c034892b06b210bc0e9425d8c865a7a0e9c38f00d2094449581d302021f6c24b865904ba45f44bc918f099e52fc4c280e729d659a4a574985892e1f6c080825d130a62840094985a5c2538c64994af1072)) (q (ReplayFast.packedGroup 6 0x34aa21dc6450cbe250c45297b902d20e3c04b932d2fae02d4231894d121a25047e18301086210ec3ab912b31ca0cdc1658d3b062e6cbc65647578a9a337a21dc6450cbe250c45297b902ca253448689411f860e3c04b85390d423e84c7281a51a6250d421d46a1871e025c9968cca8a7310c4a7887f7233e1d5c3aa94af0a721a8441447278b4652c2378d269180d183e5f98b250a9e183cc1b86450cf36f049d0460fb7f2332a2f1c34537fa581a2e7dbfd0951153e0bd8b948a9b590c43893e6894318a457042b790ea0ada1d7c7c3075e2d02202c1b527c50fce1c095cb16a64c5a1ddc0592c490d263229c4882f70e3c04b8659092e05ec9d498d5324a66840df808b08620d6437284f704124c5c15f93b707524c948f58f3082f7125c1c7809702f610c41a991df0206041498b83c520de0d2414d8829105a20e4140829306590d260bd834923bd0d4e3ea8af886930e3c04b84310317040c082980882f74d6c24b838f012e1964218834902f6080c0dc8085236e53e415f8ec92ab258ec433832b03de0a043ea83c482f705ec0c581f735a90d261c78097092e4d6c21886590412081c0c591b7057e0ea417f8349105a549438290b0869358ec991886685ff0eec17f42af857e115212cc2ad055258ec1c5423199424a3c69741ef86b66cd20e8c0910e12081cab594f483071894cc985b523350466506876127422f3a04bc069030603640e980972b1e20f45238250812f060c1c7806911fa074c0c1838f00d2025c5238119057211ac95a81d501b2074204bc183071e01a40e980d90232025c20281d5306666fc556866112823f0c0ea82af1571025e12c8183071e01a40e9835301b20ae408c809703060e3c03481d306a60ae40f74097b87a07544958231069202ec2508097036a568cbbd8581157d0d26118892b14c629a45368a6114be160423d92c484630754be78a67154a2e645468ab715762964118946884b3060c1c7958f00d1074e0e980d903060e3c03496b9107a51ac12841d383060e3c03488fd01b2060c12c838f00d251ac02a81d284b3060cd71864101b2046412c89a3306619844a08fc3055f29aca4a8a90812f293c04b8a8e84b30e3c03481832b1e6b8c32080d902323ebc157825906922a1c4d083f3152d0d264d59bf914b509665348a611332297ca3e8a4a83af38dc2f58ea881b30c4c0c1838f00d20ae41a482591092060c2a6838f00d24f5c24c94eb069e1264a8f82b920460364961875703ae51022a6c2591092060c1c7929300d109660c1838f00d223f41c7806903060c4c12c84051f5e1532202c4992a3e11ac20288008a9b0e3c0348183069e04640c1805503ba6b8c1c780692b1e408c055854d035a38e22a6c8d11cca250c4528b7d1fea2b32202c46b05720d4c06987d915120becb6c87a90025075e39681d684b30c4c0c1838f00d20ae412c83498e666faa12cc183071e01a447e8659071e01a40c1958f10ce04641a482590bce06b40ee8e3e869304643cc8259871e01a40c1831305726b8c1a981ef81a63fda0e9c11903a32ffc53541838306610a0dbd2c107021064cb394830e5e4804919418383062ac20cbc6251569060e0e881b7109204641c78069306e060ca4b921502ca0d24dcf819703a6213c23c8d2f1096346a0e9c38f00d20464c1b9497242a05944248349373e065c6678cd52f26173c2438cde832f1914a7892b3032e213c12c8cb0832f1914c1b8849199e320423f81ab2c62074cb0288b10af2101c44f81ef06b61c1403387b50f720aaca44895a830707441c78069036e21240c184050fb618dc24c875326da503ca75861b0c3a1fd4397949f22ca1be426987b10bc615d43598361032e47a406e440583a20e3c0349837178a06da0c1c40503a206dc424838f00d25dc40c1854d109e346cc5a97cb0af222bc452952709321d4ca75835b0f6915361c7806903a206dc2028183023260dc37881ad0c1e06b4bb88645109219e42a68ccf02da640c45188a71266227c498854f1fe11bc61c78069306e33520c1d8370bce6e8c2a68183109e549c4518fc32c623e84a9a893c83072124c1b9ba30cf253c4bb88645199e640c45188a51f86250cb18865d0af2320420c996703061ffc3978a05104a113437c86f112c1101608c81d1071e01a4c1b81b710926e7c1a4c4990ea624420dbc1b7123629cc32288ad03a20e3c0348405126e525c90a895d0c4a34bc393834892bb1914539893708f2600c9c999a305be03a40d296332a1224f41c08419263524f66589ba3194d24de23c9765298e2c049938b38880b246c0db88ad071e01a449b9497080a6cb41a44405871e01a40e881b7123624dc90a84790c8a600c32f996f27260b7c847894d0fc203a40d2873f121a58cca848405388a6854506826d329d24de53997652c6e6cb4580491b836e22b40e8891b19be1c9c49b8c81292e5e4cc014937b7ee682a48dc1b7115a24dca4b97933006246a49bc8ad37ee06dc24388ad071e01a4c01942505be1f840d299491901246e90a817f272e121c1c7806905be4f54a1281a501d21f84b19801318f61016248827708092446a0794eb0fea1cbc50348ad83a20e3cc1b806883eb58240fa46d7959e27549c88b4a8c1b182c66c443ba92a325a0e8c1d130850af61898a6a83a304641c78069057a0744424843b0c1a) (ReplayFast.packedGroup 6 0x2b40c38005187210c40218981318a08240db848305be06d464b90ed196106de0c3846d31ea0a4c90240ad871e001461c8483012e10c40218641015a18a4bb884a1031e1f6c46281b737ee5d9419c9bfb2a0655cc48194590f4506de42b9b0f0bc62ce2056c1ef015a06dc1c780051872120c021864105be197c0d281b5129a50d40ff41ef871e025caf580ad836e0e3c0028c39008607bc12983cb0c82197c4a6890d37f62c34320865f129a2434dfd8943114a0ac4bea978d016a337c24182df03664f5407880ad2fc1094e1c780051872010c0db81ef0906190416f865f036a25340ffc90d37f632020f7c00503de12241c08465071e30e404b843100861904ba4865f128249a4e1f8a4883df0e3c0028c390906010c04b974905be06d40f79363141907be1c780050086190432f8c3909060b7c0da81b7012e07bc0ff8b00836f001461c8483036e094ca1a81a505bd094e0db8253000a30e48788bde84a70e041c780970862001402184652e0e094ccc98bfa84a712241c086f1128106de1c780051872010c241876082f76fec92090d2815b1f8c05640c9b6e25462002c17b000a03241e49497159903261c78097000a5594129818f0fb65ef4218906f02f61964c8380c9265a1e8c04583590d421f0c37281e330b266cc384952520f206dc27b9752836f219c39d91650fde52bc38e40c9871e025c0bd80050cb2641cab282530fb610c40c780c9093e70841018fdb3366014c14d9859230620b483c81e30b761fe40db886681930e3c04b817b000a1f6c0c783c9019262745be40c982f60f241c78097000a641c68d86410fba03243ed8431031e1b5cc1b96d116ee080cc2c81e28daf082c1c7809702f60014c838d1b0c8218a41e48b7d1f721d5c4a089431f7e22940f7928f0dad1f760bd8b4907930e3c04b800528ae0f223e1c3590862063c3ed906f01fe09b4970832b089e5c1a3d1c08b27911a861ac842d070209acb3b95cb2e1e004c07d82bf227d0f261c78097000a063c21887db2aca0f2483782530d42500c9ee94b3288a57ecaff99550b76113c44e8d1b19962fcc29c89031f861e66a4a8c988a7311e429c46a1871e025c002956504a61f6c218818f02f6641c35096d13842080ccd998592306078c2dd81b68d4300143508757871e025c0c787db0cc60edca42825a8d430e3c04b80050862063c4a08fc328520e3c04b80050fb6063c35087dd365a627466f46a1871e025c00299071a3625047e194950c8a07ba2f1d5a3160114e6bfa9a15148907be08c8b00800b0e3c04b8005086207bc04597b484472dcc5d4928f173d07be0bd81ef071e025c00287990f461f0c1118d1b0a72664c5cd45398d4214e421881872da20d6c3ab4539929a24344a08fbf0bc6275494789c684470e3c04b817b000a07bc21887990f86061c29c997504462734dd39a5917511f0e0bd81ef16911e8e3cc817b03de0e3c04b800532ea1a845a487a31a3619043e19993139e19823e1c94d121a564cc9497f513a11e8e0bd838f012e00140c381ef0d421e645a49975086214e411183b70f46242c4809c4a8f47178c41889d08f3305ec0f7935b16f907be1c78097000a061c99081ee8a9f153c66a443b90a64db20f7c005071e025ca99800508760e3c04b89810d4210c40f78d1b0f32061c0bd835b2da21d5c2a787a308b6191432f912b068a2fbc507454f990211fc2a7475788da214c3ab936d21b651e20f7c00508761f0c3cc817b071e025c0c3853929e21a840f78fc31206178c51c41ef871e025c21884790c8a061c2368fa103de08b23e1c38f012e10ec4c08cca8f3300141c7809702d21f0c68d86a10f3210ec1c7809713022f523e1c005087605a4a78838f012e26045ea8479071e025c218818708da4e4c16f81ef81d20694102835b2ab20b6c90092c103de0cbc2278281077d1e8e23c854f836a0b7a21dc38f012e0014350854f0876346c3d182cb0c4a4d4c97b8ca08f53116cbc08a3e8597116c23c82df225606d416547a3800a0e3c04b843b0d42153c68d81690f3311e43b0c2df036a2f3a350c18708da0e04248931f335d153e21d838f012e00142189af30a9e088cba2845b076e609c1a2860f868e29122a7c43b093e19641c78097000a061c29c886702d20e3c04b9af30862061c11184790cb20b7c0d2820501226efa21dd35b1995088e912818708da4e5c31d8222882325047e1949518f50f3e20b98f086ff11e422d86450cbe44acc61837f325a25021bfc45b0c8a197c895944b05970d1c64b41698c4a2fea002cbf30a9e183cbb88169000a191432f89411f860e3c04b89bf265a0d84586845b27263e8407481a51eae1e8c580944b37462ce2056c6450cbe250416f93d511ee01141bf4005aee2191432f8943114a5ee4beb80ad016a118c4a08fc3071e025c0f2843b0d4211e489593932f523e84165804502a60f3c0028410879f25047e18fa108f20f3c47b475790a662aca078453089a0b04afe916488775dc4322865f12862294bdc816502d225047e1860f071e025cc1b8a171f420694cc04169aee2191432f894d121a183c1c7809702d226fc59a932d31ca2c320b4d7710c8a197c4a6890d128622944a08fc30c1e0c04beb97b9016a10ec51f8a4502d2639450b854d1f72292221dc6450cbe2534486838f012e4cb421d8ccf31ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c424d9b79233e1fdc19196bb22690b2604d849b0cae0c44164836b1a361904cc98941128624cc452966705ae0e8a1b5c09b0936195c1b582391a3606943ab999286d72c1c164c2c90c4a026c68d86413326250c452836b2cce11749d28257000a6de4a188bb5177e0f4623a978086d7346ccc9894d121a0b241b5825708b24e64575436b9a36664c4a6890d06d6651c04d9b7915fd0dae68d9993129a2434164809b000a2b4cc94847536f22bba164c09b0936195c18880051466664c4a089431266229416498a305af08e40d2871c85930c445199993129a24344a188a50592095cb33836a85930c445199993129a24344a188a5013600144df966713b20b24dbc89f4859311d4bfa943113fd026e16b946f0592026c1e88d17094a330a16bc2c90136153c36b825707a21d8468b8bed0c8618a405791591862344c24282b1067610dc43082d71d351d8612b84610c52334460d8bd72766121415893af1156228c1bc837b1f7e31f441981c10926109493346d78a9e0b2404d83d1198609745f69159259e344a2a7c2c901360f4468b84a587a62fb21e8c09b062228c2164cb1f01370c44592809b0592599c45289433326346ca378cca85930b2400289fb0c860014add43a3800a27dc9d28bb685930b24181d46f19990b26002854f0dad026e5928625062211741e882572cce05d445188a7114a3efc47389051286651ccc98d1b03861294321847b32fe62243309a071c86101c3f086bf0eea44d42d986130e1e1d8424983ff06f223dc04d83030e92259c4b4887311f20b243f687bd07451d8622e8a0907a64e645d544a584ae599c452890502ea117425293991875129624f883f1432681a1e8cb2506220f440e084a51072599c4518fbf0ec2622241cc005104a0f4c5dd44a5800a1b5c452894333265db468d43d18c4a12941e8817532fe1bc62048c9887a311ec3128005104a54f45dd421388f611744a08943129a3efc452890d3112084cc32960707a255b2252c0050dae22944828b3309491b5eb338a03289a2f0a1b5c9b137f626ca188c311143e0c4436b98a51a221bc436b83111986635412b950f10720dac5f699ad19f10dae5d78c0f06d6309a41cc64131aa095c230862923be03e48a991b700fe629453a950f000a4b4c6188839367215e42c38ce9099a149241ccc9f22ba2fe2378cb1f0daf0c44c6a8257314a2c94b33854f914a250ccc98d1a86230c4468a4541a752113c0e193ab0c5265fc0b293650dca08021e6d28f1f62651a1b5c4750812518a188c6250622095c592966708c2228c4528fbf120a250ccc98541079a0daca37884b10e2213a1e6d99304ae20e41e6454186222c9437882572cce229448288a31f7e11843128541276a4eac07e88390dae153a41cd3a908e6070c9d593b504ae651c2538b09080e190c98a87e13322081c372c07f2369150612b9667114a250ccc9890519aa0f363e1994718226fec5e643118c4a61f4045810104ba0c441e686e50a820d7441c814f2cce15e49cf43cd862266840dc81bf30fa0974c92810101161894002955d06d622741e688312cce2294482994719290f36cc983cd128611ec23a9056913b189464883cd1a1231746468175343d0f3622e8625332642b44a18337114a5e6c0a34311879a66840dc81bf30fa6494080808b000a55741888af290eb10244a7487198822ff42429363154634c2427d46f19f5212ea378d34907351bc418c00518c91506a37825d1062150467f858126c6348a2a0c1750b6a196c4a089430c26229449792870b9a150467f4831800a095ccd09925034a129449a8c48894b001463b436b86d633344189355000a129465c8bd52fb631ecc4b8c18906361f466244a584ae61f4628436b800a313c0ba85b50c82129465c8bd506d618aa252c65b128632e45ea88a50c550f36cd09925034a0f34a378b30879b2ce449a8b0086232c841888b19079a0d840a785793136196a1e6c3111632235c32d8941129a3efc48683cd2e7e2c0c5878b37081211d42524447aa1e282c8ef80e910ae4af407383372d0a1cfc22389ec904b00144fd47dd966a16344df47618fc210949be46f1a6c61bc4372825728de1d843e1c1c11fb91e8e9848d228ec3349c6918d1b17e6234c64c4757928224cc38edafb28e51bc661c86e581166684080835d037e06e470a81468daf070cc8694ca8d43102485f45e398f63314b9a95ae8a9f55c412b8c190a9e4eac9d480e908e63334dab8835131a264446d86d68a9f333460c95710a9e26344c88993114a236c48085e3250e02ac35080e90daf2f54b9a831518fd1a86acf85790cb5178e5eb973518f9153eab88b4d26123462250cd3726490f361e68adc879f2e945be82530e420d1c7938f82879315ec5c3425383222e920ffd2010e3906de2d3938c815b06d449a4005836e02b41c7800504ae025cbad921711a106de0ff838f000a30e40db80ad0086190412b865f129a2434dfd8b7c83ff02b41c7800504ae30e404b81ff26c64d045f341ffa68202b41c7800504ae30e404b8981305506de1c78005015a095c5a440ad871e025c0569533036d07be66f95a3190106de0f781b7071e025c05680051872010c32085e72e92197c4a6890d37f6285c1e7854e83df0e3c04b80ad030e001461c848308625d2416f81a535be278a0dbc38f012e) (q (ReplayFast.packedGroup 6 0x1a8430d962d0b5e096c73483570e3a0e5479f82d11ded1c7671582d11c3d1a861ab8a9a8bc70024003818d09aa5fecb9b85af004e47322a0c43904050abe24b81b9236e1f1415743e787ce6b540be85bd23050f9e24b81b9280253e48c1861b04750f860c684d50bc1084e109915323be03e48db807f0936195cadc809b08725cda1b5c579029d0b5e9d580fd01f240fc0e19a870a9d084e16b809b0cb2084c3e183e106d615041f38c8f0bc620c42428aa3195a4d8c64045e3b22e1a821f3c2130a820b5c38e83e68a831f0c5e743e78136084c1f343e18f86084c5e482d704260f842a085e701361f0c32c871d0d42095c6478c15090a2a8c65693630bc51a863e19ac7092e61cc080808b0c3618543b086a118f51c763e1871d182a66b4645471d81361f0cd63849730e60404045861b0c2a1d846478dc31959150604d83e7b58e1f0c58043e184260dae3e18cb084270f8469382130f520dac1f384090a822ff21b5c09b358e2b6a109c2d707c2349c32183e70902026c38e82130f3620c4b9a898d10661f84b30836a90633104a378c208f370f2c16b809b358e196424b991730e60404045861b0c2a1d843508cc4842718a424086430812150442397d128c6084c0558c290cc2040404595d88e3b026cd638b2487cf095cc8b883087c32fcc1f0847d0602095c1bd8d27251e5ba44c643e18e3a30e43cd837b251e263c47687e90902026c32084973342040404581a5037e0f841f3840704c25cdc15f835906551e6e9478995121a263445284810796179c16b809b000a196412b849730e60404164808b0c3618543b086a117762bcc62797f528e2317a38ec5e70e3a1e6c3e18c168f37649464d471d988e0b5c04d849730e60404164808b0c3618543b0871d17e91d861b0814f028e552c9db87510e9a1e6c3cb84392ca620b238ec2c9164e0f2c32c86a1199a34046e18d248d4366840df808b0202125c1ae8437201a2b040a78147089a3cc48f5936685af026ca8582d6860710dc045836f23ba243a16bd54901360b5c12b86a106064d8c2ce8761199643ec38e8d35194e211c5fe4761a7524eac22790188e3b1c741e68c988e3b190459c8c070672241a181c09b0d420b5c12b871d0ec20c0c32187a3131a1ea4b9a8ca728de32023d4cbfd28de2f7a181c3031a391d86002912d21f6583c69386431f661e8a38ec09b05ae1a8412b8d2719324a3c4c6973517e51a8616b8c388a9f16e4aa944458c82326c6429751192d0f4622c887485af61cccd087d90c3606fc0dc9738813734541e8809b05ae543cc5282e11a3611143208625000a30e4665912d067e7014856444594720b5cc528d1b01360b5c8a981b923be46d403f98a514ea0b841e88257088a543c320854f0d4215e467f98950b02556c69146a18c4a196c4a68bf31932332c48686a08a9f30e41e8c09b05ae6294c6a8d1b0c8218942229153034a477ca8782e128620edc32d8941126651cc3f094b5063e153c3078bf31932348c665845f07a1183e0028c688a9f0edc32c85ad0e762844c1a8f110c1e278a222d549074653a216bcd1505ae026c693854f088a1c7468d809b27564ea422494d50c2e4ed4a3797db0c8644d43f0883313262654480890d000a28e4665912d34b64e64612471d94726eec32186250cb625047df928f19323f640e08493275a109430a952f29aa24542258ccb31160ffa222c54f1a4e0b5c04d987d1a36125c321862514721c7418884450eae4cd41db865b12823efc9478c988eaf190c8fc8a5c888b190c312800508f644b41e690ad068a2f3a188cfd9038210941888615030a111410e471d813661f468d8643000a6ebc32d8941129a3efc486928f203600148978c5531121f84321800508f6390cc6190ad32521cfc203833726ee2ed236bc4252de9153e04d8d2705ae5be42a78ccb08d240a4246987b018a035c8db92da8a9f0e8c3218625000a11ec8968a39215a0d14223c33f17650e8eb7c83a303726d648db43a3892e6b5411c817930f6186cb9043119fb2070444742d785ae2fb404d831105ae0e8caa48d17090a34145518d2b26c6333a1d1c2c918610b5e188809b05925d0caa482d71a3a0dae66a88711a0d0b5e188809b05ae0dac1d18c7b08d249521d1c6251a4e1fa4bf0436b81360b5c1648c0d0622026c1648c1908d21234c3d8c3b126a0694d2591d1030a46d2191c26131d90c465f9809b2e86346c16b82c904ae0c4464c833908b221d46934311859230e216bc42530410b26c3999a10202185430e81bf037225f48f388f50025026e1648bfb0622026c16482d704ae0c8c1b5849b0cae0e8c0578cc3086e215c11c823b1b66027406e9939004e08221d1c2c916590dae4ef8a1308be543c505837b088d0c8e16b809b000a0dac19191de86d70b5c16483111a362fb41b58b1f0c523eac618436b937a27b4dfd890b120250ca16bc2d70592026c2528bd706d60e8c68d44a590ae5c321d1c6410622026c1648a3128622cb48ac8e7e85af026c00283a305ae477a1d1cd1b0c820b2404d831136f250c41d18b2d094a2f2ca3e8bf8894b18a4a9e915908ea327a1d1d4312fca277c5058a3d08ea1ea216bd46f05ad0b26164809b23be00141d18323838651bc24d87f737be69244d38471226a0c8cb6099e32d750e8e04d82c906d751bc8ef800505af) (ReplayFast.packedGroup 6 0x26c2dd82332d960e361c687ea8b77027c10981050cb216b41bb89d71e19041608c809b020a0624bf9938100661742082c1192862027c10983b70cb216b411981050136040c81f81190b765fcc01685d18bc207060e0966d296916ee082809b020640fc04f811904260824adf944f0e76038ca678fb48adb3f9465c4233a3be046204fc119013e026c10986590cae126cadc915303720f4c2dd861f086e08cc42b84a52cd2210ca8996c2813f026c10981190cae126c2b69aed013d15b69c083a32a2508cea068853087259a20e0d66d30fd027e08c821301360014238809f046615b42e881c1231e5b2c1c645d18136084c08c809f046650c42b6c57904b61324db09887102227bca484233813e0464a1088530136084c08c8233296a15e424d825b2e4e53fca824233a96a126c32b998f2cda08cc12d4541aa7e40ea1c6c49b343a43dca1742c5a81a214cb3441c18426046424d80050589027e0e08119013e0014238821322a6126c162d7112a19070608c809f361a195c21d81c084e718dc2ef85e10b7a1354d3841c1800a11c410981190936195c04d865922a618dc0df81b92e220f4c8ad84550c3e0afc81f91b709aa178440896292d8615b40139714813f084c08c8d1b0136001432c94210ba2214ca5a847109365c9c1bb89d722f6027c0e0918f0a825b2c6dc838d222a109420096c304e614d4b8241c18382597a04fc455058a027cb6145d1823252d404d966d07c25fca2a0dbf50b5e3c0c78a85eb1c910f4e31b86210a6e5ce208cc1190d42026c08c8d1b0caa070c8a49af50ba2349c2a086d70b066e949e283d317c91b5ebbb87e10ffe6054a11848118f51a86a378d1a8ba3026c08c8d1b0c6e19540e185b90c024524b7e853522cd0c46397874082331ea43b086a102321744188809b0312500c10986d70f8a5d643ab47c5879a2f3a188c09b2806001412b9baf17722edc31398150fd20c445da47a9823217443508761013606243d49c2119c11ea6002809b28061ea40c486d70c821f14bac8a5c8f8b69641e68627191d1ea6dd78c4f34b2189c63047618d4217443b081188f370dec20490ea8ec3026c10984ad089206249c09403000a1b5c5008a170e721c7430d8a0904720dec20499e68e730624e10471d831218e489985dd0fae36ea350c5d1013604640c494030c82084c0028c5b0d422f0c38e8be10cc21b5c4a6949d17a11a8608c809b0ba21a841099381095a02ac22b94030c82316cdde8ccd068a1984850894708ea225409680e9275a32c2350c2131475174604d9ad702331ce42e8811916761a8238ec9e50b062faa08cc5d104261ce407181190e3a1d843cd80af0b060f4c7db8cb88f3717441098739248a084c51247618ba2084c39c9bbc8e3b1ce42e893c50ec1174608c89810f361c7439c81190c82084c3d48629042600145e0846113c61744d3683cd2f822f1c19f853f17591ea6314800513ca2fac5e19a6b0cc11e6e38e873902322b645718627042626c44c0800515a62b5c22c83cd2f822b5429f8ae48e3b04644c0871c8ec3084c4dd473997e61ce44c081188e73150439c8b2507a6332a39cc1190a821c742c48b2719be18a4109809b2a7a0d1422199870e3e1d0467b471d8a821c7432093a1161a11ecd0699288e3b19049d08b388d43084c4ee45e3942e0f345064541842628e208cc2130136196408c85412806219ce0385410136500c32c88670232084c51b8213306a1cec32c8a250b0249da2e8c00517a669b45db45418232084c1db86590b5a038c3208b250a824e846d480b117d115061098119076e19642d6873b01c660d46e682599fbe2c9208cc09b35ae04620e8c58d0c521174859411984b22c943208119083a0704314809b042619642f18203040e1a840b282572fc622944a186610122096a08ccb2503a21904109811884b32c940e886410426096408c439b8db2462a12cc1c10426026c32c84250bc61a8479442359a82475c81d4233899218dca429af90bb507461e582130136001432c8235086e178c12c81d1270e08cc26482af81221c2415490330a4d08ce0e88213046a123412c94ff04ae196404d84370bc62c943148637000a16bc12d82af0466474410191152f4908ce21b85e3270e16bc73487d708c246dc11980ab042a0e5479d42338c6e1c742b782330ba10746592825904ae084c11a848d013610dc31481d10472080c30d8165301a132412d82af2fc5074612c8257042608d424694ff0cb2026c21b85e3164a18dc8db839b0992176c30d951303a25b0a1f3d0892f390e6e23086290c6e001432c85af04b65c9473482af07ce08cc04e941507363aea1f3c23b0c36460cc06816509a60854055871c855f18a4320939e84b3196404d8213046a10dc2f1848d164a18a41e586410bce001435081b9236e53e415f8a71047602ac30d82af0fa64e1c1ab92bd25220cac40d873f04c20964048825b07ce2a9c33043e781361a840d283cb0c82179c109882506f60f9c4f287e921d10abe04d8b250c5219041099183301a0594264825b06ae1ce480642358426196443395df0136125c1578235020a040c81f8540855f001404d876108e219641e58213055e10e42f1476184261964433952521611ce622b939f04291c76b61873922f11a86d6a817d04050f9e1f384970cb206e4a0094f90476))) (q (ReplayFast.packedGroup 6 0x94c5d298f316ad0d765b28af701ef191431380f683774e7c315415382a601cc9998cfe82a701cc9b18073000a16b41ef845b143e1914bb881130376197c4a188a52cce6f8c0a98d2a837710dcbb88b1d16722cd41ae989f011a165c10381bb034200dc813435d890e12243228b130b0e5d4432d8aeb12820d749a68fc31f7e112c226926b1c8603a439f929088b701cc50f86452ee2116c32f894112863efc4529667046234a222dcb3116022ce40568b2c87bf01cc50f85ad0226001457b8c7302a631da1cfc15703c50726381978480e701cc6654099834a1faa039cbf300e616b43c58a390132174400285ad18d2191422d808b08721facdcc81c9034a071c7d093e312fa3f0c204903912066fec60a42cb8af6198a12ac643109502f60c493d122e600cc05e9be1200e6a1a04ccd1b0b5a01cc3c586450ba2026412a845b000a0e7c165837fb43a0dfa1cfc45b0c8a1f94634840519310dfe4478a0085971e2c313845b18e22912039c07319fd09c60c4997084ab16b404c837f1a36189c22d8c71000a0e7c12a84790c8a116c9c9912b05be630c0748337068a0ce40da84070a66310c60a808b29965c8c104814704e2493212ac005073e189c22d847922560b7c1a281b50a6609549938c9884ab0954165439f8c4e11e4322845b073e30e419c90ac873f189c22d8c7108f20b7c63981b5264e312a1bfc5ad00e6341c039974508f2191422d939322560b7cc6180e9066e0ce40d281b5080e30b4b3d8c8e82f711d4bf640998132026c039817b08b60d14cd28cfe82f72ea423d992912162404d2940f5b32633e204cc0991a3615340399775149205ec212845b01e905ee00285e31401026604c85d1095a112422d8073000a1f940bd837f370e0e7c68e8c6f194e651c423890318820d84b0a439f88b60f7a1bfc17b013617443f29bfd03125f3c039839f0c4e0dfc62d439f88b60e7a297cc77080a32c21cfc2df3186069490c437fab46323a191c65930f105ee2e8818922e601cc04d80050cb20c8c433873b073d026604d97cf00e616b41bf80991a0e3474ba2845b0a5e31040bd83088a5f5d141b084790cbe630c4a0944b080e0c5c6534099ae8a1d8c22d8099109e568c29785310a8e30fa298c47908b66462297c479332616d44a0861332324e4c847996f05be14bc29880450d7e2242427c47908b6001463b93932256630c16f80e9067210240d28c47260a32c204ccd0f013234121bfc5ad01365f3c039837e87bf341c6388d3086ff5d1423c845b07be31c469d991906fe310a1efc65f129a2434c729bfb1a1a0dfc61543238fca116c5d48b9f16ca088c5b9898f06f6102443a87e911da0cdc19183de8fcb10948de43cf811a168c3819753231605221cfc3cf171508b63878749113625b20d8c42115e901ce6658bf30b5a116c2e88073342a240c4858fc3120206c47d081a5045a5b2468d94950312616c64c422d8c8a540c23c889d1a366f1c61c97813746348a0d8c8a71a3601cc2d6864508f268544818fc3045a03b40758fa11f7e0d1422d85d1000a213c0c4962f2a46349c63484030f9e62247218c99073e1afcd9781b10fca0ad4120484f914e346c2d680730ba200143228479342a240c7e1822d01da03ac0748fa1034a242c4808fbf08b6540c1a28d2718d26f1c68a8c3931126964c8796330fc215e4677939531fe04144278c98914f16b43228073342a240c485890108b6540c4538fc3292a11e42e899210cc61624455937919dd22ae69d8c4335a6325a453c5ad00e668544858901113b664c68a488f880a2832299c4790c8a116cdee912b31860b7c9c983370672101c20481a501d227c4b3d8a0c81eb11e4895991928920cdcda289f080e701cc51c409988f2191431299930b6a25049c9896f05be423c309804501321c3c07a8532909f6cbc15a8176909711ecc61484389321fe4a7741698ac61772039cccb0ba2504c226845726d205e4b7c80d1287218ec04d85ad0c8a11e44258169108603a4405822d2e9a3f0c2bc890309520cdcc8f815100e64bfc088484ba826113422b936902f25be406894392f1611e4322884b378e210c074822d1f86240cc729bfb1885210e8bc8843002615e403990a1066e051a425c80b2631210e8bc93e1029120fe15d8b509073121c2418c229063055c0d048258c4e6b82119d4cb065208ca3f5c08b2e151f160dd92e28f531f844e446f990a616741b08753281e1fbc3da423386e608cc9c5456d928622942b6454d8136274a184d74f304e0c24bd6443b8ea610ec429861b0c2a090c37c93c70f610f261e48b8482a71914314865f21da02d64a08fc32c86250c45286291f4e5f5c05a81531f8615323b0c425038a08123abc7f902091d0639f87e11a651b5e840982c8ba317446654547a7963282202c409080905eea5d833902f6151c16c46a18e0a5f0a2e8c5ad164a117431484790c8a5ea416f865f080e06944a188a5236208422ddc47716a116b604d8b94871b0234b094233a64a1c14e21414b81160dcc0a54213acce330a08cd19503410416212973309225a3c009409f95f631e204dc1190136041404f84370589027e08c81050426027c32c85ad076e215c75e41058232126c32b821301360414d0980050426027c08c85bb013611c408282332d960e341db45bb842604640028471020a) (q (ReplayFast.packedGroup 6 0x1c9a2bdc3c916ca4f045cd455f813645bc2af857b199518aebed8c2308fa320a2f7d55327524eac32a82d7060a185c30f85c10892114407e8119260e5bea2bdd8e9172a43ec045809b015a02fc2bd85ad0ba2190c67882cb1a01174605f8629013619842bc814f02a203e405580cb236e5d7cbe845ad92862534452890d2cce651c650457b813602fc31482d704ba15ec2bc866112862294c9899708af7053c0a880f901fa032c8db95168abf1f0c5ca438d87260e322a6c0ab0af2054216fc62902a64c2c16f45478af25b840a880d3170d14cedab8c1886bb02b45b18b5d0bde2d9a182c1c3040108d6321862906b90536182974c817f026c0a6836d017e022c0679275291605440a386150c4615e40748533046a5d34241847f090e67dc6669295181515063fb9bed32a114ce04d80bf239e033c0a6836d011605442bc814701d249d4311974f17290e3624299f8817f026c0a6836d017e214c299808d03920e342d187030a526414abc871102a201743a791e3169e5bc459e423386da50348ef915301fa03e439881b9236e4c1cde840bf813605341b682330a6602340e4838d0b461c0cc6d815100ba034c06580bf260e04440dc820102fa137c5a7867f0d02444a119c14d01360db4299838d0b466c6c1194533813605341b6808b29966e3421c94110e0a45bc82784db27e22c420a6c14d01360da432c8533164a022c99980cf02a2169c1b4808b019e051c999835f086e486c1038f7500b209ecb3f4533813664240a6cccb164a026c06792750c463ebca1f82351a4631a422c865919fe1604ba7982701d20cdc0a64235964a026c8e78b94829b051cc6b814c8077063426a83e10076150411a82e287e7105c1f942d986720b62298c4612cb50c6623783188763191c1d841b7801a06da267c423108505ee22c817a817b50e405e415d86b2057222dc437313d10a623493a6884f1a0c939438988f220e21b5c4692cad0d7e233920a80e70b1c03940d983ca0362034c38f00d1025e1c7809680870e3c021416182c21f2a001c53d00050c4e0f28312867b0ca41c443178abe69ba188c85136710abe23793ee84a71854bb941b78022479a09bc59b25f902d64289780815b502c12b409b97e601ce056809b00e602d4bfe87d30fae4d8c2d682af0c8a500c09b9507062228e4ddd93a0826f01cc21b809b016a63ec3f080ad2ffa1f4c43082af0b5a191409b93af2742228c2c18fc31f7e67d4a2d8c47036e343a09bc073086e026c05a98fb0fc24d8c2d682af0c5202b4a018a49090e516ca11898d1f7e15e445284291f4e5f5cd488136816b0abc2d686450cf202d422d8a38816b16b415780b50c8a19e451c40b58b5a0abc0398437015a026c322808d313e081c129817d090e02d468798c11a7506de1af863c816b165c26490b70a4a018470a409b99de026c2d68645055e4c0c31481b7015a01cc002843710c223143e983710e0a20acb3a87e10db6594c38885790cc225044a18fbf114a516ca38813714921cbcdc5409b8b5a19141579303036e01cc18b85ad055e18a432281b7148a1e1c3308943114a25047df8073015a500c04d911b084e02d2157c073055e02b218bc8571a790abea018b24836f01cc9b18073143e01cc2d68645015a026c002836f01160abc22b87eb32e206940b281b70c52084445188a51f86250c114866101d20daa0dbc0ad00e6022c2198659000a0dbc48787eb00be5cdccb8817d031a16b4a018b11062e0ab437081b71646500c2c38b3915d60cf44b843179a6e0c5c141918527e112b6b5e82ac88b7287c03941b790161f640db43df810e3f4400943178506613215bc98904bd0abe0dd928106de10cc0459c3f121e1faccb8805f031a05f40f1827b0da219fcc7341759f86121c9f382b711ed02b65f98d1508b60f7c0398005086e5ff443087031bf21ab435780ad08d24cbc92e82ae815b0f7c22d80732ffa218400284370e0637e435786ad0d4e02b404d8175062e346c6de8b950c8a12b41af87b90af24e8459244ad80e610dc1574317800a026c056845b02ea19049d2831682eb274c4df8a0108c605d222dc45b07be16b40568d23147201ccc6284370c8a18942c6995f0cc225047e1809131a6081ccec8c4688b716b422d86450cf22c9222dc0ad147105d6312817502a50f7e0398981015a10f218bd993128622944a08fc300e610dc31280ad01362b34a4a8b01137e5d24575835f264e0c5c88d43038f6e0822129c6450412081c0b281a52ff23e9a056c07326c602b20a9c645099e197a056c07302a6094c0568005086e2e84940836f0116243ccb883030da261341564153815a01cc002865902a610dc1b7808b0fd665c40de81a1005e00d40a8939b05590d76b50943a82a702b40398437000a14f41b7808b121e1faccb899a9037a071c0d08e15006e00d48278dab1d4239ac7429875117d03de21b8206815b01cc9b1807301ee63140a9807301ee0d7469d8d311a5602b45d08c9682a70d7432281530c4e160432d89411f7e01cc07b82531742116c1ef823088b701cc4388d3487bf01cc32282530e4216045d083df11be349a1efcc15015a311a1aec0f702a601cc04d98c52f9e0f7c129c469037710dc9a640f7800a054c04d835d037603dc59241bb837619045cf41bb959a189c29e825303762e6a1efc53d1752) (ReplayFast.packedGroup 6 0x197204fc3cf343a09c404f82512eee0b7c1ffc4790979027e1288271079e687404f82df2eee1904dcb865c813f25044a18fc3114a525404f43cf84e20944bbb85e710920f3c1b6845307fe11e40c88ac7097a069421284952a524a543fc9a2107cb0f942bd43ff9092179c1e7845306da09c412883fe88a70db42d18703011a636cc82852b241e5a748f143ffaeee1904dcb865d12823f0ca4a8c7b084a1254a9492950ff268843a5861b34320f940d2822b090630e21f2c4010fe60ffc1f2844b08a6410c17b43cf84a221241e797770c82064432e8943114a2c94c6c8cfe8adb2cb4c638b00897b064456381b519310f26bbb8641372e15b432e4271909209c41b095370ea651acc8283c904a25ddc3208acd1716601c5a442cb86da168c3819905241e0b2a1d2d1c709e20b2602e814684e321241288233972a095c119838f23e9094616486410cb209441388069074a4ccc0d1883d0b4e6b2c25e9499035a310c66d8c730b96103c22c8165100652acb0745a784e209441d29333107a19640d182c900d219042f388490b4e12f40d694991a5631cc0b885cb99b6661463945a7a2a655fc9b49a2921fd0e961388251074a0c4cdc843a584a209c41d28849091e2f62138c251109209c494093d684e36314a9d825184e209449998bc484a309c418985a733ee09422d3d363178a09c6138859d01a20b2442485d104e2212416485cb0f26167406885a700d22e545588c991a2a62e463445d1aa524a543fc9301142a108c41545a7a826112c224844d0b4e1ca4b2990932fdd172ebc582708b4f1fd4aed4271b0860b244248271079f02342d187030dae14a2138c27103220f3c32088492e8a19744a089431f8624bc5ca8cff1a2a33bca4a85b5097e32642e584252a524a543fc9a210f9e15ee3a5861b34310f3e66b82c90c82179c4248257285e59e432b849b22a65084d63874f2b7206940dc87e12e8a25f41e781910cba2504474892319310b262d388511a46169c2bd82c90ba21796424940f0fc21be49938313152229acce48097148117462bd884926da1854a0787e10b4e0b247f18b9518d24c9cce48c988b5b0c4c54945a79092179466545818e3a4e022bdc8490bca2f12164c8490bca196416498d50d56635442485e50202068a2afd2530bb515361ae83690a8b036463444a3b3062c1a22dd41308924da4068887686d30d7407e859d06d215140689aeb0f26214c37c972d19961904207845919c62d5c5a48477318665d48ae844516e50da61ae80fd0a8a4ccc2a6810108b603f42a2933319960d7425180fd0a8a1534080838f19c60da45b9454d81fa15149998ccb06ba15346718b948a9b03f42a2933301a20d742ce864126d2504c0b284570a9a337c623840f08ee630ccbe862500ce34bcd5881488a9b151407e933306ba1674665854781fa504c22b936902ca0344207825508f61894cbe806702926ac468a454586ba12ced128b2488b7337c6718ba8888b214ca9492950ff268843a593012ca6480c3974369a9420d84382826b08460a948a28d3732c104061b08101305d0d7e0028a8286bb02fc558430588b2439a17dc0bf1531083e2c0831083770c4c554414d8cae502207ec0bf3085034e07e91d100a6053a05fc08b017e06ec04d803b06d2119c21b84b308a2053406982fb08e618a4707815101d235d20ddc09b00760da4233900d1729053604d803b06d2119c21b84b308e64034da180bf0c520d24182814d011a116c1038165034a08ac4578fc3114a2504107854d0cc10536182803b01360da42338437096611cc32c936303760d7c05f86290b4e15140a68c38860b026c01d83693686119c9b181bb021e403421b84b308e602fc314883f060a02342a3909117510c1632c83c90b4e3ae216fc43903910b2e388874f22ca2cf201dc03b19950aee39988532bb9072642981c8807700ec23c80bf08ba022c21c82de8323625467f403b832200ea12edb57199906461b2809a807700ec04d940b172900ee165825d00762e52056c191062100ee04d91df22a6629424d950f01f203f40dc91b7260e332c03f81510af2026c056838f017e0aec01d85ad0cc50aee2bc809b015a19642d382bb060a0d047424305817e18a418286610c8230ca182c0bf08c217bc23a8c14857702fc04d80ad08c21e241d685ef0ba1097612e8b7904ba0d2416580bf08ba2d445cb90e71725097604d82bb01a60b2c05f820b0cb202b41c7991f0abe097443383051832333405f8629196a5d44664430584ba026c056810f017e18a43e190fb060a3b5cc9b844508125ea2182d0fb017e0974230862918660c1460b840931850c161e68c0c85770b2c05f809b060a0e3c0568b7908ba0aea182c2cb017e026c182835d08c22de415dc3490c522d4415d8b9721ce5eb4b708b8886bb0d7461c43058af6332c3e1808d017e026c056846121f617bc2e8864304ba30ec6928305068260a22f7c0bf12862534452890d1f46129c0b28407313d15ee32c85a70a8a3aca2afd553275617bc2e086e48597026c2af88532e5a026cd8d82ca83930724af442cb8abe15ecc74855f0af6026c1198b79013608cc05f8629059618f45b242cb87921984df482cb170118f64a6890d1b9d15ee04d823310a602fcd0e9295084a1fe4a949a210c3618fc3a59a190af6072604681c9233a)))) (q (q (ReplayFast.packedGroup 6 0x59c5e2401f82ce2f140218849047a503ccce87ef003e15e4096872f039104b69b6861d281e1fbc3a99b3302dd007e424823d281e1f849938043003e074ca0b8d1b025a326211ec2c1187203bc021822503ff04346f4401f803e31a20b3d681207a4d040b3846703fe5a0400f88492b4e2d94b1e825682cf096c0ff9681003e569c5b282bb332e0b840b38d1a83ff5a0400f95a72d7e5a0412d801f0c8a212415d81ff187256ac11e90cf15ed07feb40801f2b4e665c68d82bb057a2a1412d8645109267d407794fd1f8607fc4a0873f31f256ac3f0860d0cb90af6b40825b003e569cccb8d1b318a059e57b95ab02cd0aee00f8bc084b7007c0218a008297007c424953704ad007e0a5801f207908a622f833b249505cebae8bd282cf190411e41558e061654d3484c9124e148c02b80d721566f64b37414b803e5a045e240b782ce27c204ac6392e61007e00f814b2a75007eb5f8849016e055400f957f05c2665c68d8641012a05cc2c68ab1057a2c040d782292ee22cb432e908b20a908a642480e70cae4294a578701038210d44164173829602dc17099971a36007c424957f05bd055600f8849016e55fc17099970296346c04a81550b1a05cc15e8b2482e72a4453f8a57057629ea0aacc97188605540b98b2282ab295c15d8a78812b010c4df89ab02e6283200fc849016e50843f0957f01ce195cccb848f02960e3c0218659086e48ec2528d1b0976119c8a991df2b724144b9381a514ea458c6dc810b29720254385868104be565c2d7825b1cee3adc7348e931d5236a434c9101072a007c02786c9117221a44358391072e16dc0aa87be816f123c4248b45016d07fecfa80ef09060e82096c47f036a633456340c9825a496c11440b7ad7e0b04ccb814b1092346c05b80c9058a0b7c592858d03fd0b7e59a8abd02e632b2162c48f083e41fc3fc926d25520c747dd40c9858203242c680b7332e346c59281ff857a2ac205bd9971a360b0442482df06c20f245ca858d03fe5dc416280b7160107fecce8437091e0ce4c7c87e12cd21fbc90083ff079e07fc58043ff83fe2f3a1e7d00b01d20d5c94843c9a6225dc459282c58b1a0b1468a436185820b7c5ca8b25248e1634314894b17e50b7e0a58d2283ff0b7c0ff43398eaa59b4dc4882685bf09841ab832c8193665c68d82c10296300c5d28b350192310a165c05303b50b1632098c88583010c51c42bd8c8262da15dc461275e0ac494588a284e316342c18b8884a30d8c9e642438b06322a0ffc37b08fe56320a5d681029507e622c81f88297052c02184b503fd086e5588c3919320cfcb3541ff9996010c51c814b04364c9c0ff421b8296212410d9383281e1bcc3f08ab1172a55d464c421b829607fe22c8ab1172a30e40fcc40f144d06461aa9014829719644248043071e06440a541f389de4a8c3439248832310e438281f928d6503c3a9999d140e5b441ad87ef0e5e13dc35085a9012212b20a5cccb109210e438281f9032259e48288043147210e438281f9029607cc6778589281a1bf4b3c8705071e20b4356967531221bc479541f3a81a1c1421c809103e60b14df841f98fee20aa0c8cccb109206440218d1b147230e419f8b951f8e32620f9c67f0b2a1bea0e4d24519fd0646212938482df66740ff824280873cf4021409f9cd66bbc70c4043aa762f144248043013e4e0c68d40438392027c021884902de30e40c88c6f0c8a0754bbc972d189e2ac46258bc1081a07ca0b7c1c9109207e40ea98bd0fee6a7cbbc995106665cb43a5844f08e6244c10d816f0c8a2ac4207825103e63054c5c8c3e84a32fecc5c8bce83e707cce27890282df116442481d52e5a16745358b4916ae2dcc5cd833906f605c40b787cf2b8e59f210dcb7d152631ecc5c8cc28393027c0218c690392212466581f92ef265443a58913164a326468a837b081252ec29841f9813e346a0e4c09f10920724a0984490666346a0e4cd1b0fd60ccc2248653037a071c4be82210436185c0fc81c90a8102de23f80b68467036462a41738c5208ca04fcf3d013d03ceb8b8830813f54ec79e8bc5013e09440798225012e21240b984790bca0b042ce972d31262ac4be588af1f86229448182710c525fdcae7978d18722f0463680ab03e611142068c4a84e32bac57b997915c105ce04b9bf70b5a1be458388d5152503ce15d809f04a221241388069032205cc31482c12e5a11c415e8a6b16ae2d2423b80f28583027cc21417394b62b340b983128577094404f827100d2212415d972d08e22de415ed72d0f490aee04f85ac84e32124a9b86f9057908ce0d78aec8323095c5b24173ae5a47d20a5db0d2841027e04f859d04a221240b98ccb0296109424a9a1d2a524a543fc9a210e96186c30a861d34320644cad856f0ae61cbca7584a0832348c43f987df0e5e1ab48a6414b832205cc37c859d346a1e647e18903115e22945928bf318725e340f980ab080e052a0c8c6f90465052e04583730e0a5e0c0a541738b3a0aea04fc2512eee1904089884904e2027c1808361281e1d4c99399050fc20b041658479032215b432e81731a290b063a9940f0fde4c9ca35849906c26c2421d84710582456cb6a971110826b7a165c849013e1d4c1b0990528d609441e4409f84e20944bbb8849079e687404f82cb07fe5ddcdcb86410822) (q (ReplayFast.packedGroup 6 0x95c0ae80d916c204b4056815d01b230e40a6801f0c8a059c8979503140105760568257172a02b461c814d04ae007c0ae9ae302ce0704dfc99f5104a3f0c4a09993032a3ebc12d8b34832b007cdfc8b1d032a34120e0ca45015a30e40a6815d03823ebc1a097e50c8a11dc00f89070f4107060b39ae318720534522977508ee421c322801f0cc225047e1949504566f2c5064167829a02b461c801f13f66fe44128af71f5e31820aec645003e001404d8a6f210626720a6c0ad025a007c0a680bf00d2313a0a6c0ad025a08cc09680ad04ae0af40ae814d16f105761608a98829b30e400f9749074102b6056814b90a6007c76440ad803e052c0b393bf114a24141b09947015a05340ae8c98829b059c0a5801f0c520d84b4d8477187102b60a58361081e02b48a981a502ce18a448c40ad86c2052c00f80ad0c5229ccd1294d335c6083c4e940ad82960c4c0e0836103ca02b41c7814d1a36467c0e986370b725b24b3693d883a70534d71833883830d84096814b003e07043148a73344a534cd7189c48383052c1b080ad03f226fa0a6c40f003e338c18e414b9562052c00f809b029a5034b3c943120a24a720a6c14b06c2348c0e0816736f218a400f812d0076026cd7186410cae02b42e3866112862534452890d2cce5f8cca38165141a32840a682ba8383348c0b38629003e026c096803b08b26b8c32085c7062227c449c84752a1e30520b3c0ad164905360e0827307c206fc0dc94f9018d052e00f835d029a214c1b080ad0436052cdd1946b264e346c0e981668437214c00f809b28d604346f8821b04790b16dd389cc847b274ce128b568437007c429809b28d604346f880b7a48e02da0a6c14d03e3007c1ae41d38c82116400f8405149e6fe44cf414d825a02b41b0801f029a026c0e9864135c5074e00f809b172a007c0e99bf91649074ebf281d31489077e00f86591f11053611e8a5a815b086c00f80ad01fa053437c83690f261674068836108b20ccc1e484450de62e7c6df8ca6829b007c05680fd06c2086c0a69acb07920b120a6c3610436103c00f80ad01fa02fc1c7837f0cae126c8a993692b721cf487f8157005200d401b971d029a346c9b4915302ae195c24d95b923be3ebcc39863b01a269249289727303e57bc2ba96df22d22dd20a6c01f01fa4da40b2915302ae069432b849b2b723ebcc3980bf0bce077c0f8814d113e5c9c4a2981f0af2198a1bfc3610436103c22c9bc7172a191400f847931850cce00f82df311e242c480801f172a3454170c64532c5086e00f835d015b02b41ca836105c250c44299bdf2cf2508410d8d1a85c30d8451c82e1081e0cca10dc7e1003e086c4d589e713e22834c4793c307dd0ccebd98d2285c302b41ca8ab0832f411404d40ad815a065c1b0801f0666026c1708b4914d6274c1a28313081e12ac0aa890b170a2404cd342e1803e026c1704333815a065c1b08459003e3ebca359ae305be1904199975b13a62e2c5ab858334b90cce320801f062611641c783332a0630e2199c37f1355083e1a2834b168d02b61b08197015a007c04d820f06c2007c170c645156211642078ce327c66c6468d40ad832e11bc02a8d1b0c823ebc189945d06c211641998ba52eb629ac4e980ad016a02545ab82e101861d5a199cd233072074a0cbc38f003e065c32987f700aa075404d863b076e214c1998449124a087c87f819f02b6180a1dbc19700aa0d8419ccb95003e19145f985390393242c48099631a29065e1b0801f032e026c00f82c51561065e1b081971a363ebc320974528d6116400f81c905be19848508941129a0cdc7e1890d328e129c203833913a60cfc5ab433990a6326411584950ff254a494a9a21034a0f920cbc1971a35074e2e3847908b202d418883cf13e1065e1b0801f03a6026c0cb820f94d6274c20797b31749065e00f809b0c82116467184790672065c85641d39a363ebc00f831303a60d841db8459041e1904ba28b95079f007c330894d121a651cba788cb1931083eba28641003e0b7c1078ba5148a540c621420f816a28b410789f087931fdc32985b920d617fc29a8537032668dc82086d52ede62a21d0c12d14210e5624d8657071e007c04d95c11fd10e4600f8faf01350d860968cca86bf0d7c51e834517f10d7e1a5834713bd0ce64cd89a9068a29e218ec9af2f662b2a03bc7d10a6e01da0eac01f03aa015404d42e188f2564a03bd62f0992249c03b9b9b20810b7e23c85ba858b2e546718d1a83f330e40fc8b9485835d64bc99a1737ed08f600f8a9913566fe4535412d825a4ac411e801f0c1d0af600f809b06bd08f611e82bd06260b04ccb8d1b003e12ca160d1df0c7669348a942bd825a08f42528ab0847b04b411e846910ae4cc211ec23d03ca04b400f8857332e0b1468d81dd344a38fc0d68acc825b3134946848f003e08f418982bd0cae6ba412b812d344a2bac3ee88572afe428c3318b010fc225041bd840b08fa06bc44142bd803e0af451c858d0cc625047e18b9533ea30e215ec12d1a450aee5809a05191d08f6b5f823c84b7007c51c8b250c52657c5ca416f803e05ba11ec01f03a7026c558414b803e052a0b7d33301f9059e00f809b14c9052e4669b30825b216c33a401f803e04b2021d51d2fe5007e021801f02962e5200fc01f025b506c0b38cca8087) (ReplayFast.packedGroup 6 0x2694001801f013657044e9806b003e04b4ad18003013664240628a0111fa2832062c01f0006026cae080c50259025600f809b08de0254061945d0312052c31c8003057212443e2810505fa1f843b094232b9a01ec1aa8a1a818b274c035801f0136000cb5a85e280d7007c04d80bf35c5000e0018c3880d3190c23d80d8800703c4001801f10c23b22001c16701a6054c01d810f00d203c424680d3022603d418981e502ce095c1c7863b06d611a40689ae923a60884492861b018a523c0aa843d03ca000c18984f909923b0c6b28ea1301a1d0c3a3806b098e206c75f415582ce01a412b801f01ea03c401d831306d6346cb48810f2b8a3b5c20d984a81e3059c07a864300d2095c078816f003e68d432f40f181e2065c0b380d301ea01a412b801f0626332ccc1890b120202b60aa80ac81e3059c00f80f50c8601a412b9bc70352197a069c0f5062601a412b8167034e03c40e08a3906ea16740dd863701a6007c2a684850c86074c9df88a31f7e20cc3f08d1b0b723b64cc891b51c2a56b40a841d383822c920ddc643003e06eccb181e5071e067400f8233163d06ee0dd89428383069c07a80f100d20c4c0b38257003e0dac9998a332d2232a2078c0f502ce01a412b80f11996660c48281bb914a4efc592416f92862534452890d277e128a078c1a701ea0c4c0f2806902de03c451c416f834e03d4189816700d2095c0b7859d035201a407a81670c86095c00f865f0a8e5e4a0d4c94d121a660c665416f8c86007c0b79963146105be0b7894c834f03d40b3864300d2095c00f81a7164a4efc4518fbf0f45069e0cb803b021e03d41899333372a3b0a0cbc03b021e059c00f865910ce62ca0b7c90d330628420a9cd2324462c9207ac0f5156103f60b78a5a81eb007c04d80f5322601a207ac0f501fa332c00f81670c86121419f88d881fb03d40a980fd156105beb338ab481fb01a412b8167003e02fc04d9ae32fca190c4df80fd2865054e549801f017e284207ec459090a25044a1894d114a2434bf184a9071a129a07ac19701fa05bc558806902a6346c0b3801f0c86500c07a89411f7e123499a87a282df05bc0cbc391156105be07e8ab10226075468d8167003e01a412b819701ea253448681d3199503d600f9a5b01e9054ea37842881fb007c1ae8a3881e346342ce845a81a3123431d84692052474c4928d94810f00ec66f4077803e2b34d128b9e80d32e5461c801f010e02fc03480770c5207c4634846102d6054a03bcb250906191400f8087017e01a407e803b02de03440b381df00ee16742a68ccb03e2346c63485b908b21544207963712064f8ca53974b193206940d481a70e8e1d14078830b11ee0df40dd8bf304820b6438f930128d906ee00f8fbf28b61f842a680fd01a21ccc23794ab28ba0db4cc58181217218b203bc1df003e059c3228087017e01a407e81bb038207e410d8077048a11648738d22848b007c6338c5733ae161cbf3421b9a320c1463241f9803e02fc0348ce3035a579cade41bb803e05bc07e81bb03f201dcdab88812fce4d420fcc16f198906ee0dd801f02de06b4dab95bc83bf007c2418645010e02fc03481df03e26f1c63484590435077e0b78cca8383007c32280bf155e0c1454141bb803e05bc17d407781a2165c03b4087810e2e520cbc01f032d021e61c8a39010e67d445788a503766b8ca5641bb803e28e4cfa8fc3128250cc0438b248177191400f9c56810f30e40fc81c1010e346c0ea8a3933ea3f0c4a08155003e02b6cd38cee810f120c0fc86450382007c043809b147267d407788b311623f0c46d887b1282669c05695a3017605540dd9627035a182c2f68be306760ac441b41bb803e67d47e18941334e026c55040bb803e209404d81ba815b00ec0ef815519ed021e2f381f9038200ec00f808728066c8c43081dd015a209407780bb37b656a45458dde815b07040439b2303f2500c0348645140202b4a558165134a608c50640ad803e0c4c0ef95a3133d021e0fc801f1f5e0c4c04389a5104a2aa2043c01f062611bc2418645012a02ac12299f5104a03bc05688b31f864a9cad188db1282669c043833f2a0659c4a80843f08b22304187408788de0254061818918f2021c659424588de02540c4801f2eea04b4ad18a17048a1c742de83d904e6116412d4273803e568c18483ab00f21d8212dca0d27ba2802122c01f2b4611bc04a8189141a1f14048876107b1021e3e283d9010e1d82119c16b10c238720fcc1f91871086e00f9bb083f328e468a99f51f86250400f82e083bf007c189803b15562a0441289ac838307045ca41d388b24e620e0cc391472007c0b395811a45065601d8d2482cf00ec693415d80762c9a0a5c01f342e026a096c03b1475009607580ed003e696c4a18627090e191422c90ad04aa036408b811b23fe259c436895110e6131412288790726009206cc459016902b600f88250087343c01dc14b01b202b400f8005012e010c06c80ad012e007c002812d0076015415c846b0932547c32c824b0c2232ec1a78ff729ce0574ab290db2c8e1574195883b067a104c7f3415d803e04b405680970076036400282b908d61264308834f1fee591c86d81df067a0caa021c43106a6010a0a6c46b082e2d4c1f98381240a572c95c40d9803e036405f8069015b02b463440d9815a))) (q (q (ReplayFast.packedGroup 6 0x26c5be8b730fd265ba056c025012e01ac00f80bf000a000c86195a311fa3204dfc8a0c8137000c00f802511fa0012039c005000600540394077802a2b34034801f004a001404b8003002a01acad1807391fa2c02034c0d3003e009404b80bf000a000c861803b14922ea4dfc8cde804b0094634404389021fa42c69422804b007c0128043003e0094001803b01a618a403493bf114a250c32f863f30e60d22034c1f10049010e32180bb0c52197c00f8943114a4efc1ae4025803e01dc012804302ce190c05d86290cbe250c45293bf0c86007c314865f12823efc4d58a91274a4a3cd718a7a8087000c01d801f013601ac02a82b9017650cc4a08fbf008601a4245807280d3007c03580bb286625047df8043251e18a44a188a5370a02ac320809b002a000c2f182bb190211ec84e996f03a220d420387e1195a1c14a0c873f105250f46c940438176007c035943312823efc7e1809b00aa000c01d804306a2119c658949500d1010e05d801f00d650cc4a6890d0076007c5998cde804b010c01280bb02ce18a400f86430cbe250c45293bf083e000c4d593a5201e29ea012c0250087000c00f80ad0c86010c05d8629018a11ec84e996f120e1d0484740c58c52190c00f865f128622949df8a92817700545924043815a190c001801f017618a421280c5003e026c05d806b2866250c05680d134da18a44529b850156000c15c8491197e010c1aa8733345608d4225941d16f9034600f86290c86000c2128a17018b11eccb780c5120d02ee001801f013602b400a948101a2025423d80bb01b25ad429f8acc81b3005459a40bb803e163405d866281a300544df40c5a11e0cdc3d440ad81a6000c01d801f025a010c66f9bf90a7e2ea203bc0150076007cbb8807702ce190c32f894112863efc45280ad01a2599c11840ad802a059c03b8b01165a0054bb8801f0c86197c4a6890d328e25047df928f00d602b4d718481284a0dec4a2889f12862394452800301fa26fc57081710816117c0fa99dd073a019c589823f06ae10d444240ad802a05bc5284077802a5dc400f81670c86197c4a188a500ee4efc07e80152ee2007c0b3800301360094056801f002a5dc40b386430cbe250c452821300ef01dc68d80152ee2059c0628003161a4dd4bb68acc80ef0054bb88167018a2cb42f380d9002a5dc400f86430cbe250c452894112663efc7e180030b6a03f458698fd00ee51fc98e8fbc81b30054bb88003003e026c06c80ad88f602b206cc01f0136005400198eb1619034e00a815c81a36b8c0358015003e18a432f8943114a4efcbf19667074e4e9453b40c588f611643218003003e65bc12a908f0e8242b205dc34b213d02b6b6d908e812b0054583407388ce0d44b508069a01a088a012c01f000663ac04d4015804a151400a4025804a00540b399831216240404a831300e6007c056801500060c4c0348095020228e2034c069172901ce00a801f004a01cc0b34095804a127c02140738c860724cc14069803e009400a840f08b24f4c4818fbf0c8a01a498a87e1294e1cfc23c974b01d24f8c0d28dbf0006558464c4069803e0054012840f08b219149f181a51b7e338c01d8d1b1936646c0014025804a332a021c03b003e0c8a012d8d30005005655880c5002a00941c880430006007c04d95c100d65d6c0398069017602542c1858916be1c1c5bf409588f6007c04a40bbaeb611ec00f8271012b508c3f48b7280d301cc021847b0006007c04d95c12eb60ae4237872316be160c0344073808601ac001801f01365704bad83cd16e611ec0018113003e0b14034d6db2121010e001801f013657040698b7c804b00ec00a8003003e026cae08b96802b0e44035801f018a005431380252b46323c0628095004b00543138042802b01ac3208003003e026c15c846f060200ec06c95a3017624bc00a876306aa034403480732f5a6054ba78661004a1cfc35f87e301d203ac4a083311f86113cb2185e90c261c3c116874912ce312c0c384312bfe25441e188f109826a52039c0d100d6036400f95a30485009600f806b2b461904039800306025eb4c0a974f0cc21afc3f189411f86323cb2181b30bd20094387861280d3034400f809b000601ac01d990903dd005603580d9003e568c04d8003002a034464b80691f82312a068c0d9012b000c00f96b50135005603580d9003e568c04d80030076005464b858d284e07ba00ac0d900d6121c00f86410006026c0688cbd0cc2508c4a087e11f86590c0d2992f189e000c00f809b01b2121c0688cbd2e9a03a415c849100d6190433089412d0e09dca118fc32c8617a4309852d21221c3c3f081b30fc61f9c07580ed017624bc0398113060202542128cbf24d25a3c1bc95d7199e0054261817503060e642e640d98006007c04d806b022600ec07a80d90296054c08281b52ef6160c511870718c5054e001801f013603d40a5806b0c8200ec1c784590a5d052e00f811300766ef4465974e81e30ae4248907d258203c206cc06b003e036408281b52ef616340ca4105807632c206cc0f50006007c04d803b01b223f463b40d9807611e4035864101b234ea07ac01f0136000c01d80f501a2333207ac06b003e026c00199090076007c6608c830b064e72078c355092209e40c840d3803e642404d40d186a263d2062c01f06ba) (ReplayFast.packedGroup 6 0x10e40564055808601547d780170746212400f999b0176332c04bc09701a6326205dc07b1999015621c80431092007c2f38055018a6a940689b5f017602fc39d809701a6325c6448bcf191e328439088e081a745ac10783d0817f1cec65b80bf197e238466740d183124e04b2280d08177010c0628055003e666c66f80bb002e021405a807a81a3255410197b103c501ee5248c07068a01ea05ddb5f002e179c1048207030a05e405a81e300c202ea062c043002e007c2f38739015902d632897f0815b70840488709030a05e410380ad03c653e4cd540ad80be0184df8405580864bbc03c8054813745ac5d2407b99623f1c5d4405580864bbc103806100be01640d2904500aa6d7c31a8017057265dc424801f33360d3c155832b07761b84239873f00f6026c2bc866d0c7e009441a898f11da5a3464b8a0d0b1656f45b5409b8176191c41a898f132223b443e968d192e61a45064097941a51844e9407bb0c2285a02ac04325de01ec103801700be0d3cb3f401f8086025cc40861b00aa062400f9c210b01015604b80430136674cb7c8faf310218fc212801709224aacccd85e72cee09ac7e98055002613c44aa9261057e112c22b96e707fa468c3f080ad066e02d40d8870109ba332c05d80c5109a61d467a40c588f63ecc98a40bbb0ea33da05ac2952ead02b619682b70545026e0218097084a005c95d80bb084a09ac04895970e125d5a04bc043012e007c39c80b4812f010c00b85e7012e5be47d78425255618d4b3b8fd300aa004c4aa92610a6e112c05640978086025cdaf806b1092109400b84912556666c31a85e704d63f4c97784f10e76468404d8337018a0344a6a8109063e112c16183fd084e520c40788150d65034632383350e7e332c22c847b1f6620d2062c4251fa609ac2d5849105260a54104820727e206149dc825f10522624b8883352a86436c2a18b7e813718d48d0826b09224994196971b29aa436c4c4844b12aa097cb0896e6812f010c21280170176025c930844b0135025e0218635002e109405d91a12556179cb2290db012d02fe66d8bdf0e4232fa05dd2ef208e5c7c061800f07bd02d62d585810c36448a056c49104d65b9c1fe91a3102a4d1c1549b832e49026e212849104d6565c04896e707fa34dc1f34055acee015204bc425092209ac0488709066a478cdf8409588726c1203bc84d08f66b4200bc04326d6005c634407398164a3c6114017802e01cc04a92ab331218d4a32999b367a01dc60a8c211092311c4eb83d0812b000c61a807380e6005c02192ab331218d4a32999b1092332c19f8d2707a2326203bd1c10c6a6cf49779047018601dc00781bf36f901de7d785aa80e727c400b803b0c6a6cf4039803b0c6a005c9559465333628344e0884907a22922039c0170076662450b401f83122554212801e80ab3f4c06b401f8f8a085c1014017802e2d5c08680b71bd1005e02a804300ee005c42f9125310219cc5c2861b021a70942cc8581171601cc5cd4017803e01540218077067e11dc22c838f0bce079432480ef2a06021c4248407021a378489298810ce6186c2bc85990f561e9c2c08fff2e0237ac0f98ded002e1a3c4448de4810f0cfc23b94c32a3101de021805513a6217c89298810ce6288430d810d016e16642c08a2d147e01cedaf84bf1bfd015661c801f05be11644e0804300aa01ac3238073174a1d0c426883507a226445b988db084a3f4c9778b49047a0c52039c0ef2a062124c408ee5021a62bc6f7406b8086666c6934055803e010c4e089d3148a666c5248743109a4d441e88991141a236c2128fd325de278c05b8314803f30e400f8ccb00aa01ac5ca846910ca497424280b725a232641bd82272dd62fca035c00308d2290c5d180ef25a23004430925d19565cd499f40559872007c66580551f5e11a4035925d00e62e945a488d316e501cec5780b700e5015661c8055003e332c0219263015611a4242807717162e94431925d16e60dec9658b49386a08a203bc055003e332c23480ef00d64974c578073845e3262035cccb00d3218c0214055803e332c0218469148a27c4431925d141a234c96589e28087000c690403b800628d2012cd251476162c678401f803e6314693401f999a666c0018cc6802b1abc15440058ffe53ba001c0690006125c012801f000a00ec15c99b9002a0d5404b80bf08d65334a3a92c106621caca8a403b80ee010c23d8025012e01ac00f803b0c52117402a8073251e1fa44c68995284622944868ff5024a12a2039c03b00ee010c02a81d1004a007c002809700d2245c64b4055808600ec22e862900ee11ec012801f000a025c00182b900d60154947898d132a22944868ff5095202ac19b8ff680ab009404b801f000a02fc0348917141100ee03b801f004a001404b80bf00aa01ac00190c308d6005401d865900e64a3c4c989013326219c39a8b2c80e7009400f8072808701dc012801f000a025c0018069122e01ac86180870c52025466d804319010256012801f000a025c00180bf2186285a043c025003e001404b80032186025203bc025012e01ac320801f017e00ec069862900ee117404d8475010d026e012801f000a025c03489170209021e52480b51a7501de012801f000a025c00190c3010d01a6034801f004a001404b8003218601ac03b8629015a)) (q (ReplayFast.packedGroup 6 0x61ba15fc59711f50af604685a102a10aee88282bb1e961de47a442bba20a0aec3b78f4685771da488242b7949a2aba15ac46b070a1f541e042b38a02361a158c50d09a109461288cfc84f33b346b591771d5d09de30b922084e74beccfe4271892a202212ec4492aa1096e74a9a391c71095e70c8d6503ce38e2117c64b045d095682f9235001e001c103820108620682128cd010e863092126cf9d1f361de47c242458a66097461142438c32238a120d229226d08fe319964f261908d642a929a846713bc95186d534a108be22e847927c608ac20388af33f60822116d36b1561089e63381711655062e05a99ab010a062a111c64f34f9086e2349b24842f16e42e0819e842703644318cda83f304ec8ef4145885e20aa07ccf6d0ef63daa069c04319de49f410980d13332085c0fc821b09e203e4887911108a2089c0a1814524c2034c218979904124fc498b80a90c32088ca3242298e86326a113c21b01f2443c22891cb0372034410b867323824384069861908625e64113813f015266ea113c09704470a5440d97b681f3666407c813d0272470436280d284374eacaa9813d0c2e43820fcc08b24fa084c068821703de0d04ccc8cef03f2417c84298771aed085ed6382d73366034a0fcc1f919dd084e93e8cca83f3022cccc92ab250a10e4cb8902501a213c49f890650552467487a882883eb1944cf741f390aa4a0a0f8c59b12a507be9428c3883bf276c2d28bdc83ab218cc4c41d382660c0a0b0c1610c4107460b0845483930d5c61c41c195a202bc57341bfabca187489841159ad236bc08a8dec837719fcb0b41b59142393a0d9cc071a761c8468741b1b86a2e2a0d4cadf11322c6a0d3c1ad035e2dc20cbd9890085065640387cd0eea1e0c7cb41918a424fa20c6c51f2181000e2848002830f0f543de869b0fda00044bf88c921a9060ecc480448007000c34b4049800601220bcc0030b2105de001858e82eb000c643416f80062e0a0b4c003153d059e0018bda8297000c67940cf88c60f6a02dc05129b100c6b59834f0062033c0a5816708960d3cd32826b084670b4384805b05560fdc04896f702dd052e1a7803102d25acc0678177029605d435284db02ce112c13584912d12205417c829b0006150ca6781510ce628a20bbc031019e5acc1a78167089605dc7ba84cf20a505ded3296b3069e00c40b482f920ca257c2a1985f19c905d6b598031069e033c12682f904d6461c34f842307ed03c60788e171c361e0c7094169819e00c41a796b334ca09ac2d5813b02ea09340b482f882eb033cd3296b30b564f6c558813b00620d3c0b3846f08960ae41a78ff708465b9c89381e082df09ac8858491000a41c2067c34f00625acc248943d0e9a033cabd40f19b36384c7088e17069a386a067c7312dad00c6d32809d006211bc0678175347603c2067c03102de0c1c21180cf003e2ac41a79a6504d6436c02c805100b66344b3f88150b5609440bb8673034505de40a959b1c4505be248846f057241f4067834f2d666994a57831921b6093cd1d869f28bd00c6d32834f04d600c41769bb7013a04ccb494031b4ca02741a796b3057212440b7817505ee68ec01892c101be5a9c40541758e6203c20b7c34f2d66699413582b9092205bc07f9307070e11520b7c09d336e5a9486f9693116e09340b4dc11230d059e15c96cf2005011631a8fe3008905761b286d282ab1934824415382a205241ac93f882971a7c8c3412d88ba4664ae8410590aa0414092c499249d0416d95936e8203044c00f40fd8e1216aa075c63528f5039e00180d31a4103660018d1e81a7026442a93290c62514c96f80eb250a126c8a9942101ce52e40dc87c90e32115406c84708133349c04c80d31a3603f4426834718d20f445ca87c3193103f642698e52b46240c7e18fbf2c86516c0d285eb0fc23aac64c90350dd9026604c8d1a81eb497c27891c72e760802076d5a52c85026604c8d2681b34a14ccc87c332e20d943f5843901b206e40d099c72bda5a6204cc0d3164a03b463487c31932213404c40f3aafa2d62076cbf3172a213432395a301da4f6c64c40ed88ba439c61c40ebb2e203cc3f540d98ca266643e1997106ca1fac0ab818d260e0f72069d2df1a4503463199ab6813302643cd40c580ba478a05fd92b1d8d02ee51c80459996005c68d80430c9a18d4337801f008a4eac0e193a930fa5b2c224926129aa035c02e93df2e05011600b8d1b008618d489b80bf017601145ca40bb8b7202ea022c01f17e6010cccd80171a36193405f90490806007c31a866f225a2124d0a89031f860d146348d151932349cd97964327ce0acc15a804502ed02fe00f80171a36010c32686350cde217c056c73b17e633fc69187211d81026e2b19242812f3bc404b8f710a123d4204bc50d2f4101ee0018cea80ab11bc86b83d905e9007e00b8d1b1f5e5c7c021864d0c6a44dc977866f001a003c42f93730b55005e001801726d6348200bcc690086005c9af80433336005c2f3801f10be015403d835b08721c1404a96750f820e2a03dc01f00aa010c42f8017084a0d6c13587052cea025202ac043003e005cb6892ee803f010cccd8635003e0154a3280ad1f5e332c03d809b012d02ee31a818902d24e0204dc84d0136325a056c05500864aec39c8043003e015495d80170bce) (ReplayFast.packedGroup 6 0xe40a5923f0202413c287827d0dba018c009809d05c643248c582ed8be617e422042e38c6607b615f803a8297040401c904f0a1e1b748d7827d02960e742e981ed07423f3a0f6c39d0ba6052c01c904f0202143c13f86b10dba46bc13e8283070e0ca4192832104d60ea412f82bb02fa07b455842bb80c6004c40580a500760e5431041ed8752056482e82e305da119c3d981ed0576614a0f6c37d06fe0e140f68c66870f1b74031803902960e742e984f7209e0404287827f235e09f481983a1002604441c39576874302740528621072a054401d439d84fe1b748d7836a83db103c2058c7e829709fc36e91af0bae0daa080d04f0a1e1b748d7827d299e052c08980390dba018c35881ed013a004c080839d29b60e842ad886f09ed0e862e085c3018a19f21cec039029607b4080856900c6027406d979f1a6d04060898ab121f2040486f43998f9a1dbc3bc8f24872b1b74031864d09ed07b613e86dd235e413c287811c8297052c827850f04fe09f479d8395024e3be20a5c399209e143c36e91af04fa0e741be811d029664e40f68e28873b413c28786dd235e09f408e827d0296049c742414b82960e66827850f0dba46bc13e94ce829709fc36e91af03c268e40a5439584fe1b748d78d5c829764e46a741238246052a1c9c0532b2a25dc0ed439189e2497c103964c86d708240f08ab0836b372c1b581b4871b056c0af8368871759340724369840203921aec55d0a7602940a3431d86ba0da418e43858efe1dd47c7437f9aee07ac725437db52636121bcc83f035a64da1bac30302a1025e04b852b19dd0db62be8cee86d707a40f58d4c86d31e0cc2443618a8633f41b08e891d6e1e0c765436186c21de43bd8e8286c33a8c7438eb50efe61421aece8720623ad21aac61f0b8257240094353a0ca48e42a9906a86a333bc7588ea6869b0074349850b228d0d2604080750276050482d434782d605b45de4339867213c219ec05f07f90ce68f195d309ed0b3e6db82cf1b6a0b446e442cf859e0b4c76d42b18a520ac4677433380c2478a198d28500850cb625f8cee864702949f9414daa3e053218ece830ede3a2a18cd15f10550bce0dd91c510190ba62dc9188858b2d4cb724285850a1df43bb8e86850b3a3c130c77b1d9d0936a33844311fd086630490e6839b0d2c0588cfc83470a54c05417582da5784ae7416f8c2e603a0a5c9b538462bc2091d6c513f103c61d789c31395039612b8ab081bf1874337407b8872037c174828d0516052c29485f901e26a2c08983ed00be05bc0ec80112096450429584f900f609ec1808285226e41240a99139029e41a455880e524220c9419094b7058e1ecc0918e33044d048e70981950cee386a078c07b050a0a2c146814b0a520ba40b783ed00be076486280df0bf2412489b86351f02048c13f9139209609ec180842f01e105be1f6828d02960ba403d805f04f605bca6f9ba882df0ba40a5828b051a14ac29485f90be60fb406f816f00be01ec13d827f050a05d494291c10a560c04dd49139006e4494a67873b058a03c61d380f082eb0ba40a5828b051a14ac29485f90be60fb406f816f00be01ec13d928504fe0a1417c99ab299e48443d98a37306a0654744416f899a18cc2ad844121924eea06fc3ed051a0a2c0a5852905d217cc2fc852b00be01ec13d80df099a156c0b781cd277653e4538416f87da0a1402f81d9057e43140d140df850a0a2c1f6805f02de05d410c914103b2004406f421980760a2c146814b05d201ec14283ed00be09ecdd494df299d05d60b7828d0516052c174852b07da017c03d828504f605d4dd494df299e00ea0bac27f07da017c0ec90c502ea068e091803a82eb5ec42378a1d169e539a0b7c2e9051a0a2c0a585290bf201ec14283ed00be09ec18a817530e641340ec801102a6053c90883250642115410c84692c1615740b7417585160a140a882e9051a0a2c0a585290bf201ec14283ed00be09ec18a94df30e60a341f6805f209a076400880e50572053c908832508aa119c179816f8f66036443381a30499052e145828d0296413c15840df8076037ca67416989b660fc26c414ba09e010c17481690caa052c13b85fe829705a41748655029609840d284070fc205bc1f188eb114a2a743368623254210bc62c416f87da32220b4c3ed00be0c541748261034a0c643f08c89080e0f8c47788b5245e2e120a5c3ed00be0c541748261034a101c18e83190fc217ec0a58169158a2c54529832315f905a631a88170cd5052e0b7814b02d205d4191c64b29a2429a18ec04323822c4203dc28b05d20a341f6805f2c6a1b7436d82b1063219542ff86170caa19b403d431983b2057c2ff864d00f50c564b5804285d340d4146828b0a5233bc146828b0561099e1748266862718d44aa821f2b62014488841d38b42074a188d15300b2477a187c28f065d029e0538454861739348c042b3857a2ac2158d76b05620acc6c14309835a3fca183c63123e24a0a182d28303390af60ce81e083a70af404681d3029d0bf679087691e450bee51b8a17109a29220b9dc2302e602bc582422798ce05ac113424d849a3dfc3b4876f1f310bdead8921c830f1b1c0c342f5a34a19ba170ce551e6607ac6c142df86965cf216cc45d1ffa4e6216bc7090992149a162c46b05f20f1c17a42c1882a))))) (q (q (q (ReplayFast.packedGroup 6 0x185c18c44a1b366039a24aca7536164232248cea91d3e0ebc75a448f879a2692242c63328c9120e2a9911687ef0d3c2119a65070a09acb7b969507ee1bdc39644819aee0edc77e447f9e2e11f677e83af1e0911ae0ee80be88c711248b6446186ce038a22dc0912a4a10e4415820721123df21a1c43905590c8e2de85de824f167c0214003824e1dfc00141778d821dd40bb43038c9a5f6208fc303023e075e0eb8f768607382c6ee85eb1c01094e41082b0849f37fc1ea83b71c0a417c70041b99ba237141d78dc682430484101418384a63a5a090d7ff2f46496200bc0171a350286050845a81fb048404880850306010c32880fd339a1c148e3840503721362109c4d9080906e63189b3c8307010c09081c301fa024442f83fe824310e407e804302420cdc42f9b75040d03f602186510306048408983370606275c1098d1b01fa126c8ef9153037236e4a8986c31fee093c11a81a0849f044c090830313ae010c19b81830426346c07e82350242010c328830302260cdc0c189d70426346c07e849b2a264aac8288439049e0a9417c8a153539093e090830300860cdc08989d70306084c68d80fd0872082436186510936544c7fb824f053621546fc42138ca24ea40e193ab1b725b2c2248451042610b415a81a104024fd445d42b58c6216e496a83230c41084e9d484512756070c32897032ace081c0098455012202947fb83f30a9e046207ec1212a5603f415a834304250ad60908303184103f62f381210606044c4eb8043066e4aac21c80fd28ca19cc12582b50c661184366958681fb519431986732d5a4aac21c8463123a03f46fc446388725194319867308c303f44154303a6b2010a090c043335602d40428439060635940908daa88bf101401b9b8088b7155c29d445788722ac20bbc17707b5115604e90db3752042a229c67f230105be0b78f0682ef24a40bb4445821a042c02c98248887471ccb2814e8883010c31a8651028604f4cb642bf8086034c21c82be887f1c2415f443d97ea65ac5a144278c9a18c433785b92ffe1774356881d101e0daccea842688772134691442b9a6a33544268d30885333b4be291a8884f136c8e495ad06d5106e31a80172512346a126c72104990536248814c882f262c1ed44158b2642aa209c74d0ea24b04b298a2e882348a4944410181c60402202c4051d7d102e75085071d6505a60168168880b3aac1d78ea087ff4a241f9c617245249e478343ef8c9e216433743ed8c9a19cc33785172a990f9e326860127be185c33743e58c625aaa1f1ccdd19a6319c5bd9a0918fd0f863268277328a090206fc61901bd09ce13981de87bf2e347a643dd89f21ba20bcc4f902f105de27c817687b713e427243d58a1633ba1e7c57f19dd0f362c58cee8793142467743c78a0a33ba1e1c50319dd0eee2808cee876f13fc67743af89fa33ba1d5c4fb19dd0ea62718cee8747143467742838dc633ba133c2831ec108fe35e82668077044c01d41df8b3608fa0b3c1df02cd062e216818a800b12440024269b15e349a119c6c904d100760ca823280070074001415d909a19ea073c49f01cd02ee24f80ba8197032c0ae43a18872565a1cec1332a61060e0898182808b044c022439986ca64ea1c3d0fb0c550e163448426870717d43e3418d8d4606321bfd27d008507be0f7804286fb001cd8f4269809e139c13443258c6a25540148fe086433324666878516f10bf68e397e9012d0bd635196d285df003cb2c423d99da449a06ccb9d032a2cbc65280d919a507ce05b823c832b010c6298c0910aa07cc3fb9339251225ac0ca922900c245a48308823224a5b02176c37d1e750b8e8a485b91a15094e7378e7b030e3b4a0f9c0430ca61fdc42a945333ca0b8cde9870903e619ac0b7854104a507ce3fb885505c66f4ca64870903e6605c2d542e38fee2154cff844f089210bc0a283bf05360daa0f9cc0910aa1fdc9448195351e3fb491440d981b2193c0f98d13081a06acc6742dd8b4209dc0469a432266061426f95c2857f16840468207313e0ac4295919d2ad50aee3f89bce8507397c2f58f8a817f02fc71c42058c660be4377857281db06cc0768062839f1c6c31041c182ae218c38481c103ee10d40e7966305ba57da0e0c1c1040a09f629382b10b264672102c86302ae4224030882b086e107c21581cf03b249fc0ce41c190c620b421b841f085607040e7c1970296086c0ee41c1833a5994318959c832b193417a406d80da33ba0a5c63526c1040639d80f11b5e018e0d88ba480770704e118bac8073018c080904f0a1e1b748d7827d0072053c01d4063a09e143c13e8283039e0ca40a587b3032a036401cc6b10072018c827850f0dba07b427b4195832a1f341cc82fc83db43bc89b414b8dba462c0a5923f0ace073c1908325020200e413f86b10dba46bc17681ed0c360aec102825f05de5b72102c38307524d920f6c5670ab200e4310960b0b7e202c3968d37075206d410289a4839f052c91f810104fe00e4827827d0dba1ac481981cf03da0b8c2ac919122ce0afc32a920d0c4227f412f42bf82960b8c0868b4f209e48fc13e82be85c71ac413e904f0202052c91f81cf03da143c36e918b20661b7417192f5260215cc301853510090b8e031809d280a04420f6c6330ad207b20e7d0330dba0b8c0e7918a85c7) (q (ReplayFast.packedGroup 6 0x5d940d488032ba2103465040bd80e602641b7836500860cdc665912d2f96200c7e1840d081e240c6258c671782514c0ae8c76813304e45ca408d909a2ea203fc235008501ce5588043013202f411680430b364c34039914d011a0304066945700fe04dc15887092f2901ce021859b03e219cc073945700fe02345a780970d3e0d9440d82950dc21c7c09a80ab01e62124986863f0c6644dc1b78431040e5edca7d901d05120694cad8335070e55041b78387040e0694809836f0412059409c8365066e228c467807301fe4dfc122832081ff10f45f8407380e65d941068ae880e701cc662408d8086166c073945700fe18cc89b813906ca03fa03fc0430b36090c319813f011a01fc2b792fb258d03ce07380430c66166c89b813906ca03cc07fd2c7029203fc9f282730e1214a40dd918a81ff010c2cd81490fb203fc36240f381ce010c05580c1027a18cc2cd913703e24c3431f867310920d94bb2813906b24c84216883f2152059498b8207038a05ec0798b9082f72b2c5d38fa9041903cebb280f3041a2b22079c8a31f7e03cc5cb413d82720dbc5bc4137a64210b4987931681cf010c2cd9108817b010c04c86330b360d9412180bd011a44dc1be97250e120ac481a83a0817b010c2cd8633226e0dbc09b80e7199502a636f898302f5026605e8099008608b45588421087e010c7ee81a52642059404584211fb656dc1ac837324be5adc10882290ce621240db4099808602f4a298ab1017a12b4210808b00863f54a7b8fdd2b6e0dac04c87e512fa06140c4926109b2004c92f844b0892113436f828907fa47dc09e80a9102a037a0c4c43f008505ee7c38f63078e36220a9c821012d02f622b8043156204e41b2808b017a054c2d08665040e05ec0ab97170a4a0ac40f186a3233a003402c82dd253d054e05e8ab10116054c0bdc139040e0dac030839e82a702f4558808b06b20dcc021813906ca081c1b5815703c600340bd867302a62124be9822d0312010cd458ee50c9e0d9419b873b045206f425681b3328610241e89937096905ee558808b00860dac05e8207034a0d641b9836f06ca1cec108822d0312666c11481bd095a06cc0bd99430856213420487e917e215dc621421186ca1cec0b2836f04221754166822928ae039c1228f8e859b0d9415fc1b7095a10ec0d9421186ca1cec0b2804302724ca411a8623045212b403181a92eca11e410888a31f86524c68d417b8baa0dbc1c3814306ca0cdc0d984ad328644b40de840907a205ec1bd993717fa240c47b82cd1b8102f605e8ab0846336247a983d51f0d08a684d822e836f04e41b28337095a018c0d4976508f212a448189051f862294b66822a817b022c021836b02ca081c0d2837302720d9419b8195017a12b403181b3036e06a4bb29643115e3f0c45289030422173c31192e6836f0d9409c804306e602f403181950366192c2568229027a0dbc1ac83870116081c0e381a506d6193431a988135e606149739943200e06dc30f9585042a0aa49dc88290fc220cc4c788ed124606f664b9c33191502f6114813d008616841b283730e76022c10381c706d619341ac81bd0c6a620405e818536be401c0db861f2b0a085415493b9105217f411741bd86ca0dcc021873b0452168409c835906de065424e808b040e06f40e3864d046218c4a2b9737267216e423882150b62029e053862084630dac84d8231045f08bc6c4423184aa40cc844984d055108be7a983b71ec508a61b2837300861cec0ca808b040e06941b5864d0bce0d6489c9137348619cc13b86231092561421f909b04520a5440a881b045e3b547b98231057e35cc6b781871b210afe1e48f52846335f41e48f2e845f022c1b9813906ca12b403181a9045e06ca114c36b2136025a10ad061102a17fa105c9892022558c7d6413986e6034415f822900860dbc1b28cfd0c5e04e41d68aaf011665c421c90252faa05945f880b9042a228c7df820b0ce625ac4248d311a764a3c656420b857e08a40688cfd0c5e0d941b78043075a2abcbea997102ca022c21c902517e202e410a88a9123e228c7df99990272082c32885790b42050c09e96df095a08ec07384a108a24c5c054852d01be152c4248d31065a08c21d6c1390452034467e82bf066e110425683ad381a519a09cc0430926443c09e8139109219ca09cc0430ca2124c887813d224604d409c82bf0452034467e836517e202e49558239041636cc5588423056607848668097102a206c20c40d181a2010a220c22906ca2fc215fc373057e08a459142bf808611048e0422980860afc114896a857f0afc55882290086194489184ad1a4e213425e83310ec6043c0f7847706ca0cdc06891c10e765d942548ed1120a06a445295d11a290afe06980430ca2412415f44bd83de1d8c134422983de12b423b8763008619441988365066e16842cd813d08825b7c069823b1562124c25e822904a21d0c2068bf528ce2c9a25ec3310ec65b7c0878ec2857f1c2415f44b59afe3d041e18f3889671a04269853a835306a456d8721163912b61b78cca82d72cb40b5816d98da05b457b4347868e2b6a255cf8d07463de2253cf591ef20f246c744a580da359220cc41907020a5414497b72d11102e764866908163afa251c7ff3299124624884a31d460eac75644a38a0e0eec74e43198c2a) (ReplayFast.packedGroup 6 0x16e02192dd003e438c018834f080e014423799770c6a0b6c384859f0b26528c15381050442030c02d86ef127e174c2878065381e604468d80bf1d7e1f848f588171d863b24046876d192e4bb4633406580864b7400f99770c6a019419781dd247a0f7a02dc04300a24b7400f8031069e1c24153846f0c6a08841788ab132ee0d3402d832f247a0f441efc64d0c410f4668d81dd30c20f4202dc05b21b50f4663a8a371c6238ec3bd8e3c869b010c96e801f0e120a9c237863504420bc4558861b071a511c33783d91a36077440b803d00b63b1c1e8986118ea28dc1ef8e311d7e0d343bd8e5287bf355c6a8877b1aa90b6e02882da8657085c30142db80860d3c96e846f05723ebc4a485ab00864b5c3828a7d3839082e02192dd003e2ac2028c34f008611bc96e82b932ee18d411096230656126402183f732ee4b7423786350442588c19783fb1f5e082ca73829700a1082e02196e30f221e3c3394051808611bc31a822101aa030c96e801f043e0fdc01883df00a2024c8208709224a082a028c05107fa1c1416d81d687fb346c8f580be87f7015c8f141d78086217c8d9411f823e075c3c18a3687ef010c01883df25ba007c31a864d07de00a410b86012d5e44da1f7c04308de4ba21efc04325ba007c23799770c6a667cad9436d869e0aaa170c60505c2346c99e83b707bd02365be808d17490836106836d14490f6e823804287a31ae475f43cf879e13d436f43cf89ee149a1e0c6d5075b13cc164c07300ae0b221d1c05700a64f7a1d0c073309e0a9a1cfc0730d9e3b821c0d795006701cc040803286fb002400380273591086ed648027143a03820cbc1c325a9052e718823d1c2503260a58d1b0086498c055885d06e20cdc064819706ae0724094810f107e3b0a094c0ef025254620a5c14b008500c67d7803082370a8c155803526e10326021811301922ac4431841a8193052c879821b03ca065c0ee811300da217423481270192218c25c988109163b940868ec306f2376c08d8e30819301b41be846909624cc408984b1066e049c2bc819724c602ac42e85d531023b0c31f883f06f207cc064437d843607940cb81dd03d73a540f58e38814b029404e902e86f71aa4913437382524f9a1b7c06d28590db61b6820d146d0d9692e84bb050e0fea1acd73b09e50cfe4eb847e852b107c43184650fb60e04904882d052a0f02196d1d50abe1782139c70908b502ee9b580ba82f31dbc35b8179125a0f72019c03302a102be0578b16810f021c109d37b0085021e0219aa9010d06f60298272810f084c19081951a361924021812735420d64112810d0b3215e4665847906ca2c5c612845d01de0cfc0438fff285a101c057806717ca0d9c19681bc86cb010c1098359032a346c665836515d2553c4518fc3292a514c60643658af203bc19f8fa516490d661908a388427010c4bd81951562346c0d68225042633b471c4213808616640939aa106b234e43cb821286b3010c31883ee867b3c2c1d78f00865b69cc0939065237e1e7c15643218b4a010a176c04f082d03ce17080f305da0f0cd1c8d7a85bb0fdc01842d3ab6264fa0e7c151169e025a053c0a7039d0b3677c88171e390b162a98037222e5e5215fd9b72d4a076a139c63101265a8cd144265802200242dc8217033611b4162424d84ca453c1ed41e7849a0a3c14d91a7028204ec0398e891b4a079a126d1a7011e084211ad1c7230219fc0f6422d80e60542114c01b00dd08467a98f87075e3d8a106c3cd079e33f20f8c76b1f2500862a482d3004222320f3cf531dba3d8c70398471ddd06f66a38df5076e37da0dbcd651d420edc7554189814a02742ba4185876e3d9a0bdd0db20b215d20a4c46323c904e67a78d85076e3d7a096c4811e0903fe32685f101b26204e1b40d98cd2188204cd915024a45c2039c04325be01cc03f814880e712b402192df027201cc04c80ff06de05ec1b28043066e0614327885528a619c406c8189166203fc09c809916de01cc1b28337025a10345e68c8d06b24cac608418997ee2ca464e8d03081a09320c2c09901fe344407f813901326dac1b2817b00e60dbc19b9765085612a448288a52b9e2cc20a4c0ff013205220bdc043013203fc96f8635265205261ac810f326e3b0a0a1c3a3027903fe02192df1a46010c3268365261a03fc09fccff0e422fca07fc0430c9a0d9498680fe801b19fc259800d09e504f671681e71cbd04d666580e7909a349a060d339008502661b98098817b4b7c0214099817a010c04c813f12e603041b280e701ff1cec76040998bce02f404c8073035a04d407f40c181ce030404c807306ca12b40d981a92f962fcc4578fc3114a240ca38815d19f904d60398139026a38e40f293eb026f018488381e0826b010c2d0914a81ff02f40398099035a179c0f28139008603fc09a82b101e607749f58381052a19cc0f0881b102a441cbdb833c826b179c0398099035a02f406080e706ca1cec09c8043028625cc71c93eb03c2059415f8ec081ff497c71c40f39caa39741e18d5281cf0d9405e80c1348201cc04c8337095a5f2cbb28fc312065df421d8d26819b422481a83fc8183010c32788550ce212b41b280bd0e7603342f3813900e60794021945303ba01fc04c81ad066e030471e40cd808618d44b9814325c90306be588af114a))) (q (ReplayFast.packedGroup 6 0x15468bb8eaa830f399c73981871d1914ae22d82210b550156170809104860154295808b041b0834759440b9092102a106c361041915361b082e08a9701a4415449da2061dbc3b48f86841f083c5bd42ff893a0bfa2a4cd252b7a2e4a2a3c3cf07ca0024ca94545aeca57d21e2c22120010ba61e882e886f71174bbe4039855600e415642e9879e0ba20fec1f703fa0f440458029375208dcbb196cb03410156238805507fa15141bd809703ee088417083611eea07f413b83d10c02025cd3f918086f70b8440a824104ee0f442ff806104ee0f44170881513d217fa02ac2e100aa206c1fe9af108e208841bd82e1109211c4048840a80ab015421c847104420b841e2836104961cea02adaf107a20b8413b8055102a45dc2ff405587fa11c411082e135e20dec424840b05c20d84d788439040611c411083fd06f6148c2fe882900aa4e222a2c03720d103d607a81a107a20e343014343811601cce0e906506851506b8b81e309b20e341f2453f9d423aac1d58eb284c33c6c78c87671e3d0846108877d04c1029629c85b903ee0f92021c0a500850a5614a8042817702ec0214235846a010a07fc0ff0085036606c80428133026402141bd837a010a29dc9730085102e205804287db0fb40214427884e010a0b4c16900850fce1f9804287ff0ffc02143e787ce010a29cd811008505be0b78042882310440214415882a010a1f2c3e5008514d68f0804286070c0c02142b5856a010a111c223008512162428042888b111402141218242010a299da6300850e561ca804283830704021427d84fa010a0aac15500850c96192804287270e4c0214205840a010a298da3d008514bed16804287c30f84021452da056010a295d1db008514a692c804281bf037c0214527b3b6010a182c30500850c1e183804286270c4c02141d383a6010a120c24100851496cf08042803b0074021451fa4fe010a0eac1d5008506fe0df804283bf077c02141ed83da010a286da9d008509de13b80428487090c02141f583ea010a285d2e70085062e0c5804281d703ac0214105820a010a284d30d008504960928042816b02d40214045808a010a283d36f00851416ccd80428a074ab40214501b67a010a27fdb7f008513f6dc1804289f76ad402144f9b102010a27ad915008513b6972804289cf6abc02144e5a092010a271da310085134ece6804289a34b1c02144cf9c8e010a266d9eb00851326a298042898f4d3c02144c5b2ba010a261cee500851306ce98042897f66ac02144bdb3a2010a25cd883008512d6c2e80428967448c02144b1b08a010a256d82500851286377804289336014021448ba1e6010a240d407008511e6a28804288ef4d740214471a26e010a234d26100851196887804288b74a240214441a506010a21fd329008510f695d804288774aac021442da626010a210d2cd0085107e96e80428837472c021441992ea010a20bc955008510268e0804287fb44e402143f7a222010a1efd0e100850f66892804287a3193402143cf8c62010a1b6c64f00850d8642f804286bb1944021434d8b42010a195c59b00850c9e2cc80428647164c02142f190aa010a170c67300850b6e3378042855f19b4021428d8cd6010a140c669008509be333804284db18d402142218c66010a10fc71306b90316062814e842f462c81a832e84173b2c6d685491d4502e605c89b883af15c41b04181901e02fa06dc0bf1a35015634f86a7105101461ec83da803f11bc02a80db003e010c42f87052de21fc4d1d9486803f010c06d805104da09ac27692dd003e11bccbb8635043e0586021864d20960caa06dc04300a20154cbb826b25ba007c0ee94a1156209bc136834f08de0ae406d825b055e0a3419398f712920f3a06dc04304d64dec137828b051e075a02ac043208e0144137826b00aa082c10b8161101a1a2448e846f01b6060414098e082c3010c23786350c9e0584400418180864b7400f8ab104da0f64cbb826b03ba09bc237863504b609fc146881329ce0f3c5a781810645085e021997700a209ac96e801f00aa077423783db15621574a73827f0502096a02ac20b00a209bc136834f09da11bc15c87f1042e015480196d90e5a6a2202ac04309da01441368055042e09ac96e801f08de65dc31a855d29ce09fcb1c804325ba007c10dc25b1561085e021864d25ba007c23786350c42582c10b83d930010156021864d04da0d3c276846f0c6a0a04dd994e700aa17042ae86208417082c1ed80430c9a0144136826b25ba007c23799770c6a0f642e096390c05082e021822132ee014413592dd003e0774136834f08de0ae410d8faf156206d416d820b0e120b8210dc04304420144136846f25ba0a3c14088293766539c35380c301b61cdc344821b2e110b8683b82e085b725248ce94ec84430144136846f051609fc1469bb329ce28745a7820ba06a707202dd2e900850146021820b05b6193402d805100624b7400f846f32ee18d4110821f0cde035412d904b21fe064c40a836c85b7010ccbb803125ba007c0ee805b00a22ac416d804325ba007c55899770062438c68d81af035a27cc5ad840f1d290b6e0f58d5280cb01b417d405b808611bc31a821f008618d402d92dd003e00c41a7805108de65dc7d782210ce644dc55880c310be20841588097054e24fc178805d07a1) (q (ReplayFast.packedGroup 6 0x1712174c07f131107e6190833103f2043a16ac0a1069a0f02167cde5075e37aa13dc35d054e0ab4886827a850702841a683ac84e30f3c1ae832b069a04ec11b81cb0726002c26d9a1084ab1a1433f94b504e2412a107c4d72da6136c1b4836b084e083a10dc07302760c3a0a0c77302d102860508141069a086c13683cf036e032c82f923504aa0e2a0b4cf6502d23d5210dc283059e02840a0834d08b606dc4109235040e086a167c283014205041a697e9036d0a0e0508141069a032a120c0d905b502861a6832b0142050405492371d7d02868df86810142490cd55823f87a203042dc80d8843f0cac1a68342830b3d640c28d8e826304c459341fdb8121cea0e5d1a3280200a40c4c49303966bfa0bed6af326a002c192408186c202020afcced2175033e0678f3281eb107c39d4081810203d47ba918101ea638c29f40f59eea03d41b592710102025c052881509de48d41204081810216aa07ac081104216ac158809702fa5d9a065cd651d7e0f5475040a99aca0f1c75540818e3e032c14080f5031202040fe815f10420d0c054820f884668a20afd2bf019601cc1378081043e03640c4815f03fa171414080f506d6174c0db41fd8196020414080f505d25d9c0db4081819606240af873b0282022c09d8053072607f4040835483fb032c09d8189011601cc0af839302820a0407a826f0e760364181961f0e2656cc39b83f72db1057e137801102be4e3c06c418981960a0407a81890116231c55881fd080a208489441fd8196062404588c702820a0407a80730e76107c20280290502208440d829b32220cb40ce418981960a0407a826f00e64afc10f80d9071a06242e2819703fa174c34f9c1c83fb065cb6981b6832f2374072418981960a0407a82e90c0a5d9c40a9c1c81eb01cc39d841f1eea460427784f3043e0ba4003806122ce0e2c1038201086203d2065c0731eea3b840c480cb09210626019898281971cec34f80cb09b614fa006c187355616e41e883cf0c42003426d96d3000e151a0c3d08509ae652c26c867f27fa0ac209cc3d1079e5a8a052c139014a36041d58d8282fb0ff4d5582fc82f721346654169876e362a085d1c9041103e611084d6814b04e41e183c91e99026e02a84e107a20884272809b0b7256b429c80a50989026e07c80690135033e0858f428137033c02a84e101f2026c08cc605102a1012067c0cf01f1042e1d78f2c81f3022c29582e0819f0154270809b080a0a3c0fd85e7102a206c76380cf053e0a6c0c38ef8819f0f44045805509c2026c20288150bfe09dc2d581f71036172442481c3034a5bcc0ca8b8f0e021bdc34580cf0e7e56f468b40cfa9520d7c66740c79276092205dda771bc1026e02a802d031a652c97d84dd24720884238809b01761aec3468195131256843738e6b1b56419c76040bb8d1a06544c4853d1cda3b2c6d68ecd05aa440438688bd12ca1c92052c3d1200e17d41e2408584420f4403cc06905b501561e880550442134c16d806900f1015602a8091010a136c26c8453014901e602a808b0122031c0c68439017601e2063c3fd018216e42d5855309f901e602a8091080601e404283d10116652c26e9239044219fc238809b0aa6582c00980c714e20ddcafc40bb819e01e40459059021602ec07c410b88720154048808507a207dc0b4822108e20b6c06c85b9070606347eb882881f30f4404580cf021a0c0403c9059010a11540748439032a015404881e507e60f841ff82030a16231c1a985ab01b247242dc8119031a13741c78ff910521a344c487e124f2042c14382cf1d0203e451b820f254e301207cc0f90ee21dac7b4410b821605f4141817b1e6e39644798eea82fb3ba47b58f352f2e395a0bdc2830eca3ce477688f31cb5042e7568e751d2208fc71a40cf80f20154048808507a2022c0e193a92aa64eac1f084490b7211541a98fd708d207f421c956680ab024403c808507a2022c02a8551019e51bcdd481c327524eac15d83f308921154085850108d216ac0c4817b0ff649e43968197067d05ee06793ab01160214dd480790122070c1f980552752112422a846928de06542858403321a153c21c95670aa215e42ab82a514720cdc07480671a4e332c592845d10fe57d2098c74315d1033e21c81950aa201542bc8091080601e404283d10116019c1e984fb0442134c0be85590ab61574202916924f2460441486870cfe0bfc3ef817b244a37a400980c719ce0f1429b960334ae17cc055820302ca0cdc09895a111262cdc60288a5019d15762ad855900f213ec04880550aa20f4c0ca83d109a60884285817d087215e420180850116019c2ae916924f2413c8c088290d0e19fc17f87df02f6489400980c7078a17cca9f8203015605942ab82a5066e04c4ad08893112a229448485451616033c5ea455d81221544202455b811628e217fc3d109a608842aa960b00260f142df85f30376080cb848ff921ae0bfa2acc55107a6022c05dc045017628422abc3d110524e541de811889f7154421c809109f60d841ff882b0bfa101227dc55700a90f4e21c809107a2022c27d898100d210b41b181c908b620ac11087fb07a6038c89e8de9020236ac077825887a70244202417d87a216e429a817d07a5065e1e8822105b60a4c14e9567032e070c0fe880f0c09155e048808b0b55) (ReplayFast.packedGroup 6 0x359a07adc03171d006e00d8247110e08a2079d81d12ad037e22080f905b5034e16282f481a300dc0ad8fe12f5d028601082e0806b00d405091c71d5601fc01080bd9d7e0eec759407f80fe00d488c8221031a008405e86cb01be13b4829901120f604cc01a80bd00fe446406f8021044213b480880d3021e0a8406880a123461464039967b2ac602fc05e803500fe446406f80d323920a84010822109da404405080d12346043c039967b2ac60a3c365829b1cd6414c1cc8ec71d0a060c1688bf281bf008407940bd806a01fc88c80d10142034c8d180bd006a028428c828f00420b8440a882101be3b1c7558e7907ae08ca06fc0350142146405f40bd806a02f4010807f2232088427680d10142034c8d1851906020b8440a80de81e71e5417040d380fe00d40c6911901a6186c8c1802110360b82069c07f006a142488c40a1806a01fc1e880a10a12652a050c02107f900d60108073006a053a04ccf791b1e0f0c7b3403580fe0084019822d013200d415891d5070209dc17080731042206c1ba9183156264e40794099879e0884921407f804214fc010839f00421244170840b006901d6b268f12806b008403982af07a2110a010c035079e02841958321069a01cc04c813b00ea1384827917705060b241d2830b234e49e402a86b50cfe3dd41e885b9229256b41f2825509b608c4010820b04a100867918dd71eb6383477a80211f2d01d604c832b00ea446403988c7084238cc03a834d0656026401684db06420ba401a4075869a101403a8099006a0f3c19080f501a61b2c03f881b0e02404408785db302648042de834881eb0a3c04c40d3864200d404c807501a609bc09d8073065e01fc40a881b0bc2072c06fcec3017e64da069c26f0b72564410a4075884201cc03a81f100ea00d4060809901420cac19080731eea03d4069869f04f21a2c045821b00fe0c1c38a8ab104e21cec0b28ff71d8606141bc814a81a701cc1a68421065a01d603a803501320cac19081e71eea01fc8294075884201cc142809901a607e438f803501820284039807501160a6c1838da505f212645fe9107102202fa069c71f084201cc0f8409988420284195834d00e6051c04c80d301be04b40a0808102d1037e01a80a106560d340398283074a1a14df9823e81a70264210807301a61a8c3548e3281a70264039803508420cac1a696d309b60024069938f01be5ef440d8e3281a70d3419584db000e5b4c01a8421047e0dac1b480ff01a610942a040ff86560d34b69803509b6001c1b5800b047e6aac07f8369079e076c1ae882105b503fe1958369013200d41e78421069a01cc10f81db06ba084416d4099806a0cac1a6809901fe1c04cb8836b041e62ea07fc2d5014201cc0a3832b069a03fc16a80a100e6051c1958321069a45c4e0e906509b660c4003827b27c9026619582d506420d3404c811b22e25b4ce0e411b85aa02640508073028e0cac1a680ff86520a9c8329c1c81330b54195834d05ea06da01ac42101420cac190834d00e6026426b822f067e03fc3f5808b087265c416a812d02ae051c17f81a905e20a8c0878035101503fe07f8321045e0284195807302ea09b420b84690a765b9484b811b02760a3c192846302b6130c120411b845e0b54050853b082e107c1a6832101fe026419f832b09ae108403981470352046c410833c8353484419484c9021d05d61a6822f01320cfc0508175033a5934c35916903510cf617f812c83530d341178099067e0cac26b8421035204fc0f341a9869a0cac04c84d7036d05d6558833d085e0dac1a181a5069a0c8407f822f0142026419f986b06fe0cac26b807300ce079c14d8ccb0352368cbb2817517f50d0e2179128867b2ac41a3834d01fe0cac04c84d700e60d0c19e4347845e0b541a680ff01320cfc19584d708420d0c1b5882105fd0d0e1178ab1069a03fc04c833f0656135c050807303ce0a6c17c8da3068e386219ec12d246a5d0213cc32b06424afa117c26101fe0d34190832b045e108404c84d701023dd41418141051e0a6c09d806701421b840c282791bd236c47388e7d30e23a920c2c4210ee63b220a0c141030908be21082611d821dac7614169845e1dac0b4426180e63a120f8c26103e23e443b98f8e83e31df40f842ff845e1df40c240ff81fe01cc78b833d05fe03fc21082d5202d0cf61a6832b0132135c20242ff80e6026419f842122a203fc1a6832b01023b3a07fc34d0656026426b8421064201cc118871f01023dd419f82ff05060cf43b880fe867f0cac190918684630d3419f834303ce08c21a1c4210ef60d3403982d508f90cfe21080731c650c3e8279181054d0bfe3c0876d1e4a698477f83d5075e35e48c08f0881ff3d741d78f6e81330c8404c898908420cac1a680730e0203fc108c0811c6503fe190809913121084195834d00e603fcd30830e81ff1c0407f83210132262419f40ff8cfe0a0a04cc32105fe0bc404c80a100e60db4422845108925b6407f834d0e021084195873b04210cfe210834d00e60cb68a8835081ff1a0433f832b069a01cc89e9181254613ccc2080fe84230c3c1088260861f421471942ff85aa0bfc1a6870108090bfe190917106620db4195834d210a652c84d84d90012001c84b916905fe036404c821f22760da217fc34d065613640058683032a)))) (q (q (ReplayFast.packedGroup 6 0x22c04a8223044202442d540c1886e01a406f80c1010a042a06fc4370315028e03980a306361112060c0f7018201a421b88270412081c0e091c9036d030621680850916008400b80df0182122421d841d0412081c0ab81c500d220440e0849930760d5c08381f3049e352a08dc13f1a45030606f80850916008400b8069086e204424c8209040e055c06083572e76068408d81e281bf122c04a86a30a3601a40e4835701be0db426182691d8503de07b8515091503de36780852f8e03da042c095010a00d4034852b0915030603481a2810b055404284cd086e063a042d46f012a021404d8433018201a44168f0f07a5030602a84e107a20f3c2dc80c1237214e40fb911c810b10dc0428207041206e404a848b038216aa098c1311645063e216848b012a16ac0c8818b841207041034121af12063c1e78095291a072c0e9884905e201a4218941f2aca1f6c7ed8203055e0a4c12593ed20de069402981db0316048499b873f1d0a3b042a4877b1d7d076e01a89d71d09074e1e7941f05b5072e2188fdb053655920dcc07303a600d20d5c30923d9060e1b08122828b0f6400f82fd030501d61ec8035003e02541e884cf0a622ac40c3816b0306063403a800d230249e433f8145367501d600f809520be45dc91a807483070f6400f87050921049ebf491c72546470c92f8e2f1e26050c0a54123803e0b82067c01f0b5502e607f8d9a816f12244c34087803e00842d5401f824e0c9c043801f012a2ac4033842f030607aa00fc01f06ba02dc0938095064e2ac4043806d00ce00841b08441060a0acc1d383690172207cd8b8e2d07aa389205cc3610e0a38b441183c7230a389a043c087016f007c1b084b880530c4c01495393036106a043c127012a008404387ab06e21eb405b829d05260d6c1b3949b012a00840938327311a007c1ae8ab10ec60b6c11b846507ee0f3c0299539089e124cca58093077e68a418c92790372033c05c840f024502de0108327016e28e40b6ccff01622c9205bc021064e021c2308d44815f096405b9c23015d02de12c9c2317d1021e19381270e0a021c05b91c73556032a05bc127064e1c1400f835d016e0f3c1b082da82570d74c0d8093046e003c1c940b781f23592043c705003e0d74193812706c2110404380b701f3652c20240b78e0a021c09380f8810f0d8400f835d0882049c0c68087016e465c3d89185028a5c2205bc01f06ba049c04a8021083661b484c9aa7293636e415a86032f5e0da2043c01f06ba049c4af97bf22d100ee91a922d0835007e95b8127003e00ec38280ca80771c1401d835b024e007c1939065349e0c3c015c0a91d7d007e01d80950042049c8bf835b06161c1400f80b7035600ac095809300a6021a095c03b012a0084093917f06b61c1400f80b7061606ac01599b52282021e1f984e2805700ec04a8021024e0d6c8bf830b010e0c0455887631a3606b40958093326a00ac6768d9f1c8264cc72f412b807a014c7288e55217a397a05bc0950042049c382836104260c9c463994b005a04e426d8a070d061f5c05b8412810f02541938ab1024e008423f802d0272024c68d80533319007e04a8021024e1c141b0803b22fe0d6c1858213064e021c00f847f329600b409c84db0126346c3eb80531e3a02de41684231239021e04a8021024e1c1401d917f06b60c2c193988d080a419446382f902d9007e01081270076007c5bc89cd068a2d0a00fc26d012a0ae400f846f085e092cdf5878d05a500ee5ca80871a4e02dc04a8ab1024e01b401d8579039611bc923812b015611a20e5c0b70c96021c95b8389012a2ac40938579038e491c1b741c7838e111c5ea41c7868a0cec60c40b7804228e201dc1c70076008405b403b807600844e6403b838e00840868127012a0c9c558806d00423594c468dab022e3a143ce828706ce0c3401d41c7804207fa09cc139329506ae38282cf1bc5003604b800d056106a601a82fb156205040368d53077204720d3c22105b5052e827925f1b1635b46b88d871aa6363434a876d029506363438feb0575062686a8ee6830b212417041758662043a0b9cd2d166e3bec66e407f8e1201fa04ac3d90129059e01993b0812b1c1404a836102ce10e4085c82b105a4a8c0859c1c82cf10e41b0854d064e20b40b3802d25d5059e04a91c7080902e60108173144a02e40b34171814a025c103806120ed02f605e8eaa812b0f441b0844106c214c41ec8171362e02520b8c18506c20f6422d817502e2081a0bac705030a70741b083d9038e05d20c2c70507b20154270840483070d84382882b2112707483282a9055a0d6c8c9417589e64614343867f063210c4d9d417188620f4427c844107ce104410087fb06b105b619380f1096105ae2bc854d02b7348c67f8585147101de016815b04420b84238852f00d2346c11a816b02da07ec7598035002e01da0b6c035044211c400b82e11a3601a429780bf102e3acc03bc0771a4505ae01a81691d6501de11083df09da0f3401a8025139a28444dd8647109a1174ad190e7141227acb5a8a1100ee27720b4c48f155d056e01a820d05c1052e35c86e7218e012a070dc0901c2105a0a3c1a7194a06ac5ce4141811a10aa09dc2370472125c6dc412d8926062411c408d956206b4046411b9b72120207fc16d071e05c40b540f98152) (q (ReplayFast.packedGroup 6 0xe401e803f0066067482783d1031a01049ff872d04ea032c14e96af001203642f9813b021237a46fd85c9061603d44f640418006006c0ca84390846008440b842f003e16ac40e8039007e00cc1108575327a032a019c003003e16ac11083d1353215842b185530942081412e960b069e043c02080610065012e5578a4d1d850106001810f35320f44279867f09ba0024a6281d900673b0c01982b6807f000c00f85ab04420f4401f85f30082012c2a986208097006c06540418006006c21c8021085e007c2d58817103a00e401e8041033a0a74d4c8297327a36942e48bec807f000c00d8439004210bc00f85ab102e207401c803d008206741e8803f2009010600f9a6103764604065403f8006007c2d5843901ca6a64c9e953e807b000c21c801f0b560f4400d80a9007a015c065403d8006008400f85ab087210bc40b881d0072006c001817d003e16ac1e880a9019500e611083d10b72139c0c983c51f9a4f6201ac003011a28da019c3d10c06139c0688256803710e4410801b10420b84010c13f010d006e21188191a365fa4235800305421c14bf4835d0036069c2d5401b8a4a0a340528221030d0066044807d0025000e00c800304c200f418080330036020c01a80a1004201cc089808f029e358c6b58d671a8635840bb804f009a35648dd8d4e803300cc01a8019011e01fc01c40038dc2000c0c7803980420ac2001c0330036008400c80031ac6615c01f4019804201cc1fd80c4800700cc81a86e1007a000c01a802100e60cbc02e80fb0096144c01c80190081012e019903500e600f4197839b1d8e085c35a82610f06006c0018035007e35646af869307ba255c3ae80190096353a01fc03d006640d4039832f042e000c01a813303be062a01ec035011e006c0018035004201cc089814f1ab6358c01f805d007a35840bb8d6b142a0ac201fc083004201cc0a792f302a100e60108073039d00ce01a80030066023c00c403380420b842389229102e00e200dc033007e006c039802100ce05440a7809d000600d4158809700ba2d3c020d7dd074100fe0338003006601cc0108151006a0ac404b94df206a1aa40f64033803602840108ab105c220840f5401b80ce000c00cc0730042053c0a8993905c200641fe836b169e054a00cc02104ee0b84039814f02a20164c9c803527622d3c04d836a80070084039818f029e05446b28003007e010471c8e79327201ec1b5400380420984096818f1aca3b040018ea1006601cc0a8814f013a020c01a80a10226006c73586b103da0444c9c93f903ba386418083cb003209ac03782631cf104460c781971c720084130812d031e359476080031d4200cc35881ed0efe02845588073004205440a7809d010607ac13f817b0766017419c91e304be0444b588146825b008475940838322008418a803505c22124096808302e60f640f7833100e605d41a082691d1505d60108315006a13341ec82451d8505ce0508ab1006a0f642668331070e07d4664875b1645059e657840d02e504b60108035062a0f640ba4083806a0084d66812d276a020c0b3419180421022027c6c9009e09320c7c08f0069062e1ec8f7482f70a6415840c79c7e3a6c0f48e1c8133026425380c70956363a063d7e907a2133c14682212109009e0428ab08017002c0138324811b30141a28cdc807300d40478709004201cc04b80390561011e023840505420a7c20c4047956200d40af8405051e0a6c1508d1b008e132420080c7102a20440468f591dbe3d147b38ef31f2a008cca040c78796100472a8e511c9e390472288110046455c3af8e62808f00d468d8405051e0a6c150829f03ba031c72a8e511c96390472283ab0752008c34e8e5d008e230c831824724564fdc7308d9f058e1594b774047806a495c023830132e5031e01a8d1b13e605ec7338ef91e0a3bf4771869d081e008c06340a98ac611a420b846d09060c5a01bcd1b080a062cd308ab1015200b401b8ced04ad062e01a8d1b080a10f426a8561156202a601a8ebf1d923b0405487771726024c0d680531c7105ee0d681af16d2051c1a58c7482ab0db416d413f8442116a096c35d0259047e08f82668087010c7e54079844201e2090c22108e1042e904848912c60a2425140f18e76038c0d880f11b41041e1c783cb0bce5a441f18fc7174d028621c81b881372074294408bae160156048805480ef11741bd95f5174d015603b84e100aa471a03bc08b012a01dc2d5809b1a3602840838815017d041e045809500ee16ac04d8d1b017e10e410180a10116025403b85ab01360a0413784050aa61884241934880ef02840f28107102a01dc248410787c2036a07bc35d30d9028604880a104420b6c1b68d271d92037e04280c1812a05ec69140a185c2028407b4085810a122a051c15b04420aba042c0c10122042c05180850182471c202810b08661ab4034882c8147042c21980df01461ff42a540a3810a03040858107238e101421680c1005a13742a98121014610b41ab80c1011610b409f81f31bd1028e110835d090212342428621014612bc0e840df8216041c11080c10116021406f842d086613fc09f806923660b6c87281550c3637e43e2836500a607dcb9c8535237e45e20aac451089a11da09fc3570219042e216829f0181041e060808b01ef02542d540df8182) (ReplayFast.packedGroup 6 0x87402081e104ae003440e84c100b10106001803700b611342248615043a702400e818300220e541e8835d238e45dc1fd85172c460b8419a837736a900de00e801107a25fac00fc4f70d0e6f2200ec0030306004455883d11a360d741b6801f006e5facb7284f723c640dc27881090cfe1a1437a882910466214203884904de006c8a686071d863acc75f876f146e047419b99e3003900de0088ab107a2185430d805b043a112c01b825702c6471c8bb98570a2e015c06b9b61003620a201bc01107a20d7401b401f80222ac41e8835d033a007c01bc1dd2112678c92f401f8006060c1ca83d106ba095c89491c722ee0fecc2b85170036172414e8043063a0cbc6fd8c3c802300dc1e8801104de007a008c03707a2346c008818105c100460018041006e2ac41e88d1b06da012c1ec82e1017e3acc7628817102a056c8948e951d7e148c8a184cb002206740cf8faf02b2097c735839718ce1dbc76184c32dce47aa008c00300960b841e88d1b006e02fc40a82b100820f6440b8ab12252450c759815b00fa3b1475f86910a7a0d741b694e12bee004486281592426037426890d905e63b0cb73876f02f2071c1bb80ba809700dc1e88d1b05c202fc40a80bc808300dc1e88d1b0082000c30d8183017e3acc170880f102a056cb0c80bc808309bc1e88037003f3b2400f803f86ba0db40a08e38806f0f441ae81dd007e00dc0208423000609bc1ae818315620f441b686150c363b24024823d23461f6c8f9882d05f6146c252404980060f441ae861b0a6a078428e815e808300dc170804910360ac402080bc8093000c0c183d106ba186c29491a31d66056cb0c804d1ac900de1ae803f07a233b4558804f216a00dc170804104a60782020c00306ba0f440ee83cb07721c247558eb31bd23afc0378049050e3a1201bc03f07a20d7467690b503ba2ac402583d106ba33b40ee804f006e09bc1e5852108463aac41583f91d4239e475f80f3223d00fe020804f00ba0194191803e80cb010402783d106ba1c24676852300e60194be640738082013c1e8835d0e1207741e599e307f23aac037ce792ed20bb2032c00307a20d7402e91a32956010402787090a46132c0ee842307b233b41b68615224203ac02d99570fbe027c1c2901118ce0ddc18e405d8082013c1e8835d03ba33b402e914b006f09bc19180372f9a208c1f8882c80bb0104c53804e80b3000c1e8835d0f75013e00183d106ba33b40af81b72f2a00aa020c00307a20d74020815f15620db40c1804f04de3b240328d64809f000c1ae83d10082057c6b28eb3009b0f0c755404186ba0f4430d8041234658b401f404186ba0f440ee8ab10082012e21181e08083000c1ec82d702b60f441ae81dd08463acc137870904fa551a01fc00307a20d7430a8ced23460b2c01ec01101c100e600683d10bee5fa441540378a364212010c3d900ea05140069085362e20b200ecc97020e319a00dc003001a0f640ad8eb2801b00742a6801d05c2000c00d800d003a0ac421c80211a361244016809300a6606c14e8407102e047c16640218006006c006801d056210e4248802d0126014c1d1816e803b003400d802b0006006c006801d0872008401e802d0126014c1f38d1b003e02fc40b8036804312fc001981b005a101200ec0030042007421c949a806701a4242402580060432010c01d0006008400f829d051637ec2d5801f04420092010c457086a000c00f800d0036007414b829d084600cc01c803d118e00fc2b180211b4a275c5d88f170eee3c6201fc00303ca00b4424813909b61ab44118155123900f6006801b080900e61e7822101f100ce00e800d003600cc1e782210502652c1a840338036003400e8423085e0a7421f8033080a000c0f2801f005a231c0498e3300a6307c6338c13188a106c22c963716a900ce00f8025887e043a010c56128ed0076006801b0055003600d80210066000c0128021086a10bc21c800d32ca007c00d9a99007a158c00e925f238613c4951803905f62ac4036814b052234fa01cc01f1d9209bc05482ef04ae012a012c003007e10e401c9a99086a003400f8021003600748e192a314fa0a44558802505f500fe001843900726a642178021001a00f492f84f11d9209bc05482ef01c900f600180cf001900e6010801b0067471c065402580da052a006c4390006006c01980970042003401291c332ca00f42b5818302d200e201ec03d06c21eba01ec003155e05a48814039ac962692012c01b0066025c006803d0d52008492f84ef238613c4342800f000e4bec68d803f0082212440e8025310a10bc0cc402580060884276801b23063c4c2d980250072050c1d884231b161dbc64b4041801a008400d8033012e00fc951822109da0264146882306ba47240938291086a06a201fc02109de1a1c95191c3003600cc04b83610f6a208c14891c9024d00f6010801b007a0d848e187ae807b000c01080330036470c761849d094a28da006c01b001a00ce8e380218006006c21c8021006600f414e9a9900ae000cad8852d05c2000cad883610102075a01ec021003600340108120807304f46c34033848600860018423085e10e40ca801b003e16ac0108817103a00e401f8033007a15549ca80610196000c14e82f72d5d00f6001801b032a10e42118021102e10bc00f85ab103a))) (q (q (ReplayFast.packedGroup 6 0x13624f8166809703fc558404584da4482021c2f12e3900fe13681fc8073060c08d400588460012005c37d001500de0c18d22806702140224021886a0082013c3091c7d00860008069088201a4b39802101d21204011c00303e5008600080030066152c01c804b00d2008429383d9004e008c27c8085007e12340ea84bb2a260d8c01b80b8807f000c89d8f812be2043c7049b95026209440588d98807300e40348021004e012c1f681b48073000c00080690042149c27c80392592038a01cc00100060084013804b0066152c03480c7095a1f041ec802309f200e4b5f965506c6558c0868e212ec200fc0218117147100e6000802700d212b4010852707b200e2025c001000601a4019854b105a00842938027004613e404281c1033a5934d3384ad077a6d9487a9587055207241b180892bee5ebcb8c8001038212b4034852707b213e40258d1b009a000400184ad00d213e451c92f901de0c24078404d800602bc6cc404b8002000c29383d902b659440f980371b2d010e6ee8dd903d237f2019c709004300cc000806909f2134c0104033800600cc2d5848a8067000403c4023810a2ac4000806900461ffc2a5902105c600cc03480230ffe152c14f828f016d00ce000808500d213e4011810b0579008e0008003004e00cc0118069008611e4264841906ae043c086804983e638241bc8ddc808701a4024812300850126000800300d213e4b7f80e2808701a4b7f80010066008c0138069007313e401c403f9b3a089c6e8876d1ba900e668d873b006e374c03181ad1b3d00de00180ae806700040018027091201a427c8085090200cc28f81d5096e0acc1828467073a02bc05c4023804e00dc0f08003000200e4034803f0a4e0f6404283b90992019c29096ff2042010caa383f900460cdc000800300d213e404283b900061cec0878cff03e638247039b95107e06cce11837280730004034803f0a4e149401c805320421c24aa390371ef500e600080690a4a00fc29383d9010a33b437f803900c23dd427b403f800600fa01cc003000201a427c8085057e33b401c84df0a8633fa01fc08502be00fa021c35704d6052201fc027006e078201cc48900d21c04416854b0d5a0fd40669c1c806f00040428ced00d213e411e82952169008eb7f92092ce9007e220800187a2346c0c18000802f000c51c4001800628e4001801704de0f440008027010a0d74011806d001a00e46b284bb02be011c14f9129003e176441640238006005c1378001004e0d74191802309760cdc0648037007e07ac67f836303920404e118128807f000401380850382012201bc0030002005c13780230976032419183d1004e02141ae801f03ba070415f92a921ca33fc2339c230171007e000801704de12ec0648027010a44a40ce90e5003d008e21a8000803f0d74000808507a2077401383091c71005e24580008023060c692400180020d745ca4001800600dc011836d003e0e241e88001002e025468d835d00224be4a528fc3120600fc59192a5048a30dc03b403f8002037c0114011800600dc0118001012a0db400f810f06ba043401f884d243e004201fc003006e008c00f83d10002005c1ae863f2b023064574845d03e63f2201bc00300460db400f8001012a284451b9b95109a0104ade402386da349a00fc36d1a4e000c1e88001002e025468d8023142228dc42695a3006e240c0ae801f15b65ad44db401f800600dc48180231422000404a8a37109a121c31f9865080e00fca2d8993116a007c115403f8006008c5088001012a28dc426803712060dec19b9865080e0f4468d95a30fc200fc45a899326a22724504403f8002121c31f8042806f0004243863f0095008e24380010c7e008c01b8ccb007e01347f7403f800600dc665834b00460f4468d95a3090e000400b863f15fe00fc026c90300973f0c021c22b00830694045403f80060f4400b977d0a8a11640a68af2806f000404a8d2280470304000401f834a007602a8206803713041394011848a37ba000c3d106ba007c83680110002007400f8023003609bc764801f001a0f641e8803e803700349fd801a804700341e886150c36615c28b80410bb5007e00e800100220e5455883d106ba187430a861b0046471cc2b851707b26d848d685db0bba47cc34291a30802007c20a81bf23fa58a417582a4803f000c1e8835d003d008e0088ab107a20d7409b825a803b00040088ab107a2185430d86cf22ee5fa428884f70bb6018440f825a8003004400e800100460074000803700222ac41e8804303c20e44b2684f7206e1bd44144043885e007201bc01115620f441ae80eb02fe5b1c011842f04b5008e1e891c722ee615c28b9b6137cd0006001801d030600441ca8ab107a20d7400080eb02fe0ed4b63825b238e45dcc2b851700ae6d84a708401003f056c0d58e368003000c00e818300220e5455883d106ba000467681dd00c25b1c844925f27d642d4ca684f703c2112434286f530ae145cab482c10526588421481d68003000412b83b504b500061c7839507a2471c8bb98570a2e6d848d682e11d8e1ad440e8ebf22523a541de8e6b0d2a56244ac895720c61d7412480010046062200ec01115620f4400e8037033a007c12b9129238e145c020c81d05c1007e00e801107a2018400f4037803a2ac430a80373812) (ReplayFast.packedGroup 6 0x5c0168017003a00ac3848013383900b600e80910055005e2648e39002e0024558401780561c2400980553839004e00288490056000408286ad2a490026184802680030014424801f00561c240058013383a00b4286849b002e137c00480008027004c016402f804e179c0028ddd1c0a38243b68018805b00940118de8802700ac04880128057002c04381850009002e00288490442002a014c00501ce00da013c0370042001468d8195026900760ca84c903b900660c181468007000c0b54017830645c2009c0030a0500060018001298900460c19160801b060c00183768017000416d4005802e0004006826d00660abc00e808715620014009851704b600040018183002e00cc00e8ab1000a09b415780870a2e095c005801105b6205c00c84eb200a1704028873b085e0584b8d802f0072045200cc1ab1c71004e000800d000a09b416d8013102e4f7c06d4013802e0034005803315620044010801316f22db42068e94802700340028e39002e002c01999c2801700040c18003002e0014019801d156209b41578087002210fc0058031021a043c00991750091004e000801704da0abc00e808700662ac400280128017002c009c5170846096a005c1830e7645d468d80bf0fc23b0407681ad00c500160008003002e060c13682af003a021c00880330042004c28b8053001600140ab91a300a2006418180390e76099401340058006005c0c18011003a004c005803300420fbc02d8417007e112c02780050072009e1bb89e11d11002e00b800300a600cc005826d2b66412c01e4013830600740568001002e004c019801d04da0abc043801108de0f6c1f7815700a2017c013870905520b94b3f40278002055c16d8821102e707401384c5085e41ca013c00103ba4fac1f583e92fd6174c053401380c2004c1f7815700a1004e00b800100c209b4157801d010e143c00882db0066004c40e80270052441c02784168053005c0008003006609b425a85f333d20112013c0170066108c8a040138002005c0018183003a1cec030908904da0abc043851500662ac4008843f004207844148157255e441c27485f30c42416402e8013001200bca6b8d3f022a112c1bb81b32a86018a009c0170002000c13682af0066004c84a82c32ca6011200ec0170002004413682af006613940548ab1003a009c0659235036d009e00b80030066002c85d401d8002005c001818300da09b415782db0066359400596af0232011a008c01700662ac40108ccb002201ac010804119fe000c0c18017003a00e439d803706963a245f9837702ba02cc7fd84be803b0f6c06a85330156030c01b8017069632647cf840d1206225c7df80e9251e580468d4011802e0004001826d055e00cc25e80a9005100360108065001a33340208010801b0194013800d00820074593843f062a0bc40ca84c90a1a454c18891df04423a3c8aa8087003652fa00ec01703060d2c59b801180ee10fa006c0170002060c03280270042117400684e5003a0794008834b039a33f4aa788a5120a55bc015986d124200b401a82dd195d00b600182f100865a946d9402b8006140c03a40118002000c0f2800d09ca010401580110a0601cc68740118022005a015c001002e00342728041005500760008017004e019400684e500822ac407e801d00573a3c178802b097e03a47d28d0e8057060c087807304a23a2a00ec001002e03f4272801d0872006c33282f102ca01cc0378c2e803b000400b80fd09ca004625f80e9063e3e942838d0e801b1174020800d009a0044558802b00ee00040018183002e3a14033800d00b200ec00e843b0082008421f82af010e0a7c202845f0ac6154c05a91b706ee43ecae484a901d221fa015c00100b200ec03c8209005606dc11080d3055d004600b804d008207940368eb3010e0884016843f1aca000400b806d03ca0044034986d097e03a416f812f081a103c44988a52ba201eca798c6a80f7000400181bd194501a6000800303ca1174a4d823b046e11cc24981bd09522414452888a809b005c00080030306010401080fd06962ac47598087044210fc03d803500ea0b74c368caf037a11d402640658006060c032900900d101ee252801680cb2c94013802100ca332a016c00104420b6c2728815005a6a9cbdd402d8006000411082af09ca00ac2028553005a1884c0d812b0bea08da03cc0011562021c02c84b3030e05c2032c0170002060c22e95f5121222544818fbf08f65554417804119fe13940068079156201b409780e9047612fc2498c39021e3264134806480f310ec02c9207193101962068e988083060c00180010af2028a013cb2500ca009c5ca8041002e0084b218fc3120600dc7f78cca80d300846654065804e349c21f831505e208840324027806e2ac4000807909ca009c5928b95004201a46658001002e3fbc22e8903120a51b445285b92b9e345203cc027164a005c0108b95199605b467f848706961baa013cab1004e349a034c0691a35009e17881950992346c0ee80268077000401d40779d920a047594075b832005a039dc17002e555459c406f9a1e2c740c18cfd004232fc00b845d04320b62034c017000601b411281ad1aca057c71c40658036021a02ec1830e2e1d6201dd96524be08da014c029019600ec0db405983860072027c0030f75)) (q (ReplayFast.packedGroup 3 0x1c28380270bce0004004839b002e12540158709099254945588023005d001e00080270bce002481b8057000e003c00b903500561c2400288490016041400895250025004640980148017002400086d9004e179c24a80110007008c00080270bce002481b80570736005c81a849500561c24264800b000600147018ddd1c0a37cc6a58e070a1e1ddc6ff801900e100260008017004e179c24a802b09920014424901f024a009455880230012377200bc0270bce00144248333211213d2009c01f098e066c1b44001800a212401580010026006c28281050992009c2f3801f097e03dc0819a291f9e55640258e188027) (ReplayFast.packedGroup 1 0x401080291995000601587090042009c2f38001092a40d4004903700ae001c283800510260aac154800d05ce000a002c0051092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43513 : (runProg 6 (evenMask 217) (s43513,get4 s43513 0) p43513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h44 h62 h80 h84 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4641 u39 39) u62 62) u103 103) u126 126)
  have u81 := (R (R (R (R Z4642 u39 39) u62 62) u103 103) u126 126)
  have u33 := (R (R (R (R Z4643 u39 39) u62 62) u103 103) u126 126)
  have u97 := (R (R (R (R Z4644 u39 39) u62 62) u103 103) u126 126)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u61 := (R (R (R (R Z6323 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have good : Claims4 f s43513 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3037,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z613 u80 80) u108 108),(R (R Z4836 u62 62) u126 126),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1410,(R (R Z5501 u62 62) u126 126),Z1410,Z1410⟩,⟨(R Z2237 u108 108),(R (R Z7138 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨(R u84 Z179 84),Z3339,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1018 84),Z4978,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u29 Z1566 29),(R (R Z5661 u62 62) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2507 113),(R (R Z7425 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z334,Z3613,Z334,Z334⟩,⟨Z1148,(R (R Z5136 u62 62) u126 126),Z1148,Z1148⟩,⟨Z1824,(R (R Z5795 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7651,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z492,Z3861,Z492,Z492⟩,⟨(R u93 Z1281 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2044,(R (R Z6841 u44 44) u108 108),Z2044,Z2044⟩,⟨Z2858,Z7808,Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3096 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z721 u77 77) u80 80),(R (R Z4866 u62 62) u126 126),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u84 Z1447 84),(R (R Z5540 u62 62) u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7231 u44 44) u108 108),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩⟩,⟨⟨(R u65 Z227 65),Z3437,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1035 84),(R (R Z5019 u62 62) u126 126),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1624,(R (R Z5691 u62 62) u126 126),Z1624,Z1624⟩,⟨(R u113 Z2550 113),(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z365,Z3670,Z365,Z365⟩,⟨Z1186,(R (R Z5166 u39 39) u103 103),Z1186,Z1186⟩,⟨Z1863,(R (R (R (R Z5830 u39 39) u62 62) u103 103) u126 126),Z1863,Z1863⟩,⟨Z2750,Z7673,Z2750,Z2750⟩⟩,⟨⟨Z510,Z4740,Z510,Z510⟩,⟨Z1330,Z5302,Z1330,Z1330⟩,⟨Z2074,Z6927,Z2074,Z2074⟩,Z2879⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3259 u125 125),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z900,Z4888,Z900,Z900⟩,⟨(R u29 Z1473 29),(R (R Z5575 u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),(R (R Z7313 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z277,Z3498,Z277,Z277⟩,⟨(R u93 Z1083 93),(R (R Z5056 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1729,Z5724,Z1729,Z1729⟩,⟨(R u49 Z2587 49),(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z392,Z3758,Z392,Z392⟩,⟨Z1210,Z5213,Z1210,Z1210⟩,⟨Z1931,Z6719,Z1931,Z1931⟩,⟨Z2792,Z7708,Z2792,Z2792⟩⟩,⟨⟨Z544,Z4767,Z544,Z544⟩,⟨Z1355,(R (R Z5441 u62 62) u126 126),Z1355,Z1355⟩,⟨(R u109 Z2122 109),Z6988,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u124 Z3308 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z936,Z4926,Z936,Z936⟩,⟨(R u29 Z1506 29),(R (R Z5623 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2459 u16 16),(R (R Z7378 u44 44) u108 108),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z296,Z3547,Z296,Z296⟩,⟨Z1124,(R (R Z5100 u62 62) u126 126),Z1124,Z1124⟩,⟨Z1765,(R (R Z5753 u39 39) u103 103),Z1765,Z1765⟩,⟨Z2628,Z7567,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z452 65),Z3800,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1237,(R (R Z5239 u39 39) u103 103),Z1237,Z1237⟩,⟨Z1962,(R (R Z6784 u16 16) u80 80),Z1962,Z1962⟩,⟨(R Z2839 u103 103),(R (R Z7776 u44 44) u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z563,Z4809,Z563,Z563⟩,⟨Z1383,Z5463,Z1383,Z1383⟩,⟨(R Z2186 u108 108),(R (R Z7070 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z2999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3043,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z617 u80 80) u108 108),(R (R Z4841 u39 39) u103 103),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1414,(R (R Z5519 u62 62) u126 126),Z1414,Z1414⟩,⟨(R u45 Z2297 45),(R (R Z7154 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3357,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1022 84),Z4993,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u93 Z1580 93),(R (R Z5670 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),(R (R Z7429 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3617,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1158,Z5142,Z1158,Z1158⟩,⟨Z1831,Z5806,Z1831,Z1831⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7656,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z498,Z3880,Z498,Z498⟩,⟨(R u93 Z1293 93),Z5281,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2048,(R (R Z6864 u44 44) u108 108),Z2048,Z2048⟩,⟨Z2865,(R (R Z7819 u44 44) u108 108),Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 (R Z3102 u108 108) 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z746 u13 13) u16 16),Z4871,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1451,Z5553,Z1451,Z1451⟩,⟨(R u45 Z2333 45),(R (R Z7265 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z244 u77 77),Z3455,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u84 Z1039 84),(R (R Z5027 u62 62) u126 126),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1630 u16 16),Z5697,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2554 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3689,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1193,Z5172,Z1193,Z1193⟩,⟨(R Z1869 u108 108),(R (R Z5841 u62 62) u126 126),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2763,Z7684,Z2763,Z2763⟩⟩,⟨⟨Z517,Z4747,Z517,Z517⟩,⟨Z1341,(R (R Z5312 u62 62) u126 126),Z1341,Z1341⟩,⟨(R Z2078 u103 103),(R (R Z6938 u16 16) u80 80),(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z2883⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3264,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z4903 u62 62) u126 126),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u93 Z1484 93),(R (R Z5590 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),Z7335,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z284,Z3506,Z284,Z284⟩,⟨Z1096,(R (R Z5065 u39 39) u103 103),Z1096,Z1096⟩,⟨Z1749,(R (R Z5728 u39 39) u103 103),Z1749,Z1749⟩,⟨(R u49 Z2591 49),(R (R (R (R Z7473 u16 16) u44 44) u80 80) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3762,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1217,(R (R Z5220 u62 62) u126 126),Z1217,Z1217⟩,⟨Z1943,Z6740,Z1943,Z1943⟩,⟨(R Z2810 u39 39),Z7719,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z548,Z4773,Z548,Z548⟩,⟨Z1359,(R (R Z5446 u39 39) u103 103),Z1359,Z1359⟩,⟨Z2156,Z7004,Z2156,Z2156⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨Z146,Z3317,Z146,Z146⟩,⟨(R Z962 u17 17),Z4933,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1529 93),(R (R (R (R Z5630 u39 39) u62 62) u103 103) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2475,(R (R Z7403 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z300,Z3572,Z300,Z300⟩,⟨Z1135,(R (R Z5107 u39 39) u103 103),Z1135,Z1135⟩,⟨Z1799,(R (R Z5761 u39 39) u103 103),Z1799,Z1799⟩,⟨(R Z2651 u20 20),Z7599,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z466,Z3822,Z466,Z466⟩,⟨Z1241,Z5247,Z1241,Z1241⟩,⟨Z1968,(R (R Z6788 u16 16) u80 80),Z1968,Z1968⟩,⟨Z2843,Z7782,Z2843,Z2843⟩⟩,⟨⟨Z568,Z4815,Z568,Z568⟩,⟨Z1389,(R (R Z5479 u62 62) u126 126),Z1389,Z1389⟩,⟨Z2205,(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),Z2205,Z2205⟩,Z3018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 Z3080 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z694 u13 13) u16 16),(R (R Z4851 u39 39) u103 103),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5526,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2306 45),(R (R Z7188 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u84 Z187 84),Z3390,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1026 84),(R (R Z5000 u62 62) u126 126),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u93 Z1590 93),Z5679,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3633,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1170,(R (R Z5149 u39 39) u103 103),Z1170,Z1170⟩,⟨Z1847,(R (R Z5817 u39 39) u103 103),Z1847,Z1847⟩,⟨(R u113 Z2708 113),Z7662,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z502,Z3884,Z502,Z502⟩,⟨Z1309,(R (R Z5286 u39 39) u103 103),Z1309,Z1309⟩,⟨Z2056,Z6875,Z2056,Z2056⟩,⟨Z2869,(R (R Z7826 u44 44) u108 108),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3232 u61 61),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z767,(R (R Z4876 u39 39) u103 103),Z767,Z767⟩,⟨(R u124 Z1455 124),(R (R Z5559 u39 39) u103 103),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2356 109),(R (R Z7295 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z262,Z3463,Z262,Z262⟩,⟨(R u29 Z1044 29),(R (R (R (R Z5034 u39 39) u62 62) u103 103) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1650,(R (R Z5707 u62 62) u126 126),Z1650,Z1650⟩,⟨(R u113 Z2558 113),(R (R Z7460 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3710,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1198,(R (R Z5181 u62 62) u126 126),Z1198,Z1198⟩,⟨(R u45 Z1880 45),(R (R Z5858 u62 62) u126 126),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2773,Z7697,Z2773,Z2773⟩⟩,⟨⟨Z524,Z4753,Z524,Z524⟩,⟨Z1345,Z5427,Z1345,Z1345⟩,⟨Z2082,(R (R Z6942 u16 16) u80 80),Z2082,Z2082⟩,Z2888⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3284,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z923 84),Z4910,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1490 93),Z5602,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),(R (R Z7355 u44 44) u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z288,Z3528,Z288,Z288⟩,⟨Z1108,Z5088,Z1108,Z1108⟩,⟨Z1753,Z5737,Z1753,Z1753⟩,⟨(R u113 Z2605 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3767,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1229,(R (R Z5227 u39 39) u103 103),Z1229,Z1229⟩,⟨Z1950,Z6767,Z1950,Z1950⟩,⟨Z2820,(R (R Z7748 u44 44) u108 108),Z2820,Z2820⟩⟩,⟨⟨Z555,Z4780,Z555,Z555⟩,⟨Z1364,Z5453,Z1364,Z1364⟩,⟨Z2170,(R (R Z7016 u44 44) u108 108),Z2170,Z2170⟩,Z2966⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3321,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z970 84),Z4955,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1552 u126 126),Z5642,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R Z2485 u80 80),(R (R Z7407 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z314,Z3579,Z314,Z314⟩,⟨Z1140,Z5118,Z1140,Z1140⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z5767 u39 39) u103 103),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u124 Z2659 124),(R (R Z7614 u44 44) u108 108),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z475,Z3826,Z475,Z475⟩,⟨(R u84 Z1245 84),Z5254,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1973,(R (R Z6811 u44 44) u108 108),Z1973,Z1973⟩,⟨Z2847,(R (R Z7797 u44 44) u108 108),Z2847,Z2847⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4824 u62 62) u126 126),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1396,(R (R Z5484 u39 39) u103 103),Z1396,Z1396⟩,⟨Z2229,(R (R Z7081 u16 16) u80 80),Z2229,Z2229⟩,(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u124 Z3087 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z717,Z4858,Z717,Z717⟩,⟨(R u124 Z1443 124),(R (R Z5534 u39 39) u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2315 109),(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3399,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u84 Z1030 84),(R (R Z5010 u62 62) u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u93 Z1594 93),(R (R (R (R Z5685 u39 39) u62 62) u103 103) u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2529 49),(R (R Z7440 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z357,Z3647,Z357,Z357⟩,⟨Z1175,Z5158,Z1175,Z1175⟩,⟨Z1854,(R (R Z5824 u39 39) u103 103),Z1854,Z1854⟩,⟨(R u113 Z2720 113),(R (R Z7668 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z506,Z4734,Z506,Z506⟩,⟨Z1326,Z5294,Z1326,Z1326⟩,⟨Z2070,(R (R Z6894 u44 44) u108 108),Z2070,Z2070⟩,⟨Z2873,Z7836,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3242,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z773 u77 77) u80 80),(R (R (R (R Z4881 u39 39) u62 62) u103 103) u126 126),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R (R (R Z5564 u39 39) u62 62) u103 103) u126 126),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2362 109),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z267,Z3488,Z267,Z267⟩,⟨(R u93 Z1070 93),(R (R Z5045 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1656 u80 80),(R (R Z5717 u39 39) u103 103),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2577 49),(R (R Z7464 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z385,Z3724,Z385,Z385⟩,⟨Z1203,(R (R Z5192 u62 62) u126 126),Z1203,Z1203⟩,⟨(R u109 Z1917 109),(R (R Z5868 u62 62) u126 126),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2782 u126 126),Z7701,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z539,Z4757,Z539,Z539⟩,⟨Z1351,Z5434,Z1351,Z1351⟩,⟨(R u109 Z2110 109),Z6974,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2892⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3298,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z927,Z4915,Z927,Z927⟩,⟨(R u29 Z1501 29),(R (R Z5615 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,Z7365,Z2435,Z2435⟩⟩,⟨⟨Z292,Z3538,Z292,Z292⟩,⟨Z1117,Z5093,Z1117,Z1117⟩,⟨(R Z1760 u97 97),(R (R Z5745 u62 62) u126 126),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2615 113),Z7503,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3794,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1233 84),Z5234,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1956,(R (R Z6780 u16 16) u80 80),Z1956,Z1956⟩,⟨(R Z2834 u103 103),(R (R Z7753 u44 44) u108 108),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z559,Z4800,Z559,Z559⟩,⟨Z1376,Z5458,Z1376,Z1376⟩,⟨Z2182,(R (R Z7046 u44 44) u108 108),Z2182,Z2182⟩,(R u124 Z2987 124)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3330,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z980,Z4962,Z980,Z980⟩,⟨(R u29 Z1556 29),Z5654,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2491 49),(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z328,Z3591,Z328,Z328⟩,⟨Z1144,Z5126,Z1144,Z1144⟩,⟨Z1818,(R (R Z5789 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u124 Z2665 124),(R (R Z7636 u44 44) u108 108),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z486,Z3850,Z486,Z486⟩,⟨Z1254,(R (R Z5260 u39 39) u103 103),Z1254,Z1254⟩,⟨Z2030,Z6825,Z2030,Z2030⟩,⟨Z2852,(R (R Z7802 u44 44) u108 108),Z2852,Z2852⟩⟩,⟨⟨Z594,Z4829,Z594,Z594⟩,⟨Z1406,Z5490,Z1406,Z1406⟩,⟨Z2233,Z7110,Z2233,Z2233⟩,(R u124 Z3032 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3038,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z614 u80 80) u108 108),Z4837,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1411,(R (R Z5504 u62 62) u126 126),Z1411,Z1411⟩,⟨(R Z2238 u108 108),(R (R Z7145 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨Z180,Z3341,Z180,Z180⟩,⟨(R u84 Z1019 84),(R (R Z4983 u39 39) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u29 Z1567 29),Z5662,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),(R (R Z7426 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z340,Z3614,Z340,Z340⟩,⟨Z1152,Z5137,Z1152,Z1152⟩,⟨Z1825,Z5796,Z1825,Z1825⟩,⟨(R u124 Z2671 124),Z7652,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z495,Z3866,Z495,Z495⟩,⟨(R u93 Z1286 93),Z5272,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2045,(R (R Z6849 u44 44) u108 108),Z2045,Z2045⟩,⟨Z2859,Z7811,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 (R Z3099 u108 108) 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z722 u77 77),Z4867,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5541,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2329,Z7240,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z232 65),Z3451,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1036 84),(R (R Z5021 u39 39) u103 103),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1627 u16 16),Z5692,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2551 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z366,Z3672,Z366,Z366⟩,⟨Z1190,(R (R Z5168 u39 39) u103 103),Z1190,Z1190⟩,⟨(R Z1865 u108 108),(R (R (R (R Z5833 u39 39) u62 62) u103 103) u126 126),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2758 u62 62),Z7674,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z511,Z4742,Z511,Z511⟩,⟨Z1332,(R (R Z5305 u62 62) u126 126),Z1332,Z1332⟩,⟨Z2075,(R (R Z6932 u16 16) u80 80),Z2075,Z2075⟩,Z2880⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3260 u125 125),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z901,(R (R Z4896 u62 62) u126 126),Z901,Z901⟩,⟨(R u29 Z1474 29),(R (R Z5582 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2385 45),Z7320,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z281,Z3500,Z281,Z281⟩,⟨(R u93 Z1088 93),Z5058,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1730,(R (R Z5725 u39 39) u103 103),Z1730,Z1730⟩,⟨(R u49 Z2588 49),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z395,Z3759,Z395,Z395⟩,⟨Z1211,(R (R Z5214 u39 39) u103 103),Z1211,Z1211⟩,⟨Z1936,Z6723,Z1936,Z1936⟩,⟨Z2796,(R (R Z7712 u44 44) u108 108),Z2796,Z2796⟩⟩,⟨⟨Z545,Z4769,Z545,Z545⟩,⟨Z1356,Z5442,Z1356,Z1356⟩,⟨(R u109 Z2128 109),Z6991,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u113 Z2927 113)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u124 Z3309 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z957 u17 17) u20 20),Z4928,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u29 Z1508 29),Z5624,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z7380 u44 44) u108 108),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩⟩,⟨⟨Z297,Z3559,Z297,Z297⟩,⟨Z1128,Z5101,Z1128,Z1128⟩,⟨Z1773,Z5757,Z1773,Z1773⟩,⟨Z2634,(R (R Z7571 u44 44) u108 108),Z2634,Z2634⟩⟩,⟨⟨(R Z455 u77 77),Z3811,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u84 Z1238 84),Z5243,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1963,(R (R Z6785 u16 16) u80 80),Z1963,Z1963⟩,⟨Z2840,(R (R Z7777 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨Z564,(R (R Z4811 u62 62) u126 126),Z564,Z564⟩,⟨Z1384,(R (R Z5471 u62 62) u126 126),Z1384,Z1384⟩,⟨Z2187,(R (R Z7072 u16 16) u80 80),Z2187,Z2187⟩,Z3011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3044,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z671,Z4842,Z671,Z671⟩,⟨Z1416,Z5521,Z1416,Z1416⟩,⟨(R u45 Z2298 45),(R (R Z7156 u44 44) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u84 Z184 84),Z3372,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1023 84),(R (R Z4994 u39 39) u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u93 Z1581 93),(R (R Z5672 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7430 u16 16) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3618,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1164,Z5144,Z1164,Z1164⟩,⟨Z1834,(R (R Z5812 u62 62) u126 126),Z1834,Z1834⟩,⟨Z2681,Z7659,Z2681,Z2681⟩⟩,⟨⟨Z499,Z3881,Z499,Z499⟩,⟨(R u93 Z1299 93),(R (R Z5283 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2049,(R (R Z6865 u44 44) u108 108),Z2049,Z2049⟩,⟨Z2866,(R (R Z7821 u44 44) u108 108),Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 (R Z3103 u108 108) 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z747 u13 13) u16 16),Z4872,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u124 Z1452 124),Z5555,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2334 45),Z7267,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z247,Z3456,Z247,Z247⟩,⟨(R u84 Z1040 84),Z5028,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1631 u16 16),(R (R Z5700 u62 62) u126 126),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2555 113),(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3691,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1195,Z5174,Z1195,Z1195⟩,⟨(R Z1870 u108 108),(R (R Z5848 u62 62) u126 126),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2764,Z7689,Z2764,Z2764⟩⟩,⟨⟨Z518,(R (R Z4749 u62 62) u126 126),Z518,Z518⟩,⟨Z1342,Z5419,Z1342,Z1342⟩,⟨(R Z2079 u103 103),(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),(R Z2079 u103 103),(R Z2079 u103 103)⟩,Z2885⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3272,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z920 84),Z4904,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1485 93),(R (R Z5596 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2398 45),(R (R Z7336 u44 44) u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z285,Z3519,Z285,Z285⟩,⟨Z1098,Z5069,Z1098,Z1098⟩,⟨Z1750,(R (R (R (R Z5730 u39 39) u62 62) u103 103) u126 126),Z1750,Z1750⟩,⟨(R u113 Z2602 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z402,Z3763,Z402,Z402⟩,⟨Z1221,Z5221,Z1221,Z1221⟩,⟨Z1946,(R (R Z6741 u44 44) u108 108),Z1946,Z1946⟩,⟨Z2815,Z7723,Z2815,Z2815⟩⟩,⟨⟨Z550,Z4775,Z550,Z550⟩,⟨Z1360,Z5447,Z1360,Z1360⟩,⟨(R Z2157 u44 44),(R (R Z7009 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u113 Z2939 113)⟩⟩,⟨⟨⟨Z152,Z3318,Z152,Z152⟩,⟨(R u84 Z967 84),(R (R Z4935 u62 62) u126 126),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1531 93),(R (R Z5631 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2482 u108 108),(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z302,Z3574,Z302,Z302⟩,⟨Z1137,(R (R Z5113 u62 62) u126 126),Z1137,Z1137⟩,⟨Z1800,(R (R Z5763 u39 39) u103 103),Z1800,Z1800⟩,⟨(R (R Z2652 u20 20) u60 60),Z7600,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z471,Z3823,Z471,Z471⟩,⟨Z1242,Z5248,Z1242,Z1242⟩,⟨Z1969,(R (R Z6789 u16 16) u80 80),Z1969,Z1969⟩,⟨Z2844,Z7783,Z2844,Z2844⟩⟩,⟨⟨Z573,(R (R Z4818 u39 39) u103 103),Z573,Z573⟩,⟨Z1392,Z5480,Z1392,Z1392⟩,⟨Z2209,(R (R Z7076 u16 16) u80 80),Z2209,Z2209⟩,(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u124 Z3082 124),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z695 u13 13) u16 16),Z4852,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1440,Z5528,Z1440,Z1440⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7190 u16 16) u80 80),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩⟩,⟨⟨Z189,Z3393,Z189,Z189⟩,⟨(R u84 Z1027 84),(R (R Z5004 u39 39) u103 103),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u93 Z1591 93),(R (R Z5680 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),(R (R Z7436 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z353,Z3635,Z353,Z353⟩,⟨Z1171,(R (R Z5155 u62 62) u126 126),Z1171,Z1171⟩,⟨Z1848,(R (R Z5819 u39 39) u103 103),Z1848,Z1848⟩,⟨(R u113 Z2713 113),Z7663,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z503,Z3885,Z503,Z503⟩,⟨Z1310,(R (R Z5288 u39 39) u103 103),Z1310,Z1310⟩,⟨Z2067,(R (R Z6886 u16 16) u80 80),Z2067,Z2067⟩,⟨Z2870,(R (R Z7829 u44 44) u108 108),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3234 u61 61),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z768,(R (R Z4877 u39 39) u103 103),Z768,Z768⟩,⟨(R u84 Z1456 84),(R (R Z5560 u39 39) u103 103),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2357 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z263,Z3464,Z263,Z263⟩,⟨(R u29 Z1050 29),(R (R Z5035 u39 39) u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1653 u80 80),Z5708,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2574,(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),Z2574,Z2574⟩⟩,⟨⟨Z380,Z3716,Z380,Z380⟩,⟨Z1199,Z5182,Z1199,Z1199⟩,⟨(R (R Z1894 u33 33) u39 39),Z5859,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2776,(R (R Z7698 u44 44) u108 108),Z2776,Z2776⟩⟩,⟨⟨Z525,Z4754,Z525,Z525⟩,⟨Z1347,(R (R Z5429 u62 62) u126 126),Z1347,Z1347⟩,⟨Z2083,(R (R Z6945 u16 16) u80 80),Z2083,Z2083⟩,Z2889⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u124 Z3295 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z924 84),Z4911,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1493 93),Z5604,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),Z7357,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z289,Z3531,Z289,Z289⟩,⟨Z1111,Z5089,Z1111,Z1111⟩,⟨Z1755,Z5739,Z1755,Z1755⟩,⟨(R u113 Z2612 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3773,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1230,Z5229,Z1230,Z1230⟩,⟨Z1951,(R (R Z6772 u44 44) u108 108),Z1951,Z1951⟩,⟨Z2822,(R (R Z7749 u44 44) u108 108),Z2822,Z2822⟩⟩,⟨⟨Z556,(R (R Z4782 u62 62) u126 126),Z556,Z556⟩,⟨Z1368,Z5455,Z1368,Z1368⟩,⟨Z2171,(R (R Z7017 u44 44) u108 108),Z2171,Z2171⟩,(R u124 Z2975 124)⟩⟩,⟨⟨⟨Z172,Z3323,Z172,Z172⟩,⟨(R u84 Z971 84),Z4957,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1553,(R (R Z5648 u62 62) u126 126),Z1553,Z1553⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7411 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z317,Z3581,Z317,Z317⟩,⟨Z1141,(R (R Z5119 u39 39) u103 103),Z1141,Z1141⟩,⟨(R (R Z1814 u97 97) u103 103),Z5782,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2660,(R (R Z7617 u44 44) u108 108),Z2660,Z2660⟩⟩,⟨⟨Z477,Z3829,Z477,Z477⟩,⟨(R u84 Z1246 84),(R (R Z5256 u62 62) u126 126),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z1974,Z6813,Z1974,Z1974⟩,⟨Z2849,(R (R Z7798 u44 44) u108 108),Z2849,Z2849⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4825,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1400,(R (R (R (R Z5486 u39 39) u62 62) u103 103) u126 126),Z1400,Z1400⟩,⟨Z2230,(R (R Z7100 u44 44) u108 108),Z2230,Z2230⟩,(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u124 Z3089 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z718 u77 77) u80 80),Z4859,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u84 Z1444 84),Z5535,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2318 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3410,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u84 Z1031 84),Z5011,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u93 Z1595 93),(R (R Z5686 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2531 49),(R (R Z7443 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z359,Z3649,Z359,Z359⟩,⟨Z1177,Z5161,Z1177,Z1177⟩,⟨Z1856,(R (R (R (R Z5826 u39 39) u62 62) u103 103) u126 126),Z1856,Z1856⟩,⟨(R u113 Z2726 113),(R (R Z7669 u44 44) u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z507,Z4736,Z507,Z507⟩,⟨Z1327,(R (R Z5296 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2071,(R (R Z6902 u16 16) u80 80),Z2071,Z2071⟩,⟨Z2874,Z7839,Z2874,Z2874⟩⟩⟩,⟨⟨⟨Z87,Z3245,Z87,Z87⟩,⟨(R (R Z774 u77 77) u80 80),(R (R Z4882 u39 39) u103 103),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1468 29),(R (R Z5565 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2364 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z270,Z3489,Z270,Z270⟩,⟨(R u93 Z1076 93),Z5046,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1657 u80 80),Z5718,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2578 49),(R (R Z7465 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z386,Z3733,Z386,Z386⟩,⟨Z1204,Z5208,Z1204,Z1204⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z5871 u62 62) u126 126),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R Z2784 u126 126),(R (R Z7705 u44 44) u108 108),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z541,(R (R Z4760 u39 39) u103 103),Z541,Z541⟩,⟨Z1352,(R (R Z5435 u39 39) u103 103),Z1352,Z1352⟩,⟨(R u109 Z2115 109),(R (R Z6975 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2893⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3299,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z928,(R (R Z4919 u62 62) u126 126),Z928,Z928⟩,⟨(R u29 Z1502 29),(R (R Z5617 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2456 u44 44),Z7366,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨Z293,Z3540,Z293,Z293⟩,⟨Z1118,(R (R Z5094 u39 39) u103 103),Z1118,Z1118⟩,⟨(R Z1761 u97 97),(R (R Z5748 u62 62) u126 126),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2616 113),Z7534,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3795,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1234 84),Z5235,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1957,(R (R Z6781 u16 16) u80 80),Z1957,Z1957⟩,⟨(R Z2836 u103 103),Z7755,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z560,Z4802,Z560,Z560⟩,⟨Z1380,Z5459,Z1380,Z1380⟩,⟨(R Z2183 u108 108),(R (R Z7053 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 Z2988 124)⟩⟩,⟨⟨⟨Z176,Z3333,Z176,Z176⟩,⟨(R Z988 u81 81),(R (R Z4964 u62 62) u126 126),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u29 Z1557 29),(R (R Z5655 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2492 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z329,Z3594,Z329,Z329⟩,⟨Z1145,Z5127,Z1145,Z1145⟩,⟨Z1819,(R (R Z5790 u39 39) u103 103),Z1819,Z1819⟩,⟨Z2666,Z7641,Z2666,Z2666⟩⟩,⟨⟨Z488,Z3854,Z488,Z488⟩,⟨(R u29 Z1255 29),Z5264,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2041,(R (R Z6832 u44 44) u108 108),Z2041,Z2041⟩,⟨Z2853,Z7803,Z2853,Z2853⟩⟩,⟨⟨Z599,(R (R Z4830 u39 39) u103 103),Z599,Z599⟩,⟨Z1407,(R (R Z5492 u62 62) u126 126),Z1407,Z1407⟩,⟨Z2234,(R (R Z7111 u44 44) u108 108),Z2234,Z2234⟩,(R u124 Z3033 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3041,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z615 u108 108),Z4839,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1412,Z5505,Z1412,Z1412⟩,⟨(R Z2239 u108 108),(R (R Z7152 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨(R u84 Z181 84),Z3351,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1020 84),(R (R Z4989 u62 62) u126 126),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u29 Z1568 29),(R (R Z5664 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2511 113),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z343,Z3615,Z343,Z343⟩,⟨Z1154,Z5139,Z1154,Z1154⟩,⟨Z1828,(R (R Z5800 u62 62) u126 126),Z1828,Z1828⟩,⟨(R u124 (R u84 Z2672 84) 124),(R (R Z7653 u44 44) u108 108),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z496,Z3868,Z496,Z496⟩,⟨(R u93 Z1287 93),(R (R Z5275 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2046,(R (R Z6856 u44 44) u108 108),Z2046,Z2046⟩,⟨Z2862,Z7814,Z2862,Z2862⟩⟩⟩,⟨⟨⟨Z61,(R u124 Z3100 124),Z61,Z61⟩,⟨Z724,(R (R Z4868 u39 39) u103 103),Z724,Z724⟩,⟨(R u124 Z1449 124),(R (R Z5551 u39 39) u103 103),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2330 45),(R (R Z7250 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3452,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1037 84),Z5023,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1628,Z5694,Z1628,Z1628⟩,⟨(R u113 Z2552 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z369,Z3675,Z369,Z369⟩,⟨Z1191,(R (R (R (R Z5170 u39 39) u62 62) u103 103) u126 126),Z1191,Z1191⟩,⟨(R Z1866 u108 108),(R (R Z5834 u39 39) u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2759 u62 62),Z7678,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z512,(R (R Z4743 u39 39) u103 103),Z512,Z512⟩,⟨Z1335,(R (R Z5308 u62 62) u126 126),Z1335,Z1335⟩,⟨Z2076,(R (R Z6934 u16 16) u80 80),Z2076,Z2076⟩,Z2881⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3261 u125 125),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z903,(R (R Z4899 u62 62) u126 126),Z903,Z903⟩,⟨(R u29 Z1477 29),Z5583,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2386 45),(R (R Z7325 u44 44) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z282,Z3501,Z282,Z282⟩,⟨(R Z1091 u81 81),Z5063,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1731,(R (R Z5726 u39 39) u103 103),Z1731,Z1731⟩,⟨(R u49 Z2589 49),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z398,Z3760,Z398,Z398⟩,⟨Z1215,Z5215,Z1215,Z1215⟩,⟨Z1937,(R (R Z6724 u44 44) u108 108),Z1937,Z1937⟩,⟨Z2802,(R (R Z7717 u44 44) u108 108),Z2802,Z2802⟩⟩,⟨⟨Z546,Z4770,Z546,Z546⟩,⟨Z1357,Z5443,Z1357,Z1357⟩,⟨(R Z2133 u97 97),(R (R Z6994 u44 44) u108 108),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨Z139,Z3310,Z139,Z139⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z4929 u39 39) u103 103),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u93 Z1527 93),(R (R Z5626 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z7382 u44 44) u108 108),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩⟩,⟨⟨Z298,Z3564,Z298,Z298⟩,⟨Z1133,Z5104,Z1133,Z1133⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z5759 u62 62) u126 126),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R Z2649 u60 60),Z7576,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z459,Z3813,Z459,Z459⟩,⟨(R u84 Z1239 84),(R (R Z5245 u62 62) u126 126),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1966,(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),Z1966,Z1966⟩,⟨Z2841,(R (R Z7778 u44 44) u108 108),Z2841,Z2841⟩⟩,⟨⟨Z565,Z4812,Z565,Z565⟩,⟨Z1385,(R (R Z5473 u39 39) u103 103),Z1385,Z1385⟩,⟨(R Z2188 u108 108),(R (R Z7073 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3051,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z692 u13 13) u16 16),(R (R Z4847 u62 62) u126 126),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1419,(R (R Z5524 u39 39) u103 103),Z1419,Z1419⟩,⟨(R u45 Z2299 45),Z7159,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z185,Z3375,Z185,Z185⟩,⟨(R u84 Z1024 84),Z4996,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u93 Z1582 93),Z5674,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,(R (R Z7431 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R Z350 u103 103),Z3619,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1167,(R (R Z5146 u62 62) u126 126),Z1167,Z1167⟩,⟨Z1837,Z5813,Z1837,Z1837⟩,⟨(R u49 Z2682 49),(R (R Z7660 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z500,Z3882,Z500,Z500⟩,⟨(R Z1304 u81 81),Z5284,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2050,(R (R Z6867 u44 44) u108 108),Z2050,Z2050⟩,⟨Z2867,(R (R Z7822 u44 44) u108 108),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 (R Z3104 u108 108) 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z748 u13 13) u16 16),(R (R Z4874 u62 62) u126 126),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u84 Z1453 84),(R (R Z5557 u62 62) u126 126),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2336 45),(R (R Z7272 u44 44) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z255,Z3460,Z255,Z255⟩,⟨(R u84 Z1041 84),(R (R Z5030 u39 39) u103 103),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1632 u16 16),(R (R Z5703 u62 62) u126 126),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2556 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3694,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1196,(R (R Z5176 u62 62) u126 126),Z1196,Z1196⟩,⟨Z1871,Z5849,Z1871,Z1871⟩,⟨Z2770,(R (R Z7690 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨Z519,Z4750,Z519,Z519⟩,⟨Z1343,Z5422,Z1343,Z1343⟩,⟨(R Z2080 u103 103),(R (R Z6940 u16 16) u80 80),(R Z2080 u103 103),(R Z2080 u103 103)⟩,Z2886⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3273,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z921 84),Z4906,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1486 93),Z5597,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),Z7341,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z286,Z3524,Z286,Z286⟩,⟨Z1105,(R (R Z5071 u62 62) u126 126),Z1105,Z1105⟩,⟨Z1751,(R (R Z5731 u39 39) u103 103),Z1751,Z1751⟩,⟨(R u113 Z2603 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3764,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1224 u20 20),Z5223,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z1947,(R (R Z6757 u44 44) u108 108),Z1947,Z1947⟩,⟨Z2817,(R (R Z7734 u44 44) u108 108),Z2817,Z2817⟩⟩,⟨⟨Z551,(R (R Z4776 u39 39) u103 103),Z551,Z551⟩,⟨Z1362,Z5448,Z1362,Z1362⟩,⟨(R Z2158 u44 44),Z7011,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R Z2942 u125 125)⟩⟩,⟨⟨⟨Z159,Z3319,Z159,Z159⟩,⟨(R u84 Z968 84),Z4936,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1532 93),(R (R Z5636 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7405 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z305,Z3575,Z305,Z305⟩,⟨Z1138,Z5114,Z1138,Z1138⟩,⟨Z1811,(R (R Z5764 u39 39) u103 103),Z1811,Z1811⟩,⟨(R (R Z2653 u20 20) u60 60),Z7601,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z472,Z3824,Z472,Z472⟩,⟨Z1243,(R (R Z5250 u39 39) u103 103),Z1243,Z1243⟩,⟨Z1971,(R (R Z6799 u44 44) u108 108),Z1971,Z1971⟩,⟨Z2845,Z7787,Z2845,Z2845⟩⟩,⟨⟨Z579,Z4819,Z579,Z579⟩,⟨Z1394,(R (R Z5481 u39 39) u103 103),Z1394,Z1394⟩,⟨(R Z2211 u44 44),(R (R Z7077 u16 16) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u124 Z3083 124),Z35,Z35⟩,⟨(R Z696 u13 13),Z4855,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u84 Z1441 84),(R (R Z5530 u62 62) u126 126),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2313 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z194,Z3395,Z194,Z194⟩,⟨(R u84 Z1028 84),Z5006,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u93 Z1592 93),(R (R Z5681 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z354,Z3639,Z354,Z354⟩,⟨Z1172,Z5156,Z1172,Z1172⟩,⟨Z1850,(R (R (R (R Z5821 u39 39) u62 62) u103 103) u126 126),Z1850,Z1850⟩,⟨(R u113 Z2714 113),Z7665,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z504,Z3886,Z504,Z504⟩,⟨Z1321,(R (R (R (R Z5290 u39 39) u62 62) u103 103) u126 126),Z1321,Z1321⟩,⟨Z2068,Z6889,Z2068,Z2068⟩,⟨Z2871,(R (R Z7831 u44 44) u108 108),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3235 u61 61),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z771 u77 77) u80 80),(R (R Z4878 u39 39) u103 103),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z5561 u39 39) u103 103),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2359 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z264,Z3465,Z264,Z264⟩,⟨(R u29 Z1051 29),(R (R Z5040 u62 62) u126 126),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1654,(R (R Z5709 u39 39) u103 103),Z1654,Z1654⟩,⟨Z2575,(R (R Z7462 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z382,Z3719,Z382,Z382⟩,⟨Z1200,(R (R Z5188 u62 62) u126 126),Z1200,Z1200⟩,⟨(R u109 Z1905 109),(R (R Z5862 u62 62) u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2779,Z7699,Z2779,Z2779⟩⟩,⟨⟨Z531,Z4755,Z531,Z531⟩,⟨Z1349,Z5431,Z1349,Z1349⟩,⟨(R u45 Z2084 45),Z6950,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2890⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u124 Z3296 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z925 84),Z4912,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z5606 u62 62) u126 126),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u109 Z2421 109),(R (R Z7363 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z290,Z3534,Z290,Z290⟩,⟨Z1114,Z5090,Z1114,Z1114⟩,⟨Z1756,(R (R Z5741 u62 62) u126 126),Z1756,Z1756⟩,⟨(R u113 Z2613 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z429 u13 13),Z3774,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1231,Z5231,Z1231,Z1231⟩,⟨Z1953,Z6773,Z1953,Z1953⟩,⟨Z2828,(R (R Z7750 u44 44) u108 108),Z2828,Z2828⟩⟩,⟨⟨Z557,Z4783,Z557,Z557⟩,⟨Z1369,(R (R Z5456 u39 39) u103 103),Z1369,Z1369⟩,⟨Z2179,(R (R Z7018 u44 44) u108 108),Z2179,Z2179⟩,(R u124 Z2976 124)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3325,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z972 84),(R (R Z4958 u39 39) u103 103),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u29 Z1554 29),Z5649,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7414 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R Z323 u39 39),Z3585,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1142,Z5123,Z1142,Z1142⟩,⟨(R Z1815 u97 97),(R (R Z5784 u62 62) u126 126),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u124 Z2662 124),Z7619,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z478,Z3830,Z478,Z478⟩,⟨Z1247,Z5257,Z1247,Z1247⟩,⟨Z1975,Z6821,Z1975,Z1975⟩,⟨Z2850,(R (R Z7799 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4826,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1402,(R (R Z5487 u39 39) u103 103),Z1402,Z1402⟩,⟨Z2231,Z7108,Z2231,Z2231⟩,(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u124 Z3091 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z719 u77 77) u80 80),(R (R Z4860 u39 39) u103 103),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1445,Z5536,Z1445,Z1445⟩,⟨(R u109 Z2319 109),(R (R Z7201 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3427,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1032 84),(R (R Z5013 u39 39) u103 103),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1604,Z5687,Z1604,Z1604⟩,⟨(R u49 Z2532 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z360,Z3651,Z360,Z360⟩,⟨Z1181,(R (R Z5163 u62 62) u126 126),Z1181,Z1181⟩,⟨Z1857,(R (R Z5827 u39 39) u103 103),Z1857,Z1857⟩,⟨(R Z2731 u125 125),(R (R Z7671 u44 44) u108 108),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z508,Z4738,Z508,Z508⟩,⟨Z1328,Z5299,Z1328,Z1328⟩,⟨Z2072,(R (R Z6910 u44 44) u108 108),Z2072,Z2072⟩,⟨Z2876,Z7845,Z2876,Z2876⟩⟩⟩,⟨⟨⟨Z88,Z3246,Z88,Z88⟩,⟨(R Z776 u77 77),Z4885,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1469 29),Z5568,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2381 u126 126),(R (R Z7302 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z275,Z3491,Z275,Z275⟩,⟨(R u93 Z1077 93),(R (R Z5052 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1658 u80 80),Z5721,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2579 49),(R (R Z7467 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z389,Z3735,Z389,Z389⟩,⟨Z1205,Z5209,Z1205,Z1205⟩,⟨Z1924,Z6713,Z1924,Z1924⟩,⟨(R Z2786 u126 126),Z7706,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z542,Z4761,Z542,Z542⟩,⟨Z1353,Z5436,Z1353,Z1353⟩,⟨(R u109 Z2116 109),Z6981,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u49 Z2895 49)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3300,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z929,Z4920,Z929,Z929⟩,⟨(R u29 Z1503 29),Z5619,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7370 u44 44) u108 108),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨Z294,Z3542,Z294,Z294⟩,⟨Z1119,Z5096,Z1119,Z1119⟩,⟨(R Z1762 u97 97),Z5749,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2617 113),(R (R Z7547 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3797,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1235,Z5236,Z1235,Z1235⟩,⟨Z1960,(R (R Z6782 u16 16) u80 80),Z1960,Z1960⟩,⟨(R Z2837 u103 103),Z7765,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z561,(R (R Z4805 u39 39) u103 103),Z561,Z561⟩,⟨Z1381,Z5460,Z1381,Z1381⟩,⟨(R Z2184 u108 108),(R (R Z7061 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z2992⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3335,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1016 84),(R (R Z4971 u39 39) u103 103),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u29 Z1564 29),Z5656,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7419 u16 16) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z331,Z3595,Z331,Z331⟩,⟨Z1146,Z5128,Z1146,Z1146⟩,⟨Z1821,(R (R Z5792 u39 39) u103 103),Z1821,Z1821⟩,⟨(R u84 Z2667 84),(R (R Z7645 u44 44) u108 108),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z489,Z3855,Z489,Z489⟩,⟨(R u29 Z1261 29),(R (R Z5266 u62 62) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2042,Z6834,Z2042,Z2042⟩,⟨Z2855,Z7804,Z2855,Z2855⟩⟩,⟨⟨Z605,Z4831,Z605,Z605⟩,⟨Z1408,(R (R Z5497 u62 62) u126 126),Z1408,Z1408⟩,⟨Z2235,(R (R Z7121 u44 44) u108 108),Z2235,Z2235⟩,(R u124 Z3034 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3042,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z616 u80 80) u108 108),Z4840,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1413,(R (R Z5508 u62 62) u126 126),Z1413,Z1413⟩,⟨(R Z2240 u108 108),(R (R Z7153 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨Z182,Z3352,Z182,Z182⟩,⟨(R u84 Z1021 84),Z4991,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u29 Z1569 29),Z5667,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2512 113),(R (R Z7428 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z347,Z3616,Z347,Z347⟩,⟨Z1155,(R (R Z5140 u39 39) u103 103),Z1155,Z1155⟩,⟨Z1830,(R (R Z5805 u62 62) u126 126),Z1830,Z1830⟩,⟨(R u84 Z2673 84),Z7655,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z497,Z3875,Z497,Z497⟩,⟨(R u93 Z1292 93),(R (R Z5277 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2047,(R (R Z6863 u44 44) u108 108),Z2047,Z2047⟩,⟨Z2864,(R (R Z7818 u44 44) u108 108),Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 (R Z3101 u108 108) 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z745 u13 13) u16 16),Z4869,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u84 Z1450 84),Z5552,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2331 45),(R (R Z7258 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3454,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1038 84),Z5025,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1629 u16 16),(R (R Z5696 u62 62) u126 126),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2553 113),(R (R Z7452 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z372,Z3679,Z372,Z372⟩,⟨Z1192,(R (R Z5171 u39 39) u103 103),Z1192,Z1192⟩,⟨(R Z1868 u108 108),(R (R (R (R Z5837 u39 39) u62 62) u103 103) u126 126),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2760 u62 62),Z7681,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z513,Z4744,Z513,Z513⟩,⟨Z1336,Z5309,Z1336,Z1336⟩,⟨(R Z2077 u103 103),(R (R Z6935 u16 16) u80 80),(R Z2077 u103 103),(R Z2077 u103 103)⟩,Z2882⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3263 u125 125),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z906 u17 17) u20 20),Z4900,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5586 u62 62) u126 126),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2394 45),Z7332,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z283,Z3505,Z283,Z283⟩,⟨Z1095,Z5064,Z1095,Z1095⟩,⟨(R Z1735 u33 33),(R (R Z5727 u39 39) u103 103),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2590 49),(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3761,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1216,Z5218,Z1216,Z1216⟩,⟨Z1940,Z6736,Z1940,Z1940⟩,⟨Z2805,Z7718,Z2805,Z2805⟩⟩,⟨⟨Z547,Z4772,Z547,Z547⟩,⟨Z1358,Z5445,Z1358,Z1358⟩,⟨Z2136,(R (R Z7002 u44 44) u108 108),Z2136,Z2136⟩,(R u113 Z2933 113)⟩⟩,⟨⟨⟨Z141,(R Z3314 u126 126),Z141,Z141⟩,⟨(R (R Z960 u17 17) u20 20),Z4931,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u93 Z1528 93),(R (R Z5628 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2469,(R (R Z7399 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨Z299,Z3566,Z299,Z299⟩,⟨Z1134,Z5106,Z1134,Z1134⟩,⟨(R (R Z1791 u33 33) u39 39),Z5760,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z7590 u44 44) u108 108),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z463,Z3820,Z463,Z463⟩,⟨(R u84 Z1240 84),Z5246,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1967,(R (R Z6787 u16 16) u80 80),Z1967,Z1967⟩,⟨Z2842,(R (R Z7781 u44 44) u108 108),Z2842,Z2842⟩⟩,⟨⟨Z567,Z4814,Z567,Z567⟩,⟨Z1386,Z5477,Z1386,Z1386⟩,⟨Z2189,(R (R Z7074 u16 16) u80 80),Z2189,Z2189⟩,Z3016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3079 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z693 u13 13) u16 16),Z4848,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨Z1425,Z5525,Z1425,Z1425⟩,⟨(R u45 Z2303 45),(R (R Z7181 u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u84 Z186 84),Z3385,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1025 84),Z4998,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u93 Z1583 93),(R (R Z5678 u62 62) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2523 49),(R (R Z7433 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3620,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1169,Z5147,Z1169,Z1169⟩,⟨Z1845,(R (R Z5816 u62 62) u126 126),Z1845,Z1845⟩,⟨(R u49 Z2693 49),Z7661,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z501,Z3883,Z501,Z501⟩,⟨Z1307,(R (R Z5285 u39 39) u103 103),Z1307,Z1307⟩,⟨(R Z2055 u39 39),(R (R Z6868 u44 44) u108 108),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2868,(R (R Z7823 u44 44) u108 108),Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3211,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z750 u13 13),Z4875,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5558,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2338 45),(R (R Z7277 u44 44) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z261,Z3462,Z261,Z261⟩,⟨Z1042,(R (R Z5032 u39 39) u103 103),Z1042,Z1042⟩,⟨Z1647,Z5704,Z1647,Z1647⟩,⟨(R u113 Z2557 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3708,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1197,Z5179,Z1197,Z1197⟩,⟨(R u45 Z1879 45),(R (R Z5852 u62 62) u126 126),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2772,Z7692,Z2772,Z2772⟩⟩,⟨⟨Z522,Z4751,Z522,Z522⟩,⟨Z1344,Z5424,Z1344,Z1344⟩,⟨(R Z2081 u103 103),(R (R Z6941 u16 16) u80 80),(R Z2081 u103 103),(R Z2081 u103 103)⟩,Z2887⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3274,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z922 84),Z4909,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1489 93),(R (R Z5600 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2411 109),(R (R Z7346 u44 44) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z287,Z3527,Z287,Z287⟩,⟨Z1107,Z5072,Z1107,Z1107⟩,⟨Z1752,(R (R Z5736 u62 62) u126 126),Z1752,Z1752⟩,⟨(R u113 Z2604 113),(R (R Z7478 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3765,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u84 Z1228 84),Z5224,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1948,(R (R Z6764 u16 16) u80 80),Z1948,Z1948⟩,⟨Z2818,(R (R Z7741 u44 44) u108 108),Z2818,Z2818⟩⟩,⟨⟨Z554,Z4777,Z554,Z554⟩,⟨Z1363,(R (R Z5452 u62 62) u126 126),Z1363,Z1363⟩,⟨(R Z2159 u44 44),Z7015,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z2946⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3320,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z969 84),Z4953,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1534 93),(R (R Z5641 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7406 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z308,Z3578,Z308,Z308⟩,⟨Z1139,Z5115,Z1139,Z1139⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R (R (R Z5766 u39 39) u62 62) u103 103) u126 126),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R Z7613 u44 44) u108 108),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z474,Z3825,Z474,Z474⟩,⟨(R u84 Z1244 84),Z5252,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1972,Z6801,Z1972,Z1972⟩,⟨Z2846,Z7793,Z2846,Z2846⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4822,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1395,(R (R Z5482 u39 39) u103 103),Z1395,Z1395⟩,⟨(R Z2212 u44 44),(R (R Z7078 u16 16) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u124 Z3085 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z714,(R (R Z4857 u62 62) u126 126),Z714,Z714⟩,⟨Z1442,Z5531,Z1442,Z1442⟩,⟨(R u109 Z2314 109),(R (R Z7194 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3397,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1029 84),Z5008,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u93 Z1593 93),(R (R Z5683 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2528 49),(R (R Z7439 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z356,Z3642,Z356,Z356⟩,⟨Z1173,(R (R Z5157 u39 39) u103 103),Z1173,Z1173⟩,⟨Z1851,(R (R Z5822 u39 39) u103 103),Z1851,Z1851⟩,⟨(R u113 Z2719 113),(R (R Z7667 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z505,Z4733,Z505,Z505⟩,⟨Z1322,(R (R Z5291 u39 39) u103 103),Z1322,Z1322⟩,⟨Z2069,Z6893,Z2069,Z2069⟩,⟨Z2872,Z7833,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3237 u61 61),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z772 u77 77) u80 80),(R (R Z4879 u39 39) u103 103),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u124 Z1458 124),(R (R Z5562 u39 39) u103 103),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2360 109),(R (R Z7299 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z265,Z3467,Z265,Z265⟩,⟨(R Z1065 u17 17),Z5043,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R Z1655 u80 80),(R (R Z5715 u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2576 49),(R (R Z7463 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z383,Z3722,Z383,Z383⟩,⟨Z1201,Z5189,Z1201,Z1201⟩,⟨(R u109 Z1906 109),(R (R Z5864 u62 62) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2781 u126 126),Z7700,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z536,Z4756,Z536,Z536⟩,⟨Z1350,Z5432,Z1350,Z1350⟩,⟨(R u45 Z2096 45),Z6973,(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z2891⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u124 Z3297 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z926,(R (R Z4913 u39 39) u103 103),Z926,Z926⟩,⟨Z1500,(R (R Z5609 u39 39) u103 103),Z1500,Z1500⟩,⟨(R u109 Z2424 109),Z7364,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z291,Z3536,Z291,Z291⟩,⟨Z1116,Z5091,Z1116,Z1116⟩,⟨(R Z1759 u97 97),Z5742,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2614 113),(R (R Z7485 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3793,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1232 84),(R (R Z5233 u62 62) u126 126),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1954,Z6774,Z1954,Z1954⟩,⟨Z2831,(R (R Z7752 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z558,Z4799,Z558,Z558⟩,⟨Z1370,Z5457,Z1370,Z1370⟩,⟨Z2180,Z7023,Z2180,Z2180⟩,(R u124 Z2986 124)⟩⟩,⟨⟨⟨Z174,Z3327,Z174,Z174⟩,⟨Z979,Z4959,Z979,Z979⟩,⟨(R u29 Z1555 29),(R (R Z5652 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2490 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3589,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1143,(R (R Z5125 u62 62) u126 126),Z1143,Z1143⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z5788 u62 62) u126 126),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7635,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z479,Z3841,Z479,Z479⟩,⟨Z1251,Z5259,Z1251,Z1251⟩,⟨Z1976,(R (R Z6822 u44 44) u108 108),Z1976,Z1976⟩,⟨Z2851,(R (R Z7801 u44 44) u108 108),Z2851,Z2851⟩⟩,⟨⟨Z593,Z4827,Z593,Z593⟩,⟨Z1403,Z5488,Z1403,Z1403⟩,⟨Z2232,Z7109,Z2232,Z2232⟩,(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u124 Z3093 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z720 u77 77) u80 80),Z4864,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u124 Z1446 124),Z5538,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2322 109),Z7230,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3434,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1034 84),Z5016,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1606,Z5689,Z1606,Z1606⟩,⟨(R u113 Z2549 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z363,Z3668,Z363,Z363⟩,⟨Z1184,(R (R Z5165 u39 39) u103 103),Z1184,Z1184⟩,⟨Z1860,(R (R Z5828 u39 39) u103 103),Z1860,Z1860⟩,⟨Z2734,(R (R Z7672 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨Z509,Z4739,Z509,Z509⟩,⟨Z1329,(R (R Z5301 u62 62) u126 126),Z1329,Z1329⟩,⟨Z2073,(R (R Z6925 u44 44) u108 108),Z2073,Z2073⟩,Z2878⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3258 u125 125),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z883,(R (R Z4887 u62 62) u126 126),Z883,Z883⟩,⟨(R u29 Z1470 29),(R (R Z5570 u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2382,(R (R Z7306 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z276,Z3495,Z276,Z276⟩,⟨(R u93 Z1082 93),Z5053,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1723,(R (R Z5723 u62 62) u126 126),Z1723,Z1723⟩,⟨(R u49 Z2586 49),(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z391,Z3756,Z391,Z391⟩,⟨Z1209,Z5211,Z1209,Z1209⟩,⟨Z1925,(R (R Z6716 u16 16) u80 80),Z1925,Z1925⟩,⟨Z2787,Z7707,Z2787,Z2787⟩⟩,⟨⟨Z543,(R (R Z4766 u62 62) u126 126),Z543,Z543⟩,⟨Z1354,Z5439,Z1354,Z1354⟩,⟨(R u109 Z2121 109),Z6984,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2916 u61 61)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u124 Z3307 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z934 u81 81),Z4925,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1505 29),Z5621,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z7377 u44 44) u108 108),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩⟩,⟨⟨Z295,Z3546,Z295,Z295⟩,⟨Z1121,Z5098,Z1121,Z1121⟩,⟨(R Z1763 u97 97),(R (R Z5752 u62 62) u126 126),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2626,(R (R Z7551 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z447 65),Z3799,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1236,Z5238,Z1236,Z1236⟩,⟨Z1961,(R (R Z6783 u16 16) u80 80),Z1961,Z1961⟩,⟨(R Z2838 u103 103),(R (R Z7769 u44 44) u108 108),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z562,Z4806,Z562,Z562⟩,⟨Z1382,(R (R Z5462 u62 62) u126 126),Z1382,Z1382⟩,⟨(R Z2185 u108 108),Z7067,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z2997 u126 126)⟩⟩,⟨⟨⟨Z178,Z3337,Z178,Z178⟩,⟨(R u84 Z1017 84),(R (R Z4977 u62 62) u126 126),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u29 Z1565 29),Z5659,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),(R (R Z7423 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z332,Z3596,Z332,Z332⟩,⟨Z1147,(R (R Z5130 u39 39) u103 103),Z1147,Z1147⟩,⟨Z1822,(R (R (R (R Z5794 u39 39) u62 62) u103 103) u126 126),Z1822,Z1822⟩,⟨(R u124 Z2668 124),Z7648,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z491,Z3857,Z491,Z491⟩,⟨(R Z1278 u17 17),Z5268,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2043,Z6835,Z2043,Z2043⟩,⟨Z2856,Z7807,Z2856,Z2856⟩⟩,⟨⟨(R Z612 u80 80),Z4834,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1409,Z5498,Z1409,Z1409⟩,⟨(R Z2236 u108 108),(R (R Z7130 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u124 Z3035 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43513 ok43513)
