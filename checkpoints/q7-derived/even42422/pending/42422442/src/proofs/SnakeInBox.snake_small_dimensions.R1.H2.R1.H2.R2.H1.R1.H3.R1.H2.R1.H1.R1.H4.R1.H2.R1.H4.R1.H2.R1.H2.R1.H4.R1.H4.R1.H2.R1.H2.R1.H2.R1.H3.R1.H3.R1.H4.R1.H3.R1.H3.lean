import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s22372 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 810731499300438040) (lf 90117) (lf 90117)) (node (lf 134702591025301) (lf 963886876946251860) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008927826794610844) (lf 882796791798988838) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3522869)) (node (node (lf 9887797112474035109892) (lf 810733698323693596) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 125907840344261) (lf 7969885227341442498568) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257831) (lf 1062950674377605176) (lf 15638257831) (lf 15638257831)) (lf 3195235)) (node (node (lf 48929945329673) (lf 1080958476085542956) (lf 48929945329673) (lf 48929945329673)) (node (lf 59928820162629) (lf 738671708118220820) (lf 59928820162629) (lf 59928820162629)) (lf 132507192074417) (lf 83571339976728)) (node (node (lf 3825524745) (lf 8265105214304626065460) (lf 3825524745) (lf 3825524745)) (node (lf 14430134471) (lf 8781442902787499622436) (lf 14430134471) (lf 14430134471)) (lf 1720445434923499614) (lf 131948912074806))) (node (node (node (lf 7158066364012550996100) (lf 8855247886883911794712) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339772813337) (lf 891820483057057819) (lf 31339772813337) (lf 31339772813337)) (node (lf 843877) (lf 9076770953051996094502) (lf 843877) (lf 843877)) (lf 3506497)) (node (node (lf 1215997189164187654) (lf 8264952078723155656732) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8486466154191170060422) (lf 738667307118739468) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 8560181070686570725444) (lf 16040960235) (lf 16040960235)) (lf 3195253)) (node (node (lf 237595) (lf 1008900882987483180) (lf 237595) (lf 237595)) (node (lf 1949894) (lf 6789194534027151147028) (lf 1949894) (lf 1949894)) (lf 16443662517) (lf 963856087936163868)) (node (node (lf 3154485291) (lf 109959619084342) (lf 3154485291) (lf 3154485291)) (node (lf 12691792317210438467608) (lf 7969876235535350530084) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3187075) (lf 954873077803057219))) (node (node (node (lf 13221601413) (lf 83571339952152) (lf 13221601413) (lf 13221601413)) (node (lf 4362575925) (lf 8560027915313891016712) (lf 4362575925) (lf 4362575925)) (node (lf 1990819) (lf 7969822198936891752496) (lf 1990819) (lf 1990819)) (lf 3490125)) (node (node (lf 46732801155093) (lf 1080949679992602652) (lf 46732801155093) (lf 46732801155093)) (node (lf 48933166948361) (lf 7969876222341210996748) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057823917) (lf 1062958370958999622) (lf 132507057823917) (lf 132507057823917)) (lf 3506557)) (node (node (lf 303139) (lf 123151745286190) (lf 303139) (lf 303139)) (node (lf 8929188018558074372242) (lf 8560172037099036901396) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577896681) (lf 1008900885470511148)) (node (node (lf 129754184654988) (lf 963882476215304256) (lf 129754184654988) (lf 129754184654988)) (node (lf 14564270233) (lf 1153011673150914596) (lf 14564270233) (lf 14564270233)) (lf 3326221) (lf 1080980466318344259))) (node (node (node (lf 1630343) (lf 8855401009271242670104) (lf 1630343) (lf 1630343)) (node (lf 614467) (lf 9002803816279254106120) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 9445705840024416354352) (lf 15906676901) (lf 15906676901)) (lf 3178841)) (node (node (lf 7822230220957885309074) (lf 8265105201110486532124) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1044953874296258756) (lf 891802890870751246) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 131957436268774) (lf 9445831962804215513176) (lf 131957436268774) (lf 131957436268774)) (lf 89620398653464)) (node (node (lf 1368103) (lf 98960341909556) (lf 1368103) (lf 1368103)) (node (lf 9003002018649834406036) (lf 7305658340891777351716) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 15638143161) (lf 918833290969448500)) (node (node (lf 7583834161) (lf 918844283602698312) (lf 7583834161) (lf 7583834161)) (node (lf 6510321749) (lf 6789194543922755797030) (lf 6510321749) (lf 6510321749)) (lf 3375401) (lf 7526974227183351070744)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918817891967942680) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 134152768102548) (lf 8855446079352376918102) (lf 134152768102548) (lf 134152768102548)) (node (lf 1843297) (lf 9002893904764476096550) (lf 1843297) (lf 1843297)) (lf 3506487)) (node (node (lf 13758472331) (lf 918820090991198236) (lf 13758472331) (lf 13758472331)) (node (lf 8412634141899923931268) (lf 1044909887320621064) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781959) (lf 9002983986652628320312) (lf 16577781959) (lf 16577781959)) (lf 3178857)) (node (node (lf 5973155865) (lf 1008900880973955116) (lf 5973155865) (lf 5973155865)) (node (lf 100344827939109294114947140) (lf 8781388850795878055956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 141303419347121) (lf 810733699330375708)) (node (node (lf 3288637449) (lf 1080962875072053300) (lf 3288637449) (lf 3288637449)) (node (lf 53332287348821) (lf 7231952429390097743908) (lf 53332287348821) (lf 53332287348821)) (lf 8658083953) (lf 112155286855744))) (node (node (node (lf 4630585349) (lf 918817891968008216) (lf 4630585349) (lf 4630585349)) (node (lf 4362543157) (lf 1152996279987585032) (lf 4362543157) (lf 4362543157)) (node (lf 843843) (lf 9003056034351061729318) (lf 843843) (lf 843843)) (lf 3195205)) (node (node (lf 11812307080) (lf 900805692213346332) (lf 11812307080) (lf 11812307080)) (node (lf 57729259987013) (lf 6493992581253686394892) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 1044942872669454404) (lf 1941613) (lf 1941613)) (lf 3211639)) (node (node (lf 1946329101) (lf 4295409710) (lf 1946329101) (lf 1946329101)) (node (lf 62128917192781) (lf 8560081965106489327636) (lf 62128917192781) (lf 62128917192781)) (lf 1103514964915290292) (lf 1080949679992627228)) (node (node (lf 90673421238059478307651620) (lf 1080980466318344246) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564384981) (lf 9445615761434799013924) (lf 14564384981) (lf 14564384981)) (lf 3482023) (lf 109959619084355))) (node (node (node (lf 7231862348606289805445) (lf 8855337958876459368472) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4094074925) (lf 6494001586253917896712) (lf 4094074925) (lf 4094074925)) (node (lf 7852597349) (lf 9002839867066505691184) (lf 7852597349) (lf 7852597349)) (lf 3260753)) (node (node (lf 99516339626131) (lf 7896107269240841109532) (lf 99516339626131) (lf 99516339626131)) (node (lf 57729796874249) (lf 9076861010750892507148) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080994218402152620) (lf 9445705852119044259910) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3408255)) (node (node (lf 1351717) (lf 1008916274136809518) (lf 1351717) (lf 1351717)) (node (lf 64327403610133) (lf 1044916484390387732) (lf 64327403610133) (lf 64327403610133)) (lf 17249001657) (lf 1080958476085649452)) (node (node (lf 61026049777679) (lf 963886874261880896) (lf 61026049777679) (lf 61026049777679)) (node (lf 761883) (lf 9445705833427346587684) (lf 761883) (lf 761883)) (lf 3375385) (lf 1080981565829988419))) (node (node (node (lf 9740205143286557491204) (lf 1080947481909264408) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1663171) (lf 7969822176946659196936) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 9445795912016963928112) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3293529)) (node (node (lf 1253523) (lf 1008892086894460956) (lf 1253523) (lf 1253523)) (node (lf 1044953874296258696) (lf 1062939679260966926) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129856913489) (lf 9076870070726705397868) (lf 62129856913489) (lf 62129856913489)) (lf 900809545872900120)) (node (node (lf 11208507526) (lf 98964502659124) (lf 11208507526) (lf 11208507526)) (node (lf 65427317923927) (lf 8707610890496253411364) (lf 65427317923927) (lf 65427317923927)) (lf 1108019664322756792) (lf 1008905283517022260)) (node (node (lf 1482805) (lf 8855401035659521736776) (lf 1482805) (lf 1482805)) (node (lf 6241820749) (lf 7969786164642314584102) (lf 6241820749) (lf 6241820749)) (lf 3375405) (lf 702645113209454616)))) (node (node (node (node (lf 1335429) (lf 1080947480969199640) (lf 1335429) (lf 1335429)) (node (lf 65424633258023) (lf 891787497707888648) (lf 65424633258023) (lf 65424633258023)) (node (lf 8657838169) (lf 9445624769733565399078) (lf 8657838169) (lf 8657838169)) (lf 3440955)) (node (node (lf 13758472325) (lf 1080949679992455196) (lf 13758472325) (lf 13758472325)) (node (lf 12027736542807803314182) (lf 9002983960264349253640) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282160193960349040712) (lf 9003074058645175894072) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3244397)) (node (node (lf 14563877013) (lf 7896107278036934131756) (lf 14563877013) (lf 14563877013)) (node (lf 1062970472097464516) (lf 6494001592850987663380) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 135256306770130) (lf 85766403784732)) (node (node (lf 7046733833) (lf 117653516058678) (lf 7046733833) (lf 7046733833)) (node (lf 53332287348761) (lf 8560118002699601379364) (lf 53332287348761) (lf 53332287348761)) (lf 70927023743041) (lf 123151745286179))) (node (node (node (lf 4630683653) (lf 1080947480969265176) (lf 4630683653) (lf 4630683653)) (node (lf 12416622745) (lf 7969660047360073564168) (lf 12416622745) (lf 12416622745)) (node (lf 1925349) (lf 9003074048749571244070) (lf 1925349) (lf 1925349)) (lf 3342661)) (node (node (lf 1441928) (lf 1008892084880850972) (lf 1441928) (lf 1441928)) (node (lf 44535120453641) (lf 738667310071709708) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584194605) (lf 8707836088069808390212) (lf 7584194605) (lf 7584194605)) (lf 3449251)) (node (node (lf 14765236372) (lf 117653515976750) (lf 14765236372) (lf 14765236372)) (node (lf 1513271053890756684) (lf 9445525680646158417940) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 13798732086116386390102) (lf 94568939175980)) (node (node (lf 90673421238059478307602444) (lf 123153758814262) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564384921) (lf 8707755005684329529380) (lf 14564384921) (lf 14564384921)) (lf 3211529) (lf 1008918477656555596))) (node (node (node (lf 4764803079) (lf 8265060162915189489688) (lf 4764803079) (lf 4764803079)) (node (lf 499757) (lf 7969741112153366380552) (lf 499757) (lf 499757)) (node (lf 7852564517) (lf 8560172052492199690288) (lf 7852564517) (lf 7852564517)) (lf 3424597)) (node (node (lf 117108525703317) (lf 7822338307344378200092) (lf 117108525703317) (lf 117108525703317)) (node (lf 110514274869385) (lf 81369229328398) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 9445831952908610863174) (lf 1957999) (lf 1957999)) (lf 3539327)) (node (node (lf 99517413499013) (lf 1080976068271767598) (lf 99517413499013) (lf 99517413499013)) (node (lf 102762974726248130400632852) (lf 9003074038853966594068) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17248985305) (lf 123156241842222)) (node (node (lf 3288719405) (lf 1008923970718318656) (lf 3288719405) (lf 3288719405)) (node (lf 679963) (lf 9076843009546522525732) (lf 679963) (lf 679963)) (lf 3391773) (lf 131952335110256))) (node (node (node (lf 13490004101) (lf 774704902110019612) (lf 13490004101) (lf 13490004101)) (node (lf 55531042086981) (lf 7305793433487435923464) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927751) (lf 7969876246530466807864) (lf 7449927751) (lf 7449927751)) (lf 3473755)) (node (node (lf 14429659271) (lf 954857684640055340) (lf 14429659271) (lf 14429659271)) (node (lf 5167996939) (lf 118753162035214) (lf 5167996939) (lf 5167996939)) (lf 62129454063665) (lf 954852741401444376)) (node (node (lf 126455045701766) (lf 963869282075672628) (lf 126455045701766) (lf 126455045701766)) (node (lf 12618104422856315822162) (lf 9445480653445977653284) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 1711438234930479196) (lf 10939269174)) (node (node (lf 64325255864357) (lf 7896161338824648720460) (lf 64325255864357) (lf 64325255864357)) (node (lf 6241755165) (lf 7231952430489609371686) (lf 6241755165) (lf 6241755165)) (lf 3506477) (lf 774702703086764056)))) (node (node (node (node (lf 1335431) (lf 7379508360984463310872) (lf 1335431) (lf 1335431)) (node (lf 1396180759429439526) (lf 891802890870751259) (lf 1396180759429439526) (lf 1396180759429439526)) (node (lf 15101296856) (lf 1153012772662542374) (lf 15101296856) (lf 15101296856)) (lf 3350935)) (node (node (lf 95118293049477) (lf 7379508363183486566428) (lf 95118293049477) (lf 95118293049477)) (node (lf 15503794375) (lf 9445795890026731372552) (lf 15503794375) (lf 15503794375)) (node (lf 16175145161) (lf 9445831945212029468728) (lf 16175145161) (lf 16175145161)) (lf 3408241)) (node (node (lf 101715094446217) (lf 8855355984270085161004) (lf 101715094446217) (lf 101715094446217)) (node (lf 1062970472097415308) (lf 7969741118750436147220) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 7852564533) (lf 918820090991370268)) (node (node (lf 7046897673) (lf 954873077803057206) (lf 7046897673) (lf 7046897673)) (node (lf 48933972287513) (lf 9076626836764408348708) (lf 48933972287513) (lf 48933972287513)) (lf 8657838145) (lf 131948912074816))) (node (node (node (lf 11074084997) (lf 954846689523925016) (lf 11074084997) (lf 11074084997)) (node (lf 499739) (lf 6493992579054663139336) (lf 499739) (lf 499739)) (node (lf 1990887) (lf 9445831935316424818726) (lf 1990887) (lf 1990887)) (lf 3260743)) (node (node (lf 1728659) (lf 918820090991345692) (lf 1728659) (lf 1728659)) (node (lf 48933703852101) (lf 7969741114352389636108) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507057873101) (lf 9003083072441500418116) (lf 132507057873101) (lf 132507057873101)) (lf 3391869)) (node (node (lf 6510092317) (lf 109955995140142) (lf 6510092317) (lf 6510092317)) (node (lf 14430150867) (lf 9002839851673342902292) (lf 14430150867) (lf 14430150867)) (lf 13798732086115580952630) (lf 918828887084392492)) (node (node (lf 130303739076749) (lf 1008916274136809536) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564368537) (lf 1062939679261327396) (lf 14564368537) (lf 14564368537)) (lf 3178765) (lf 963886874261880899))) (node (node (node (lf 1122439) (lf 8265096191712208519192) (lf 1122439) (lf 1122439)) (node (lf 8657575993) (lf 9002758780282980319240) (lf 8657575993) (lf 8657575993)) (node (lf 15638241477) (lf 1044931877553176624) (lf 15638241477) (lf 15638241477)) (lf 3408215)) (node (node (lf 117108525670533) (lf 918820094346887196) (lf 117108525670533) (lf 117108525670533)) (node (lf 128107668906181) (lf 747687700647411726) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826438291503) (lf 1108015258624950352) (lf 69826438291503) (lf 69826438291503)) (lf 774708756306296856)) (node (node (lf 1026919682631049378) (lf 1008923970718318638) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 119311307415701) (lf 9445831925420820168724) (lf 119311307415701) (lf 119311307415701)) (lf 16443449529) (lf 98966985687092)) (node (node (lf 7583703087) (lf 123153758814272) (lf 7583703087) (lf 7583703087)) (node (lf 1810635) (lf 9076861023945032040484) (lf 1810635) (lf 1810635)) (lf 3277089) (lf 6641530511643681980440))) (node (node (node (lf 13557137547) (lf 7895981168451274506268) (lf 13557137547) (lf 13557137547)) (node (lf 97926681079912863791333380) (lf 8707745983091911983112) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 9445615772429915291704) (lf 6912794663) (lf 6912794663)) (lf 3408225)) (node (node (lf 1253401) (lf 8264952087519248678956) (lf 1253401) (lf 1253401)) (node (lf 15772246155) (lf 6493992585651732906004) (lf 15772246155) (lf 15772246155)) (lf 111225898279994892218925104) (lf 1008889885857701912)) (node (node (lf 7046750245) (lf 8265042163909842763828) (lf 7046750245) (lf 7046750245)) (node (lf 14564384979) (lf 792723699739787300) (lf 14564384979) (lf 14564384979)) (lf 1711431637323710524) (lf 112155286855734)) (node (node (lf 93091568025198314593337380) (lf 8855446073854818779212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101304989) (lf 8781478932684030279718) (lf 15101304989) (lf 15101304989)) (lf 3375413) (lf 7895981166252251250712))))) (node (node (node (node (node (lf 548869) (lf 83566507966488) (lf 548869) (lf 548869)) (node (lf 134702322458773) (lf 8855446078252865290324) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510338135) (lf 7969876236634862157862) (lf 6510338135) (lf 6510338135)) (lf 3359031)) (node (node (lf 9887797121270128132100) (lf 85765531222044) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 125908377247941) (lf 8560181037701221892104) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 1098979471933440056) (lf 16577847527) (lf 16577847527)) (lf 3228003)) (node (node (lf 48932092846101) (lf 900814488306450476) (lf 48932092846101) (lf 48932092846101)) (node (lf 44535388872717) (lf 7969732111551181389844) (lf 44535388872717) (lf 44535388872717)) (lf 141303419363505) (lf 89620667023388)) (node (node (lf 7046897703) (lf 8855401024664405458996) (lf 7046897703) (lf 7046897703)) (node (lf 16577650887) (lf 9002803831672416895012) (lf 16577650887) (lf 16577650887)) (lf 1720445434923434078) (lf 109962102112320))) (node (node (node (lf 1089541) (lf 810731504266543128) (lf 1089541) (lf 1089541)) (node (lf 4362543159) (lf 972885277557686299) (lf 4362543159) (lf 4362543159)) (node (lf 942181) (lf 9445705834526858215462) (lf 942181) (lf 942181)) (lf 3522881)) (node (node (lf 148437156880394) (lf 8855247889082935050268) (lf 148437156880394) (lf 148437156880394)) (node (lf 1646665) (lf 6051198665889813790732) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 8707755023276515573828) (lf 15906726091) (lf 15906726091)) (lf 3277173)) (node (node (lf 221203) (lf 98960341893166) (lf 221203) (lf 221203)) (node (lf 15973564614) (lf 7231916391796985692180) (lf 15973564614) (lf 15973564614)) (lf 16443547861) (lf 1008895937198424092)) (node (node (lf 1417261) (lf 1008918473160097846) (lf 1417261) (lf 1417261)) (node (lf 12691792317210304249880) (lf 8560172045895129923620) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3293443) (lf 963880277192015939))) (node (node (node (lf 11074183301) (lf 7822320290746845429784) (lf 11074183301) (lf 11074183301)) (node (lf 4362575917) (lf 8707601867903835865096) (lf 4362575917) (lf 4362575917)) (node (lf 8929278100447367282850) (lf 8560118009296671146032) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178833)) (node (node (lf 46732801187861) (lf 85770363207708) (lf 46732801187861) (lf 46732801187861)) (node (lf 57729259970569) (lf 8707745985290935238668) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057627309) (lf 1153030364848586822) (lf 132507057627309) (lf 132507057627309)) (lf 3539325)) (node (node (lf 319523) (lf 131948912050222) (lf 319523) (lf 319523)) (node (lf 1744981) (lf 9002893894868871446548) (lf 1744981) (lf 1744981)) (lf 16577896633) (lf 1008900880973979692)) (node (node (lf 129753983254668) (lf 1008918473160097856) (lf 129753983254668) (lf 129753983254668)) (node (lf 8265118743802991411352) (lf 8560262117887677497380) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3162383) (lf 116556688949315))) (node (node (node (lf 13356032135) (lf 963853891597418520) (lf 13356032135) (lf 13356032135)) (node (lf 680003) (lf 9445525674049088651272) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 9003056039848619868208) (lf 16443547845) (lf 16443547845)) (lf 3211609)) (node (node (lf 7822230218758660702340) (lf 8855401011470265925660) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 972888033719779464) (lf 90165322481678) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1974385) (lf 9445840970003470270552) (lf 1974385) (lf 1974385)) (lf 83567380447256)) (node (node (lf 3691372583) (lf 900818886352879668) (lf 3691372583) (lf 3691372583)) (node (lf 9002984002601856041108) (lf 747687703466000420) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1153056760913527000) (lf 954862087988478004)) (node (node (lf 16174686381) (lf 8265096218100487585864) (lf 16174686381) (lf 16174686381)) (node (lf 6510321741) (lf 7231916401692590342182) (lf 6510321741) (lf 6510321741)) (lf 3408169) (lf 7895909108658213191704)))) (node (node (node (node (lf 1106053) (lf 954846689523777560) (lf 1106053) (lf 1106053)) (node (lf 134152566636692) (lf 1008923972731666518) (lf 134152566636692) (lf 134152566636692)) (node (lf 6510338137) (lf 9445615762534310641702) (lf 6510338137) (lf 6510338137)) (lf 3522871)) (node (node (lf 95118293049483) (lf 954848888547033116) (lf 95118293049483) (lf 95118293049483)) (node (lf 8412670170696942895236) (lf 1152996279988125704) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 9445705844422462865464) (lf 16577781927) (lf 16577781927)) (lf 3211625)) (node (node (lf 10330573028832560971784) (lf 1080958476085624876) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 100344827939109294114947084) (lf 9002749779680795328532) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 141303419314353) (lf 89620667088924)) (node (node (lf 7046832165) (lf 109955995140150) (lf 7046832165) (lf 7046832165)) (node (lf 48934106603593) (lf 7305739405685070168100) (lf 48934106603593) (lf 48934106603593)) (lf 8658083937) (lf 116559171977280))) (node (node (node (lf 1409392645) (lf 954846689523843096) (lf 1409392645) (lf 1409392645)) (node (lf 35737953542169) (lf 6051198663690790535176) (lf 35737953542169) (lf 35737953542169)) (node (lf 942187) (lf 9076843010646034153510) (lf 942187) (lf 942187)) (lf 3227973)) (node (node (lf 1147016) (lf 918820090991263772) (lf 1147016) (lf 1147016)) (node (lf 40136939708425) (lf 6789140486433576091660) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584194667) (lf 1062957271447371844) (lf 7584194667) (lf 7584194667)) (lf 3252619)) (node (node (lf 85837127663780156267462668) (lf 109955995058222) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 62128917192777) (lf 8707655917696434176020) (lf 62128917192777) (lf 62128917192777)) (lf 2023543) (lf 89620667678748)) (node (node (lf 90673421184014633310388236) (lf 1008923970718318646) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 123709622509769) (lf 891802891542118436) (lf 123709622509769) (lf 123709622509769)) (lf 3514795) (lf 954875282128011340))) (node (node (node (lf 1105927) (lf 900803496814116888) (lf 1105927) (lf 1105927)) (node (lf 4094074909) (lf 6789149491433807593480) (lf 4094074909) (lf 4094074909)) (node (lf 7047258181) (lf 9076626843361478115376) (lf 7047258181) (lf 7047258181)) (lf 3342673)) (node (node (lf 117108525670547) (lf 8265042150715703230492) (lf 117108525670547) (lf 117108525670547)) (node (lf 57730333745161) (lf 738671705165299726) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080994218401956012) (lf 9003074066341757288518) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3441023)) (node (node (lf 3557138469) (lf 109959619084334) (lf 3557138469) (lf 3557138469)) (node (lf 64327135043605) (lf 1098959680724140052) (lf 64327135043605) (lf 64327135043605)) (lf 16577798361) (lf 10939269166)) (node (node (lf 11142049619144025096206) (lf 1008922871206674496) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 778323) (lf 8707908128071660404772) (lf 778323) (lf 778323)) (lf 3424537) (lf 117656200593475))) (node (node (node (lf 10268778631) (lf 774704900902060060) (lf 10268778631) (lf 10268778631)) (node (lf 1728707) (lf 8560117987306438590472) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 9445831940813982957616) (lf 1892455) (lf 1892455)) (lf 3359067)) (node (node (lf 14429659283) (lf 1080949680932519964) (lf 14429659283) (lf 14429659283)) (node (lf 1044953874296242312) (lf 1153011673150554126) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 62129722695761) (lf 9076897092324469669996) (lf 62129722695761) (lf 62129722695761)) (lf 900803493190197272)) (node (node (lf 15436406946) (lf 900818886352961588) (lf 15436406946) (lf 15436406946)) (node (lf 65426915254343) (lf 8781397866791225835556) (lf 65426915254343) (lf 65426915254343)) (lf 1153056760108089528) (lf 1008905279020490804)) (node (node (lf 29140480991253) (lf 8855446071655795523656) (lf 29140480991253) (lf 29140480991253)) (node (lf 761941) (lf 8560081975002093977638) (lf 761941) (lf 761941)) (lf 3391789) (lf 774702701878804504)))) (node (node (node (node (lf 1597573) (lf 83571339804696) (lf 1597573) (lf 1597573)) (node (lf 1396146674501828646) (lf 74772159619080) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 8657838161) (lf 972868784883367974) (lf 8657838161) (lf 8657838161)) (lf 3473723)) (node (node (lf 11611119757) (lf 85770363060252) (lf 11611119757) (lf 11611119757)) (node (lf 98531217821732469624815622) (lf 9445705818034183798792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257865) (lf 9076861034940148318264) (lf 15638257865) (lf 15638257865)) (lf 3260783)) (node (node (lf 12416393353) (lf 8265042159511796252716) (lf 12416393353) (lf 12416393353)) (node (lf 990904631520952460) (lf 6789149498030877360148) (lf 990904631520952460) (lf 990904631520952460)) (lf 2007157) (lf 900809546141335580)) (node (node (lf 3825606665) (lf 123151745286198) (lf 3825606665) (lf 3825606665)) (node (lf 48934106505241) (lf 8707691955289546227748) (lf 48934106505241) (lf 48934106505241)) (lf 70927023611969) (lf 123156241842240))) (node (node (node (lf 4630814725) (lf 83571339870232) (lf 4630814725) (lf 4630814725)) (node (lf 12416614552) (lf 8559955857719852957704) (lf 12416614552) (lf 12416614552)) (node (lf 1990885) (lf 9076861025044543668262) (lf 1990885) (lf 1990885)) (lf 3162439)) (node (node (lf 11812307080) (lf 1080949679992520732) (lf 11812307080) (lf 11812307080)) (node (lf 57730333745223) (lf 7969732107153134878732) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129722466349) (lf 9445705851019532632132) (lf 62129722466349) (lf 62129722466349)) (lf 3187075)) (node (node (lf 14765236364) (lf 123151745204270) (lf 14765236364) (lf 14765236364)) (node (lf 1513271053890756680) (lf 7231952420594004721684) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 13798732086116386390070) (lf 94568939257900)) (node (node (lf 97318390243469) (lf 918844280247222336) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709622493385) (lf 9445624768634053771300) (lf 123709622493385) (lf 123709622493385)) (lf 3260681) (lf 1008918473160097859))) (node (node (node (lf 2617368583) (lf 8855355973274968883224) (lf 2617368583) (lf 2617368583)) (node (lf 499741) (lf 8560036922513145774088) (lf 499741) (lf 499741)) (node (lf 6778560549) (lf 9445615768031868780592) (lf 6778560549) (lf 6778560549)) (lf 3490133)) (node (node (lf 99516071190661) (lf 7896125283639350624284) (lf 99516071190661) (lf 99516071190661)) (node (lf 128107668906183) (lf 972858889278226446) (lf 128107668906183) (lf 128107668906183)) (node (lf 69826572574823) (lf 1044953867785797712) (lf 69826572574823) (lf 69826572574823)) (lf 94568939282476)) (node (node (lf 125906229502117) (lf 963886874261880878) (lf 125906229502117) (lf 125906229502117)) (node (lf 102762974726246480931749908) (lf 9076861015148939018260) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17248985273) (lf 123151745310766)) (node (node (lf 35737416622125) (lf 1080981565829988416) (lf 35737416622125) (lf 35737416622125)) (node (lf 614427) (lf 9445777891021384646692) (lf 614427) (lf 614427)) (lf 3440925) (lf 131949851967555))) (node (node (node (lf 13490135177) (lf 7379472334386467536924) (lf 13490135177) (lf 13490135177)) (node (lf 46734412128261) (lf 882780299124572168) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927719) (lf 8560172056890246201400) (lf 7449927719) (lf 7449927719)) (lf 3490139)) (node (node (lf 1761427) (lf 963864884029014060) (lf 1761427) (lf 1761427)) (node (lf 1679563) (lf 1062968266563715086) (lf 1679563) (lf 1679563)) (lf 70926083956785) (lf 954846689523949592)) (node (node (lf 3288653861) (lf 1008905279020466228) (lf 3288653861) (lf 3288653861)) (node (lf 12618104419557713788998) (lf 6789194542823244169252) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 1711438234930479164) (lf 4496818230)) (node (node (lf 64325255864341) (lf 8265096220299510841420) (lf 64325255864341) (lf 64325255864341)) (node (lf 761885) (lf 7969822193439333613606) (lf 761885) (lf 761885)) (lf 3359023) (lf 7379472332187444281368)))) (node (node (node (node (lf 1204363) (lf 7527082313574408159256) (lf 1204363) (lf 1204363)) (node (lf 1515577) (lf 1062939679260966939) (lf 1515577) (lf 1515577)) (node (lf 140752589652184) (lf 8560262118987189125158) (lf 140752589652184) (lf 140752589652184)) (lf 3375425)) (node (node (lf 112711552966797) (lf 7527082315773431414812) (lf 112711552966797) (lf 112711552966797)) (node (lf 13490512007) (lf 9445804897225986129928) (lf 13490512007) (lf 13490512007)) (node (lf 1080992019110461640) (lf 9445840952411284226104) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3457393)) (node (node (lf 119307280490633) (lf 8265096202707324796972) (lf 119307280490633) (lf 119307280490633)) (node (lf 15973564614) (lf 8707610881700160389140) (lf 15973564614) (lf 15973564614)) (lf 7852433461) (lf 954852741669879836)) (node (node (lf 10920724719606016802824) (lf 963880277192015926) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 53332287234073) (lf 9445561718239270469668) (lf 53332287234073) (lf 53332287234073)) (lf 70926084087873) (lf 8456241187))) (node (node (node (lf 13221568645) (lf 963853888912883736) (lf 13221568645) (lf 13221568645)) (node (lf 417835) (lf 6789140484234552836104) (lf 417835) (lf 417835)) (node (lf 1892515) (lf 7231952435987167510576) (lf 1892515) (lf 1892515)) (lf 3293511)) (node (node (lf 1220629) (lf 954848888547180572) (lf 1220629) (lf 1220629)) (node (lf 57729796874309) (lf 9445480640251838119948) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057873069) (lf 9445831951809099235396) (lf 132507057873069) (lf 132507057873069)) (lf 3416479)) (node (node (lf 6510092313) (lf 112155286831150) (lf 6510092313) (lf 6510092313)) (node (lf 16309199059) (lf 9445561709443177447444) (lf 16309199059) (lf 16309199059)) (lf 16577880279) (lf 954857684640227372)) (node (node (lf 96768634421388) (lf 1080973869248479296) (lf 96768634421388) (lf 96768634421388)) (node (lf 15101272265) (lf 1071946878650286116) (lf 15101272265) (lf 15101272265)) (lf 3195149) (lf 1008922875703066708))) (node (node (node (lf 11208302727) (lf 8855392002071987912728) (lf 11208302727) (lf 11208302727)) (node (lf 11806492703664571351088) (lf 9445480638052814864392) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15638241445) (lf 1153018270220681264) (lf 15638241445) (lf 15638241445)) (lf 3424599)) (node (node (lf 117110136348821) (lf 7896161312436369653788) (lf 117110136348821) (lf 117110136348821)) (node (lf 119310502109321) (lf 792723697592205326) (lf 119310502109321) (lf 119310502109321)) (node (lf 13503584177088541573222) (lf 1153055653616320592) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 774702703288090648)) (node (node (lf 1026915284114751620) (lf 117656200593454) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 134704470204565) (lf 6494001601647080685604) (lf 134704470204565) (lf 134704470204565)) (lf 17248887001) (lf 98966985769012)) (node (node (lf 62126769446959) (lf 131949851967552) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728715) (lf 9445795905419894161444) (lf 1728715) (lf 1728715)) (lf 3309861) (lf 702645108377616408))) (node (node (node (lf 1155085) (lf 8264916049926136627228) (lf 1155085) (lf 1155085)) (node (lf 97926681115941660810297348) (lf 9002893888271801679880) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 8560181064089500958776) (lf 16040927463) (lf 16040927463)) (lf 3490145)) (node (node (lf 1677893641) (lf 94562295398444) (lf 1677893641) (lf 1677893641)) (node (lf 1679437) (lf 6789140490831622602772) (lf 1679437) (lf 1679437)) (lf 132507192107241) (lf 1080953530968047640)) (node (node (lf 3825606695) (lf 8855337974269622157364) (lf 3825606695) (lf 3825606695)) (node (lf 135804250415303) (lf 7969786163542802956324) (lf 135804250415303) (lf 135804250415303)) (lf 70927023792239) (lf 116553870237750)) (node (node (lf 93091568025198314593337364) (lf 1008918475173527628) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832804045) (lf 9076626837863919976486) (lf 14832804045) (lf 14832804045)) (lf 3391797) (lf 8264916047727113371672))))) (node (node (node (node (node (lf 90119) (lf 83567179055128) (lf 90119) (lf 90119)) (node (lf 101167217803412) (lf 1008922873220038740) (lf 101167217803412) (lf 101167217803412)) (node (lf 8523620447) (lf 8560172046994641551398) (lf 8523620447) (lf 8523620447)) (lf 3408183)) (node (node (lf 10537246859) (lf 85766202310684) (lf 10537246859) (lf 10537246859)) (node (lf 8412670172896167502018) (lf 9445624753240890982408) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911047) (lf 1153022668267192376) (lf 16040911047) (lf 16040911047)) (lf 3260771)) (node (node (lf 3825410057) (lf 954857684640202796) (lf 3825410057) (lf 3825410057)) (node (lf 59928820162573) (lf 8560027921910960783380) (lf 59928820162573) (lf 59928820162573)) (lf 141303419347177) (lf 85766403637276)) (node (node (lf 7046750217) (lf 8855446060660679245876) (lf 7046750217) (lf 7046750217)) (node (lf 1108004270019068102) (lf 9076590807967389319204) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1720444884563640414) (lf 109955995164736))) (node (node (node (lf 872488965) (lf 83567179120664) (lf 872488965) (lf 872488965)) (node (lf 35737953558553) (lf 972886377069330459) (lf 35737953558553) (lf 35737953558553)) (node (lf 827459) (lf 8707908129171172032550) (lf 827459) (lf 827459)) (lf 3547567)) (node (node (lf 148437156880390) (lf 810733703289798684) (lf 148437156880390) (lf 148437156880390)) (node (lf 44535120453701) (lf 6124985642184786214924) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943819) (lf 9445624786226239815748) (lf 16040943819) (lf 16040943819)) (lf 3309941)) (node (node (lf 221195) (lf 1008905279020367918) (lf 221195) (lf 221195)) (node (lf 53331750395977) (lf 792714903646765076) (lf 53331750395977) (lf 53331750395977)) (lf 16443547829) (lf 1008892084880957468)) (node (node (lf 59926672416805) (lf 1080976068271767606) (lf 59926672416805) (lf 59926672416805)) (node (lf 123709622509781) (lf 8707745998485074772004) (lf 123709622509781) (lf 123709622509781)) (lf 3318163) (lf 1008916278633300040))) (node (node (node (lf 13221666949) (lf 7896107267041817853976) (lf 13221666949) (lf 13221666949)) (node (lf 4362575901) (lf 9002749773083725561864) (lf 4362575901) (lf 4362575901)) (node (lf 1876069) (lf 8707691961886615994416) (lf 1876069) (lf 1876069)) (lf 3211601)) (node (node (lf 86321931657363) (lf 7527172387765978988572) (lf 86321931657363) (lf 86321931657363)) (node (lf 57730333810761) (lf 972854491232206860) (lf 57730333810761) (lf 57730333810761)) (node (lf 130307497500845) (lf 8560262136579375169606) (lf 130307497500845) (lf 130307497500845)) (lf 3359103)) (node (node (lf 1351843) (lf 8456241198) (lf 1351843) (lf 1351843)) (node (lf 64327403610181) (lf 9002902902068126203924) (lf 64327403610181) (lf 64327403610181)) (lf 17249001705) (lf 1008913530458210348)) (node (node (lf 61026184060971) (lf 1080976068271767616) (lf 61026184060971) (lf 61026184060971)) (node (lf 778333) (lf 8707836070477622345764) (lf 778333) (lf 778333)) (lf 3244303) (lf 1008923970718318659))) (node (node (node (lf 1122313) (lf 8855446045267516456984) (lf 1122313) (lf 1122313)) (node (lf 1614019) (lf 7231952413996934955016) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 9445777897618454413360) (lf 16443547813) (lf 16443547813)) (lf 3227993)) (node (node (lf 7822230220957683957892) (lf 963856090620674076) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1044945627757707400) (lf 972867685371379726) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 70926084202605) (lf 9076861061328427384936) (lf 70926084202605) (lf 70926084202605)) (lf 89620398735384)) (node (node (lf 6912663591) (lf 1008905279020384308) (lf 6912663591) (lf 6912663591)) (node (lf 9003002018649834291348) (lf 7969741127546529169444) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1153056760913526968) (lf 963869287243235380)) (node (node (lf 16107577516) (lf 8855392028460266979400) (lf 16107577516) (lf 16107577516)) (node (lf 794717) (lf 7305703377987562766374) (lf 794717) (lf 794717)) (lf 3424553) (lf 8264843990133075312664)))) (node (node (node (node (lf 1138821) (lf 963853888912736280) (lf 1138821) (lf 1138821)) (node (lf 1098979476296204436) (lf 1080987064327864416) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 70925010280529) (lf 891803991053746214) (lf 70925010280529) (lf 70925010280529)) (lf 3359035)) (node (node (lf 10537246853) (lf 963856087935991836) (lf 10537246853) (lf 10537246853)) (node (lf 8412670172895966150788) (lf 8560262102494514708488) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 8707908139066776682552) (lf 15503777959) (lf 15503777959)) (lf 3309929)) (node (node (lf 10268876937) (lf 94566456229932) (lf 10268876937) (lf 10268876937)) (node (lf 100344827939107644646129676) (lf 9076536755975767752724) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1153054011597586608) (lf 85766403702812)) (node (node (lf 3825508361) (lf 112155286831158) (lf 3825508361) (lf 3825508361)) (node (lf 48934106603545) (lf 828752496758816804) (lf 48934106603545) (lf 48934106603545)) (lf 8658083905) (lf 116553870237760))) (node (node (node (lf 4630618117) (lf 963853888912801816) (lf 4630618117) (lf 4630618117)) (node (lf 3825639449) (lf 6124985639985762959368) (lf 3825639449) (lf 3825639449)) (node (lf 106994141370981130044981282) (lf 9445777892120896274470) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260741)) (node (node (lf 11812307080) (lf 954848888547098652) (lf 11812307080) (lf 11812307080)) (node (lf 48933703852103) (lf 7231862344203410636812) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315742797) (lf 1153029265336959044) (lf 7315742797) (lf 7315742797)) (lf 3277175)) (node (node (lf 10537304204) (lf 112155286749230) (lf 10537304204) (lf 10537304204)) (node (lf 1513262256791060552) (lf 9002803822876323872788) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 69826975031351) (lf 85770363232284)) (node (node (lf 90673421238059478307651596) (lf 1080981565829988406) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15101272279) (lf 7969885242734605287460) (lf 15101272279) (lf 15101272279)) (lf 3547567) (lf 954875276826345539))) (node (node (node (lf 1006706695) (lf 7822338305145354944536) (lf 1006706695) (lf 1006706695)) (node (lf 499765) (lf 7231871349203642138632) (lf 499765) (lf 499765)) (node (lf 7852630117) (lf 9445561724836340236336) (lf 7852630117) (lf 7852630117)) (lf 3375445)) (node (node (lf 86321931657349) (lf 8855337961075482624028) (lf 86321931657349) (lf 86321931657349)) (node (lf 119310502125765) (lf 828743699054886926) (lf 119310502125765) (lf 119310502125765)) (node (lf 1067481769849749676) (lf 9076861042636729712710) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3473791)) (node (node (lf 3557072901) (lf 963882476215304238) (lf 3557072901) (lf 3557072901)) (node (lf 102762974726248130400632900) (lf 9003056024455457079316) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577798329) (lf 4496818222)) (node (node (lf 11142328842871013457958) (lf 1080980466318344256) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 778267) (lf 8781695104366632828964) (lf 778267) (lf 778267)) (lf 3522841) (lf 123156242088032))) (node (node (node (lf 13490004103) (lf 6641602571436743295004) (lf 13490004103) (lf 13490004103)) (node (lf 1613893) (lf 8707691939896383438856) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 9445840948013237714992) (lf 7047274567) (lf 7047274567)) (lf 3391835)) (node (node (lf 1253511) (lf 94561624244268) (lf 1253511) (lf 1253511)) (node (lf 1663051) (lf 1153012772662198286) (lf 1663051) (lf 1663051)) (node (lf 62129722499121) (lf 9445840980998586548332) (lf 62129722499121) (lf 62129722499121)) (lf 918823944382414872)) (node (node (lf 126455045701766) (lf 918833285130879028) (lf 126455045701766) (lf 126455045701766)) (node (lf 103367511432038939215151174) (lf 9002758795676143108132) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1153055660596461752) (lf 1080962877555081268)) (node (node (lf 64324987412517) (lf 1008916276150272072) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241820701) (lf 9002803832771928522790) (lf 6241820701) (lf 6241820701)) (lf 3440941) (lf 6641602569237720039448)))) (node (node (node (node (lf 1138823) (lf 810731499434704920) (lf 1138823) (lf 1138823)) (node (lf 11437512781245968695334) (lf 972852292208517128) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 106390194929471084095537232) (lf 1044926379995037734) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3506491)) (node (node (lf 13758603405) (lf 810733698457960476) (lf 13758603405) (lf 13758603405)) (node (lf 12027736550504384708614) (lf 9445777875628221857800) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145189) (lf 9445795916415010439224) (lf 16175145189) (lf 16175145189)) (lf 3285391)) (node (node (lf 14563877001) (lf 900814491930394668) (lf 14563877001) (lf 14563877001)) (node (lf 1062962225558880396) (lf 7231871355800711905300) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7852679253) (lf 900805692213452828)) (node (node (lf 7046897713) (lf 131948912050230) (lf 7046897713) (lf 7046897713)) (node (lf 53332287332425) (lf 8781478931584518651940) (lf 53332287332425) (lf 53332287332425)) (lf 8657969249) (lf 123151745310784))) (node (node (node (lf 9463472261) (lf 900803493190172696) (lf 9463472261) (lf 9463472261)) (node (lf 499763) (lf 9445399573259522048008) (lf 499763) (lf 499763)) (node (lf 1876131) (lf 9445795906519405789222) (lf 1876131) (lf 1876131)) (lf 3211591)) (node (node (lf 10109185075051814354963) (lf 85770363125788) (lf 10109185075051814354963) (lf 10109185075051814354963)) (node (lf 48933166964745) (lf 8560027917512914272268) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315497005) (lf 9076861041537218084932) (lf 7315497005) (lf 7315497005)) (lf 3219847)) (node (node (lf 4362313753) (lf 131948911968302) (lf 4362313753) (lf 4362313753)) (node (lf 12396716473473078755400) (lf 7969822183543728963604) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 13798732086116386258998) (lf 94562496806956)) (node (node (lf 130304007577765) (lf 954873077803057216) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101272277) (lf 972867685371740196) (lf 15101272277) (lf 15101272277)) (lf 3293449) (lf 1080976068271767619))) (node (node (node (lf 4764852231) (lf 918817895323631640) (lf 4764852231) (lf 4764852231)) (node (lf 4362575929) (lf 8707610875103090622472) (lf 4362575929) (lf 4362575929)) (node (lf 15906709733) (lf 9445624775231123537968) (lf 15906709733) (lf 15906709733)) (lf 3539285)) (node (node (lf 117110136316053) (lf 8265060165114212745244) (lf 117110136316053) (lf 117110136316053)) (node (lf 119310502125705) (lf 1062930883167813646) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826572574767) (lf 1062968266563715152) (lf 69826572574767) (lf 69826572574767)) (lf 734172511369134104)) (node (node (lf 125906229436549) (lf 1008922871206674478) (lf 125906229436549) (lf 125906229436549)) (node (lf 119311307530437) (lf 9003083046053221351444) (lf 119311307530437) (lf 119311307530437)) (lf 16443580633) (lf 131952334995502)) (node (node (lf 62125695688749) (lf 117656200593472) (lf 62125695688749) (lf 62125695688749)) (node (lf 12765570287955020955674) (lf 8781713118765142343716) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3490077) (lf 6346382606463792283672))) (node (node (node (lf 900803497552822404) (lf 7527046286976412385308) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97926681115943860034904130) (lf 7969876220142187741192) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798663) (lf 8707746009480191049784) (lf 7986798663) (lf 7986798663)) (lf 3318163)) (node (node (lf 1761415) (lf 1008900880973807660) (lf 1761415) (lf 1761415)) (node (lf 1925323) (lf 1108015258624950286) (lf 1925323) (lf 1925323)) (lf 111225898279995991999184944) (lf 963853888912908312)) (node (node (lf 3825524773) (lf 1080962874132135988) (lf 3825524773) (lf 3825524773)) (node (lf 12618104422856315822150) (lf 7231916400593078714404) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 1711438234930348092) (lf 109962102112310)) (node (node (lf 64324987297813) (lf 8265105227498765598796) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101305045) (lf 8560118003799113007142) (lf 15101305045) (lf 15101305045)) (lf 3408175) (lf 7527046284777389129752)))) (node (node (node (node (lf 1335435) (lf 7896017195049270280216) (lf 1335435) (lf 1335435)) (node (lf 35737953558581) (lf 1062940778772611099) (lf 35737953558581) (lf 35737953558581)) (node (lf 17181712604) (lf 8707836071577133973542) (lf 17181712604) (lf 17181712604)) (lf 3408193)) (node (node (lf 7527046286980775231620) (lf 7822230220953321111580) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15503909063) (lf 9445831918823750402056) (lf 15503909063) (lf 15503909063)) (node (lf 1925227) (lf 891820483728162884) (lf 1925227) (lf 1925227)) (lf 3482023)) (node (node (lf 119309428007049) (lf 8265105209906579554348) (lf 119309428007049) (lf 119309428007049)) (node (lf 1654982) (lf 9002758786880050085908) (lf 1654982) (lf 1654982)) (lf 13724904574675183108148) (lf 954848888547205148)) (node (node (lf 10920940896786848202788) (lf 1008916274136809526) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 12691792317210438565960) (lf 7305793448880598712356) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 17248952545) (lf 10939777088))) (node (node (node (lf 10000375941) (lf 1008889885857677336) (lf 10000375941) (lf 10000375941)) (node (lf 417819) (lf 738665111048454152) (lf 417819) (lf 417819)) (node (lf 1990891) (lf 7305739412282139934768) (lf 1990891) (lf 1990891)) (lf 3375437)) (node (node (lf 29139004497941) (lf 963856087936139292) (lf 29139004497941) (lf 29139004497941)) (node (lf 44535120437257) (lf 9445525676248111906828) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307900154029) (lf 972886377069412422) (lf 130307900154029) (lf 130307900154029)) (lf 3441021)) (node (node (lf 1297089473536032792) (lf 116553870213166) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 16309215443) (lf 882786896194338836) (lf 16309215443) (lf 16309215443)) (lf 16577781975) (lf 963864889196724268)) (node (node (lf 129754184655012) (lf 109959619084352) (lf 129754184655012) (lf 129754184655012)) (node (lf 123709622395033) (lf 1098968476817162276) (lf 123709622395033) (lf 123709622395033)) (lf 3244301) (lf 1008922871206674499))) (node (node (node (lf 13355786375) (lf 954846692342661144) (lf 13355786375) (lf 13355786375)) (node (lf 565315) (lf 6789194527430081380360) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 8560262124484747264048) (lf 16443613413) (lf 16443613413)) (lf 3490135)) (node (node (lf 6641530511650192507012) (lf 8265096193911231774748) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 128106595131529) (lf 828752495148040206) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194347) (lf 9076861052532334362712) (lf 16175194347) (lf 16175194347)) (lf 89620398587928)) (node (node (lf 1026919682161262724) (lf 1080987063388209198) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 9003002018649834406084) (lf 6789149506826970382372) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17248886969) (lf 98960543318068)) (node (node (lf 4362477613) (lf 8265060189303468556360) (lf 4362477613) (lf 4362477613)) (node (lf 14765670602) (lf 9445804912619148918820) (lf 14765670602) (lf 14765670602)) (lf 3227943) (lf 702645109048705048))) (node (node (node (lf 42334217805837) (lf 8855211860285916020764) (lf 42334217805837) (lf 42334217805837)) (node (lf 97926681115943859833552900) (lf 9445615746041636225032) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 9445624779629170049080) (lf 16577798375) (lf 16577798375)) (lf 3514795)) (node (node (lf 3825410069) (lf 900814488306368556) (lf 3825410069) (lf 3825410069)) (node (lf 44535388921925) (lf 7231862348601457147924) (lf 44535388921925) (lf 44535388921925)) (lf 132507192107185) (lf 1080947480969371672)) (node (node (lf 3288653833) (lf 8265060178308352278580) (lf 3288653833) (lf 3288653833)) (node (lf 14564384967) (lf 8560081973902582349860) (lf 14564384967) (lf 14564384967)) (lf 14093889002893308969054) (lf 123151745310774)) (node (node (lf 101716973625493) (lf 1080976069211586636) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832803997) (lf 9445561719338782097446) (lf 14832803997) (lf 14832803997)) (lf 3424565) (lf 8855211858086892765208))))) (node (node (node (node (node (lf 548871) (lf 900803493190025240) (lf 548871) (lf 548871)) (node (lf 134152768102564) (lf 1080980467258097748) (lf 134152768102564) (lf 134152768102564)) (node (lf 8523604055) (lf 8707745999584586399782) (lf 8523604055) (lf 8523604055)) (lf 3424567)) (node (node (lf 11610988683) (lf 900805692213280796) (lf 11610988683) (lf 11610988683)) (node (lf 7822338331541218279556) (lf 972852292208951304) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911015) (lf 8707836081472738623544) (lf 16040911015) (lf 16040911015)) (lf 3309923)) (node (node (lf 5972893705) (lf 963864884029161516) (lf 5972893705) (lf 5972893705)) (node (lf 59928551661581) (lf 8707601874500905631764) (lf 59928551661581) (lf 59928551661581)) (lf 132507057856689) (lf 810737553593761820)) (node (node (lf 3825606693) (lf 1008905281033994292) (lf 3825606693) (lf 3825606693)) (node (lf 1777753) (lf 9445525689442251440164) (lf 1777753) (lf 1777753)) (lf 2105473) (lf 112161125400640))) (node (node (node (lf 1409359877) (lf 900803493190090776) (lf 1409359877) (lf 1409359877)) (node (lf 3825655833) (lf 127550328799259) (lf 3825655833) (lf 3825655833)) (node (lf 942183) (lf 8781695105466144456742) (lf 942183) (lf 942183)) (lf 3178821)) (node (node (lf 11879424137) (lf 85766202376220) (lf 11879424137) (lf 11879424137)) (node (lf 48933166964805) (lf 6125057699778824273932) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857723322570) (lf 972885277557784644) (lf 130857723322570) (lf 130857723322570)) (lf 3162487)) (node (node (lf 1286173) (lf 98964502642734) (lf 1286173) (lf 1286173)) (node (lf 62127843418185) (lf 7969786154746709934100) (lf 62127843418185) (lf 62127843418185)) (lf 16443416757) (lf 1080953531236483100)) (node (node (lf 90671650296583557193433100) (lf 1008922871206674486) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119311441764553) (lf 9002893903664964468772) (lf 119311441764553) (lf 119311441764553)) (lf 3449251) (lf 1080973869248479299))) (node (node (node (lf 13221798021) (lf 8265042148516679974936) (lf 13221798021) (lf 13221798021)) (node (lf 532541) (lf 9445471630853560107016) (lf 532541) (lf 532541)) (node (lf 7315726437) (lf 8781478938181588418608) (lf 7315726437) (lf 7315726437)) (lf 3244369)) (node (node (lf 99516071190675) (lf 7822320292945868685340) (lf 99516071190675) (lf 99516071190675)) (node (lf 48933703852041) (lf 8707836057283482812428) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080994218402152652) (lf 8707836089169320017990) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3383707)) (node (node (lf 1368227) (lf 963880277192015918) (lf 1368227) (lf 1368227)) (node (lf 48933972254741) (lf 972858889278717972) (lf 48933972254741) (lf 48933972254741)) (lf 17249001689) (lf 1080958479508570156)) (node (node (lf 26941189316623) (lf 112158642372672) (lf 26941189316623) (lf 26941189316623)) (node (lf 761931) (lf 9002983975657512042532) (lf 761931) (lf 761931)) (lf 3391763) (lf 1080981569252753494))) (node (node (node (lf 4899151881) (lf 1008889887871205400) (lf 4899151881) (lf 4899151881)) (node (lf 1630403) (lf 7305739390291907379208) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 9076861030542101807152) (lf 15369543845) (lf 15369543845)) (lf 3277145)) (node (node (lf 7822230220957885309060) (lf 8855446047466539712540) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8560262138234951729288) (lf 1044925280483049486) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129856946257) (lf 9445795942803289505896) (lf 62129856946257) (lf 62129856946257)) (lf 83567380529176)) (node (node (lf 88859811120685952352403462) (lf 1080962874132054068) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1761367) (lf 8560036937906308562980) (lf 1761367) (lf 1761367)) (lf 1153056760913395896) (lf 963869282075697204)) (node (node (lf 3691421747) (lf 8265105225299742343240) (lf 3691421747) (lf 3691421747)) (node (lf 6510321693) (lf 792724799251415078) (lf 6510321693) (lf 6510321693)) (lf 3457321) (lf 8855139800492854706200)))) (node (node (node (node (lf 1204357) (lf 1008889885857529880) (lf 1204357) (lf 1204357)) (node (lf 65424767508519) (lf 882780298318929928) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288977) (lf 7969885243834116915238) (lf 6510288977) (lf 6510288977)) (lf 3391803)) (node (node (lf 11610988677) (lf 1008892084880785436) (lf 11610988677) (lf 11610988677)) (node (lf 1630279) (lf 8707836055084459556872) (lf 1630279) (lf 1630279)) (node (lf 7584161865) (lf 9445777902016500924472) (lf 7584161865) (lf 7584161865)) (lf 3178861)) (node (node (lf 12416393365) (lf 7527172396562072010796) (lf 12416393365) (lf 12416393365)) (node (lf 130305886822541) (lf 9445471637450629873684) (lf 130305886822541) (lf 130305886822541)) (lf 7986913395) (lf 89620667170844)) (node (node (lf 7046897701) (lf 116553870213174) (lf 7046897701) (lf 7046897701)) (node (lf 53332287348809) (lf 7969822192339821985828) (lf 53332287348809) (lf 53332287348809)) (lf 70927023743073) (lf 117653516083264))) (node (node (node (lf 2483200005) (lf 1008889885857595416) (lf 2483200005) (lf 2483200005)) (node (lf 4362543129) (lf 6789068426640514777096) (lf 4362543129) (lf 4362543129)) (node (lf 1892581) (lf 8781713119864653971494) (lf 1892581) (lf 1892581)) (lf 3293509)) (node (node (lf 1441932) (lf 963856087936057372) (lf 1441932) (lf 1441932)) (node (lf 57729796874311) (lf 7305649320498383061004) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584194637) (lf 8560262135479863541828) (lf 7584194637) (lf 7584194637)) (lf 3309943)) (node (node (lf 120956816359564) (lf 116553870131246) (lf 120956816359564) (lf 120956816359564)) (node (lf 1513271052884082760) (lf 9076590799171296296980) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 65427854778423) (lf 94568939110444)) (node (node (lf 90673421238057828838834188) (lf 1080987063388209206) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564384969) (lf 8560181053094384680996) (lf 14564384969) (lf 14564384969)) (lf 3178761) (lf 963882476215304259))) (node (node (node (lf 2617319431) (lf 7896125281440327368728) (lf 2617319431) (lf 2617319431)) (node (lf 4094009373) (lf 747672310303211528) (lf 4094009373) (lf 4094009373)) (node (lf 7852564549) (lf 7969876242132420296752) (lf 7852564549) (lf 7852564549)) (lf 3391829)) (node (node (lf 99516339658901) (lf 900805695837372444) (lf 99516339658901) (lf 99516339658901)) (node (lf 128106595147973) (lf 882786895388639246) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080994217999302828) (lf 9445795924111591833670) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3506559)) (node (node (lf 88255274414894044026257412) (lf 1008918473160097838) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 102762089264516544363790356) (lf 8781713109969049321492) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17248985321) (lf 112155286855726)) (node (node (lf 1450033) (lf 116556688949312) (lf 1450033) (lf 1450033)) (node (lf 680011) (lf 9003056033251550101540) (lf 680011) (lf 680011)) (lf 3375389) (lf 123153758814275))) (node (node (node (lf 10268778629) (lf 774704901438930972) (lf 10268778629) (lf 10268778629)) (node (lf 46734412161093) (lf 9445561702846107680776) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 7305793459875714990136) (lf 7047274535) (lf 7047274535)) (lf 3440987)) (node (node (lf 1761433) (lf 94562295332908) (lf 1761433) (lf 1761433)) (node (lf 7181279307) (lf 972885277557686286) (lf 7181279307) (lf 7181279307)) (lf 70926084153425) (lf 918817891968114712)) (node (node (lf 126455045701766) (lf 954862082686713908) (lf 126455045701766) (lf 126455045701766)) (node (lf 12617996333166656897094) (lf 9076545771971115532324) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 8658002029) (lf 1080962874132160564)) (node (node (lf 31339638464533) (lf 1080973870188331080) (lf 31339638464533) (lf 31339638464533)) (node (lf 761933) (lf 9445525690541763067942) (lf 761933) (lf 761933)) (lf 3457325) (lf 774702702415675416)))) (node (node (node (node (lf 1204359) (lf 810731500105793560) (lf 1204359) (lf 1204359)) (node (lf 1396180759429439538) (lf 747687700647411739) (lf 1396180759429439538) (lf 1396180759429439538)) (node (lf 140752589652184) (lf 1062940778772955174) (lf 140752589652184) (lf 140752589652184)) (lf 3522875)) (node (node (lf 13758734477) (lf 810733699129049116) (lf 13758734477) (lf 13758734477)) (node (lf 14430052551) (lf 9076861008551869251592) (lf 14430052551) (lf 14430052551)) (node (lf 15638241481) (lf 9076897063737167347768) (lf 15638241481) (lf 15638241481)) (lf 3375473)) (node (node (lf 14564139161) (lf 8265060173910305767468) (lf 14564139161) (lf 14564139161)) (node (lf 1062970472097464460) (lf 747678907372978196) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7852679221) (lf 918823944650850332)) (node (node (lf 7046832137) (lf 8456241206) (lf 7046832137) (lf 7046832137)) (node (lf 53332287332377) (lf 9002839860469435924516) (lf 53332287332377) (lf 53332287332377)) (lf 8657969217) (lf 131952334995520))) (node (node (node (lf 10000343173) (lf 918817891968090136) (lf 10000343173) (lf 10000343173)) (node (lf 499755) (lf 6125057697579801018376) (lf 499755) (lf 499755)) (node (lf 1925351) (lf 9445804913718660546598) (lf 1925351) (lf 1925351)) (lf 3227975)) (node (node (lf 1220755) (lf 900805692213428252) (lf 1220755) (lf 1220755)) (node (lf 57729259986953) (lf 9445471633052583362572) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016382146554406048989228) (lf 9445795923012080205892) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3375485)) (node (node (lf 6509797401) (lf 8456159278) (lf 6509797401) (lf 6509797401)) (node (lf 5839167571) (lf 8781478922788425629716) (lf 5839167571) (lf 5839167571)) (lf 13798700558169410289718) (lf 900814494413422636)) (node (node (lf 130304007577741) (lf 963880277192015936) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564368585) (lf 1044925280483409956) (lf 14564368585) (lf 14564368585)) (lf 3326217) (lf 112158642372675))) (node (node (node (lf 4765048839) (lf 7896161310237346398232) (lf 4765048839) (lf 4765048839)) (node (lf 4362543153) (lf 8781397851398063046664) (lf 4362543153) (lf 4362543153)) (node (lf 16443580645) (lf 972874282441506864) (lf 16443580645) (lf 16443580645)) (lf 3359063)) (node (node (lf 99516339626117) (lf 8855355975473992138780) (lf 99516339626117) (lf 99516339626117)) (node (lf 128106595147913) (lf 1098959680723648526) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826438324271) (lf 1153040260453302352) (lf 69826438324271) (lf 69826438324271)) (lf 702645109250031640)) (node (node (lf 810742502000967812) (lf 116556688949294) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 134704738771141) (lf 9445804903823055896596) (lf 134704738771141) (lf 134704738771141)) (lf 16443580601) (lf 10939777070)) (node (node (lf 4362477615) (lf 1080987063388209216) (lf 4362477615) (lf 4362477615)) (node (lf 1810643) (lf 9003074047650059616292) (lf 1810643) (lf 1810643)) (lf 3522845) (lf 702645107840745496))) (node (node (node (lf 1006739467) (lf 7822194192156302082076) (lf 1006739467) (lf 1006739467)) (node (lf 97926090784102505085681668) (lf 8560172030501967134728) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798631) (lf 9002893914660080746552) (lf 7986798631) (lf 7986798631)) (lf 3375457)) (node (node (lf 117657945915526) (lf 810742495222071340) (lf 117657945915526) (lf 117657945915526)) (node (lf 1663115) (lf 6125057704176870785044) (lf 1663115) (lf 1663115)) (lf 111225898279995991998988336) (lf 1008895936929988632)) (node (node (lf 2617548809) (lf 98964502741044) (lf 2617548809) (lf 2617548809)) (node (lf 12618104422856248672326) (lf 7305703376888051138596) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1711438234393477180) (lf 109955995164726)) (node (node (lf 93089501971846011145191444) (lf 8855401037858544992332) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101305037) (lf 8707691956389057855526) (lf 15101305037) (lf 15101305037)) (lf 3457327) (lf 7822194189957278826520)))) (node (node (node (node (lf 1335443) (lf 8264952076524132401176) (lf 1335443) (lf 1335443)) (node (lf 3825655861) (lf 972878680487821339) (lf 3825655861) (lf 3825655861)) (node (lf 17181712600) (lf 9002983976757023670310) (lf 17181712600) (lf 17181712600)) (lf 3473729)) (node (node (lf 148435076464646) (lf 7896017197248293535772) (lf 148435076464646) (lf 148435076464646)) (node (lf 14430036103) (lf 9445840926023005159432) (lf 14430036103) (lf 14430036103)) (node (lf 7449976939) (lf 7969885260326791331908) (lf 7449976939) (lf 7449976939)) (lf 3178869)) (node (node (lf 972878684850651272) (lf 8855446056262632734764) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1949898) (lf 9445480644649884631060) (lf 1949898) (lf 1949898)) (lf 16443662549) (lf 963859940924637212)) (node (node (lf 10920940896786848202760) (lf 1080973869248479286) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 12691760790363645214744) (lf 882795692287361060) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 17248944352) (lf 8456265792))) (node (node (node (lf 11074117765) (lf 1080947480969347096) (lf 11074117765) (lf 11074117765)) (node (lf 1414163271698956314) (lf 7969732104954111623176) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 1925283) (lf 828759093828583472) (lf 1925283) (lf 1925283)) (lf 3457357)) (node (node (lf 46731190542357) (lf 1008892084880932892) (lf 46731190542357) (lf 46731190542357)) (node (lf 57730333745221) (lf 9445561705045130936332) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507057823949) (lf 1044943972181082182) (lf 132507057823949) (lf 132507057823949)) (lf 3473789)) (node (node (lf 1335331) (lf 117653516058670) (lf 1335331) (lf 1335331)) (node (lf 14430134419) (lf 7969876226739257507860) (lf 14430134419) (lf 14430134419)) (lf 135805928259798) (lf 963864884029186092)) (node (node (lf 1062946280693858444) (lf 954875276826345536) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101272217) (lf 1107975676206120996) (lf 15101272217) (lf 15101272217)) (lf 3260685) (lf 1080980469741125716))) (node (node (node (lf 1368199) (lf 8265105198911463276568) (lf 1368199) (lf 1368199)) (node (lf 581699) (lf 8560081958509419560968) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 8707836077074692112432) (lf 15906676933) (lf 15906676933)) (lf 3539287)) (node (node (lf 7822122132367603810436) (lf 954848891365916700) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 128107668906121) (lf 882795691481792526) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175194343) (lf 9445795934007196483672) (lf 16175194343) (lf 16175194343)) (lf 810737553325326360)) (node (node (lf 8412526040113556504708) (lf 123153758814254) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8117540287063797563540) (lf 7231871364596804927524) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17248755897) (lf 900818892459933748)) (node (node (lf 62126769446957) (lf 8855355999663247949896) (lf 62126769446957) (lf 62126769446957)) (node (lf 1810525) (lf 9445831934216913190948) (lf 1810525) (lf 1810525)) (lf 3309863) (lf 7379400274593406222360))) (node (node (node (lf 9887652997285959254020) (lf 774704906270769180) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 117111747322053) (lf 891787498379329544) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257863) (lf 972878680488017976) (lf 15638257863) (lf 15638257863)) (lf 3162467)) (node (node (lf 5972893717) (lf 1008900880973873196) (lf 5972893717) (lf 5972893717)) (node (lf 42336231399437) (lf 7305649324896429572116) (lf 42336231399437) (lf 42336231399437)) (lf 141303419363561) (lf 89620399243288)) (node (node (lf 7046832167) (lf 8855392017465150701620) (lf 7046832167) (lf 7046832167)) (node (lf 135804116164807) (lf 8707655926492527198244) (lf 135804116164807) (lf 135804116164807)) (lf 1720445434923499630) (lf 131952334995510)) (node (node (lf 134702591025317) (lf 8265105231896812109908) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832738461) (lf 7305793449980110340134) (lf 14832738461) (lf 14832738461)) (lf 3506485) (lf 774702707247513624))))))
set_option maxRecDepth 524288 in
private def p22372 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e7c58083470206210c1cf8da906be149c334854f07ea206433a8bc1108e087c357858b084d108e23f826705ae0a841c18bbf05a62ed45c6836701f204340758b010bba2d8c6c984770eea1ddc211806f02f62e7c0108b7908b20bdc24d8501063d17760a3865c814317740504dad821a01d21b2c535147a2edc5d583650ac215742a68557176a2f045df8bbd08ea0dac28781131a462d8c02b8d850c6a18ec31986b50cea1acc31486af0cc214c4249807505ba2e7c1a28d158b160e72249c023007635fc5cf436597562e3468a849305be2ed40b88b6302122ed46d78b8d1b5a2ed45c685451782107c12c841110790d8e1b183d706c9108e1a38031073e198c33486b50cea18a4357827b084614da68acbab1b5e2e3468a8bb51a462d8c03a80371602040c6d485411b5b36b45df4d1584be152c2aa8bbf177a143c03a8023007600dc5cf8b01089e07cc1a5827b1a2a14726d7cb8d01f204540868bb51a462d8c6d68bbf00e636ba6d6c47900ae0dac1078dad1b0936be5808bb5171a15142a08bc1083e2ef4106841103e625e26d6c63b0c6619d435986af0cc214dc6ca850f177a153c5e04dab806e01d26d4cb01171a2ef410681f31031369e07f8b009b4b03fc5da4da386ce03da145c2650515368601b80fd1601367e1fe812e9b0f18a435a80571b0d36761ed83849b370bcc18f45338ab6152c2aa8bc1177e2ef42bd850f0a65364e1078383177d363631483470d6a198c1d14d75893e12da169c47f04ce0b4c6ba437b84ce11f4169837a9adf11c41484535976e14d42108423088a36345df8d9b1772364c5c685610aba155c6918bb517822ef45b1844f009e2e7c6ce847f08f62eac5dd8d8506d615ec6b74d9d82fa2de4283804f09360b3c5d58d8506d618ec33a86af0a6215ec5dd84a109c1366e2268bbd0aae364c5c64d99820e365620883a09adf18ec6b785309b1701446c24535976e14d422a8d93171a15842ab8bb5177a348c5b1804f02fa2de42838d8b173e36545d5847f1b2f0b3c24d4d959b1a2efc6c98b8d1a462d8c23b804f0aae2ef4287855d178215845da8d8506d6365431d847b0cea2eec357857b0a61362e0148d8b1afd365629a8d8d1b262e346918b6302fa2de42838bbf08ee013c0a18557177a143c2ae8bc10ac22ed412f8d8506d618d431d86b50cea1a04357842d0a6212742bd84e11775364e0c08d919a462d8a6c6c47d1b1935be33a86ae8a6b2ee46b78b63030214d268acd150c5d363e35986a69adf35bc23f81709b1b15346c64d8b8c521ad42d8810700d135be5dc8bab04be362c235848108f611f45b18bbb177e050c0c0849f171a15842ae8557176a2f045de836b0af6143c6b74d8b9b1614d26c6cb8d1b1706040b88b629b0f18d42ef4539821e347a16cc26505b114d65c6855d0aae361a213c539084e14d26c4c0291afd0b6602282d89b0f2f042b78bbc85b30b641454d8584be11d41b582929b07342c31a45a18b42189a6c0c43d09c135fe12e844f068a09ea2edc26705a2176a6bec34704f50d5e23183571a7d16d633a85b49af704546bcc05900e917762ee8d778d5617126bac37d054135ce14b83849ae30fd420c465d80c619726b7c42d0a621a0435a86a89adb091c12888f69ad7051401f81569ad308b410f82291049359e179831c9acb02dc06e44cf8776132e2ce841e87670fd41d984188863133c21884ca9ac706b46b0c6bf0bdf1a742f74acd82122b326afc46702bd3576217843109c1353e05b80e28197032c6a74d5b87ee10626acc41907b20c6a6abc26507ea0fdc1464617847e189430b4d55842e354e36586078d62181a6a8c26508c60a341fe835b0261353e1fe81309a9b18d435a86a08b43168431982908bbf11e4148c25f0521169634a86a2852b177c2d2863b05290de605c83790681352e243805b02d93526147831c9a8f168431982909a8b34e43214d43869a350635e86518d62194269fc26505b6176e01d828a829f05042ed814e9a7b091c2b94d3b84ba09e269cc6b30c6534de12e844b057609e269ac0ff068e2162699c0b701bd34c61fd827f062534be12884b50aed34b61f08395082933d61f784af19e934ae69589d90b12275a695c5970b1a2832073c8650b2e20f2070c0e1001e039a0ffc145007211940ff815c9a5301141434d2799e219da2e5c6b10b95349622d849a86f70dec1504d23828e12040b64d2187f60c5a68fc0b701ed34760a381689a3709940a280470041346619c83dc9a2f0fec1ee4d158b4a1a92689c467008e0a22688c6750c5d199e34a86669a1f0bcc189416f891605ba0b8c14702e133be1fe8cee9a1b051c32e46918c561aac2de46018d561a422d6c5ad0c01342e35a86288cbb12340b746578d8e195a2f5c6bb0bd5196e33e865c8b4f169c32d4d098cba19f430445db8c5e19d42ed4d078c521ad4331409b87fe026a34dc69b09ed1b162fe86b10d791a6e36286c70d2d16a62d4869a9a03093c6804d0599e21ada2e8c6bb0ba1340e67f825a8bf71aec2fd4cf3866e0dc227cccf309f134061f984b10aed33fe35c861c99fb033c0984cfb81aa047a67cc6d104b6188e2d686228cff168433f842c8bef1a742fb45f38d8e17ca67bc33906c133d627b857719e71a6435cc6bb0d7133c636386c48137026c09945ab8b561752677c0d10261) (ReplayFast.packedGroup 6 0x14c602c8538852b0a5432780590a622e3426d8b010b7a0df46d24531852a03e432780591b4201d214ac5dd0a6218bc1be8bb50c522e34327811300b20a5403a84db007600d45808b9f15620d1c15f81291086367c3ef46298c520a52317c62f16c5197602c84748c5f14c432782950cba16f602c811300ea003c07b45318a62193c224c44900b20a5c68f82a3052a193c1688b9f089611bc16a8bb5160209ec31786750d1a1244271862b0d5616f40bf8b7900622b8c32780a7156201dc094853380fe068c0f24449852a193c089865c86af0f6418f429387aa08fc224867284f700c4299416d82da09ec5da8da7016e193c02c8357052a2eac13d8bb5056605b407c846d04be029c6d18ab115c60a4c319c0770b8b18dc35585c5013d1856099860d87b20c721abc60d052a05fc5bc427b9756193c14a86a70d020d5c14a8bab08da097c327866916021a8c5cf80310ab209ec5de45d58baa08fc224c67d0c2910460a38d4a86af193c14a844908962ef41ab8b9e82db193c0b6810d0d02183414a8bab0d262ed4159864f02da00dc236825f00b202dc6d182930c661acc330839f07420d0c699853902fe2de420880a7178204cc2a483d707091a06340860c8d430ffc099469382da19a632780370d262d8c3348b8d00b235ec1d785388d27193c02d811b006e02dc6bd83af01ed150e094808082db05b4327811317561a841c3869316c605b4580864f0d522efc2a4854317822ef41a486ad16f2029c20f8ab1082204a442c8d9f0fc91ab60bf82948d530a54159836b1b0a18cc3598661073e0d245de85531b2a2f0218bc2f3062d1a863278bb5052a2eac35086a785521a8c5cf46a1976a2eac580864f052a11b412f86a1177a11243518b9f006209ee1a5827a8d4700ec16d8d7a8d4315640b6427b84f6351c31346938c9e1a1602d8d1c8d030a5432ec183171905b65d5816d052a2ed45c6862916022e3432e8bbf0c9e05be02d816e8cbb0a54159864f06d6361431a86330d6a1acc2dd8661073e0d0c1a48347177a2e7c231826500760a3417d864f0cba2de40538ab115c600ac0948077010119760ca829482db193c0b68115171a0a5431482950c9e2eac1548b9f00760a8c31dc05b00e905b65c6829502da18a60c18b6282db2c0432781150d022e7c5d5865d02da2b8a13cc68d092105b601882950896193c02c846d04be05b431a863b0d6a19d431485bb0d1a09e424882fb09c6029c558812900ee0c1c03f8bb9034610c20b6c1471ade05b42438bba8d03193c1ab82db1b5119a60c182948cbb2e3414a819516f1193e14a8a3d030a18365b18169828e017c0b445af8c661acc2d780688b871aec327453384ba112c6be45318bba2d8a22ec45d098d12b612e827a8927017c0b7c14702dd0d7e236829086b312842634295976e0d7c151829506b215842ae8557176a2f040308493147a136c0898b0100ea00ec5cf8363083e104469a4493852a0d7c1518bb708fe0d642ab8bbd095a15745e08561176a0b045cf8459093605f45bc85070925136e08c8daa85a70184169437b84ce01841bd44ad976e0a5423f8b63084f018c0b84359976e0a5423f826706be0a8c5c6853316c6050c298805d05420d9c6c98359176a109c222845908ae11545cf8bbd177209741a2817b16f218345df850f09b611dc29b86a90d6a1a04314842d095a09f226dc02d014e2ac2213cb8d0a662d8c14a8bb708fe0d7c15182670a6201741508d9306ce18345df847702f6126c5bc84e30a0e14042858bb917762f0424f857b084e170c26d460d852a0d7c1518bb708fe099c298805d06f70e0c1504359971a14cc5b18295176e11fc1af82a304ce14c402e82a11b260d9c1bd8bbf08ee15545de850f0a6e1aa435a86a10cba0d645cf8b0103e61832298c5330a622d8a2e1c6ad0d2a1a4a299cbb7052a108e0318d22852b0a54211805914791206280849a88470a545d5835f176e0ad45da856108450a565d5835f05462edc14a8561176a0ad41538a3d173e00ec23ac11300e90a565d5825f06be0a8c5db8b8d08ea2ed41538b9f08b214cc57180550b86126c235848108f611f45b18bbb177e050c0e4836b041e0a540b345c38a020c82299cbb7171a2de42e184810a65170e5bc8b8d02e214ce0bd8b62893b0bcc1ee4475971a2eac1af82a3176e152c2aa8bbf177a11d428785c3147a19a45bc8359160207cc32e8b9f0c1a1a7c35986a7093a120423d8b631776083c299449d8aaa2ef40f98bab0a962efc23a825f1a462d8c10781430a962efc2aa8bbd0a1e113c30686a30d3e1a5435986850d4e10b4299849d177614042704669976e05ec6c8465d8076116469f83b900e91836227834b0a39170e5c6818116c6348c5db45358d66170a1acc11b1b550b6622c835905b10e06363860d047d0d7e1af8061070114c651e81811719124e2b78bb887030d7c02c8bb706be0e045d58a3d0ac215742a68bb517822efc6c5836b0c661acc3308d98870301645c683811479108e5c6838180be06045b1436588420a421afc535147a2edc1b2826708fe0b5c150836706be15842ae854d0aae2ed45e08bbf177a143c0898d2300ea2d8c01d8037092611dc5cf8b010c5e18a41a386750d6a1abc3318d150a610d7e23f826705ae0a841b38b8d05a60e0c1c08bb5177e108c03a803b006e)) (q (ReplayFast.packedGroup 6 0x1684151846f0bbe18dc6bb8d390d12014c0538ab5013e01dc556844b092213bc2af8ab68b43177c31b8d7700a6029c2d08183156916e65ce8baf00a6029c2dc8aae95d30a8c16d8b65175a014c2ef86371aee2ace0538aab156514c603f80a1070e0b842988ad915ce2b84237829500b205b401d80a10546103c14886370c7234e432386670d120cb422382fb15d2117c1468343074628f608480ff15ba14e45654531814201fc1c382e1054605b451e8b6716c2015423682910c6e18e469c86470cce1a242238b6908be00ec207832d05f60a341a183a3021203fc5ae853115ed28f6050807f070e0b841518053147a2bf45d785df0c6e35dc55ac0a715562ad257ec16d01420a8c5c2803b00b2029c57e85df0c6e18e43238667081e0ccc19684ef09d60bec68f8b0707460e7407f836b161e15245864b0786860a3422f8463160e0d245eb4afd9a3e2abc03b83870d66014c35d8aff01fe00ac2e08b8905f60c143308bb10746117c1a1828c947b01fc050838705c20a8c0b68a3d17222ebc2ef86370c72191c333803b081e042419683a305f60d0c146845f014e2f2c1828ab4947b01fc51e4447888e13ac2484aab80ee027a51ec0a10546014c053818317162aac3bbc6330bbd01fe05082a302da0b54168807f16ce2d94053840f16be2a9c12b877680ff028416882d5054605b403f8ae715ca2b7c0538a3d154101fe05082d105aa05b4029807f17862e8405385b9156501fe05082a302da01fc5c2805d1a3e029c0298b8d014e16e4551864b881e03fc5c745b980ee1a1c5c4862680ff028416882a302da2e1402e8d1f014e2ab457e802b00ee014c20781290b820bec1828ba5171216e4321807f0666068c27184308b830cb404085c10c952e3655a8303005a01dc5c68b8906860d1c2dc8b05010200dc0938d32971b01dc1818b8917192e3e6c6827a971b189c13b4b898a6a027a5c2c07301412de66c3868696c734e42ef4b0387ee0c422d0cb91155616845c44687805a1a1a580c03b08b20a22237c46f08f22eba57dc03b15c7017403a4ab1978605fc5bd446b88d62e445ae817f16e51686016868708da168251ec40f11330c0c3bbc02d0d0e1dd619686c78c8e18aa35dcaaf02522bfa35ac45f062d1ace2078bac8d63017433846af88f60c82356c48106411aae27d849a8d532ebc5b0817f16ed0286050800f00b203dc03780a084af2a9c1818b5e8143028402c816d04ae19c403a8d7b01f2044c0868625171e2e2c57d840f055a279c1b58b9909262d742ef86390cce15041d18349172d095e6bd82568d271a542ef468d890a0a8212bc0a100b205b434682570d2601d40898add171e2e445c58b730d4f0154207869d88da13c414886959a8a0cca349c68d0c4a05b412b860d0142016403a80a7022604345558b8f15f604bc094840f11951a36050805902da0a8433984850c9211d45ca8add171e2e445ae81c9081e0b144a44687860634da341c3db063919f617b80208ceb19f45bd45d9810a008209ec077025200ac040813d0bb216fa22bc3f9025d095e33a8bad055e2f0a050c05900ea35ec07c810d0142115c12b467d86d62e1212bc16d0cfa0c8431286830d0e103c235847b0d1a2d6c12b89b88d1b05ec57c8b770bbe18dc31c86470cce0ccc271849b08b22dd41a383a28d071a0c343cb6502f62dea341c2ad16ee05ec5b0467d8ce211ae235866f830606545ad464986ae1062235cb7d02f62d9a050c0590142115e339832103e7121c0b840a180b2029c03a810d1af6086c0b680a106421894306812f08d6120422c845508ae0c6410683630c9219bc2078b0315662f1c09481f3113119be46589dd12f2278c0618aa306062bf2324c649175a0a945d0464985720ab45ce446b88d62d940c18bc288d7103c33a88cb0286060c58281291569050e57b8129154d028614782a10ce211ac21784850142050c0c18b64828703e40b6840f058a050c27183330c8a19240c18d0b0cce2bdc13d83a316be0d0c145414382da0b140c18b6b09d226ec111899e81432b9c5b38ab50cde2f340298077039202840a1467b8fce04e441f4675858a0ab45d74673891a0a82338c47f054119be5b38baf041e0dec5e846258c1a1062240c47b090109f628184e082570484095427584ba09d213bc25d04ed059e12e827c8287050c0b3427b857e09ea305c6250c15175e31285d68b9b18942e646118cfa1842329c67d0cf5190633e86528c3319f432045c18c3217022dbc6190b6d002633a80088c7f1a7431f45e78d3a179a2fec6b10bf9179635885e48c1f1aec30745a38d76168a05ac6bb0169184e36386128c071b1c30145d98d2a1762323c6ab0c8d16ee35a85ba885b1a1c216466d8d0610b21eac66f07a919ae33883d48c2719ac1ea46118ce60f52307c66d07a908fe308823e8b8f184c11f45a38c1e08fa05ac5c7016900262d180088d0301546b7466987f21062327c3a51ae10de60a28d5e84d709ac1bc45df80ae177a244c2651a5105ae0a3816a82bf05140af415d828a05720acc14502b1056e0a2815a850f0994143428d84ca0a32150c26705410d06135834082af05140ab428984ca0a22142c26505090dee244837a8c5f017c691462984ca344a14ac05500ae2b620b6c295175605b402a8ae2889303a401042958bba2d8c32784490529) (q (ReplayFast.packedGroup 6 0xae0158c6703fe0b6416a82df19ca05fc0168c3285b307fc0158c671af600e416c8bd8863319441ea41ff8056319c0ff831919ca05fc1b2c5dd18650c660ff805d06322f6401c802b18ce116c16b83a102ba01d4619823106c90ffe04b829483ff337466681ff19ca0acc0158c6715ea1a9c66c41ff86322f641d08c33007207fc0158c6702f6197464943a180b6348a1a3c45b02b507fe666834700da0c645ec80390056319c1708d2308b630cc0ae81ff06cb05ec64941ff868e32d4151831917b233740ff81fd19d62d4c227803106c90d1e66e8cd915ea0154207802b18ce0a8c16882dd199a1a74672432f87f60c5a18cc02b05b2319a18ac34709590b660c5817319ca09663178c328103119c0ae402b99b20204619802b00b6096465a82bb08dd096612c86a319b9096601580811866016c162846e80570204619841119d2016c57a802b199a1a0431a86371a16191c0538ac919b2348c0b88ce5085e13a4343832f196a0bec01d828905b6112c66e413d88ce056a015c31519b20204619805b0056103c66e82d506fa19ca015c2d916a604a457a8cd9010230cc015807700f6016c2e082fb060632d401d82d1050e19cc6cf864f1195020657a825919b2029c564813d19ba0b645a980ff0252103c0158319199a016421080810b7e199c1ff81131926060c1d08ce506ce19c21ffc7df08ae211a040c2d916a6029c564802b15ea01dc0948cd90a86020465a82fb0c522c045ec817919c90c6603b85df0c6a1a4c2dd84e30a6504f612c813d05b60b5416f8cb5199a336467285df063218d209eccd9027a33946bd803902f22f62199c03902ad096666c82a304b2337416282b919ca32d422c8b010902366a12cc2a30666339409ec55b19da0b645a98af5014e2b242098561192603f412c813d05f60c0c5808cb486670a8c15782bb199a32d402e803b00ea04741ff42d9806e0ccc66e811b05b2333402e82d500e90b661998cdd15ea01540538cd915920b6422e8c33082218cc3408ce888bb0ccc66e8cd905b22bd40538ac900aa1dda16cc2af054a339416c8cb486672bd401b810d08ba333402c80a719b22b2420782ad08da30cc2088ce90d0218dc323833309d211be6918ce488db01dc15680550b8a177a22ec059014e3364564840f00ea108666c82a305a20b5c65a889919c90ffe0c18c9286cb0d1c6c384ac86b7033c1acc3ff02610c666858687062b029c5644295862a0f6418c40a5806216e2051c3db063d00160528005014509ee22a835884ef0d6c14640a1851e0c8203fc437098d00b620883208003000402d81f30642000402d8d0c8003000456c80a1005a09dc5728adb05be01fa13bc16d01420a8c0008ad9005a2b6c13b8ae104f6103c349427b89e213cc5738aeb0aba05ec56e427795b60b5c03fc17f15cd000603f805502da2e1401680a1054609dc5ad827b16ce0b7c16e8b6516be103c1b283330c8a190c68585351a720a44210805916ca015404f8001095a0d1c14a436582da2d94207828f09e62dc42ae854516ba2dbc084836b0c4a217a13dc055054611b427882910c6e34e432386890666103c5b282db0b422d7a13bc16d005a01fc02a8b8501420a8c2ef86371aee09dc16f82dd04f60d92225c40f06650d965bd8b75081e015402c8d1f15f203fc1b2427781420a8c03f85df0c6e35dc02a827704f7071c052427781420a8c03f816d005a2e1413b8b7b05b62dd45be844b0bbe34e434486351a1611e4248844709c613a45bf8b81094209ec57c80591a3d09ee0188d3b095a0bec1a5845d170509de0168b7d01420a8c03f816d0bbe18e433386370c8e0a3c1c3840f03060b84196833316e600ec17d84eb09de2dfc5c3845f051a0d0c1ce85490ce901fe5c2802d01420a8c0b6827716b62d8403f840f05ae01741688b6716be13c419986451a1609ec14acd1f15ed09de050802d170a09dc16f82d716ee071c0b686b300b20b5c16e8b9d05be2eb4151829501fe11ba14ac29508df347c57f429580a60a5213bc02d014209dc55882d50d5109de01686a902da00b405082a3170a01641688d1f081e014c13b81c702fe2e8c58280ff052b0d1c1d186610a6a029213bcb7516fa192c57c425782fe2f0a0a1c6c7065d01fe5b082d516c900b6050807f05ae050c570829502da028416f8ae5081e0b7456f82d715c20a8c02c8257014e2a840168303147a016413b83471a3e2b2a13bc3a31a0e09da196c5df1a8a0cb212bc0f9021a0d945654143814211bc03f82df16ca0b745af816d081e01cc1518059014e2a9c12b8077005a347c0a185c086cb00c41a383a30cc619846858d3906ca12b2237c07f0a6211ba2dcc34704ed14c605082a30bbe18dc6bb805305be2acc0b680a100a60a8c2ef86371aee14c4039806d014e177c31c86670c6e191c207832d060616e407f8d1f154516e668f85b88a8700c403b83030a8516e6207832d07460c0c1a38aa28a630b740538aab155911be050807f05ba0b5c16f82a302da2eb45ce807300da029c55780770606347c237441787ee105a237caaf005a2bfc35d834701021a4413b407f814205b403f853108de2b645738ae515c20b6c56f82a3014e2de455045a188961242237c53100fe0284151816d15d20b842378b6716c22d7c02a846d052218d46858687014e2a9a237c2a30b72) (ReplayFast.packedGroup 6 0x2ebe5d781cc97a312645e8444981da1122666c4b1034206a265ac6b90aed324e292856898cf0524102440188020f72619c0c901ae00825ddc3fb17750a0626282808e8b081c104804302b51d063a0874508852f66258891697a30f042b44bcd87de0fcc46a44a785ea129a56fc3fb04fe2b7c1ae4bc1807e082a5dfc153037d2ef6020828c8037006c07b4bbb84fe0c425dcc5ef16192b7e1ed83108d6b12bc56f468781aa0d8a234c13d02b600e41754281850211a21e3c4dd09be110a17ec3c705f9170617986b486a3100c3434315849a0d42091c1e30b8100c60188314816b048c05a466f831e19ba016c03300591b1e1f586c680a311fc0284bb785823622564c251159116be1fe85ae84ef118c13b413d808e04f2580c2dd160119ce031867286f3011c1bc4531880e14c235ac6b506252ed60498ae8976302545af4baf99e2160c2bf83cd04220e02343c38919e519c6293868684ef011413b44ad804e0b5c22c85db175a2c02229c03308a612b2148c459059e0a44031828b0ce22eb61fd82f31a312eae02c80b7021a03da5cfc097098d2e7614d82e2973300fc5cc4b9580862e525ccc4610372056a012c50708aa00925cbc0df04152e560da8ae4971f0edc1744b8d8072070a5c5c3f304a615da355c45508f61aaa5c4c43500410d460608350899b10fc266415f8086057a21ec43d09990b9e0228d6484cb099413382e6886f10dc2664b85829e34ea25fc0db01a208ca25cc4b9097e110a252c4a507b92e0607980f5004108de202812107ce183a0afc20302bd06c6201840513a906ae0d8823703552de66548a89055632fa5b7c29f06411a9e2cb86a686a30fac28d85791a820d425b0c3ad08310d4619b838d06a12c3612181d31619057e232815e85fb0f3c17e834e96bf03446cf4b5387c617146974b0f83a22c360d081ac8d4f1a9c2bb4b078b0e1072582c3f919f92bfe365858095fb0efc3344af78b1a1a4a57ac29f1acd2bae0ea81a1096601f40d64aa7954e1af22fec5fd03f107be0f78bd695d3033c0964ae7895e16fe19485be95cb11840ad4ae1849e13c428d85d70d862b2221cc4391b012b7e1f7857695bb0e042f481a882b311840ac41eb83d604aa56cc3bf083d19061fc841c89230fd424845ff8be216ac09543d183f617e42ff83810c820f441a84acb834207540d64ac9896a0fbc2bc4ab787de34ba55ac3f9152d2ace17983109563079c557c51b0b652ab605d834e95570efc20c4aa78ca20d42551c2f700f112ee26084bb08852a86114825a952f167420e4a3d877e132a44cc3f50eef0ed420c46c7849a146c2ba437188e20dc2362c4d519e91aee049812d018a033423683d900d601e401046a9811e1aa2359c22903c2096a358c4d50b051aa604380208d4f1844360469d9a0615d234dc4af0d27096c67f857688df11bc1844691842e354c2c046898b0e107a343c0d506c116ce12685b30ae91a060bb8bea8ceb0fe4236466b82c630b2325c29d088519160b182148c73024c096463781aa0822319c4d50b7d17163608653082917062618097038116fe34d85828b7735840d445b983ce058c2e385f7039916ce36281fa8b6301ec09545af81b604c22d0c4710b09150e30886ce8a6719441a645318a5a1602279c1e7070113c612483e900fa030c09544ef876a13a61fa841a89230e9420d4479807201d2238c65b0d9d11be30c86c088db024c09944678086055a22ec45b02b1115e0ac8157085e002c0b8444b87f204ca03bc45b005700e40ad402785ae1ac2011c02b152e008c619802702ee01dc0218bd888470e042f481ac80ef009c0118c3300562a5c0bb8181030a2f64649807719c9009e0118c3300562a5c01381811925108601f815a810711940ac405188b2365a013cb53004e0144672402780562a5c0138af5009a020c2ae85610aae33b466e8ceb02020d2403485b30cce0e8c2068cd886cb002c0ae434780820a1a16cc467008e0a32011c02304b3121c0b541ff861618fc33540a588b20a4203bc45b03fa0572016c4531a75009623f849a804733a40158a97004a00b4672807700462b2401f825880ef002c007800d00562a5c03b8cb5057a336203bc02b152e346c0418bd9031a324a011c02d19ca008c005802b152e348c619817703022f646498047008632d45a98d23186601dc666847300562a5c027856119ba04040ff4077814a00ac54b804f00ee01a2052c02b152e04041698cdc80ef16c46858cd90606029403b402d801600ac54b81851a3a30ca012cce900562a5c0168ac9004a0b646728185056e30cc2ee8ccc85b300ac54b8083192606046198d2300c60b62041c08300ed0b6666682b119b1020e0158a97058e3362012c02b152e00940288ce5010609665ec817704b1020e0158a9708b605743178c330302324c0158a9703fa2d4c08080778ac23372028c02b152e06140b48c32804b00ac54b802500a2333457a804d00d216c42dd807719ca06141b2407780562a5c03b808317b205dc2118c32810700ac54b802508b6056c0d1808305f60a4465a830319b10a46167828880a300ac54b847100a200940ffc5af052100b60158a9703fe2f640bb8c33032200b20ffc02b152e07fc619818502fa319c67281b3068d07fe16c81ff18cd0b660d9815b085e05aa0ffc02b152e065c016c62f19c9)))) (q (q (ReplayFast.packedGroup 6 0x63463c414f82da32b466d8c9100660d140a78166992305b466d81f1190930c66488175186130d663a8175180d2f6e64a8bdb02ea30d2686ca4314da05d42498a54983f2f345e3818d151d2f1e5e3856f17912f36645856f19112f0e611856f183d2f065e2818d190d2a4600b8db4951f2a3c549856f15212a9e0f38d549493077c12d46e9843a096a1b2c14b02d909de363851b154d09960b58d1d085e0d92024c27700920994058850b0a06157c68680ab011a021404a85af06ae0c84098826703fa03240308155149228fc33e813b0dd20e543784b6787ca2f32353c2470d4d299e619820a84ef09dc058850304ca154c0558d9b063e0bdc5e0809c8cfb19f44da8397106919f61cd8395107119c60c5817318290996132827783c602c2132c26504ed11a61be8a4084ef02c4285832106ae02ac1338469053619c404280951492379c21a855104ed19c66cd867c88d302c419085dd0a1601246cd832101560d5c204867d0b5e023409880c90ce20dec2b4852508d119f618f82f7178519c619085510786367c33e40498092099628180b082ab09945b382ea809302c40f1850b0a1208c419083570bba36947008357014619c467e82311c060c7c6e082f70912012404e80aa80930cf40088a670642099c008804902aa192a701c3210bba08c408f80d300c228dc09e815b05d637e26d2c35701620c842ee81e30a16142411885511b4a3806559813d146d36961ab8cfd0642177411880ab1b4a027400a8ce5085e056c51b4dff81a605441024dfd82a2012265ac247196933961e083b1054131ee1188ce494cf0c841338231067a03ac325867d0a4a3692234ca37007a056a13bc46905d609dc102467d84ce0c7c14f867c94830184150430f861e2902532ca650552299a639cc73055631ea529ca53050d37ee30e825a9bf310bc150409f87b60f641b0404d809a027a6fbc145037937d61e082e89be718a41b14df181be0832524cc330261064e0c98a489bdf0f8c1f089be891318a4142848908c608326f6c195050d37ae22c828a9bd337a441c8391139137a61cb83891075297e1f383e307c22342529c04714bd065606b80410259064e0c98a5302fe06545254a538326294c0bd8a6a887b10cc21e4de78412081c0a28c329bcb124c1c24beb851200442214bc3807a02725dec0910041133621a84cc886f10bc21b4b9180ea2e2601a80ae96cf2e241464a51997a334c15b8a868637367418d445f88be0a12520c45f177901260698048946f29045b38a5102f2064451b4b67948206640c18a3694a328ec0c28b5c948329045288175031a28da528cbf502ee29aa520cb9116ce06045204a3f978628fc0bc819114a128fe51f818516c92f0e5e18a8d02ee306a52fc0450415292652f8be117d606645244a5f9bca297c0c18a5c9bcb06140c08c428d4302543504de3896a36426f0c6b9156d377e04980b29bbb100c1b6401b802a006a28fc3fd08d900fe28f803e9a430bcc04b8d209bb707440d081cc9bb335ac14a4dd78d62341435a4dd583ce168a6e9cd6b08ce04b269dcd3b13ad374604c80cd819a04b26e7c2231361373658d8259169d33e667c85309b97091c10e8dc99a061b1a31bc5270c6d07ee12081fa9b8f091c2bb49df8602277a6d8c0ed0041168e0d082490b4507b62f585a303da06a25eccdb1095e2f626d8cdb1123d371611082169b87079c0fc45b38a360fac06085b28b0b101c2c24dc1852e0ba267bc0bb19ed36fe21784e08bfb17f411f4cf78a2633da6aac52d1aaa14c26dec1bb08c236ea0aec45b02b936ee01c815c955f0fcc0618aae9b7325cc2c689869b6f06446474081808e0202291c52312ca08a44c94523843e088c4b9403f8a46110a01ec03f007a0812191c4a3064536d600580de8baf175c32f4db387820baa232c46500720812676cced1326089c41e4db1896a27e26d7c39313a136ae4848d618b1a24825e0c03d178134663c9858d0f990bd617a8d1888cb0814232815a835f35840d74da9878233722c2c52d0b090e9e19c83a71b4f0fec13f835c9b4b00f401f820c9b47364c1904da188e20db219fc33f07b9367e0a282068c970c7c19082f50c953666203852d0a62365e1c68d95866e0dc2210c46508420812232c20508ca08226c9c06101ed364612881ad0af335842bc4d8d938616344fd4d8b806e037a211c1ad084617c41e98619061535de6bb8576975f17cc5d741a78342069a67bc3a919ed36261e08d87893215b2674cce90a7d36062c6895e9afb0c04016431187f60c426bbc3c50b0535be0c78bea946f292c51b818f14a51a060d085d48a2314445be868114bd1446288818503222d6a697ca6317de05dc5c34511947205e452444bb82a234ba0cbc08b00f1064e0c9819702fa2fd219ec33d0a76148428844a78976129c2214d65855229fa6afc0d7013204b26a9c6b719e214c26a5c2970635341e6838a5a9a8f1b2429844838872120a6a2cbfd14b606345b84d3b895e270a69bc05901ed34d630382189a5f00d40dd4d2980b605c268dc34518f134564a781631345344e20386b099e70e3467942158be6180c0e6857b042934362ee83209a0f291c0bc8a9499ff14b410c4ced845e088c4174ceb816e0812674c3b10ad9339629380d50419120e241853e99bb126417441bf898606fa66cc2970641) (ReplayFast.packedGroup 6 0x15142a5802900620406630817b0742308a018c2a3055a1514016802902de3064018817b18b5013e0ba816f183100c614786ac805315342a58545191600a4018804f14de12b463e82ad1909013e1638c84806300a42a685410a8a32642a58c8b005a11f40188a6f05ba013c02c8b0105f60b7401d849b00ea138c07c8c85081e0e8c19a86470cc9013e1a183490516011459d4031805215342a2803118fa0b3c1bd4031805215342a085451932152c645802d09262ff4018834306922cec022828d05f63214645840f065900c62a2854d09262ff40188b630cc100c62a685450a9600c46454033836604f2018c1070746103c64240298a8a15340148c4d006229bc0be8166805315142a68c790a96322c2a08c99006229bc5db86310b6e189c69c8029029e00b401982e304ce01842498bfd009e01a40bb810117362cec0a28043016e056c01081b3154500ce1bd8c7d0926177c5fe4031829e15142a0854d0a96322c2748c79193205746268c85089e05941b3849317fa068c31a8d0b04ea35fc018830100662cec64a8b951735068e01385df18f905960b2840f0739059622786631a1609d46bf8301060600cc64a8abf17322e6a0aec54d0a8a152c6458c85081e15142a0854d0a96322c2748c9918f2113c0a78c8502ba2afc181877504e905762a2854d006a057464a8b9903462e6a0aec5450a9a32140a78541193231e4227854b191613a4276830104ea18ac31686010b4a059425b842b0a3a07a40d2815d173506962a2854d034705cc0b3c49317f905960d181a500ee2e6a0a7c54d0a8a31e42a58a071915053665682a7198500b6016845908aa116c2a6854108fa152c2a28165029a059c0a782c1054e3434522817506fe35142138a8486ff15bc0b48a58829f307c5e08a8e829b059422a845b0a8211f42a58545029a34a45e18bc502ea30720a6c16508b2116c2a2837f029a2ea40ba8493181505360a68417096212bc1bf802d08b2116c222854d0a82151415c814e882f0dfc22a845b0a9a11f42a28d2917b50dfe0b2814d08b2115422d854d0a820dfc20b8ba5092630d220bc56f09ca2e9c65c8175082230221bfc14d0b2e16242ca837f095e12542a585451a56105c4e3437f805a0a9c22a845b0a9a15041bf8ccb0bba29b21bfc02d054e0ae40a685970b12165422a83451982116424a85410a96009c1bf8d2b1862273a0b2c165005a15142a585410a9a11545e68459140e29ea0b2c5450a82153422a84590a962f340168a7b057232042b78c82828331241a28c3a805b053422c845508b6125c222854d0a8211f42a58545040e2e142cb802d13be088c4b1402d8a8a152c23e85410a9a125c22d845508b205341038b85048e165c222852b0452059453d8c99192a2e6c12e8517095e12ac0a086b3005a186c3138cf10cfe134c2bf4165829a15142a5847d0a82153424b845b08aa11641038b850b2e11141148a7b193232545cd825d0a2e12bc2558141005a189c33f849317fa05944d04b8588662e144b5898b043e2f3464a84e9095e26d44d983fb06ba0ce429f4b858b1226f253cc6c90d722e2a4efca7b192a2e6c25784b100662e120b3c167174a063453c497b854a335a333c5d1025505362a0854d08b6081c0a644e99a3632620a6c5450a96150424a8459029a25d44ef84e912f6199a274c363045e208406888a3027213a44c2497b8a96150422c8495092e05344bd85450a9a11545e68db518ee281e15c8c8493bf12540a689750a8a152c2a0854d08aa11644bf8a0713be2f341a28db4940f12540a689750cce277e11189668ccf125424b814d12f611642a685410a9633820a6c5450a9615042a6849708b6125422a845913be26ec114814d13ca146c333414d84520534333cc99073f16344f7414d868608a45e68cdb17ae15bc5cd814d1afe18b43338a07073a04ec1cf4a0786c6281c1c8884901a204e44664bd7845232542cc8a0789d227aa4efc5450a9615042a6845b092a115422c8a0713be324466d8da519a22f5c5e64da58a8a153422d845508b2152c2a08cdb1b822f3415c8da49b8312546684cdb9b6a07c45d4856f174932466688ce093bf152c2a0854d08b208a467085450a9615042a68455092e116c24a845904522f341ed8c7718f232544ef8c9098ef15142a585410a9a115422c8bcd0ade31d45ebc2b91901281e50385450a9615042a6849508aa2f5c4e68cd1179a0e5420b89d697af15142a585410a9a125422a845918ee281c1148bcd0572336c6d28c950b1a2f5a66dc5450a9615042a684951932166420b8d2a98ef336c4e6822914f736d463b4a078a8a152c2a0854d08b6125422a845914f627341148ce1179a281c6dacc790ade31d25e6cbcd190d281e2a585410a9a115422c8ce10a8a125415c8da5140e32526d2c56f190933866448c770572320a53dc51b14f6336c13789c5140f16345034cdb8a3631dc1148cd1843e265265dc5931311281e4fe826f140d30c61fa835c978f052c1168b7297872f1c0ba8bc294f733845ef8c99197605d41538c390bba33420b3c1670ade29ec5d3818d18ed277e18882b913bd059e0b38a7c948b291c2b78a4487b70f6c1ec835c97af262428d8a0694db30c45eb4a5590a61ff403e87e69487336c5218a6d02ea295266dccdb031a06045b44cdb972605dc5fb41679752)) (q (ReplayFast.packedGroup 6 0x14a414582a10dbe02f409a878308561e2a36fc43500220a2c389871b018210ae28d8b4516860a945a541f183e21c3c393822b0b2e1c0c0ed832d1132281a0f8c43f0876051405e81350f2e1d2c36c868909c213542158b571612157c2a88b3703e22d52215c1350e961e5c05e843f087610d426a841909c20fdc21546d98f3a04d439544c98eb604d4383442b898e1e1c2578b4e83df0a2421f843b0022007c372842b0b0e167437f86fb03de037436a86dd09c2135444c86df086a110429486f10186146c5aa41ef85121bec36f843f086a004400f8441028a0fe433a86d9099224040ef87770a52038c378851b065a07bc5a8442b8c820a2436f84350022007c22080dd0daa13bc37f85290de21634061842a8d131e5c2c4879c85131a241df843500221acc3d58289083e157451d82ea85131a2451e8797077e10ec21a82888f5728f43cb83bf087610d4039828989361e0c24787830f2e10d400882888d6728f41df843b086a0044359807309361e5c3c1848f0513356c6b8878705121e2c193826f19511ace1df811f0832004400f83f507f20392344c3bf0d121aca3b6c43b086a051c0a2844716e62f8424d817700e62972359ca3d077e1acc3b6877f0eaa075c6e58d710f7d1ace1df81e11ae2091c3d5825b0d66291611187588f57091c30e86b90d6a1eac3638a448f57356c3d54a459ab61d8251dcd570831281e09a871a93bf16342cb87d0935b087c1148770935309bc3c146918776107a1c2c3850a561a424bdc1390ded24d6008801f028a081c102852701bd240625886fa8eeb079c6e2476580c2183235dc2971acd1ab61bf862918f51aa600a800b08911a761f5860e89cb13944d789950b3224d4354899503ae1aec4b382410d5a08a4418825b0c3a2d7c35c869c8d7713944d786a915d220c409d89948d5b2654272813b135d1aa627289af132a1dfc09d8831011a0214224469d8d8e26a234ac1d304b513963508669134a0eec4cf84e5076a26a2272c4e50cea240455b86bd0ca20fbc334838707f209bc1d689ad066e0d3c05d813086bb0fa4137830c85cf0d84173835c8d171cf40a587648d0f131c26481b71a1d19963418d728cc7128424284428b43101c2d0837687bb0a541bc816c817319a417983f7075a0efc1ee8d670172364a330cc8b19c6083c611464b866e100c1b7463587ee10720d1c1a317d518ce0d18de68c63068c53344a78346129a316c1a3186500fe0d1803e8c57068c6d84449834611221e3c1a3078d189e0d18b808973068c25c460183461aa22efc1a30d75110e0d184428043068c0104055855e1a5402a45d98076017416882a10bb62eb414445b780ba0ee4672842f0bb509de19b83eb04ed169601d82868ad3153c103454b806e016405b80f70c9e038a2a0c505099111f66f0861c874b0ce41d2835c805b11f4016849a8113068c0448bbc8a77068c04685d8860f37a429d43058a820c14562830115810c161828307194d150666a8ac7060632c229dc9cb13a20e3441e44e986560b3c35844e587f22c1a269c4050d6112de04981ba8957162c55b446b9a0e05dc0c88c2c833306640c78a46888f11ac2238187031605cc5fa4447888e05d46b74481951605dc60c447b855e0b24538444f87d60cdc060827682fb2d745b9817d1475111e5f08179188511165c38bd302fe2dc2215c51b16b1109e2028582882f01cc05843a3848e1ad215bc2b714e50e765ef8c6b02e630e21bfc52707721a1a1bdc093015d0d7e1af8c7314d50d7e53282b7058631ba19ac2470d390cb61268dc885c701cc08f404f880a013a167cd2708290a460c58173183509d61fc841a84d3062c5d04267858635920d2c3f308de2e2a0d1c26704d20c720c0c06505c905ee12884b107ca15da0b7c2dd08b212020b3c4a11b7e131a0b2c1d90c65057e02b815d8a1e36146a6851c829b0534685868b088d015602a835e82b702dc0af856906fa04446c9414f8a7a0e120a6c44d068a0c0413a404f8b261602023c47b09fe126a019c2f31a2d009602c80371b59004e2a58545004a004c01d80470bba00ca023c54500520094009803b0a9a011c0184033806605340278cc8829b0ad41638cc280672a4c54582ad150900c66a2818102c9004e0128011002600b423e82a30936152c2a280330062009c29d83c70c9500c60a6814e804b15142a58031004a00ce0198a7d15260ae4545403380660b1c1608cac806732cc15e8cd6804b15142a580290062056c0128a9319920a440c08c22804b0a8c2a2854b0062056c01282c700521514661829103023062012c02d05160a241fd80290a8a2a141488a5b02ba009418b803302cb05d4523415d8a8a0a4452d802902f6298a0adc15b055a0ad4545415b9526013e1588cd68063152c2a28031009e05360a6897b1965053614782ad0299013e018854b0a8a013c0a7cca519920ae40a6404f8546017401380ef00e900c6016847d0546126c014854505160a241fd8031029e057403b804f062e141c0c3815a82bb130c690414f854600c40a7415b895a31520a7c02d051211f40148545014e025c6948077009e061c080c17517dd013e2568bb280630a8c0168289005215140188101055a013c0a7816c820300a42a58545014e04020a7c09700ed00c6151802d05120a2c1fd847d093600c428383168063) (q (ReplayFast.packedGroup 6 0x7c0a2801d014a140c28583571b361b7c04e80a7026228dc087855f046612fc0aa8a3f00921bdc3bf87ba814b078c21d8147002211040a2801d039203bc29f82a101561bec235850106ae0c846cd80a505a602740a1810f02610a8621d8019028a044c08a810d00e6000410282a10dda1a2c63e8c9b06d6322a0e4c019003e1bfc07b81c9014e1b7430a41c9828e0514235850106420df4240816d03922f22240c14709020724611863782ee2a4a0e4c40f0dee1d4408381c8828705140a3846b0a021c6c5218031173631e46428c8b0c6e0b040a1471b828e051461b8bdd02ee2a6a2ddc251156e12d42dd46fb828e0514284850708d711ac6838b71030a2f4a370c223045e1b820e4c147028a341c52d8a290a02072454d4637828e051451b850b14dd0a7614e8d1888570f942e286c686c70eec20c429d8b32162c3ce417d828e05140be86fb0855010e09e804306c5053e19c83a9053a053a253c5dd1bc9116e31b807708b60514013847f05ae126c19e84a689cf0f0408f4143860235f4273814286770cec01940138ace004c2b64717801e002c07b4713807218ea385c08105291c0e2688d9a8df7073c37d464b8712192a133c2bb04cd1bc61108aa68c2f075430b41bf83c606fa269c58f09a50e961fa83a48cc31394459463788b636ea0bdc59502f507b612481ec894f0f1c253461784a233321bfc5af1bd907161188636834731ec09e837e81bb03743898145039e06ec04987030e9604e40c4c56b0ea1037638981cf0e16075c0e78713028a06fc25b86170dfe071421f843b086a051c2208661077231ec3b886ed088a058c5fe84990aae2dc40c48a5b034603741b146618e26185c0e28660837f025c0df46618f26051c0a281cf0ee211140b1849916e21bc40c38c230ac22ff230bc713038a107c0e78145096e004400f841d07ea111451e81ef0ac2037c10241c5839e1c2c0e78145096e37dc25485050b3a051c0a281cf0dfe075c223870f0f3a1dc43c982310242094c5c584050cc21adc36181e719e2071430b47138e66075c397468993be1a22385c43f086a05140dd8b9f1bed1c1e21d80190c9203bc1de82a1064111160a384450e0e2fbc0bc8c648e0f05cc0c58c2c8dff1e9414586e48df7051c0a2817d02e6062452541fb843a079c0fd46f18f160e543c146ed935a29143ad4665852e1992135c35504d51a1e3cb874b09aa1e720dbc43f087609f40a281b70386024c053859f028e05142b5874b0f2e1dc43ce816309aa2dac52b818d03222fe42ae8c26836f06dc21f843b04fa10d419083570156176434346df8876006400f80ab06421b7407b807305411b76008801901de0a5c03a46618a521d6a2a0c58b0a6114a62b587aa81cb150409c8661086a1104294801f002203942b58541028e05143b487bb0a36030c5858b1d16b208a40bc8b390aba2d32330c56b0b1a16643e6456b8ad60eb436f843f087610d40a381ef0de21b8433084cb0dfe1b7427084c70dda1bec0b184d5095e30ba378c1350a811b7e077856a8dab078c0574559926a004400f8145076a15645cb45b184161564102456b83de15ac10d8935077e10fc21d8a3d09c219222b5c54103de15ac11886d50b1a1b7c1f98245028a081c1028513017615d419a86c1039e16ac2d881ba8dbf28f42c682450dbe1d1c12d46df8c36187467886b917161b7c298873d1a021f1a36ac3f303de08c40a28a3d0eae1f444ef81db066a144c103456b8032007c07b45418a8215ac39386d50f491b662958d728dab006400f84cb075a03da2b5c5410daa091c21f843b09c6165c2b581ef03c21c0c36c84e109aa198438b8cf5064e1c4c1dd86488cc3004400f814507ee18d420c855f076a15446f8456b8f4a15062a0843b088203bc29f45418e1615040a28c7b03de1c8c2cc82470ad61c1c10e825b0c36180c0a28c7b0e0e079c10e85d50e0515ae0eb87028a831c2c21a84410e360fac395858d0a82144c29482310ad61bc40e787308ad71cac2c6870b048e1c6c1f585410a2615d435b8cf10a621c7c1d88435088214a4118856b0f7e1984389849903c21c9a330c1470cc20e5420f87228f7f1634385871b07d6144c398c22306691506395858d0e361c2c0a285410e621c1c11882068e63051c0a2821d0a360cb461c817317bd1506395858d0e36051c398821b04621574383851b065a073c2a08173031630a2398c72b0e361c2c6cf81ef0e0e1c8c2cf821d0a362f4464b87130a5a0e5438f83b119111b7e36f87308f571c1c09c87688f4b0a2c4bd86d48b67079c2d9477f87321e923bbc1a10eab13545d747478e8e1cbc3a581df0ea91d1e3bb873303b61d1a3bbc1d303aa1e5a080c147028a2e1c0808c4c838b07142c146f1828e05142a784468bab058c10941198baa13c206ec011003e046406e439d828e05141ce46df89621dfa12bc25716c915060a381450a822e0a222c147028a11122a0cbcf02fe2db2264c43f086a051c0a284470a822e4c5fb8173188910ae52e817717c10a2e145813b026e1c3a145c723026a1e4a144c0ff020e28ac51981791459041608280ff020e04245174105820a29a407e8a30820b041407d8b3483e30fe43bb41ef83de0fe4008801f051219a41da80e3026107be0f78289087610d40088019003e110406e84c903e2133c26583b5075a) (ReplayFast.packedGroup 6 0x1cb41fc81a5152e1f4a1b4c36902b70eb40ad415f87461ca20adc1a5076a056c3e0836b0b3a04d4320871c82b70ed41df8387034a057c1d5864107f20e1c17d828b04ba097c2c385470abe16742ad85510f92113c33a876f0e9210c4103813106fe12d40ad8ca28757069455a86fc82bf0fa4131825f02be1bd436b8407024205f20afc1a5051604d439487210b3a16340af8cf10a621c320afc1350e42113c38483e905f60974131864d069a0d3c28980fd01f6294c63c815f14f90e8e09a86fc86d70efc379434984ba09841a441a5834a0a2c12e8261095e165c1f782470d6a1afc31f8309061a0c9c03d844b0e290a66131826106d506962cb828b034a0a643d4436b880e150c29841a5826a0fc4090828b04c6098425786a7034a101c37580ef0f450da61df81350e0106f612e826103790a6625781a584ba098419381a485170a2c1dd8d5a85170f1c1b383b306d6138c145825d04c609841dd8691083219a432486250b0e0f7c268816708720a6429f83a30f861edc39682470d6a12bc09086bd0d7e008c35386510c7e0da41d5834e8747098c12f84070b42160c29686c90ef21ae41d143c786d60a2c1b183df07ee0fe41ce825d04c21f2c3d787210b2212bc12286b50d7e04d431f86f5061a0ef6039807b01550eae094830c873b0eac14b862486d70dac26787d286d70eec131825f0c9218942688297099e1e043e4852d0b410d86090860e8693091c1f784af0b2e11bc35a417d82fa19641b743458d7e18fc186428b85161c441dd866885170d1437383bd1ab61e2420f85870ee6049c2ce879f05161adc678853101de1e3a1a2c12707661e343a6879f0d22161c1a28387071a10646ad878f07ae1e242ce828b0f321adc26a8cf10db215fa1a2c6910b0e0ecc3c680bf07da049c12e8263069e19441dd859d0d7a356c14587888647144c2bb84a915bd0b8632c85c3069d0b7617b82e105d200ec02b429d84c6097c296837685230a5c6ce8d4a85171e640f7871084af1c646d3871c83eb01cc05541ef895e2e2a0dec4af034906de29983d483130a4412b417d84c2098c3074177848629220afc7170cb905562c4859513d9051e34b869919e21ae46bb4145877e106a0a0c4a10645004600886a8827f0044331410f802214ea044c01101110406008863081bf0044316403f802200fa06ec0110c5502960088448814700441e340578022189a023c011097100be0088600804300442ef401f8022110a00ec01100410066324868d0639004606e802f003a15740518147028a14440238019002201d4017801d0a92157c00f8480805f011c06e80df0146051c0a28447003a153c2ad80a5008e004400c817d18822dcc5f08c4b00ea0b7416b8141054630ec017845300ae360c6c240a58146051c0a284470a8a0072023c01d0146051c0a28101088e15a40a280a3028e0404223801d02aa14140de84ff09c6161c023810f087e10ec21a813f08821514052854f0932057c11484c9187e31245b98c4717c2312c226814b08e6127c28786d30e6e1d0433f83250d1e35d20afc155003a028c0a381450202111c24c8047014a156c2c3810f0ed21d7c2948cef0d421d8c3b08395064a315a0aac01d0b0e011c08780a3028e051408084470eda153c1148223040e1d62023c1550146051c0a28101088e007421d84350eb61acc3c9815f00e6011c24d87830a0a06f4399814b02da0c946cd878682bf028c376817c82ab028c0a381450202111c2b4801c81bb00742c380dc820300742c3815501bb0374087810082ab00740518147028a044c2ae8510821f077406e410183a21d2a00ec01d0146051408081dd03ae1cbc06e84b70b320622080c01d0e9607440ec80dd0f2e040451e829c8203028c00e814503a21ccc25b86e50516028c0a281d10e6612dc0f78559083d037e37081550ee10076051810f0202007414e402f8146051c0a28b7717ca05d461e401d805e043c0518147028a111c008801f15b213bc06f801d04e9055611386e4821f007c00c802f021e004429c823302aa0a741d682750922037a0aac20103d2086c0518147003205145c38bef088a34bc014839d08a2158426d82dd05ae31b463082a318a631541a2815e805f00bc14e802f0032007c0f78155046203dc1d684cb0d1105560f78145040900be0518147002205145988b87088a0404697802f0aae15342b0839d18da31840fa834908a2143c28e86a51a22197415182dd1afe314a00ec019003a07bc2aa85610c6502960f78b050ad5028e1b580a50146161c21a80111aae1072052c0a30b0e004400e8177036e078c1b0836b0812107432083f5013a15ac052878b0e66055425a8ac3099e26a21b5c29d01450d8605185870c6a0a720bbc17703c606de34480a282ef13346cd84fd087e10ec25f40e580f6358a052c7870ad61ec2051c0a5014606dc0f240a3814a10fc21d8147028a0dac0bb80a7012611ac01885570ac2107c37f823109c2043c1ab80a30e360d840728686897f13846cd4177814a10fc21d84e10dbd00c60188bfd173605dc53744818cca03da1b5c0a503c90a860ba8c2c8393323c5fe817917350556399870f00fa1e1a0a1cc230c6e2f22052c43b028e051405281430a06140420e841f08d6183416a84688287006400f83210e0e19241be80f6814b078c0a380110032))))) (q (q (q (ReplayFast.packedGroup 6 0x1c32034c15f008a0e1c14b807319b9001e51b819303c604f2001c007000610a42128a13144e09e4034415f82b61cb40ad86d702b6162c2028045072e1c741c8872106720e6c38a838704c6098414b8d730a561c3414886c90d96181c3ba87090a4e095c1f1860f047a057c112838484bb09fc1ed831282b701140ad825d05c20a4c38042e18e020e4409d81b70f1d0976022815b19de1f0c1c480ef0f95069612e82630a361b1c6a0835282b701140ad83090d420b841c783890b16103c18c834906b6069467787a10e76024c0f1807301650d262c5834906b733bc3d64349834a0d243a4851f0f810c66677878c85c30e241c8858b0de61bbc20781a505c10c261b4858b081e069439f851f01261ee41cb86f5004202aa13cc5b504f1056e077804502b606dc149c39707550a462c085830a56134414841b787fa0364098415b8b16011435086ef081e056c36d81a5896a06920adc045081e1a84377858b080a0f941c3825d04c211b428f809307ae1bcc1ca86eb02b618f418484af0daa1bf20adccf10db21602022c15b036e0dec1b5835b0526011407783190c721b6a18cc04506b203bc37783e50b16101412e826304be098425584b516a61adc35f83250c2618fc375830d052e01ec5128a2105b602aa022c4050632011407980f500ae043c551431981760c641c580d987fa03641e3c3c302650c6612e825f0632288c1be8a20871703bc37942e18a3e1b6a149c58b06b60a4c170813b0eba1a843c4838b076704cc09683d901ae0fb21c5c3e500f6024c1c5873485270a4c1d5c13b0f190a4e1f280f906b610141318261027616bc3ae851f049a1dcc3a687350442079c0d08293075208cc50f435b8b160d6c3b382e10f7233bc1d5435b8b160d6c3d783e50f1e04ec37a8ae9176a01ec1c5873e86b70d6c1d5c6f502761e3a1adc35b0ece0b8467787b886d70dec0db815b00321f141b586f90f2a00642c683b30f6606f41d5812d03f7006403d8093078e07ea1d5c019019e03441d5436b80321e5400c858d06d61d4c1ea87430a3e024c23687bd07b20b843b58d5f07db01e402b43d5848e163400c81d304b6187435c8ab70d421eca1b5c019044a1df218cc26304c20fac18c825d04c60daa1e3c4b50e850f0e0428056876700645d8835b07571ef4170876a86930ca41a4437b82b61f2c3cf80190f9e03bc09d8700868b078c1bd428b956e074c681421980321c942cc8710836f1c440ad872100321c9409d80ef0dad056e0ad871102b60064392872d0b2606dc38641fb84ba09841a28dc6836f101c131825f0a5a3684298415b82b633bc0db41bd80320f9414541b782b606f41ef83c507920f9467e81b6837b0eac05d825d04c606f41a7864d0caa195c2d680cf0176006410c876b0a361df40fd87948433097c32541bd80321ef43bd81bd0f8614b410c434d869a350456443ab825a0e8e046808501490e2e12e8261096a0c3431f86bf156e12ac2cc879e836f00643de81b70ed50b861f583aa836f0974131826107d6146c0db415b82b6006437c82e10e02162c10c42e18e0214b437142198806098c12f8ddd0b4e2bfa0dec58b0f85056e0ad81bd0276162c3cf415b82b606f410c825f04c6100c1b786590d7204ec3c6851f0e6a2adc3508788837b056c00c87250f7a06f43e7428b87de1eca0dec0190b5e1dac0cac7950b1a1bc43be415b803206f4145872502b6006435083eb032a1dac1d5858d0f2906561a182d904ba098c0ca8d5105c219341a780bb04150b86203826304be195c1b7415b837a0b841b383430716101c1f5815a8717006412e825f1446288450782d507850b860de83eb080e0974131825f01f60b841b7428b837a0d0c1b3801904ba097c145838b144628841e182d50746283a1c5c1bd05160d0c1b3801904be0e2c1e18a2506da0e8c50a438b837a0a2c12f838b07470f8412e826304be03ec170864a87170e2c51282db14210e2e16682d114290db602e8df90bb50d8602e868c85170f84203815a843304ec38841bd80321f3c09d879e82fb058c10c4019837a05f400c828b04c6097c13087850f1e0e2c3cf84070ee614b41b686590b4e1b2c2c085870c82107438883df06c10dae1f5834e837b006444c878c82fb0eb4334817c834b097413083ef08de2ada0bec17d0032132c3cc417d9ab60064145817d0f0a1e24193841f0b0e06f20bec0190e21057e090871082b7098c12f817c8033056c1df828b00232aac1ec801101de00620adc1a506d6056c09a872c82b706940ad826304be04d438c83f7152e18d420c8b610e0a057c2c383870e42344c20386cb06fe169c1b6437f8e4214b4386436b82b61bbc1fb836b0dfa1c0420c81a50dae0ed437983ed02b61bbc1fb8b610dea04842c882990dc50dae0ad86ef03e30fdc54b41a583e2056c0d286a10f5906961fc8b6102b619042ce81a506d31a843d741a58c82161c33a815b0d421ed439c87b70e9e344c1f584b1196a1b220adc1a507ea056c20c41a582b606941b5815b09960da41d183e9034a1f4c3c0858d07561dbc582872902420a641bf43ab84ba098c363851b1a850e8e0ad866902b60694265815e86d30da40ad81a505160e8c26587a68747056c0d283990746132c37e43a38716056c0d284cb06ff03bc3e4436b89961f021b4c1a50f82132c0adc15b06d2) (ReplayFast.packedGroup 6 0x594202844106520c641c884150cee33c4269853112510c6649f8329080a0f8c20484d309aa1b3436785a90ca60c6420a89070a3e0c1a220c4e513a614c429686f10d9625d42d385af19e627321c2c385026e230a1c2c3850722100c04f83e3026e230419484150cee33c429888a6870b059409b88bc813f027c1c28997128a0d1448681a1156e12d412886b70d7e17cc2f78441039e06b403d83d7026613441ab4441815e01ec587438582ca027c220839103620f8c1a28445026202dc5d58d1f1b2602c419084d10a02160c36486cb0d9e1ae42d38653070a105429686f1064a33cc22485af156e2412224c0e3171e25aa222c3570c1a134414785830d921b2c35c85a7070a14b41ba4443975602a2220c1b113aa0d144838ab70d6e33c42c184d106ae0c8409880b71b25027e0b281b1026e230c09b88bd07220f8c45385310a5a1bc436586cf112e169c329837506a2105414788bb064a0c7429382dd09320edc5c78bab013d0e0e1c1837d0ac510fe03680b08877166442044358b320c2a216c58b0b322432214c03500e9109635c84aa88370ca45a943e1815e02c401a809c87b7086c0be43d782c6376a1eac14b0b750f4620282cf0af90f26113817c878f13045df4355956e1ff20b2c16506aa166409d81390fc20d4c41481b7103603cc07a884d1b96043c0e780ae87870ebc14c43b38b12375a12ec3fb04b901a6007806882cb0bec0b242718b2e09c209fc439027d057e2ce815e87570e34227436d850a34aa168c2d106d90e56086854a829b0b140a6416586aa05941928329082604e409d839507561f7c4038353104e206407980f5043a0d640f687f2875705941928355027204ec1948297072b21241d387e686ab0e5441b898d052204dc45c8353036e0d521cac165072a0c9441a89bd0b16262c16e8353036e25ac0fd89b4872b059414b8395026e0ecc19483aa87670e9c46043ab91720e9e1508133011a0f1a16ec835026e22da14bc297075e126416e831c872b20dc194883e8717162c4de42738b16273a138c4af1b8d0026139827100110e1655b88fa86ff08940f6437b87c60f84426436b83a61ff208cc1a102310da63eb81ef10210c66259831882cb059407980f506d105960b2813b02721f843eb87db0fd203cc07a84050b26091c6eb87e706b21f54145c22303d9095e121869483db091c145416581e603d41b481ed06d603d40798137118622e4442840504ae2304257816484af10141ac8871156e2d4c35b839b19e2095c45b436b81ea03cc1ad8369821e2a8c0968057006e02aa1adc1370617162c46141ed908210142c5830b06a606dc40b88390d8e07b4215430b906e2014420858b01ea03cc20283e30fba094c6eb883f06b21fc455b807d096a1adc35f8cf10c7e160c18584d105da0c7a1acc02f0da90a6614c853d0cc90d564b681fb137d0d4e1d98349811a0f0a191c51b0442079c06083d08233093c09081e702310c660ea84f681d703ac099401f867a149400f43138bba05c426f8320827f357409f4309806e015a15bc2b702d90a6614b8cd905421a0c14c42e183322a5215bc67117ce05e462c429383820a4c26342a1852e18320c4c18916f62fa40bc8c5c839307241508183031e2dc2150c2a117a501fe217807e853b15342864299894a1382149c1c108c206ea045c01d011601e2148c58b138d0a362c58976850b16642c5859513b50a0629284950ad909fe142846314a509e66f9820a82a7054c29284970501099622c828c84c7131425e801e847308e434e42618aa2157c104425f96f2099c15b8c9c81e303c4419821d104503c6112822b12d103ae1ec8078813303c4075408b8116026212bc3af052108de1928d2c81d703ac00e42198b16165443441fb844216ca0f6c6b7070e19f4678829081b7357c06d805681c7005c00580e2837b218c1cb8a008133026400e41a59a6a1b2a0cbc567005a15b20c9c3eb07de27c2004c009032506564468163115d000e001866c8327000c216400980060022019c3550065057e1dd8d8682b7148429280a282af335422f8ca6827b1ae46e38d3d079207b206dc2f7032d0366191857481af162c2cc89d481a310142ca8ae6819f2ff41328b9a819b076c68186b48087055c0418042812b091c2cb81db19e901a608780cc8033149c1d340038006006409b813904c60984373879f080a08dc32c80ef0f1e0a743b94019800600643ca8069026a1be2034c00307e6006406787b3012a01a400187cf0242098c13086110d9e1c0c2c140cf8032000c3e7812107e20254077877d05321f1204ac01901a21e52034c0190f9e101c07787c4808b0bcc69840038032000c3928095025a006400187950e4a025403487bd008a02ec09987cf07b203643b580cf01ae1be41c683ed0f89025600c80030f2a000c00c80690f7a1c941f580db012a07ec3d940d987d616340d240698032000c39283fd00d21e5409783590f6606f406881fa80d3000c00c80690f8a006400180d90e49036e00c80d18b1a1f3a034c01900061c9406d876b01a21be43e78019032a000e1f2800302b60862001c15b0e5a056c001872904c6097c034872106fe1c1426a85a080d303bc0af400382b6057c02280030e2a0e3c07787208007126403482a309c6057c07c804500e6103c001406982b601a4390872d0532)) (q (ReplayFast.packedGroup 6 0x96a282cab7129d060e2918d8d1b72078c6d581cf0306056422b84b51b7236ac124814b0a0a25044ec89930342058c50e823e8a0b36e427f8a1d0a09060e6c681e31b5612d428681e31b56073c0a58a1b049209644a089d90306264a12cc14b1436142c27b849304b2008c2bd8bd48a1b078c6d581cf095210dc124814b02d6142c4a089d9132606840b18a17047d142e0a584ff142e14162c684f78492257c27b89b089ff163426044e59212052c48484e51385060e0d0823e82f305e40c1818f02ea30920c1cbcb03062da20bccc8d172605e45fb44f78342079c56e44f5895e2612273ca8914a20acc53f44e5928206842dd41c991f225f449281ed12e501c6038806d00390646116822f12e5016e5cd8c8f039206440b8805b14dd138622084710b0907866d789b883b307640f081d712b907664a081d913ad136e0f184a4899b01bc0524441880e11021bcc3791bb113266ea86c8898b093c57544c192be058c4d8425d876e097209fcd9b027e359a25cc22519f1129625f806f094908fe0f385b9047e15ec30386448937025424d89f91386091c2cb894f03b612e44fd413d848e087409e8dfa8973268c07789f5096f088c67c449b812a126c25b89d7097213141d9894089730934129825112e622fc5da8908896f126c1b68095096e257412381d70972130225bc49b06da02540f0824707de12bc13886930d6e33c411184b6811703b404544c5880e03bc4e844c181de26bc67c8a08897f03a407680a5005e2a8a25ec60309aa058c5d7823b042512de4998d13096d12e611189ae896f03bc4d544a581d203b4250c02f0151126e4ec849b095e283224fc2290659126e1b68247141a0fbc4af81db1b9e1a4a171c3b905c5125e1f78692889701ec57444238d5a0ee4118841380e633ea1bbc07309cd0da61e08b9c818f031c069801c86ab242403e88be854302ec095807b0381025615080950b3a133c26583ad05db107412ac76506ae1a343064147896a051c55b42359aa62ada0d5c4b5156e01f40a3cbb90d7d02561508147012a214c33a87e10242202412a8855113220a442784d5109a14b42c283f3080e0cdc36485a10c1e0a3c176831c812b02541508147107e210433a87dd100a095441d80cd84a6101c1d940958542051c33a80950fce0fc433a87e70242095443488991062108c430885b080e14b429883370d921b2c30785a705da35241bb4095828e0a8404a88130b220a84409867504aa0da46828412812b19d404a8255084606ac11a87e3048a088c066425596c203d407983d906ae00bc1f68167171a02aa11ac407076608d412a8d548357076c3f4824503de1b0c31181aa812b20cc3ed84d5048a0ecc04a8407064e20b41ce88268357088c12d41478542051c429883f0ffa204425a842306aa1afc2f78b0d00f6112c52a41478542051c41b87f1100a09441b5884108460ecc3628407064e20ec1ce8834828f091c2cb81ab0fea20240ef84b10342215426a8147105213d45d785e90c36185c0c7825683570a842cb82470d6a1adc67881ab0ffe1fac26a8d1306d633d42bf87f9064e14ac3f983bb0cc906ae12385970d6a1b0c31186c10b561afc2f786b7095e0fbc0ef849702ee086c24d87d7100601f4095821d035602ec63388008937077c0d08b0d00fa1f6c3aa87e8892f091c2cb86b50d7e17bc35b8cf1095e0fe45b0813300f62b2c209881286d7125c1b5883e892f076c0ea87f0854320f415081d7101d0a86150849b107a20bc433858d093e091c3688623092d127e298885f01e603d41ac449b90a21fec407883d10ce163467681ec892f33b412d448181e60d621adc01b07c10a8641e8865101e0d6c428886709aa0a843f2824507660254203832710be0f0c42342a189aa11b412383b3012a101c193885f0542211a1adc83d0ff6090c43281df10a2203c0d0835b10ce164426a8baf105d0d6e35b835a88e7200c296880c88df1f6c29687e288c7088c3ed4461877635ea22fc3ad0995116609880c908a7043c099438586a60e12227c21d0fb5113603d80ae88930eb420f4423884621042cb8868884716242c6883e882720341e7c53110050d6e432883d062b0fbc13841ff8e2e34ca080c009020204ec4e34101880a00240b2858b027604dc4e088b9131a14c4378852d0d9625b42d385af19e626fa025c04b0a61002600485990012040414241b183a2069a080c16500120f3c1ad831501ae162c0d8844508921c5c00d815b00f6104c4a2842d096a265c2d78273066e07fc189810115ca058c60b41ff896a09441f1842300c208f418e82ed03fd11260968bab015511161ab8321003604c403080de888314b46794315879e0d6c0048165085a035c146858b096a110418a89ce8883104c216858b132e079c12483fd026601ec4a28423896a0f8c0d081d108450d6e1ad8008879f002409b834506150e1604981e3088604b218cc1db10f90bc655b886a85df157c2ae8a3e801304ec00442398196368a05ac2270ba9027e0e781ac809714b41b8400982ca027c1c28319036227544ed8391065200245a9890c801306c44ea899707c60ca420a86790d72170c33b86570f36024c28f8239025a273c1e782ef05e212bc35a85710176347c1a8834f046a1454025852f016a002211cc6b90a3e273c35a833704710c661c2809f07c6) (q (ReplayFast.packedGroup 6 0x37602780dd02ca04044208837107603b441c819d104903b61298405076620fc1f38527104a14c429686c90d96174435c8607156e15dc3f884a903c60a841ed820881d714c441240dd809e04dc42084051b36359c26885830d9a17dc06e8047037e1fc41eb882481bb0f9c12984051b3613442c186c90d7215dc2548d67090a20fc6ae8d010fe2025c09280d8808f011c6cd40c587220e2442e404f809e031406e813900d2220206ec0c5009e04ec40040c58322013c0fb80c5042a04e406e80eb00d22292075c0691146076c26a8329048e33d206ec89b00d303a4076810f00d203ac06e42158b3632ea062c5990322013c09c8214811718e42368dd1018a0f64045421581de03a4076820f06b2043c6b688a5113e060c44a420f81562a8c26641f7835e064602781390322059408088230fb2206c0fb881c83f3101426a84b30b7d07de20282470766208440a83450a821fb40d4c4250d91064609c804f0d4204ec3ec404f835207e4107804f0362108c09c888d1106222c449852d0b260642027c20f027204043eb8809101a204c2d783e30806164c0fb821510220ca420a867719e211cc0274215870a1fac25586b719e20f3a107c0ef02c907e60d781f8840f01cc6d441f98d4206a409c813b0fad07de0fb8391072e254a0fbc80b07122032023c4df05e60cec051804705060c420e4c1d3063106d608081390fd1069e12181d3034d06a62cc81a9039204e409d81a9036a1fa41f28247070a0d4c2d786a110d2218c42e88550652100c1c485c50d6906d609c813b0352101412381f7036a05940fc8639012603260648d37015507e63f383b30fc106d6123809b0fce076c26986d10c4606d20fbc247070a048c0b287e3070a07ae0c187da839737fc25f41c9897e034c0a88231040906fe04b84c303c60a541e385db015906a62cc8139035206c412381bf10fe074c0d080ef0346239446f8403071206bc46c8ab7096a2d4c35f83250bde233c1de81ac837f06a40d88139037e03bc0d1887910ee067443741bf835206fc0d8813901de07240f581c5039507ae0f586c90d961ae42d38ab706a214b445541eb884e150426888ab156e0c8435b828f0cae192a0e5c8d1046a22b20e4c8d3051622ba0dfc1a9035f03bc07480ed035d06a609c813b03521ffc3f481d303420d4c2d786a110c6217442a8403071207b42dd8b53043605241948869088a056c10341a9827204ec0d487d506a616bc3fc87f7033a1fba0d4c1bf039216bc0b2813b0352134422241a982ca06840e98243084e1b2436586cd0da21ae42d385f70c462adc0e6825b1052213c0d4884c8393059409c813b0fc22adc35b8cf108de013a0dfc1a103a6090c09c813b0d42366c26887db175e186c0dac46304b506c61d18ae8835f359c0448d9b03ea1a320d4c20f06a1067629681918a6211c41a8418383ae12da0acc87f0a6221ba067c5c504e101fe04b84c30e1606fa02dc3f3049201f402d8ab70d6e1b041c085ab03d5016e25a807d035e2ada028c5790351000e03f805b019e000c2cf8d67027e0ffc6cd85dd090a01440408d5d0bb211aa092cd210676098a06cc3ff0bb602aa067c00303c901fe1b6800383c6000c47c8925034235b46dc898712e6016c0e7852312ca096c30d804d8e062eba001c07f009a016c291899303ce000c4e58aaf0d4222fa001c04d1282264c0b1852300b6078c484814b05f61e444ec807f00060de40b681cf019e20f411986f116ba274419c83a9094d033e0f381630296068412486a1117e04841f98dd507020ee42f186b701b206740cd82c9137101fe0f1804d1212052c4ec89410342092402d81cf019e0de4291899300fe079c11f85f903f215bc50d40cf83c60134484814b13b225040d08249039e12a40d485e900ff148c4c981630305013602d81e3039e01346b08229065a246c1fd833b1b3613f40518283156501360ac81e3048e016c27182fb039e08a40a5825b0c36187430f85f30bd61ae42f386c700fe06840d881a900f612a41ee83310c8614d406781a10296058c6ea81cb03360494026407f839e091c114825b0c3a1ae436385fb0296016c4af895507f624cc0f38cf900fe370a0c1c1e70429056602d81e302b20de42c68d810342052c1148247039e26c40f382590ade17f409086a111d105666c081a10296078c12384e3039e12a40ac81a902da17a42f685f30bca16346c081a1029608a427f84f70a16072c0ce85dd00aa2862001c1a10492138c0e784a909fa14240ac81a917ba17bc26b84d90d7e12a40ac857302da145c28c83310c8e000a067c32f134d01fe0fb8cf712b1016e0e48183039e126c0c8805b12fa25cc12383ef09ea1a4a02dc1830936064407c859f0392073c0f2805b029206d423e8d3b0466033c03f8d1480b7060c0f2849b032207240e7805b1a76090412d861b00fe253c4fc89a3097a27ea03fc24104b6187435c84e480b7126c0c8859f0a0a3254282849b0322167c03f816700b6115426384a3063d141624d80f90465139625786c7140604d428f88e688fb126c2cf80f9032208cc64a41c986da060e0f181cf0306072447c8909049a08a412d861b11ea180c114850d11fd07260f1847d0a46072223ec1cf03c61394114824904b6187435c85050c36180c23e89a30a1b058c0f3821288fb0924272822908fa) (ReplayFast.packedGroup 6 0x33a071c05b0396059431c80e31a3d04ce07280d10146147c0f240e581460024068813300b6040410a81e3039e05940e4817901ca20ec24f885682f3213424f883681cb016c08081cb02ca1c5c0bc8d4f0492068455b84b501ca04b20e4c80b100a08a428d83348267028c004813301a105e63ff87f1040e1fba099c05b0202073c0f181cb016a06d411983fd02ca05a40998d6b04ee08e425a850109fa05e20dac855106e081c41440d18392028c0e7805b020209cc33d827f036a135406841c980b6040413f80a3039e078c004827303f20a0a0bdc24d020207ac1c4885b0766202a051c1c90012028c0bd41eb820207dc42640a3824e016c00481cb02ca07ac38b80a31a9e18e20f5c05b0012072c0b280b1068a01645d580b503d60c4c09882550c1a126416a8dd3031107ae0b2810108120c1c1c480c50482202c3fb819d105505ee02d810102ca0a0412681eb0272030c41c40a3886210242cf8165020209dc145817b09621adc6348cf103be028a145c861107e21a408c86608133040404c880485071fc409c87d4850320ec09c87e284ff1f8409c8836836b04040da8840814703ac05142778ffe1fe43f881190fdd09ce3eb813910090726139805b04ee016c0b281c884ef05941ad41c987fa02c45d58130816b0594080880d10761fe405a81c9105909ce004851f00b60594080824d03d604e442080a3104a079c6b48d5483d71fa43f187d703d61f72138c1630349099612081d71541098e356827e84b3091c34d405b80b608fe25f806f011e02aa0d2c52d0349028e0b280a28097101c025421987d62ac2073c21901cd08de12086e8816b059405a421586f60252109c0091249083e0438aa2820303e4080420d849a0c8a104c5890d8907e60d083d48187030c0fc41a780e612646d9419580e612646fa83c1028d033e1f180ce828f177451f411983ce08746aa405b8232016c0d78147131a23ec0048121034e24a20a3c1390233016c0d7811919de220c43788ab114e08340a3405b823203bc0d78195001233bc104805b0272241a02dc121001204e44e0805b034224fa104c87911a622340e488bc832b00240ca853103ce14b43658607043e085a0cac009032a06bc08c8cef1186048448689c7034e25120cac1af023233bc1238009041e14c40ca86c90da204e435c86230412075c1784209841221d2107c21d027221fc46c81ed1125083603d820e840f09040ca41c9843a07b208cc0690231069e0d0805a823304640d38139039203bc4e441c9834e04e408c89cf0242072c4b7893d131e07246a341a78232237c07788db1176072c44e88770492222c456819d83a6065610e8cf8823306bc52f81950272067400480ef1382241c49f811913210676090840307120cdc0d38009018606744c688fb09e2173c2e985d10c26194433c82fd0829069e0e589c7121a2b844bb4195835e002452f81a701de22f443c88af111a08740f382570c36180c0ca8212834f0024103820d0bd2083c03d819d10de220c453814b034d08366788657084e192c050c4d10141081e1c4840311b221fc45a88c31126087412b861b0c42195c329864b082a08dc1478329119e081c47542098492222445c88ab03a61ba20fcc38904ed07de1c4842a839324146ea898e8033072400c41cb83d20022027c403009d06f606a82e2834b069429840078bba001a0ccc17b118106360c682e114dd06360c68db7173506360c6819917a506165f68a61030a318a062c0c5037907162cc8272837f0bcc5dd41a98b320e2a0c8c58b0875056e2a4829c82a70ac4662410d8aaa0832075c0eb1081037606f812c819f166419480ce81b310cc217853e813320dc06c8840810b2ba4042808d013102d6080884e8147040441d404f8b2a106a024c26505d1006643581df1121002602780190012248c07781b1110a24a449f83e7128a028c024804512850126201858f00920b3c29840a381de24fc1188387071e0e2449c84131279012619481af12750026027801900121a8444281371009002640280091275006606e8019009e25d44bb80a309a610143678653016a012447b808b112e0f9c086896d065203bc25f841512e2023c1c781f512d504360d780b4809301240d7896c81bb0064027828d016a136c06e40ed80d602c206ec0b50032013c4bb88f70032013c0d7896d01de25c44b081a90a6102d600c804f102e040440b86a1026e225a051c9750b1e25da01ec23b0169006600c804501de08c40d88409038a072c0d780e9041e00f404e82f7063e10e41a08400809307540fc4045846206c40e581af041e00f404e842105ee0434088831f00920a040ad87448033013c06e80191082162c00c87dd0d4220dc1a9883b1082028c02287f081b31fc441f836b03f1028e2d786a11bde20dc2048353060e20ec1c2883f104a1354194852d07a1011625586b719e203aa00cc1010d420c2c1f281010d42230c20280a31182134c36486cf0d72194c0bd8871012e006445e8391082a0cac45b813f008a054c06c8d6680331a84461840501da10541cb839b1176006445b40ed91820cac1e188b68147040435080a301da049602388ba81db1a8445e83911186101419b804b114d028e08080a31b36359c281829f015e03cc04440a3867a366c6b3815b014612541c140dd809e037409b858b1081)))) (q (q (ReplayFast.packedGroup 6 0xd4c4428253017e07bc36085ab025601ec03e84190c9223bc05583d902ce2e341f64219870e0eb449f81f9866e012a060c9450132201449180c1125208842c482188133138c077809902b309545554145928e24ac49c8407066e14b42c883710b01026611f8098807f23b44798d9911e100660098019007e0eb41dd813501c6242a067c1350025006600c8012807f004c09a8208803304d4104841f0b3a242a009c87110fe07e412380130b3a21f400c86c90d961ae42d3831510ea00fc1df83ad076a1f5443c8877088221ba01fcd5b03f1006643e887f0b1a07e4435801909aa344c43c83ad1ab621d4067829910e5004e43881f9048e13bc43b8013089221e2009c86f07d621fc2c681f902b200fc36486cb0d72169c22087d5028a004c1fb887d062a21d20afc4071b2e1602009c1f9077e144c28d886d0462004c0af8872837b09442bb8d0107d606fa063c24f0bfe06b2037c4f917150126252806f06a206bc107800304c606f41bb83c1018e034c14d804906d1098e001806f035e098c25f808f1bf901be03784be86ab06640b1831286a31294118800284e7091c34941e184460c8a080c1f70b1a07aa075c273113225fc4b3898901d6260c19b810110420e34025858d12e903ae13981e111460eb413983f901d507860808821026a25d2080c1e10202228a0f0c975024e03bc05141c19b7a0702004c00903c1076600481d8869b002426040038012000a04ac00901290d16004835480ab002402a43418012148a19ec00917b10cee0048cec867300244d5433580121fea198c00911e90cbe004880e865b00244ff432b801224ca194c00911610c960048964864700244d1431980122672189c00913250c4600489b0861700244f142fd801227ca17ac00910b10bc600489a685db00244e542e780122812171c00912390b8600489e685bb002447042d9801227d2167c00913a10a860048a08853f0024505429d801220f2148c00913850a3600489b8851700244eb4285801223e2141c00912f90a06004881e84ff00244c04277801225ca139c00913090996004898684bb002442f424b801220ba124c00910cd08e60048864846f00243f242298012211a10fc00911fd085600489168413002448442078012247a0fcc00910f507de00488be83d7002447441cb8012232a0e4c00911a9071600488a0837f002446e41b58012223a0d4c00912b106660048940832b00244fc41918012239a0bdc009140505e600489ae82cb00244ec414f801228320a3c00913f504ee004895e827300244904137801227aa099c00913d904be00489dc824b00244bc41238012252208cc009122504060048afd130903ae0048419130903961cf89ba81c7167417640d789c60c9c2598431195503461fc8130819f0c9c67a40458012028c4e88009000625042528009132625cc45f824b024224244ec81e70b461b240228530816b002448e88f51a262482051c0b50146002412381af134603144fa89fb0b1a060a062c009129d02d600480a3016a0fc412281210006129429180c5019e26c4490895f008a07b2067c58d019e12d40ee8692819f002448e811911fd03160048987130225942c68183042502d600480a311d2163447088a1116214c4368862304ca223a051c3bf147a08fc20c82550133079420b407f8012358202dc00911f20cb448d404f801224240a589728087163467c403f9aa615d2010c009029623fa004c021009e00fc004861b19e21c0c2134009801204e405a813b00b61f5c0e587d901a21f6c010804f04ae08dc14181db00fe1f9a01fc021009e016c004813b02721a843f4400980b600fc09b80090396008402782530242028c021807f0fe2031435b80ce8087016c01f8137024e002401080a3100a0264027804309a61b2435c80cf8d8e033a04cc05b007e04dc420403f816a221405a805b0396225c010804f0fba035c04c88bd114e07ec01f88ba81af02d402d81cb112e093446184050042013c3ee83e511821ac436486b903321b1c2ba88711176144c04b825d05ba0e6c27440b5804202d202dc02100b50346115844e819f20ec5d68838818b201441281a109e500fe1fd82f5029e0ce41d4803f05cd030e6b58467025d00860618021032204dc21a40218042030c3508164818703bc010c02101ad01160e8814b0342079c10f8add0ade17f2021c67b026e04ec4604021850a008421a8043026e0642021c599035e0114148828d018a136c1dc80c3081a0c940d480430329030e1dc80c3051903161488021086a071426d8ae10859008614286a1004204040c840218b321a84010849900e60f046d98df519de071416c8389028d00860d88cef0041030e216804306c90086061802103c6377a061c291035207141378337051a0e3c1f2842d0a360d32051c009009e1a840278d9b1ace121404c836700b6028c09f8a41018604e40df88388133002402786a1013204dc09d83ab024a013a04cc009009e1a8404c40b58d42013a051c7dd0fd204643ed409980b6093413980990506028c0908139104a132407540a38fba1fa40ce87da8133048c027c00901ca03440518133024e073c02d81650202038c02781b5109d013e02d80990482059408080cf009e103c20580c5041205ec430404f80b604040b280b50516013c13b40cf9016203440883890806) (q (ReplayFast.packedGroup 6 0x36c0a8816300622ff42b0846a805308fc17d8095000a1c5c014802d00a71184055402d8626059427082ec805308fc38b82fb012a05a400282cf139224fc4c8867502c634cc45e80ab017e1a8c5528b1706062c52002c23f03c6001405380290cea356c08f86250c9235c404a848509a200b40b38d5d0bb2070c01c83ed1a66014c182808101fe0182040c38d1176273449e80cd139d01864e9893f132212bc0b18dcc80a726fc4c689c709c22702016c005005219242688625090a107c2c3841907be08fc6ad80951ae2047c33a80a703c6073c0b38d5d0386176401c83ed026a00b4182810900a60e3446f888b023222b2029c25911c500b646c88d311a213844554029800a029c107823f03c6073c0018029005a0cec2cf836d006200f61b6833b026a091c0c881b503d60ca412d84d50c36180c01e8bae80631a140fb8199062605940b18abb034a04a41678309163d00b6107846d025a037c02e860c805308fc0f18095053a0cbc073802d082200a435d825d048e092c0c182488053039c11c8095014e08a424780290496167c335402d9b360252014c2f3063e05bc3558294800b08fc002809b01290016002806101c208fc6b880ab011e34ca002c0e100c2014c014823f03c600c40fe82010b3e0db4002846b0926158a002c36d0b3e08040fe81e9005a18bc040814300ce0e4c1cc8a5b14522a745238a9f08ee143c228851d0d3e14d46c7800502c614da018c59f06da065c293820315220634691859f06da00c2070c09301550186082805301c2018204dc09701550186014820f03c602ac047805702d2082c04d80610aae0db423540e1836602aa040c07d026d01862a9820a80a708fc00186751ae203841198104805308fc01480030cea356c20f8d71012a0384082855d05d60ba404085dd0aba0a241774029815600a420c841f03c6023c0d983570c4a357414d8d57005e0bac2ae8cea805307a4151820f047e078c05580970126023c0d9809500ae0cec0b4859f06da050c235803101fe041c014855714b628d454f8a29153a291c02985391a661144030834302ba2a12037c48f064e12bc037412f84be04bc15e82a5150504be53b82b11941047e1ec84188233091c0c14079810e01e417c829281832714051c9fd0146025408c858d134a028c04a8225032a254433a891903a6090c67c80c113ed046609a88d6814727f40ca80a301d62c144e2858d11ae25444d2824501de060c4fb40a381de06541df89f7134a271412081e9014619d413a89511232161c0ce89fc822f1a8404a40b9817208240ed833082230a1409c833505c61bc410f40d7841204d419a40d583b606d409a832e817307540ef8198811701f42718011009206bc03480ef06da167c19e8431008a022c66f80d5046202e206ac0d3175603541438a99058232da05cc465023d022e0888117022a081454c8629196e0b0c1558ce705a6333a03ec119011600fc26a80b900fa209c04a83f71ab62d8444c8387108a210c2c2852d080e365203ec12f00fa04642c8808b007e13540ed824701ae096c30d8cf10b06344c1e2825b0c3a1ae418a8693096224440a2890e81af04bc03e824702321644045803f044a08ac4b188fd096222644cc83eb0aee035c35b835319e2344c4cd412f80fa08bc045867500fa04642c8803f03b604bc454824704b633e430e88c90d720eb418a8d5b118904be09a807c8233022c03e81190cea233c05c81351095046609e88cf122a04644d0807d01720fcc097413d8d42245408c89a100fa278405c83ef025f026442541198b2e01f60458119106a00fc4de84d509c604bc07980f500fa0fdc09f8089062d01f604584e3137a00fc26a8119106a04bc32789b5018222dc05f84490b0e26cc1f483ad16c201f432483d904a61afc36081670bde16ac262812b120601ec0e180ab00720fb2097c98b136e138444c89b48233022c4c5803f137a135407789b70b0a1b242f58069047e06bc45b8903098a26ca06bc225026a22a205cc0ef02b2022a008c3bf0021026e12a84188117022c0914099896209440ef80b88117055418c809903960a340ed808b02320684258813d024a06c4350822906fe04ba045c09903960a3412381db06320554236809b01160f7c0978229095e02e611286928133094c18c8155051a076c04c81191a021adc3bb813281330a340248135045101f64d981ef116d00fe04c803f00fa22644ab880b127a254c4978591044a14c43688623026a05dc05c888a80fb00fc03e864f127902e633a88f080fb00fc04c80c10c9e222c09a880a807f026403e803f0172035c04a814587ee2d8206bc07d007e02e427180d7075a356c14c81350686222444384af073209bc193815681af01f401f80b901830fe45b040b98132256c40685910172223433a88f3018205dc30e86a10d720c544a640c1844a24c205cc099026a203201fc099007e0254025c3f71ab6366c6b38363090a11a201fc07d06ce026438b859706860eac01f8937124e089409a889307f219a405c8641026211641b1855b0abe0a1c5d5806106be252a01fc07d0b2e0e341b380990e2e0cdc1a1804b026a220c1fc80b90cea0d8c4968287007e051413780d680fb24a403e89450b12086420f407d8b0e03044948099100a251410c807d1b3224fa03ecd5b12760fac04c880509c6) (ReplayFast.packedGroup 6 0x197c2e6812d0176042c03280aa805f0fbc1768209060e05940178337096a110429686590cbe17ac2e1860b042e08ec11e81ad0d3a01ec17f8aad0259020603c8099041101e61f7869319f212d409c406f859e0b641718193053e091c11284b515ed019e0b1805880c3003412e402180420c9202cc4411a1233fa026c05902f2013411c814f06da1bc400682a080b303ac0268239051604d40c88353054216bc0bd838d02f2053c1b681f8809b053c00682a102f20a2c1b68049040e08d40d780a2805f0034167840702c9007e030808100de026c540401d87ee127200cc00503c9005600a828c801b0074001803d0032003400e800301de00bc026801f06d90136005804d012a08dc1258239008e08740f38aaf05e90136005813503220ca40e481fb008e06fa017c1c5026a0a0200cc00d003a000c07782fb012a00f400c81350389006600e8003001a03bc17d8095007a006409a8100803303bc17d8095001a007409a822b000600f400580af036a03cc07a802f03da006201ec349015d007600e80ef007a0cbc01e800d06a601e201ec00d06a600f4009c13500260ca201ec0ef049600341a980ef03ae088c1238013026a0cd404a82490342366c2c684d104b62ebc30d401383ae088c12381eb002604040d0825703da186c02681c8802b1634099400d801603bc145829701ea00345c880b0801b0034005828b033200f400e8209034200540fb8297051a059418980ef053a073c19d816300ce016417680bf0732042c2e485f30c0607342bd83c880b3002c1458199007a007410481a1002a07dc1f98297008e0ea42938291068a12d406380bb04f100f600a81f703320c4c077829d000609dc0f380bd04a60fcc09080af01e603d403d802f02561a04104401f852e03bc05880af01ea10a200ac00b05160a5c1468199062603bc14e80930d420d4c0db8209052209dc17681a107de0e64106400d862603bc14e800d06a606dc01e400d8626002c14580ef053a05940fb8253052e0a340cc808709a2137426f808b0412068400a8171001a073c001827d0a022ebc00f833b0bc20e0c0b18067033e3044576805518310036005828b00b200340cc808b002a0a5c0778075016101660cc808b00b202bc0488056802b005457a8058811703d400584810515021e0cc800b0516366c18f8b6f05ee120402cc29103ee094c104834503422adc25a86bf07c217bc04f403d84ee07ec176400b80160164104803d010e022c0fb86a106a60a441678313013308d40b2408b810e0164005820904a2066405c8d010d6e05943bb8312810f138c1b640598b2e01640438099014a340409a86b719e2022c12e8d130491022e05284b1010e091c2cb80991a021afc2f78acb00f607d404540a58132049c02c85970016138c0538135067a06bc19a409989c6002c05c803d0b2e021c05284b100b2091c04c82dd065207ac67c8777044a1adc11b81a30379026601e86a10b5e02641f583ef05f9026601e81b1011e138c00580b90b2e021c05284b100b2091c2bb80990d6e0ce46788d13062102961238013043e06c4350808f067a08541128496811f045c11b40878b2e00f40058331010e06d40d886a1065e03141f780990655021e02c81a900160cc42cb8d010d6e33c41958531027501e609a81b480b301e402c803d06a6165c09a832901320fac5b38bad037d01e602c803d01de0d4c2cb8247001602e411b832f1a021adc125877704910166077800b066a00f40058353019d00f601e8003001602e4271859f06da06bc350813f18d212c406b8012807b000c00580b909c60cf4218859f06da31a2005c00b012e037c5b384e306da0014024809501b60a4413b81f703de093405e86c10b5604ac03d81c10151002e005801d841e001407980f500ae12ec250400b812e037c00e800b010e023c052809501aa04d405a80dc803b06641488165059e03340fb400b81be138c04b836d0b3e00140058059003a03a404a81d9157a2cc4094803d03ed016600281510375002e05b801d0016034c07b401d800a01e405480590039037e06f8093812618e400283a7004a02a206fc0930c72001422140dd96ce165c1238693095e04d40e440db826a165c1238b67036a07240e281db095e08ac3494097812e001405740b5844a0ca2053c0b514f2004a04dc081055e2a32040c06100de0b141568a8280df0b24163815280c3139c52882cb056a32fa029c07d119a04d44dd403180fa2122014c12f04be099c23d4005800a00a4018823f0e2e014c0d980a702d2018412a841d0ab6157c51b4061800a0eec014403180520eb4002402982d2001410781e30006167c1b6802906fa03d40798057005e05440e185b1027e0504263803708aa11aa014c1e306da08fc19d8029000a00c404b8d671b3602ac02e82d50d1900c60a380c505b209c41914029841e08fc0f181cf005200c4001806108da024c3b280dc80c30bec01e8094806308fc0b48005075a0eec38b82551af61074055855b0abe06cc51b4029800a078c0e780290a3e0edc1da828d051607dc1b6806e805308fc0b48005041e00a404980a7011e06cc6998057005a16c411983bb04aa10742ad8a36805b16c40014029800a08fc016871700521344055832105aa35ea016c005075a083c02b8169000a08fc0f1800306760c4c2cf819906da))) (q (ReplayFast.packedGroup 6 0x662b0810c801f0ccc03b807d0055001605f84410bae04aa001c00300960064002859d00050016001808f0006003c320800501f2026400d87170139003e00780aa80b316340f6400f8006107c02c8115001e117c69b40598006133c00c4055868e16940594051811a06640e8820880870ca40fb8247001a06d40f5810103060b7200ec04d012a0bcc6cd801d027e356c581843904d500a60148249012a0fdc20c863510821a8407883b5075a07fc1304029808621a4409884100521ffc0e982430492025431a858704b6187435c86a11a021fa2021c24903e20252014c0970129008e68785c11a7e02ca009c1650a5a0c4a000c0b10046004c5bd844d155201b403980010052042407f8b7315f2017c05b8b5b021e362c3278355026a010a014c6bb0129008e06d80138046004c5bb82d50161004e0288013051e00a400083af0045014601182db059a2ddc0098b7d076e05b456d8055015a13ac1878b7e8047004c5be802300a22dd40b680b9013e2ddc2db8a3880a3008c1d8802300262df406c8a39014e2ddc08e8b730ce619ba011c01316fa008c51c809f02d9008e0098b7d02da034c05c8b7515f62dda009c01314720b7c1698b7702da028c3518b748027019405840079982029465540038026001c0018005039e00bc0118291041212d455b800b0d7e066402685ef034206b40378047836200b2011c0230026001c0018005067607840d8804704460cac0d58328808f088c10f4023800a00bc01183eb000e073c1398047096a087c03c800d05c5011e0028007002600bc0628323028e060c02340138046001c0d78013053a003416781651b320c4a009c005000e06bc028802f0d42004c124800d04ba060c1254013800a004a028c199065e04d435081b4808f003416c4023801a001c0018005039e00bc01185af00a20bb2011c005005e001c00181cf0046011c0d1805185e20cb425b82e6808f008c023824b026a0ca2023c1cf000e0014017833b008e097409a82dc808f33e407281ea8047001c001800506260bb4167835503460cec0d28164800f0db400181cf0046001c073802d0201001e011858d0622088c1a6800500fe011c0018231035e051c25a80070686014c2448bf118ea10dc0b54023804606bc1aa8165008e0c4c19d829d00b200341674023833200140238003039e031c002836d04120a4425a819903420c4c0b28355008e0fac1a1802f0b0e000c0e78231010a008c02885131b12014c2448493180e141c21b843d19d101461048291096a038c2258d908047073c0118507086e15940b5851317f630ac0c78050810b08240d0857b0a5a073416785f5010a17ac03781ac818f082414884b507d606841b6829d005a0824080806f017e031a023c36d000a00bc00181cf01d20594104831303320bb40d085af03460cec023829100de12d40d685e90be6180c1eb857b02f903a600280030b1a0b9c2d781a301ca0402073c58d01cb04d412440e384120a440378de281c3062415b809b012230146288173174503765f48be5014a2f8a06dcb7b02da026c05a809116fa2ddc2568b74802b0b0400a40d98586005206bc2bf0029035615e801481a70aec00a40cf858e0052066c3930029032615a8014817b0acc00a40bb8562005205cc2af002902d6156801481530aac00a40a785520052052c2a70029028e1528014813f0b2400a409b858a005204cc4490019024e27d827a807f00fc005405184a20142048c2b9002902360ee81d70661019e1cc8014800f01cc00c8499034e001c6d44017844e019a007c00f002e01d2043c4ed06020302040cbab016101f606c8c92803f0ba400f801480530b94014801480a709bc00a403186ea0f2c1b94015802a0a3404680e3002a0a3422f808c802b0054043807d012200c402983f913de039444c841916c227941c389e903f20202048c0110029021e00a859d03e2021c047cad90129021e00a859d026a19040434015811e020407782e10266005412381830245023e099800d05c208a409a80870102163429686f102be04942d7830a811b01f44dd408b845e08b413b4087916e0204467858d039601f4466859d09de117c26588c711920e1c0fc4081863201f44cf845f01c5017e02f8171010212342458487063502062ee862f02c2086c040868505d2021c04582e1063204cc0aa81a48117017c0f98d58810f18bc34282e90102058410d808705c20c6409980150349021e317868505d202040b0821b0116107c2c380868117132c4f440878b3a267c0d289ee810318bc15185bd003d01be1a2829080870ca40b181b4805b0e1401786a1005a0c4c191821f06220fbc25a858d06761a4a016c385005e0cec016402f848e0944104402d86a61a841c285af024e023c037802d0522010c0a3402d86a61a841c285af024e023c0378081005e00b4064812c805b023403d8127011e0fbc2c6838500fe12d42d782e7071a021c2c3808b0bda17c42f785cb0bca194430c86bf1592144c0488093005a02ec07d820b02920d340cd402d8b5e0b9c19b8127011e0e341c2835302160d3c032826d04de04cc24c82eb05ca0a3c1b9852b042215942ee80b1053614e40168ae51635024e19b838d0b8e0f4c1e6830d06ba0dbc136834b02660a3c0858499030102460d0813a810f19642f5808700f6022e586813a810f) (q (ReplayFast.packedGroup 6 0x4d4002400f8002008c0058007012a000c00c801b003a03fc62f8c4f001e317200ec00301fe315a00dc007012a006c0e3801d003e021c07f8af0803f03fc579401d81fe2bba00dc01b003a021c07f8c02803b03fc609401b81fe307200cc0010076008c0058007012a000c00d85530032007400f81c716362c540438b16803f2b54567808715a100760018b2b164e2cbc5948b2516462c4423b814c8037006c00e81c716420424593401d96320424589401b959a2b4a00ccb2d15ae071c58e4015801600a2000c00b0001003e18084eb0181001e0058006801b000c058800b001a0b5c00c400b8016000c0588003022a2e246bc40018002000c018801100a90036006800100222c02006c00100be00a400f801b068d001e023802c8003001c0168001008201740238478800f00540b080450003009400a800d0006009c692801d0aba001c00081751881001e006802d001e00ac01780110126021c003402b801a009c6928025002a2e8400e855d02ea31c2013c47f0d5d003e00c8027005a0094007802b168d009e00a802500060584021400f808e003c00e855d01fa31fa012c0030162011c0138025006600e401a803702d900e6023800f00062c940818049187d00de01c8d78806b05cc00a4033804a009c023800f01fe012a013c025004d00ae01b804715c5009e04d8091008e003c01380ff1681009e023800f02120244023800f009203fc5994015805600d400a8047001e0134048809b016a30145ff8027006600f402780ff1629013600a80471802035c0528c15181a009c019803d009a2c5c027c0371a65013607f800e802b01346008015149d013604880cf149900d601a802c80972cf406b8b48806b011c0018b890c7500ae001802b182602c431780470e2605b40018c570316334a015c02b006a034c02585dd1835012e015802d004e012c2ae8098809700ac016845b00060e845f48b65030e2fca01ac02b0006300c05880630006313c0238d23195e1c4c134402b808200ac01a83a1180500d601a802b0082028c1d08c0e806b00ac02083a1182500ce01980348087334c62b817f182501060258042805700ac020802b009a29d40518a80809b00ac05d80d5193d00ce2a780328097013404d804a809b013405a80911941013665480a5197d012e02180bd01ae3272024c55d0039011e017801900e601ac077868c808b000c07040438086329c64f80b9195d010e0218cbd014e334a021c0a301a63312004c39d001100f6334800880771a44004403589220022019c3a5001100c66b88008805f1924004402988320022011c4cf0011007e1fa8008803b107c004401b87ee002200cc6250011005e24285d88023356c004400f800602c40088095001e004e16a8d668023002404a83f70006003c008864f008e008a008c0950022003c6b3803305a1004604a801105e60c7c1b08d668023025400483f7008e343a007c0091ab60252006c4cb0011001600789cd13b6000c05880af006a004400280ef007a015c46082f7063a0df4006400593b6273400280118012265400180b112860e7403989d3002e0072007c8990011001600489cd07d6003c4608253000a004400e4005918227344e989db000626542268004801f0024001808101a10036004801d139a02fc09380670006356c0608053016202bc02a80351a662cfa005c3bb0013002401080450012002c028802d022603bc00180ed1a3a068c006803b001d003603980030002111c0178027001a046c00c400d809605d406e400b8092002619d800b009a00a40cc8313053a058c00682cf00121264066803080130cec014804f001a002c026801b00120b3c0cc831302c60a7401080430006007c07f812917d2062455c80510372056c0098c20803f0cec014800d0042010c16781990626058c1f98253000605940578cff00f6199c302401b8c5e007a004c313053a06640b18bf301fe041c004801b1626292c05b8070805300840218253026a0cbc014824b0b1a060c030404f801a06641898163070e0cec018c16506260b3c67f852d0c12181c32d86cb006202842c2402f805e37aa01dc003022a02c2017c003007600ba00fc5dd0d0a007a022c0ef0089011e1fb82f315ea0cfc0444041819e02d40488a70805f01040594021804200bc068800306a60202017c02107f204c41ca802d800602c2010c0df008e02340018069004200b46e980650001008606f804700d21a8404a80030042013c017808d005b002c016804c805f02346e9808b000200bc03f805a809f0ff40658452805f052c141805904250086350808d0016013400180f5005e013c67781b11ba60d04000802100ca163467c805b029609fa032c13902960992027c02f012a00b46e98233009e04e45e38264809f000401080950b1a12e40888bc704fd011e06f820900160134001819903a2011c104819903a209dc027800108ba030c041833308ae0ff40c2851b05d9001e003805d00ca00d423a800708b601b403a8077074201ba03bcc81012231d203acba5012205b2037c175182e0244603406d800e017422d8065006a2f140018c5f030e01d40898c8680cb000c057400780ca001c04880b51945019666a8cb10146331a02fc0030165012e61d8c3d014a3102015c02b194e29cc0648c9c805700ac00a80a9197900ae53f80a5150d) (ReplayFast.packedGroup 1 0x100060044009802c8007002c0178001004600541ec8007012a0084001800d02ce35740168009087e0c7420880170906347c007803f1122))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22372 : (runProg 6 (evenMask 217) (s22372,get4 s22372 0) p22372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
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
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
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
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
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
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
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
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [12] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h62 h72 h79 h80 h84 h103 h104 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u103 (R u79 (R u72 Z335 72) 79) 103)
  have u8 := (R u72 Z353 72)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R u79 (R (R Z772 u71 71) u77 77) 79) u80 80) u111 111)
  have u95 := (R (R (R u79 (R (R Z774 u71 71) u77 77) 79) u80 80) u111 111)
  have u94 := (R u95 (R u93 Z1484 93) 95)
  have u89 := (R u95 (R u93 Z1489 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u125 := (R u95 (R u93 Z1492 93) 95)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u95 (R u93 (R u79 Z1582 79) 93) 95)
  have u91 := (R u95 (R u93 (R u79 Z1591 79) 93) 95)
  have u87 := (R u95 (R u93 (R u79 Z1593 79) 93) 95)
  have u127 := (R u95 (R u93 (R u79 Z1595 79) 93) 95)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s22372 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4966 u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1349,(R Z5842 u127 127),Z1349,Z1349⟩,⟨(R Z2381 u126 126),(R Z7589 u104 104),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3570⟩,⟨⟨(R Z269 u8 8),(R Z5102 u87 87),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1750,Z6849,Z1750,Z1750⟩,⟨(R u113 Z2605 113),(R Z7707 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3767⟩,⟨⟨Z580,(R Z5450 u91 91),Z580,Z580⟩,⟨Z1936,(R Z7207 u104 104),Z1936,Z1936⟩,Z2873,(R Z4119 u127 127)⟩,⟨⟨(R u20 Z997 20),Z5638,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u75 Z2230 75),Z7508,(R u75 Z2230 75),(R u75 Z2230 75)⟩,(R (R Z3234 u31 31) u61 61),(R Z4499 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4987,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1416,Z6533,Z1416,Z1416⟩,⟨(R u49 Z2490 49),Z7616,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3618⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z5122,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1815,(R Z6887 u71 71),Z1815,Z1815⟩,⟨(R u113 Z2708 113),Z7735,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3843⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5502 u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R (R u103 (R Z2028 u71 71) 103) u104 104) u111 111),Z7227,(R (R (R u103 (R Z2028 u71 71) 103) u104 104) u111 111),(R (R (R u103 (R Z2028 u71 71) 103) u104 104) u111 111)⟩,(R u124 Z2976 124),Z4167⟩,⟨⟨(R u29 Z1044 29),(R (R Z5671 u91 91) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2267 u60 60),Z7524,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3318,Z4563⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5011 u96 96) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1501 29),Z6800,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2519 113),Z7636,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3677⟩,⟨⟨Z475,(R Z5144 u96 96),Z475,Z475⟩,⟨Z1833,Z6994,Z1833,Z1833⟩,⟨Z2773,(R Z7771 u104 104),Z2773,Z2773⟩,Z3878⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5537 u87 87) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2133,Z7251,Z2133,Z2133⟩,(R u124 Z3080 124),Z4350⟩,⟨⟨(R (R Z1145 u85 85) u94 94),(R Z5719 u96 96),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u124 Z2288 124),(R Z7545 u104 104),(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3380,Z4659⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z5043,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6826,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),Z7672,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3725⟩,⟨⟨Z508,Z5178,Z508,Z508⟩,⟨(R Z1865 u104 104),(R Z7086 u71 71),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R Z2835 u87 87) u127 127),Z7831,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩,(R Z4074 u91 91)⟩,⟨⟨Z936,(R (R Z5587 u91 91) u96 96),Z936,Z936⟩,⟨Z2185,Z7492,Z2185,Z2185⟩,(R u124 Z3098 124),Z4434⟩,⟨⟨(R u20 Z1219 20),(R Z5760 u127 127),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u45 Z2330 45),Z7567,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3508,Z4912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4970 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1356 u89 89) u94 94),Z5853,(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,⟨Z2435,Z7594,Z2435,Z2435⟩,Z3578⟩,⟨⟨(R u72 Z277 72),(R Z5106 u87 87),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1761,(R Z6857 u104 104),Z1761,Z1761⟩,⟨(R u113 Z2615 113),Z7715,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3793⟩,⟨⟨(R u16 Z584 16),(R Z5459 u96 96),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1945,Z7211,Z1945,Z1945⟩,Z2881,Z4139⟩,⟨⟨(R u20 Z1001 20),(R Z5649 u127 127),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z2243,Z7512,Z2243,Z2243⟩,(R u62 Z3266 62),(R Z4519 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4993 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1424 20),(R Z6747 u71 71),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u49 Z2497 49),Z7620,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3633⟩,⟨⟨(R (R u72 (R Z400 u71 71) 72) u80 80),(R Z5128 u91 91),(R (R u72 (R Z400 u71 71) 72) u80 80),(R (R u72 (R Z400 u71 71) 72) u80 80)⟩,⟨Z1821,Z6947,Z1821,Z1821⟩,⟨Z2734,(R Z7742 u104 104),Z2734,Z2734⟩,Z3852⟩,⟨⟨(R u16 Z682 16),(R (R (R Z5521 u87 87) u91 91) u96 96),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z2044,Z7232,Z2044,Z2044⟩,(R Z2997 u126 126),Z4175⟩,⟨⟨Z1117,(R Z5689 u91 91),Z1117,Z1117⟩,⟨(R u124 Z2271 124),Z7530,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3335,(R Z4587 u127 127)⟩⟩,⟨⟨⟨Z87,Z5017,Z87,Z87⟩,⟨(R u29 Z1505 29),Z6806,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2524 49),Z7640,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3692⟩,⟨⟨Z491,Z5151,Z491,Z491⟩,⟨Z1837,Z7029,Z1837,Z1837⟩,⟨(R Z2782 u126 126),Z7781,(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3882⟩,⟨⟨Z883,(R Z5546 u87 87),Z883,Z883⟩,⟨Z2152,(R Z7266 u104 104),Z2152,Z2152⟩,(R u124 Z3085 124),Z4355⟩,⟨⟨Z1167,(R Z5732 u96 96),Z1167,Z1167⟩,⟨(R u45 Z2301 45),Z7551,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3432,Z4679⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5053 u127 127),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6832,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2574,Z7681,Z2574,Z2574⟩,Z3730⟩,⟨⟨(R u79 (R u75 Z539 75) 79),(R Z5186 u127 127),(R u79 (R u75 Z539 75) 79),(R u79 (R u75 Z539 75) 79)⟩,⟨(R Z1869 u104 104),(R Z7090 u71 71),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2846,Z7844,Z2846,Z2846⟩,Z4082⟩,⟨⟨(R (R (R Z983 u84 84) u87 87) u91 91),(R (R Z5597 u91 91) u127 127),(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,⟨Z2195,Z7496,Z2195,Z2195⟩,(R u124 Z3102 124),Z4450⟩,⟨⟨Z1307,Z5775,Z1307,Z1307⟩,⟨(R u45 Z2334 45),Z7571,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3527,(R Z4920 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4975 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1375,Z5993,Z1375,Z1375⟩,⟨(R u16 Z2454 16),Z7604,(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3593⟩,⟨⟨(R u72 Z286 72),(R Z5111 u87 87),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1788 u39 39),Z6866,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2649 u60 60),Z7724,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3813⟩,⟨⟨(R u75 Z595 75),Z5467,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R Z1971 u104 104),Z7215,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R Z2942 u89 89) u125 125),(R Z4147 u96 96)⟩,⟨⟨(R u20 Z1005 20),(R (R Z5657 u91 91) u96 96),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z2249,Z7516,Z2249,Z2249⟩,Z3273,(R Z4533 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4998 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u124 Z1455 124),Z6757,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2507 113),Z7624,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3641⟩,⟨⟨(R (R (R u72 (R Z404 u71 71) 72) u80 80) u104 104),(R Z5133 u91 91),(R (R (R u72 (R Z404 u71 71) 72) u80 80) u104 104),(R (R (R u72 (R Z404 u71 71) 72) u80 80) u104 104)⟩,⟨Z1825,(R Z6951 u104 104),Z1825,Z1825⟩,⟨(R u62 Z2749 62),Z7749,(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z3861⟩,⟨⟨(R (R (R Z720 u77 77) u80 80) u94 94),(R (R Z5526 u87 87) u91 91),(R (R (R Z720 u77 77) u80 80) u94 94),(R (R (R Z720 u77 77) u80 80) u94 94)⟩,⟨(R (R Z2054 u8 8) u39 39),Z7237,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,(R Z3020 u60 60),(R Z4322 u91 91)⟩,⟨⟨Z1121,(R (R Z5701 u91 91) u127 127),Z1121,Z1121⟩,⟨(R u124 Z2278 124),Z7534,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3352,Z4602⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5024,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6811,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2531 49),Z7646,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3710⟩,⟨⟨Z498,Z5158,Z498,Z498⟩,⟨Z1848,(R (R Z7045 u71 71) u104 104),Z1848,Z1848⟩,⟨Z2787,Z7795,Z2787,Z2787⟩,Z3886⟩,⟨⟨Z926,(R Z5555 u87 87),Z926,Z926⟩,⟨Z2159,Z7284,Z2159,Z2159⟩,(R u124 Z3090 124),(R Z4402 u87 87)⟩,⟨⟨(R u20 Z1202 20),(R Z5738 u96 96),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u45 Z2308 45),Z7555,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3452,(R Z4718 u127 127)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5091 u96 96),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1729,Z6839,Z1729,Z1729⟩,⟨(R u49 Z2587 49),Z7690,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3738⟩,⟨⟨(R u75 Z547 75),(R Z5424 u87 87),(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u45 Z1880 45),(R (R Z7145 u71 71) u104 104),(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2859,Z4094⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R Z5602 u96 96),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R Z2212 u11 11),Z7500,(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R u62 (R Z3179 u61 61) 62),(R (R Z4470 u91 91) u96 96)⟩,⟨⟨Z1322,Z5796,Z1322,Z1322⟩,⟨(R u45 Z2338 45),Z7578,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3533,(R Z4955 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4981,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1385 u11 11) u31 31),Z6365,(R (R Z1385 u11 11) u31 31),(R (R Z1385 u11 11) u31 31)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),(R Z7611 u104 104),(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩,Z3613⟩,⟨⟨Z290,Z5117,Z290,Z290⟩,⟨(R u103 Z1797 103),Z6877,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u124 Z2671 124),Z7731,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3827⟩,⟨⟨Z605,Z5477,Z605,Z605⟩,⟨(R Z1976 u104 104),Z7220,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u62 Z2964 62),Z4155⟩,⟨⟨(R u20 Z1009 20),(R Z5665 u91 91),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z2257,Z7520,Z2257,Z2257⟩,(R u62 Z3280 62),(R Z4539 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5005 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1471 29),Z6794,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2512 113),Z7631,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3647⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R Z5139 u96 96),(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨Z1829,Z6964,Z1829,Z1829⟩,⟨Z2763,Z7763,Z2763,Z2763⟩,Z3874⟩,⟨⟨(R u16 Z793 16),(R (R Z5532 u87 87) u96 96),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u109 Z2110 109),Z7245,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3024 u60 60),Z4335⟩,⟨⟨Z1140,(R Z5712 u96 96),Z1140,Z1140⟩,⟨(R u124 Z2284 124),(R Z7541 u104 104),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3372,Z4651⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z5037,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u16 Z1625 16),Z6815,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2551 113),(R Z7661 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3718⟩,⟨⟨Z503,(R Z5164 u127 127),Z503,Z503⟩,⟨Z1858,(R Z7082 u71 71),Z1858,Z1858⟩,⟨Z2805,(R Z7810 u104 104),Z2805,Z2805⟩,Z4062⟩,⟨⟨(R Z931 u84 84),(R Z5572 u87 87),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z2177,Z7291,Z2177,Z2177⟩,(R u124 Z3094 124),(R Z4422 u91 91)⟩,⟨⟨(R u20 Z1208 20),(R (R Z5746 u96 96) u127 127),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u109 Z2315 109),Z7559,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3472,Z4908⟩⟩,⟨⟨⟨(R (R (R Z244 u71 71) u77 77) u85 85),Z5096,(R (R (R Z244 u71 71) u77 77) u85 85),(R (R (R Z244 u71 71) u77 77) u85 85)⟩,⟨Z1735,Z6843,Z1735,Z1735⟩,⟨(R u49 Z2591 49),Z7696,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3759⟩,⟨⟨Z565,Z5438,Z565,Z565⟩,⟨(R u109 Z1917 109),Z7203,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2866,Z4103⟩,⟨⟨(R u20 Z993 20),Z5612,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u75 Z2219 75),(R Z7504 u104 104),(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R u62 (R Z3183 u61 61) 62),(R Z4479 u91 91)⟩,⟨⟨Z1329,Z5807,Z1329,Z1329⟩,⟨(R u109 Z2359 109),Z7584,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3563,Z4960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4967 u87 87) u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1353,Z5843,Z1353,Z1353⟩,⟨(R u45 Z2383 45),Z7590,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3572⟩,⟨⟨(R Z270 u8 8),(R (R Z5103 u87 87) u91 91),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1755,Z6850,Z1755,Z1755⟩,⟨(R u113 Z2612 113),(R Z7709 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3769⟩,⟨⟨Z581,(R Z5454 u96 96),Z581,Z581⟩,⟨Z1937,Z7208,Z1937,Z1937⟩,Z2875,(R Z4134 u87 87)⟩,⟨⟨(R u20 Z998 20),Z5639,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u75 Z2235 75),Z7509,(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R (R Z3235 u31 31) u61 61),(R Z4514 u96 96)⟩⟩,⟨⟨⟨Z35,(R Z4990 u127 127),Z35,Z35⟩,⟨(R u20 Z1418 20),Z6541,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u49 Z2492 49),Z7617,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3619⟩,⟨⟨(R (R (R Z324 u8 8) u15 15) u39 39),Z5123,(R (R (R Z324 u8 8) u15 15) u39 39),(R (R (R Z324 u8 8) u15 15) u39 39)⟩,⟨Z1818,Z6903,Z1818,Z1818⟩,⟨(R u113 Z2713 113),Z7736,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3847⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5510 u87 87) u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R u103 (R Z2029 u71 71) 103) u111 111),Z7228,(R (R u103 (R Z2029 u71 71) 103) u111 111),(R (R u103 (R Z2029 u71 71) 103) u111 111)⟩,(R u124 Z2986 124),Z4170⟩,⟨⟨Z1095,(R Z5675 u91 91),Z1095,Z1095⟩,⟨(R Z2268 u60 60),Z7525,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3325,Z4567⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5014,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1502 29),Z6801,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2521 113),Z7637,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3689⟩,⟨⟨Z478,(R (R Z5147 u96 96) u127 127),Z478,Z478⟩,⟨Z1834,Z6996,Z1834,Z1834⟩,⟨Z2776,(R Z7775 u104 104),Z2776,Z2776⟩,Z3879⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5538 u87 87) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2136,Z7254,Z2136,Z2136⟩,(R u124 Z3082 124),Z4351⟩,⟨⟨(R (R Z1146 u85 85) u94 94),(R Z5720 u96 96),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨Z2290,Z7546,Z2290,Z2290⟩,Z3382,(R Z4671 u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5046 u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6828,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),Z7675,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3726⟩,⟨⟨Z509,Z5179,Z509,Z509⟩,⟨(R Z1866 u104 104),(R (R Z7087 u71 71) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2840,Z7832,Z2840,Z2840⟩,(R Z4075 u91 91)⟩,⟨⟨(R u20 Z941 20),(R Z5588 u91 91),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z2186,(R Z7493 u104 104),Z2186,Z2186⟩,(R u124 Z3099 124),Z4442⟩,⟨⟨(R u72 Z1243 72),Z5769,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u45 Z2331 45),Z7568,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3509,Z4915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4972 u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1358 u89 89) u94 94),(R Z5856 u127 127),(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,⟨(R u16 Z2442 16),Z7596,(R u16 Z2442 16),(R u16 Z2442 16)⟩,Z3579⟩,⟨⟨Z281,(R Z5108 u87 87),Z281,Z281⟩,⟨Z1762,(R Z6862 u104 104),Z1762,Z1762⟩,⟨(R u113 Z2616 113),Z7717,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3794⟩,⟨⟨(R Z589 u11 11),(R Z5460 u96 96),(R Z589 u11 11),(R Z589 u11 11)⟩,⟨Z1948,Z7212,Z1948,Z1948⟩,Z2884,(R Z4142 u91 91)⟩,⟨⟨(R u20 Z1002 20),(R (R Z5653 u91 91) u96 96),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z2244,Z7513,Z2244,Z2244⟩,(R u62 Z3267 62),(R Z4526 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4995 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1425,Z6750,Z1425,Z1425⟩,⟨(R u49 Z2499 49),Z7621,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3635⟩,⟨⟨(R (R (R u72 (R Z401 u71 71) 72) u80 80) u104 104),(R Z5129 u91 91),(R (R (R u72 (R Z401 u71 71) 72) u80 80) u104 104),(R (R (R u72 (R Z401 u71 71) 72) u80 80) u104 104)⟩,⟨Z1822,Z6948,Z1822,Z1822⟩,⟨(R u62 Z2736 62),(R Z7743 u104 104),(R u62 Z2736 62),(R u62 Z2736 62)⟩,Z3854⟩,⟨⟨Z696,(R (R Z5522 u87 87) u91 91),Z696,Z696⟩,⟨Z2047,Z7233,Z2047,Z2047⟩,Z2999,(R Z4186 u127 127)⟩,⟨⟨Z1118,(R Z5693 u91 91),Z1118,Z1118⟩,⟨Z2273,(R Z7531 u104 104),Z2273,Z2273⟩,Z3337,Z4594⟩⟩,⟨⟨⟨Z88,(R Z5020 u127 127),Z88,Z88⟩,⟨(R u29 Z1506 29),Z6807,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2525 49),Z7641,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3696⟩,⟨⟨Z492,Z5152,Z492,Z492⟩,⟨Z1838,(R Z7039 u71 71),Z1838,Z1838⟩,⟨(R Z2784 u126 126),Z7788,(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3883⟩,⟨⟨(R u20 Z894 20),(R (R Z5550 u87 87) u127 127),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z2156,(R Z7269 u104 104),Z2156,Z2156⟩,(R u124 Z3086 124),(R (R Z4378 u87 87) u96 96)⟩,⟨⟨(R Z1169 u31 31),(R Z5733 u96 96),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨(R u45 Z2302 45),Z7552,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3434,(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z5088 u87 87),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6833,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,Z7686,Z2575,Z2575⟩,Z3733⟩,⟨⟨(R u75 Z542 75),(R Z5189 u127 127),(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R Z1870 u104 104),(R Z7094 u71 71),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2852,Z7846,Z2852,Z2852⟩,Z4083⟩,⟨⟨(R (R (R Z984 u84 84) u87 87) u91 91),(R Z5598 u96 96),(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,⟨Z2197,Z7497,Z2197,Z2197⟩,(R u124 Z3103 124),Z4451⟩,⟨⟨Z1315,Z5779,Z1315,Z1315⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7572,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3528,(R Z4952 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4978 u87 87) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1381 u11 11) u31 31),(R Z5997 u104 104),(R (R Z1381 u11 11) u31 31),(R (R Z1381 u11 11) u31 31)⟩,⟨(R u16 Z2455 16),(R Z7605 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3594⟩,⟨⟨(R u72 Z287 72),(R (R Z5114 u87 87) u127 127),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1789,Z6868,Z1789,Z1789⟩,⟨(R u124 Z2662 124),Z7725,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3822⟩,⟨⟨(R u75 Z599 75),Z5468,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R Z1972 u104 104),Z7216,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2946,Z4150⟩,⟨⟨(R u20 Z1006 20),(R (R Z5658 u91 91) u96 96),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z2251,Z7517,Z2251,Z2251⟩,Z3274,(R Z4534 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5001 u91 91) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1460 u84 84) u91 91) u96 96),Z6758,(R (R (R Z1460 u84 84) u91 91) u96 96),(R (R (R Z1460 u84 84) u91 91) u96 96)⟩,⟨(R u113 Z2508 113),Z7625,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3642⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),(R Z5134 u91 91),(R (R (R u72 Z405 72) u80 80) u104 104),(R (R (R u72 Z405 72) u80 80) u104 104)⟩,⟨Z1826,Z6952,Z1826,Z1826⟩,⟨Z2750,Z7753,Z2750,Z2750⟩,Z3866⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u94 94),(R (R Z5527 u87 87) u91 91),(R (R (R Z721 u77 77) u80 80) u94 94),(R (R (R Z721 u77 77) u80 80) u94 94)⟩,⟨(R (R Z2055 u8 8) u39 39),Z7238,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,(R Z3021 u60 60),(R Z4326 u96 96)⟩,⟨⟨Z1133,(R Z5708 u96 96),Z1133,Z1133⟩,⟨Z2279,Z7538,Z2279,Z2279⟩,Z3355,Z4603⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5025,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6812,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2532 49),Z7651,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3713⟩,⟨⟨Z499,Z5159,Z499,Z499⟩,⟨Z1852,(R Z7046 u71 71),Z1852,Z1852⟩,⟨Z2792,(R Z7797 u104 104),Z2792,Z2792⟩,Z3915⟩,⟨⟨Z927,(R Z5566 u87 87),Z927,Z927⟩,⟨Z2161,Z7285,Z2161,Z2161⟩,(R u124 Z3091 124),(R Z4403 u87 87)⟩,⟨⟨Z1203,(R Z5739 u96 96),Z1203,Z1203⟩,⟨(R u45 Z2310 45),Z7556,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3454,(R Z4719 u127 127)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5092,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1730,(R Z6840 u104 104),Z1730,Z1730⟩,⟨(R u49 Z2588 49),Z7691,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3739⟩,⟨⟨(R u79 (R u75 Z551 75) 79),(R Z5425 u87 87),(R u79 (R u75 Z551 75) 79),(R u79 (R u75 Z551 75) 79)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7153 u71 71),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2860,Z4095⟩,⟨⟨(R u20 Z990 20),(R Z5603 u96 96),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z2213 u11 11),Z7501,(R Z2213 u11 11),(R Z2213 u11 11)⟩,(R u62 (R Z3180 u61 61) 62),(R (R Z4471 u91 91) u96 96)⟩,⟨⟨Z1323,Z5797,Z1323,Z1323⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7581,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3536,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4982,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1413,Z6381,Z1413,Z1413⟩,⟨(R (R Z2484 u80 80) u111 111),Z7612,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3614⟩,⟨⟨Z293,Z5118,Z293,Z293⟩,⟨(R u103 Z1798 103),Z6880,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2677 u84 84),Z7732,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3829⟩,⟨⟨Z606,Z5489,Z606,Z606⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z7222,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,(R u62 Z2965 62),Z4162⟩,⟨⟨(R u20 Z1010 20),(R Z5666 u91 91),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z2260,Z7521,Z2260,Z2260⟩,Z3284,(R (R Z4549 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5006 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1477 29),Z6795,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2514 113),Z7633,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3649⟩,⟨⟨Z459,(R Z5141 u96 96),Z459,Z459⟩,⟨Z1830,Z6970,Z1830,Z1830⟩,⟨Z2764,Z7767,Z2764,Z2764⟩,Z3875⟩,⟨⟨(R u16 Z796 16),(R (R Z5533 u87 87) u96 96),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u109 Z2115 109),Z7247,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3028 124),Z4343⟩,⟨⟨(R (R Z1142 u85 85) u94 94),(R Z5713 u96 96),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u124 Z2285 124),(R Z7542 u104 104),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3373,Z4654⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5038,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1628 u31 31),Z6817,(R Z1628 u31 31),(R Z1628 u31 31)⟩,⟨(R u113 Z2552 113),(R Z7666 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3719⟩,⟨⟨Z504,Z5172,Z504,Z504⟩,⟨Z1859,(R Z7083 u71 71),Z1859,Z1859⟩,⟨(R Z2808 u39 39),(R Z7816 u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩,Z4063⟩,⟨⟨(R Z932 u84 84),(R (R Z5576 u87 87) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2182,Z7489,Z2182,Z2182⟩,(R u124 Z3095 124),(R Z4426 u96 96)⟩,⟨⟨Z1210,(R (R Z5749 u96 96) u127 127),Z1210,Z1210⟩,⟨(R u109 Z2322 109),Z7560,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3495,(R Z4909 u91 91)⟩⟩,⟨⟨⟨Z247,Z5097,Z247,Z247⟩,⟨Z1736,Z6845,Z1736,Z1736⟩,⟨(R u113 Z2602 113),Z7699,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3762⟩,⟨⟨(R u16 Z576 16),(R (R Z5443 u91 91) u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1924,Z7204,Z1924,Z1924⟩,Z2867,Z4106⟩,⟨⟨(R u20 Z994 20),Z5613,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z2223,Z7505,Z2223,Z2223⟩,Z3216,(R Z4487 u91 91)⟩,⟨⟨Z1330,(R Z5810 u127 127),Z1330,Z1330⟩,⟨(R u109 Z2360 109),Z7586,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3564,Z4961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4968 u87 87) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1354 u89 89) u94 94),(R Z5846 u127 127),(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,⟨(R u45 Z2385 45),Z7591,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3574⟩,⟨⟨(R u72 Z275 72),(R (R Z5104 u87 87) u96 96),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1759,Z6855,Z1759,Z1759⟩,⟨(R u113 Z2613 113),(R Z7711 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3771⟩,⟨⟨(R u16 Z582 16),(R Z5457 u96 96),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1940,Z7209,Z1940,Z1940⟩,Z2877,(R Z4135 u87 87)⟩,⟨⟨(R u20 Z999 20),Z5643,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z2236 u111 111),Z7510,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R (R Z3237 u31 31) u61 61),(R Z4515 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4991 u91 91) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1419,Z6573,Z1419,Z1419⟩,⟨(R u49 Z2493 49),Z7618,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3620⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),(R Z5126 u127 127),(R (R (R Z325 u8 8) u15 15) u39 39),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨Z1819,Z6904,Z1819,Z1819⟩,⟨(R u113 Z2719 113),Z7740,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3848⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5516 u87 87),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z2041,(R Z7230 u104 104),Z2041,Z2041⟩,(R u124 Z2987 124),Z4171⟩,⟨⟨Z1108,(R Z5676 u91 91),Z1108,Z1108⟩,⟨Z2269,Z7526,Z2269,Z2269⟩,Z3326,Z4570⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5015,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1503 29),Z6803,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2522,Z7638,Z2522,Z2522⟩,Z3690⟩,⟨⟨Z486,Z5148,Z486,Z486⟩,⟨Z1835,(R Z7009 u104 104),Z1835,Z1835⟩,⟨Z2779,Z7776,Z2779,Z2779⟩,Z3880⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5541 u87 87) u96 96) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2150,Z7262,Z2150,Z2150⟩,(R u124 Z3083 124),Z4352⟩,⟨⟨Z1152,(R Z5721 u96 96),Z1152,Z1152⟩,⟨(R u45 Z2297 45),Z7547,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3385,Z4675⟩⟩,⟨⟨⟨Z141,Z5047,Z141,Z141⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6829,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),Z7677,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3727⟩,⟨⟨Z510,(R Z5182 u127 127),Z510,Z510⟩,⟨(R Z1867 u104 104),(R Z7088 u71 71),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2842,Z7835,Z2842,Z2842⟩,(R Z4078 u96 96)⟩,⟨⟨(R u20 Z945 20),(R Z5593 u91 91),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z2188,Z7494,Z2188,Z2188⟩,(R u124 Z3100 124),Z4446⟩,⟨⟨(R (R (R Z1249 u84 84) u87 87) u96 96),Z5770,(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R (R Z1249 u84 84) u87 87) u96 96)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7569,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3510,Z4916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4973 u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1359 u94 94),(R Z5865 u127 127),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2452,(R Z7597 u104 104),Z2452,Z2452⟩,Z3589⟩,⟨⟨(R u72 Z284 72),(R Z5109 u87 87),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1763,Z6863,Z1763,Z1763⟩,⟨(R u113 Z2617 113),Z7718,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3799⟩,⟨⟨(R u75 Z593 75),(R (R Z5463 u96 96) u127 127),(R u75 Z593 75),(R u75 Z593 75)⟩,⟨Z1949,Z7213,Z1949,Z1949⟩,(R Z2892 u104 104),(R Z4143 u91 91)⟩,⟨⟨(R u20 Z1003 20),(R (R Z5654 u91 91) u96 96),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z2246,(R Z7514 u104 104),Z2246,Z2246⟩,(R u62 Z3268 62),(R Z4527 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4996 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1427 20),Z6751,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u49 Z2505 49),Z7622,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3637⟩,⟨⟨(R (R u72 (R Z402 u71 71) 72) u104 104),(R Z5131 u91 91),(R (R u72 (R Z402 u71 71) 72) u104 104),(R (R u72 (R Z402 u71 71) 72) u104 104)⟩,⟨Z1823,Z6949,Z1823,Z1823⟩,⟨(R u62 Z2742 62),(R Z7747 u104 104),(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z3855⟩,⟨⟨(R (R (R Z718 u77 77) u80 80) u94 94),(R (R Z5523 u87 87) u91 91),(R (R (R Z718 u77 77) u80 80) u94 94),(R (R (R Z718 u77 77) u80 80) u94 94)⟩,⟨(R (R Z2052 u8 8) u39 39),Z7235,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,Z3018,(R Z4187 u127 127)⟩,⟨⟨Z1119,(R Z5694 u91 91),Z1119,Z1119⟩,⟨(R u124 Z2274 124),Z7532,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3339,Z4595⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5022,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6808,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2527 49),Z7642,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3707⟩,⟨⟨Z496,Z5153,Z496,Z496⟩,⟨Z1846,(R Z7042 u71 71),Z1846,Z1846⟩,⟨(R Z2785 u126 126),Z7789,(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3884⟩,⟨⟨(R u20 Z897 20),(R Z5553 u87 87),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z2157,Z7280,Z2157,Z2157⟩,(R u124 Z3087 124),(R (R Z4379 u87 87) u96 96)⟩,⟨⟨(R Z1170 u31 31),(R Z5734 u96 96),(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨(R u45 Z2305 45),Z7553,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3439,(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5089,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1712,Z6834,Z1712,Z1712⟩,⟨(R u49 Z2578 49),Z7687,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3735⟩,⟨⟨(R u79 (R u75 Z543 75) 79),(R (R Z5419 u87 87) u91 91),(R u79 (R u75 Z543 75) 79),(R u79 (R u75 Z543 75) 79)⟩,⟨Z1871,(R Z7106 u71 71),Z1871,Z1871⟩,⟨Z2856,Z7848,Z2856,Z2856⟩,Z4086⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z5599 u96 96),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2210,Z7498,Z2210,Z2210⟩,(R u124 Z3104 124),Z4454⟩,⟨⟨Z1316,(R Z5782 u127 127),Z1316,Z1316⟩,⟨(R u45 Z2336 45),Z7575,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3530,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4979 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1382 u31 31),Z6001,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2456,(R Z7606 u104 104),Z2456,Z2456⟩,Z3595⟩,⟨⟨(R u72 Z288 72),(R Z5115 u91 91),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z1791 u39 39),Z6873,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u124 Z2665 124),Z7726,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3823⟩,⟨⟨(R u75 Z600 75),(R Z5472 u127 127),(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R Z1973 u104 104),Z7217,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u62 Z2952 62),Z4151⟩,⟨⟨(R u20 Z1007 20),(R (R Z5659 u91 91) u96 96),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z2253,Z7518,Z2253,Z2253⟩,(R u62 Z3278 62),(R Z4535 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5002 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1469 29),Z6763,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2510 113),Z7626,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3644⟩,⟨⟨(R Z429 u11 11),(R (R Z5137 u91 91) u127 127),(R Z429 u11 11),(R Z429 u11 11)⟩,⟨Z1827,Z6953,Z1827,Z1827⟩,⟨(R u62 Z2754 62),Z7761,(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3868⟩,⟨⟨(R u16 Z789 16),(R (R Z5528 u87 87) u91 91),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z2056 u8 8),Z7241,(R Z2056 u8 8),(R Z2056 u8 8)⟩,(R Z3022 u60 60),(R Z4327 u96 96)⟩,⟨⟨Z1134,(R Z5710 u96 96),Z1134,Z1134⟩,⟨(R u124 Z2280 124),(R Z7539 u104 104),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3357,Z4607⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5028 u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u16 Z1618 16),Z6813,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2549 113),Z7659,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3715⟩,⟨⟨Z501,Z5160,Z501,Z501⟩,⟨Z1853,(R Z7048 u71 71),Z1853,Z1853⟩,⟨Z2796,(R Z7798 u104 104),Z2796,Z2796⟩,Z4050⟩,⟨⟨Z929,(R Z5567 u87 87),Z929,Z929⟩,⟨Z2164,Z7287,Z2164,Z2164⟩,(R u124 Z3092 124),(R Z4406 u87 87)⟩,⟨⟨Z1205,(R (R Z5742 u96 96) u127 127),Z1205,Z1205⟩,⟨(R (R u45 Z2312 45) u61 61),Z7557,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3456,Z4906⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5093,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1733,Z6841,Z1733,Z1733⟩,⟨(R u49 Z2589 49),Z7692,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3756⟩,⟨⟨(R u79 (R u75 Z556 75) 79),(R Z5426 u87 87),(R u79 (R u75 Z556 75) 79),(R u79 (R u75 Z556 75) 79)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7165 u71 71),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2862,Z4099⟩,⟨⟨(R u20 Z991 20),(R Z5604 u96 96),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z2214 u11 11),Z7502,(R Z2214 u11 11),(R Z2214 u11 11)⟩,(R u62 (R Z3181 u61 61) 62),(R Z4474 u91 91)⟩,⟨⟨Z1327,Z5802,Z1327,Z1327⟩,⟨(R u109 Z2356 109),Z7582,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3538,Z4957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4985,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1414,Z6429,Z1414,Z1414⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),Z7613,(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,Z3615⟩,⟨⟨Z298,Z5120,Z298,Z298⟩,⟨(R u103 Z1808 103),Z6882,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2681,(R Z7733 u104 104),Z2681,Z2681⟩,Z3830⟩,⟨⟨Z611,Z5494,Z611,Z611⟩,⟨(R (R (R u103 (R Z2025 u71 71) 103) u104 104) u111 111),Z7224,(R (R (R u103 (R Z2025 u71 71) 103) u104 104) u111 111),(R (R (R u103 (R Z2025 u71 71) 103) u104 104) u111 111)⟩,(R Z2970 u60 60),Z4163⟩,⟨⟨(R u20 Z1011 20),(R Z5667 u91 91),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R Z2263 u60 60),Z7522,(R Z2263 u60 60),(R Z2263 u60 60)⟩,(R u124 Z3307 124),(R (R Z4550 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5007 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1478 29),(R Z6798 u104 104),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u113 Z2515 113),Z7634,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3671⟩,⟨⟨Z471,(R Z5142 u96 96),Z471,Z471⟩,⟨Z1831,Z6981,Z1831,Z1831⟩,⟨Z2770,(R Z7769 u104 104),Z2770,Z2770⟩,Z3876⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R (R Z5535 u87 87) u96 96),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u109 Z2121 109),(R Z7249 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3033 124),Z4346⟩,⟨⟨(R (R Z1143 u85 85) u94 94),(R (R Z5716 u96 96) u127 127),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2286,(R Z7543 u104 104),Z2286,Z2286⟩,Z3375,Z4655⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5041 u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6818,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),Z7667,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3722⟩,⟨⟨Z506,Z5173,Z506,Z506⟩,⟨Z1860,(R Z7084 u71 71),Z1860,Z1860⟩,⟨(R u103 Z2816 103),Z7825,(R u103 Z2816 103),(R u103 Z2816 103)⟩,(R Z4066 u87 87)⟩,⟨⟨(R Z933 u84 84),(R Z5577 u87 87),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2183,Z7490,Z2183,Z2183⟩,(R u124 Z3096 124),(R Z4427 u96 96)⟩,⟨⟨(R u20 Z1212 20),Z5756,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z7563,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125)⟩,Z3501,(R Z4910 u96 96)⟩⟩,⟨⟨⟨Z267,Z5098,Z267,Z267⟩,⟨Z1737,Z6847,Z1737,Z1737⟩,⟨(R u113 Z2603 113),Z7704,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3763⟩,⟨⟨(R u16 Z577 16),(R Z5444 u91 91),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1925,Z7205,Z1925,Z1925⟩,Z2870,Z4107⟩,⟨⟨(R u20 Z995 20),Z5620,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u75 Z2224 75),Z7506,(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R Z3232 u61 61),(R Z4495 u91 91)⟩,⟨⟨Z1347,(R Z5813 u127 127),Z1347,Z1347⟩,⟨(R u109 Z2362 109),Z7587,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3566,Z4962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4969 u87 87),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1355 u89 89) u94 94),(R Z5849 u127 127),(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,⟨(R u45 Z2394 45),Z7592,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3575⟩,⟨⟨(R u72 Z276 72),(R Z5105 u87 87),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1760,(R Z6856 u104 104),Z1760,Z1760⟩,⟨(R u113 Z2614 113),Z7713,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3773⟩,⟨⟨(R u16 Z583 16),(R Z5458 u96 96),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1943,Z7210,Z1943,Z1943⟩,Z2879,Z4138⟩,⟨⟨(R u20 Z1000 20),(R Z5646 u127 127),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z2242,Z7511,Z2242,Z2242⟩,Z3264,(R Z4518 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4992 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z1421 20),(R Z6605 u104 104),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u49 Z2496 49),Z7619,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3632⟩,⟨⟨(R u72 Z391 72),(R (R Z5127 u91 91) u96 96),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1820,Z6946,Z1820,Z1820⟩,⟨(R (R Z2731 u85 85) u125 125),(R Z7741 u104 104),(R (R Z2731 u85 85) u125 125),(R (R Z2731 u85 85) u125 125)⟩,Z3850⟩,⟨⟨Z671,(R (R Z5520 u87 87) u127 127),Z671,Z671⟩,⟨Z2042,Z7231,Z2042,Z2042⟩,(R u124 Z2988 124),Z4174⟩,⟨⟨Z1116,(R Z5688 u91 91),Z1116,Z1116⟩,⟨Z2270,Z7528,Z2270,Z2270⟩,Z3333,Z4575⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5016,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6805,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2523 49),Z7639,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3691⟩,⟨⟨Z488,Z5150,Z488,Z488⟩,⟨Z1836,Z7017,Z1836,Z1836⟩,⟨(R Z2781 u126 126),Z7777,(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3881⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5545 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2151,(R Z7265 u104 104),Z2151,Z2151⟩,(R u124 Z3084 124),Z4354⟩,⟨⟨Z1154,(R (R Z5724 u96 96) u127 127),Z1154,Z1154⟩,⟨(R u45 Z2299 45),Z7549,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3403,Z4678⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5050 u127 127),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6830,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),Z7680,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3729⟩,⟨⟨Z511,Z5183,Z511,Z511⟩,⟨Z1868,(R Z7089 u71 71),Z1868,Z1868⟩,⟨Z2843,Z7836,Z2843,Z2843⟩,(R Z4079 u96 96)⟩,⟨⟨Z962,(R Z5594 u91 91),Z962,Z962⟩,⟨Z2189,Z7495,Z2189,Z2189⟩,(R u124 Z3101 124),Z4447⟩,⟨⟨(R u29 Z1255 29),Z5774,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2333 45),(R Z7570 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3512,Z4917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4974 u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1369,Z5989,Z1369,Z1369⟩,⟨(R u16 Z2453 16),Z7598,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3591⟩,⟨⟨(R u72 Z285 72),(R Z5110 u87 87),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1765,Z6864,Z1765,Z1765⟩,⟨(R u20 Z2647 20),Z7722,(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3810⟩,⟨⟨(R u75 Z594 75),Z5464,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨Z1969,Z7214,Z1969,Z1969⟩,(R u49 Z2895 49),(R Z4146 u96 96)⟩,⟨⟨(R u20 Z1004 20),(R (R Z5656 u91 91) u96 96),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z2247,Z7515,Z2247,Z2247⟩,Z3272,(R Z4531 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4997 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z1430 20),Z6753,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u113 Z2506 113),Z7623,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3639⟩,⟨⟨(R (R (R u72 (R Z403 u71 71) 72) u80 80) u104 104),(R Z5132 u91 91),(R (R (R u72 (R Z403 u71 71) 72) u80 80) u104 104),(R (R (R u72 (R Z403 u71 71) 72) u80 80) u104 104)⟩,⟨Z1824,Z6950,Z1824,Z1824⟩,⟨(R u62 Z2748 62),Z7748,(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3856⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z5525 u87 87) u91 91),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R (R Z2053 u8 8) u39 39),Z7236,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,Z3019,(R Z4314 u87 87)⟩,⟨⟨Z1120,(R Z5698 u91 91),Z1120,Z1120⟩,⟨(R u124 Z2276 124),Z7533,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3351,Z4599⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5023,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1508 29),(R Z6810 u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2530 49),Z7645,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3708⟩,⟨⟨Z497,(R Z5156 u127 127),Z497,Z497⟩,⟨Z1847,(R Z7043 u71 71),Z1847,Z1847⟩,⟨(R Z2786 u126 126),Z7790,(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3885⟩,⟨⟨Z908,(R Z5554 u87 87),Z908,Z908⟩,⟨Z2158,Z7283,Z2158,Z2158⟩,(R u124 Z3089 124),(R Z4387 u87 87)⟩,⟨⟨Z1201,(R (R Z5737 u96 96) u127 127),Z1201,Z1201⟩,⟨(R u45 Z2306 45),Z7554,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3451,(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z5090 u91 91),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1723,Z6838,Z1723,Z1723⟩,⟨(R u49 Z2579 49),Z7688,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3737⟩,⟨⟨(R u79 (R u75 Z545 75) 79),(R (R Z5420 u87 87) u96 96),(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,⟨(R u45 Z1879 45),(R Z7130 u71 71),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2857,Z4087⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R Z5601 u96 96),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R Z2211 u11 11),Z7499,(R Z2211 u11 11),(R Z2211 u11 11)⟩,(R u62 Z3169 62),Z4455⟩,⟨⟨Z1321,(R Z5785 u127 127),Z1321,Z1321⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7577,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3531,(R Z4954 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4980 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1383 u11 11) u31 31),Z6349,(R (R Z1383 u11 11) u31 31),(R (R Z1383 u11 11) u31 31)⟩,⟨(R (R Z2482 u104 104) u111 111),(R Z7607 u104 104),(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩,Z3596⟩,⟨⟨(R u72 Z289 72),(R Z5116 u96 96),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u103 Z1796 103),Z6876,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2668 124),Z7730,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3826⟩,⟨⟨(R u75 Z601 75),Z5476,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R Z1974 u104 104),(R Z7219 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u62 Z2953 62),Z4154⟩,⟨⟨(R u20 Z1008 20),(R (R (R Z5662 u91 91) u96 96) u127 127),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z2255,Z7519,Z2255,Z2255⟩,(R u62 Z3279 62),(R Z4538 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5003 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1470 29),Z6793,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2511 113),Z7629,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3645⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R Z5138 u96 96),(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨Z1828,Z6958,Z1828,Z1828⟩,⟨Z2757,Z7762,Z2757,Z2757⟩,Z3873⟩,⟨⟨(R u16 Z790 16),(R (R (R Z5531 u87 87) u91 91) u127 127),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u45 Z2084 45),Z7244,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z3023 u60 60),Z4330⟩,⟨⟨Z1137,(R Z5711 u96 96),Z1137,Z1137⟩,⟨(R u124 Z2282 124),(R Z7540 u104 104),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3359,(R Z4619 u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5036,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u16 Z1623 16),Z6814,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2550 113),(R Z7660 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3716⟩,⟨⟨Z502,Z5161,Z502,Z502⟩,⟨Z1854,(R Z7050 u71 71),Z1854,Z1854⟩,⟨Z2802,(R Z7802 u104 104),Z2802,Z2802⟩,Z4051⟩,⟨⟨(R Z930 u84 84),(R (R Z5571 u87 87) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z2176,Z7289,Z2176,Z2176⟩,(R u124 Z3093 124),(R (R Z4418 u87 87) u127 127)⟩,⟨⟨(R u20 Z1206 20),(R Z5743 u96 96),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u109 Z2314 109),Z7558,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3458,(R Z4907 u87 87)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5095,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1734,Z6842,Z1734,Z1734⟩,⟨(R u49 Z2590 49),Z7694,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3758⟩,⟨⟨(R (R u75 Z562 75) u91 91),(R Z5432 u96 96),(R (R u75 Z562 75) u91 91),(R (R u75 Z562 75) u91 91)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7202,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2864,Z4102⟩,⟨⟨(R u20 Z992 20),(R (R Z5607 u96 96) u127 127),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z2215 u11 11),Z7503,(R Z2215 u11 11),(R Z2215 u11 11)⟩,(R u62 (R Z3182 u61 61) 62),(R Z4475 u91 91)⟩,⟨⟨Z1328,Z5803,Z1328,Z1328⟩,⟨(R u109 Z2357 109),Z7583,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3540,Z4959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4986,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1415 20),Z6505,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),Z7615,(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩,Z3617⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),Z5121,(R (R (R Z322 u8 8) u15 15) u39 39),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨(R u103 Z1809 103),Z6883,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2682 49),Z7734,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3842⟩,⟨⟨(R Z617 u80 80),Z5499,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R (R u103 (R Z2027 u71 71) 103) u104 104) u111 111),Z7226,(R (R (R u103 (R Z2027 u71 71) 103) u104 104) u111 111),(R (R (R u103 (R Z2027 u71 71) 103) u104 104) u111 111)⟩,(R u124 Z2975 124),Z4166⟩,⟨⟨(R u20 Z1014 20),(R Z5668 u91 91),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R Z2266 u60 60),(R Z7523 u104 104),(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R (R (R Z3314 u96 96) u126 126) u127 127),(R (R Z4551 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5008 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),Z6799,(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R u113 Z2517 113),(R Z7635 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3675⟩,⟨⟨Z472,(R Z5143 u96 96),Z472,Z472⟩,⟨Z1832,Z6991,Z1832,Z1832⟩,⟨Z2772,(R Z7770 u104 104),Z2772,Z2772⟩,Z3877⟩,⟨⟨Z830,(R (R Z5536 u87 87) u96 96),Z830,Z830⟩,⟨(R u109 Z2122 109),Z7250,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z3051 u91 91) u127 127),Z4347⟩,⟨⟨(R Z1144 u85 85),(R Z5718 u96 96),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u124 Z2287 124),(R Z7544 u104 104),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3376,Z4658⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z5042,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6823,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),Z7668,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3724⟩,⟨⟨Z507,(R Z5177 u127 127),Z507,Z507⟩,⟨Z1864,(R Z7085 u71 71),Z1864,Z1864⟩,⟨(R u103 Z2819 103),Z7826,(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z4070⟩,⟨⟨Z934,(R (R Z5580 u87 87) u127 127),Z934,Z934⟩,⟨Z2184,Z7491,Z2184,Z2184⟩,(R u124 Z3097 124),Z4430⟩,⟨⟨Z1216,Z5757,Z1216,Z1216⟩,⟨Z2329,Z7565,Z2329,Z2329⟩,Z3505,Z4911⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z5101 u127 127),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1749,(R Z6848 u104 104),Z1749,Z1749⟩,⟨(R u113 Z2604 113),(R Z7705 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3765⟩,⟨⟨(R u16 Z578 16),(R Z5449 u91 91),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1931,Z7206,Z1931,Z1931⟩,Z2871,(R Z4118 u127 127)⟩,⟨⟨(R u20 Z996 20),Z5634,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z2229,Z7507,Z2229,Z2229⟩,(R (R Z3233 u31 31) u61 61),(R Z4498 u91 91)⟩,⟨⟨Z1348,Z5838,Z1348,Z1348⟩,⟨(R u109 Z2364 109),Z7588,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3569,(R Z4965 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22372 ok22372)
