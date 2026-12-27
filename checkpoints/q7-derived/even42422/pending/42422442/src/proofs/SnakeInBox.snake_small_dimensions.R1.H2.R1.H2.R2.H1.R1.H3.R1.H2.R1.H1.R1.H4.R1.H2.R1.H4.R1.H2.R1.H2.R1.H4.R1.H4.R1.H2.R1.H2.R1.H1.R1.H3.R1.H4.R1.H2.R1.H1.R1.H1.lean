import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s36408 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140753999036600) (lf 1130538756467507222) (lf 57349)) (node (lf 10846928735012479320070) (lf 138549405089916) (lf 9445615749340171108366) (lf 10846928735012479320070)) (node (lf 16980091037) (lf 14228324436) (lf 16980091037) (lf 16980091037)) (node (lf 16980353237) (lf 1135039059573309492) (lf 16980353237) (lf 16980353237))) (node (node (lf 145140366778374) (lf 3285391) (lf 1044931880975925296) (lf 145140366778374)) (node (lf 8707709976289488486540) (lf 900827139535339566) (lf 8560181059691454447664) (lf 8707709976289488486540)) (node (lf 8412670170696942895236) (lf 112160655638556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852630117) (lf 9298113886230101524552) (lf 7852630117) (lf 7852630117))) (node (node (lf 46732801187861) (lf 3506485) (lf 1130538759688732742) (lf 46732801187861)) (node (lf 1482805) (lf 1135017070347386952) (lf 1108015258624950360) (lf 1482805)) (node (lf 114912724082885) (lf 16107421726) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429720636300764741676) (lf 137998641561608) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 237595) (lf 3342691) (lf 1153003976569045000) (lf 237595)) (node (lf 171528109367348) (lf 900806797093830686) (lf 171528109367348) (lf 171528109367348)) (node (lf 65426781003847) (lf 1080987067414741036) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880275) (lf 747682759824424974) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1597575) (lf 9445872513900345131228) (lf 90170356072484) (lf 1597575)) (node (lf 12416589991) (lf 1144003926019784732) (lf 9445561710542689075222) (lf 12416589991)) (node (lf 17114341567) (lf 7895918118056491204636) (lf 17114341567) (lf 17114341567)) (node (lf 17114587351) (lf 117659958689846) (lf 17114587351) (lf 17114587351))) (node (node (lf 9887797112474035109892) (lf 3244303) (lf 1130512370469748792) (lf 9887797112474035109892)) (node (lf 97318524477583) (lf 12080144436) (lf 1153022668267257912) (lf 97318524477583)) (node (lf 57729259987013) (lf 9298122869240100470812) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 139651667968076) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 99516339626117) (lf 3350935) (lf 138004279394392) (lf 99516339626117)) (node (lf 101716973625493) (lf 14362001475) (lf 101716973625493) (lf 101716973625493)) (node (lf 8707854109071898083468) (lf 7084333445201925619756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368016167084) (lf 138002668584968) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 990895282651873420) (lf 3162487) (lf 891813885987192840) (lf 990895282651873420)) (node (lf 12416622745) (lf 131952939302956) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348821) (lf 7896071250339426730030) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664576181) (lf 1153059502846640142) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4630683653) (lf 9445881521099733975230) (lf 1130504672680280102) (lf 4630683653)) (node (lf 7181017131) (lf 1008895937332641822) (lf 7674737337554715590692) (lf 7181017131)) (node (lf 96718788228421268288241712) (lf 7379481341585722294300) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 123709958095056) (lf 8265042170506912530496) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 112711552966797) (lf 3326241) (lf 891820486613844036) (lf 112711552966797)) (node (lf 1450033) (lf 1008906383028650038) (lf 9445669822222513602628) (lf 1450033)) (node (lf 57729796874249) (lf 7895990176750040891422) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 138552827412566) (lf 16577847527) (lf 16577847527))) (node (node (lf 10256777031044682629126) (lf 3375437) (lf 1071984265065775208) (lf 10256777031044682629126)) (node (lf 31339772698647) (lf 131955757334595) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309199059) (lf 8264961094718503436332) (lf 16309199059) (lf 16309199059)) (node (lf 1144046262788374758) (lf 140754333728776) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 158333969612828) (lf 3408255) (lf 1044943972181000200) (lf 158333969612828)) (node (lf 2056381) (lf 963869286505037876) (lf 2056381) (lf 2056381)) (node (lf 104576584825608356753915930) (lf 8265096203806836424750) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975031351) (lf 1044920335634071572) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2617368583) (lf 17249067201) (lf 1130537658029604902) (lf 2617368583)) (node (lf 59926672416781) (lf 900827139401121836) (lf 9445615762534310641702) (lf 59926672416781)) (node (lf 1728707) (lf 8264961085922410414108) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 9298113881832055013440) (lf 1876131) (lf 1876131))) (node (node (lf 11812323468) (lf 3440941) (lf 1153029265336860699) (lf 11812323468)) (node (lf 12953460909) (lf 131954483134528) (lf 1098987168514900038) (lf 12953460909)) (node (lf 1679437) (lf 105563719991326) (lf 1679437) (lf 1679437)) (node (lf 1908965) (lf 1135039061855010902) (lf 1908965) (lf 1908965))) (node (node (lf 118208171532423) (lf 3178841) (lf 1108016360619688046) (lf 118208171532423)) (node (lf 135802102669463) (lf 810733705034629148) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726246480931749908) (lf 112161729380396) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419347177) (lf 936833944040112140) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10773132750418740527108) (lf 105564056256576) (lf 1108015258624950280) (lf 10773132750418740527108)) (node (lf 8389140541) (lf 963875883574804544) (lf 8389140541) (lf 8389140541)) (node (lf 1810525) (lf 9371810779537410097204) (lf 1810525) (lf 1810525)) (node (lf 140204310192311) (lf 1130494776001740822) (lf 140204310192311) (lf 140204310192311))))) (node (node (node (node (lf 155655) (lf 1040507) (lf 1130494776941264932) (lf 155655)) (node (lf 12282355879) (lf 734173611149213724) (lf 7674584206371291693076) (lf 12282355879)) (node (lf 4362592303) (lf 16912679036) (lf 4362592303) (lf 4362592303)) (node (lf 16980353181) (lf 7822284278442500816950) (lf 16980353181) (lf 16980353181))) (node (node (lf 2885804043) (lf 3457285) (lf 1071953478740197424) (lf 2885804043)) (node (lf 61026184060971) (lf 1008901980485607470) (lf 9076861030542101807152) (lf 61026184060971)) (node (lf 12027664485213765386246) (lf 9298077833243826683932) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852564517) (lf 9371909869724328706120) (lf 7852564517) (lf 7852564517))) (node (node (lf 10182981059645553156100) (lf 3424567) (lf 138002668650576) (lf 10182981059645553156100)) (node (lf 64324987412517) (lf 954875276826345539) (lf 9076870070726705397868) (lf 64324987412517)) (node (lf 130305886871693) (lf 8265096195010743402526) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 137999715434504) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1286299) (lf 3260777) (lf 90165859352584) (lf 1286299)) (node (lf 12416639157) (lf 1008893188150919198) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215151126) (lf 7822230230848925761582) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329415253) (lf 882783600545136654) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1335443) (lf 9335178535360133824700) (lf 1062939682415673380) (lf 1335443)) (node (lf 15637815461) (lf 783715955963707422) (lf 9445669796933746163734) (lf 15637815461)) (node (lf 12819226783) (lf 9371657643955939688476) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 139650191573046) (lf 1843297) (lf 1843297))) (node (node (lf 13758472331) (lf 3162391) (lf 138001058037816) (lf 13758472331)) (node (lf 131403384971431) (lf 1008905283517022260) (lf 9445840952411284226104) (lf 131403384971431)) (node (lf 44535120453641) (lf 1135039057962696732) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274567) (lf 9371900864724097204300) (lf 7047274567) (lf 7047274567))) (node (node (lf 6641530511650192507012) (lf 3522881) (lf 130852286480472) (lf 6641530511650192507012)) (node (lf 134702859460757) (lf 1966243) (lf 134702859460757) (lf 134702859460757)) (node (lf 1513262256791060552) (lf 7084360466799689891884) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 9298240007367613317292) (lf 138004279394312) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 4228112399) (lf 3449251) (lf 1153022668266995720) (lf 4228112399)) (node (lf 1515673) (lf 864786796167823406) (lf 1515673) (lf 1515673)) (node (lf 1549291054346977364) (lf 109962840309806) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16443547861) (lf 1130494775867523092) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11074117765) (lf 70927023841377) (lf 1130512369261789222) (lf 11074117765)) (node (lf 11611234443) (lf 1134996726899245086) (lf 8560226089090658467876) (lf 11611234443)) (node (lf 9445602264933595545776) (lf 7895990175650529263644) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 843877) (lf 7896125303430559924288) (lf 843877) (lf 843877))) (node (node (lf 9961448981879698046982) (lf 3260709) (lf 107758045659163) (lf 9961448981879698046982)) (node (lf 167130062790702) (lf 1144014371850010678) (lf 1098986069003272260) (lf 167130062790702)) (node (lf 128107132035271) (lf 9371729702649489375262) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 139653010145376) (lf 16577781927) (lf 16577781927))) (node (node (lf 87421443301523) (lf 3178833) (lf 1108013062084804712) (lf 87421443301523)) (node (lf 65424633258023) (lf 131956429316192) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929188018558074372242) (lf 7822284272944942678060) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144046262788341934) (lf 1130484879725854732) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1335331) (lf 3539327) (lf 1153030364848504840) (lf 1335331)) (node (lf 2056383) (lf 864791194214334518) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 9298122879135705120814) (lf 2056413) (lf 2056413)) (node (lf 17114783987) (lf 1071941933398343700) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4765048839) (lf 17249050849) (lf 1153059504457252902) (lf 4765048839)) (node (lf 90673421238059478307651620) (lf 11543273516) (lf 1153012772662607910) (lf 90673421238059478307651620)) (node (lf 46734412128261) (lf 7527136358968959959068) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892515) (lf 9371909865326282195008) (lf 1892515) (lf 1892515))) (node (node (lf 13960085646) (lf 3359023) (lf 1130517868967493702) (lf 13960085646)) (node (lf 16174817457) (lf 1144019866924638272) (lf 9445777909713082318918) (lf 16174817457)) (node (lf 59928551710733) (lf 9371810767442782191646) (lf 59928551710733) (lf 59928551710733)) (node (lf 1908937) (lf 1144046261780856928) (lf 1908937) (lf 1908937))) (node (node (lf 7896026205551489900690) (lf 3391835) (lf 1153055653616320539) (lf 7896026205551489900690)) (node (lf 135801968320663) (lf 918820096091717660) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 9298077842039919706156) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057660081) (lf 1062934733606715404) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12148121765) (lf 112160387203139) (lf 7674584201973245181964) (lf 12148121765)) (node (lf 4094009373) (lf 1144019868669952064) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 9371846808334429126708) (lf 6510321693) (lf 6510321693)) (node (lf 16577896633) (lf 1130511268676403222) (lf 16577896633) (lf 16577896633))))) (node (node (node (node (lf 1106053) (lf 2056427) (lf 828752501791981604) (lf 1106053)) (node (lf 15503646887) (lf 810737553593761820) (lf 9445624759837960749076) (lf 15503646887)) (node (lf 4228309023) (lf 131955757875286) (lf 4228309023) (lf 4228309023)) (node (lf 8523620447) (lf 9371810780636921724982) (lf 8523620447) (lf 8523620447))) (node (node (lf 11476787339) (lf 3211529) (lf 1107982275759226928) (lf 11476787339)) (node (lf 61026184060943) (lf 1144009973803499566) (lf 882806687940509752) (lf 61026184060943)) (node (lf 1035945575462789314) (lf 123155772080156) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241477) (lf 1135039060915486792) (lf 15638241477) (lf 15638241477))) (node (node (lf 99516339626131) (lf 3277113) (lf 1071971070926241872) (lf 99516339626131)) (node (lf 64324987297813) (lf 1008918473160097859) (lf 64324987297813) (lf 64324987297813)) (node (lf 130306155323533) (lf 9298122870339612098590) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057823917) (lf 138000520839176) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1286173) (lf 3195245) (lf 1062940778772611080) (lf 1286173)) (node (lf 12416639129) (lf 783720903363379244) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068439) (lf 100067235512366) (lf 135804653068439) (lf 135804653068439)) (node (lf 13724936101522781798484) (lf 85221681332238) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 872488965) (lf 115457138711704186634616894) (lf 1098968479434702884) (lf 872488965)) (node (lf 1044936280432230564) (lf 864777994370547742) (lf 9445480653445977653284) (lf 1044936280432230564)) (node (lf 1581121) (lf 7527046286976412385308) (lf 1581121) (lf 1581121)) (node (lf 70925010280529) (lf 1080981570527608886) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 11610988677) (lf 3391773) (lf 1071957876786708536) (lf 11610988677)) (node (lf 131403384938639) (lf 1144013272338382900) (lf 8707755023276515573828) (lf 131403384938639)) (node (lf 48933703852101) (lf 7084324430306089467934) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927719) (lf 9298167931624653324364) (lf 7449927719) (lf 7449927719))) (node (node (lf 7822230220957683957892) (lf 3227973) (lf 135250333057112) (lf 7822230220957683957892)) (node (lf 9002857885867424759956) (lf 16912449603) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206733) (lf 7822230229749414133804) (lf 15101206733) (lf 15101206733)) (node (lf 1648378493627318318) (lf 138004682096648) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 999886538786652302) (lf 3391869) (lf 1044942872669356040) (lf 999886538786652302)) (node (lf 516139) (lf 1135002773810544686) (lf 516139) (lf 516139)) (node (lf 778333) (lf 1080976072432517166) (lf 778333) (lf 778333)) (node (lf 139104664461493) (lf 882786895388696596) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 13221798021) (lf 1729453183866994752) (lf 137999850078246) (lf 13221798021)) (node (lf 15771984011) (lf 783720904101576748) (lf 9076734923155465437220) (lf 15771984011)) (node (lf 1153027620096901296) (lf 9371729701549977747484) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 942183) (lf 117660629778496) (lf 942183) (lf 942183))) (node (node (lf 10671480967) (lf 3211559) (lf 1130531062973005892) (lf 10671480967)) (node (lf 12953460911) (lf 12886237248) (lf 9076861041537218084932) (lf 12953460911)) (node (lf 127556839325892) (lf 8264952079822667284510) (lf 127556839325892) (lf 127556839325892)) (node (lf 197919140266084) (lf 1080981572540874836) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 100615985504407) (lf 3424597) (lf 1099008061853302892) (lf 100615985504407)) (node (lf 93696104730989123407855654) (lf 1144037459110920259) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133264076869) (lf 9298023798844391161900) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507192107217) (lf 747682759690207244) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 417827) (lf 89620802109470) (lf 1153035862406725640) (lf 417827)) (node (lf 1400987) (lf 963870386016665654) (lf 1400987) (lf 1400987)) (node (lf 2056415) (lf 9372080992216517935150) (lf 2056415) (lf 2056415)) (node (lf 17114783959) (lf 1107970730417373204) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 11208417415) (lf 17248952545) (lf 882802294390292528) (lf 11208417415)) (node (lf 130303739125901) (lf 1008900885470511148) (lf 8707691961886615994416) (lf 130303739125901)) (node (lf 97926681115941660810297348) (lf 1080969474154692636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 9372081002112122585152) (lf 1990851) (lf 1990851))) (node (node (lf 10134659219) (lf 3506479) (lf 1130531063107223622) (lf 10134659219)) (node (lf 3691421747) (lf 954873077803057219) (lf 9445831952908610863174) (lf 3691421747)) (node (lf 59928820162573) (lf 7896125284738862252062) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 129752774959212) (lf 15906726091) (lf 15906726091))) (node (node (lf 101715094462613) (lf 3375457) (lf 882782497342062600) (lf 101715094462613)) (node (lf 9076626847213796245654) (lf 131951865561116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653364884) (lf 16107536428) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8892402629997261095088) (lf 1130537656284774412) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 15369281669) (lf 116558433779779) (lf 9445525676248111906828) (lf 15369281669)) (node (lf 12953559213) (lf 131954818351176) (lf 12953559213) (lf 12953559213)) (node (lf 8389369933) (lf 117659824472116) (lf 8389369933) (lf 8389369933)) (node (lf 17248985321) (lf 85222218203158) (lf 17248985321) (lf 17248985321))))) (node (node (node (node (lf 1597573) (lf 114852675792889672658288700) (lf 891802896575283236) (lf 1597573)) (node (lf 8486322024707295297670) (lf 10469531676) (lf 9445831925420820168724) (lf 8486322024707295297670)) (node (lf 8523341855) (lf 139654084100222) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 1080973873946099766) (lf 8523603999) (lf 8523603999))) (node (node (lf 1155085) (lf 3326217) (lf 1153059505128341552) (lf 1155085)) (node (lf 61026049777679) (lf 900818892459933748) (lf 891813887195267128) (lf 61026049777679)) (node (lf 1035945575395639430) (lf 1080980469271134236) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676901) (lf 117661435084876) (lf 15906676901) (lf 15906676901))) (node (node (lf 117108525703317) (lf 3440955) (lf 1153035862406725659) (lf 117108525703317)) (node (lf 101716973740197) (lf 1135019264605519939) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117504253868195217548) (lf 1135039058096914462) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590605) (lf 138001863180296) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 121506572181645) (lf 3285391) (lf 96762929217544) (lf 121506572181645)) (node (lf 106115288703129) (lf 918828892184739884) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108007568553951382) (lf 9297978763947629002798) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549875) (lf 1062934733740933134) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1409392645) (lf 141304358887615) (lf 1153059504323035172) (lf 1409392645)) (node (lf 127555698294948) (lf 10603749406) (lf 7305793448880598712356) (lf 127555698294948)) (node (lf 4362543153) (lf 9297933718055750565916) (lf 4362543153) (lf 4362543153)) (node (lf 106390194929471084095537232) (lf 1135039059707527222) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 13758734477) (lf 3522845) (lf 1153022670079524920) (lf 13758734477)) (node (lf 8781442908838841073806) (lf 918834384642531382) (lf 9445624786226239815748) (lf 8781442908838841073806)) (node (lf 48933166948361) (lf 1080958479172468766) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 16107864148) (lf 16040927463) (lf 16040927463))) (node (node (lf 47832446984211) (lf 3227975) (lf 140746079297624) (lf 47832446984211)) (node (lf 1499191) (lf 131955623100483) (lf 1499191) (lf 1499191)) (node (lf 16175079633) (lf 9371756731943835041836) (lf 16175079633) (lf 16175079633)) (node (lf 132507192058031) (lf 138005219033096) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 4362330141) (lf 3506557) (lf 1107993268392067080) (lf 4362330141)) (node (lf 1564861) (lf 900818891721736244) (lf 1564861) (lf 1564861)) (node (lf 778323) (lf 16107552814) (lf 778323) (lf 778323)) (node (lf 69826975260759) (lf 936833944576983060) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1543577607) (lf 141304359002337) (lf 1130533259983028262) (lf 1543577607)) (node (lf 24741897609229) (lf 819749694678155308) (lf 9445525690541763067942) (lf 24741897609229)) (node (lf 680003) (lf 7084369465202851627036) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 139650862661696) (lf 1892581) (lf 1892581))) (node (node (lf 11879440525) (lf 3326247) (lf 1098986071620747332) (lf 11879440525)) (node (lf 16174686383) (lf 963875879145463872) (lf 9445669823322025230406) (lf 16174686383)) (node (lf 15772262603) (lf 100066161770526) (lf 15772262603) (lf 15772262603)) (node (lf 197919140249672) (lf 1135039061720793172) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 118209782161559) (lf 3359063) (lf 1108015258960576620) (lf 118209782161559)) (node (lf 105015777091751) (lf 1144052854756982908) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135043605) (lf 7822320301741961707564) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074417) (lf 1130504670935449612) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1466531) (lf 95668451606574) (lf 140746079010824) (lf 1466531)) (node (lf 1548349) (lf 900825488791502912) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 105565196386356) (lf 1728667) (lf 1728667)) (node (lf 16577650871) (lf 1153059503249293332) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 145136138895364) (lf 3162371) (lf 936845489918836784) (lf 145136138895364)) (node (lf 130303739076749) (lf 131952938606636) (lf 882802289893998640) (lf 130303739076749)) (node (lf 117111747289221) (lf 7822320292945868685340) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 16107765832) (lf 7315726437) (lf 7315726437))) (node (node (lf 14161207443) (lf 3309873) (lf 1130534361642156102) (lf 14161207443)) (node (lf 16308936883) (lf 131954817695779) (lf 9076861048134287851600) (lf 16308936883)) (node (lf 100344827885064449117683724) (lf 9371864810638310735902) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9224444023324234301610) (lf 137998104625160) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 101165338640532) (lf 3539297) (lf 1152999578522468360) (lf 101165338640532)) (node (lf 35737953558581) (lf 783713206781984798) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 1080980470344876076) (lf 1761367) (lf 1761367)) (node (lf 7986913395) (lf 1153059502712422412) (lf 7986913395) (lf 7986913395))) (node (node (lf 8412526040113556504708) (lf 123158389784672) (lf 9076861010750892507148) (lf 8412526040113556504708)) (node (lf 12685058205) (lf 963882480644571212) (lf 12685058205) (lf 12685058205)) (node (lf 15101305037) (lf 139650057355316) (lf 15101305037) (lf 15101305037)) (node (lf 140753999134952) (lf 1062934734277804054) (lf 140753999134952) (lf 140753999134952)))))) (node (node (node (node (node (lf 90117) (lf 140753864818872) (lf 1153006726825377814) (lf 90117)) (node (lf 10847144912193109418018) (lf 138551552573564) (lf 891790797451083790) (lf 10847144912193109418018)) (node (lf 9298023808193998979228) (lf 14362542166) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 14832803997) (lf 1144046258828066868) (lf 14832803997) (lf 14832803997))) (node (node (lf 145140366778372) (lf 3293443) (lf 1130531061630828592) (lf 145140366778372)) (node (lf 8707709974640019669132) (lf 918841538044854318) (lf 9445624775231123537968) (lf 8707709974640019669132)) (node (lf 8412670172895966150788) (lf 7822338307344378200092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 9371900862525073948744) (lf 7315693637) (lf 7315693637))) (node (node (lf 46732801122309) (lf 3522869) (lf 1153030366660919366) (lf 46732801122309)) (node (lf 31339638579237) (lf 1144024269602144328) (lf 1153051255569743960) (lf 31339638579237)) (node (lf 114912724082829) (lf 138549069316126) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091627) (lf 85222217662472) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 253979) (lf 3178857) (lf 882795691481792520) (lf 253979)) (node (lf 106115288719541) (lf 918821195603345438) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426780905495) (lf 1135039059036438572) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880243) (lf 1130494775464869902) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1204363) (lf 9445872513900345131196) (lf 137999715860516) (lf 1204363)) (node (lf 15637815463) (lf 774708756708950046) (lf 882787996242837526) (lf 15637815463)) (node (lf 12819292335) (lf 8264852999531353325596) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 123157516910646) (lf 14967038111) (lf 14967038111))) (node (node (lf 9887797121270128132100) (lf 3424531) (lf 936849887965347896) (lf 9887797121270128132100)) (node (lf 131403519221927) (lf 954862087988478004) (lf 9076861034940148318264) (lf 131403519221927)) (node (lf 40136939708425) (lf 9371909845535072895004) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 7896161338824648720460) (lf 1892455) (lf 1892455))) (node (node (lf 117108525670533) (lf 3375425) (lf 129749620555803) (lf 117108525670533)) (node (lf 134702591025317) (lf 15033720928) (lf 134702591025317) (lf 134702591025317)) (node (lf 1712209) (lf 7822203208151649861676) (lf 1712209) (lf 1712209)) (node (lf 8855504637150434525356) (lf 10402594824) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 8117414155484147122316) (lf 3252619) (lf 101160975794184) (lf 8117414155484147122316)) (node (lf 12953526425) (lf 1135001674298916908) (lf 12953526425) (lf 12953526425)) (node (lf 48934106603593) (lf 1080969475362652206) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980549861) (lf 738675560972320788) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 4630814725) (lf 9445881521099197104318) (lf 882796796832153638) (lf 4630814725)) (node (lf 7181033515) (lf 1008893184392585246) (lf 891802892078989348) (lf 7181033515)) (node (lf 141300197728441) (lf 7527055294175667142684) (lf 141300197728441) (lf 141300197728441)) (node (lf 140752589668572) (lf 9371846814931498893376) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 7527046286980775231620) (lf 3178789) (lf 1130512371275055172) (lf 7527046286980775231620)) (node (lf 35737416622125) (lf 1008906378532118582) (lf 1044942872669519940) (lf 35737416622125)) (node (lf 57730333745161) (lf 8264925058224903012382) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911047) (lf 139652339056726) (lf 16040911047) (lf 16040911047))) (node (node (lf 10256777044239291965458) (lf 3457357) (lf 1130534363923857512) (lf 10256777044239291965458)) (node (lf 65424767508519) (lf 131955758227542) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295916691) (lf 1080963977670213676) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762366017710) (lf 698136016963354636) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 158336117096476) (lf 3441023) (lf 1062958370958917640) (lf 158336117096476)) (node (lf 1564851) (lf 131953476173876) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 1080980470479093806) (lf 1827037) (lf 1827037)) (node (lf 13798732086116386390102) (lf 1130531059751780372) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 4764852231) (lf 141304358904001) (lf 1107976778201088038) (lf 4764852231)) (node (lf 33538124849165) (lf 918828892922937388) (lf 891803991590617126) (lf 33538124849165)) (node (lf 1613893) (lf 9297978754052024352796) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 9371900858127027437632) (lf 1925351) (lf 1925351))) (node (node (lf 13959807116) (lf 3457325) (lf 1153029267149291588) (lf 13959807116)) (node (lf 132504104607917) (lf 1135012670153392192) (lf 1107994367903858758) (lf 132504104607917)) (node (lf 44535388921925) (lf 7896071241543333707806) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175145161) (lf 1144046261109768278) (lf 16175145161) (lf 16175145161))) (node (node (lf 118209782210711) (lf 3277145) (lf 1130538762373087342) (lf 118209782210711)) (node (lf 100617327796375) (lf 819740904289386524) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400518164) (lf 7822338316140471222316) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507057856721) (lf 85221547114508) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10773348923200854310916) (lf 105563317362752) (lf 1153051255569743880) (lf 10773348923200854310916)) (node (lf 4094074925) (lf 1008911879848591424) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 7896107282434980642868) (lf 6510321749) (lf 6510321749)) (node (lf 9372058511608756486326) (lf 792718756635082774) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 548871) (lf 2072827) (lf 792723697592205339) (lf 548871)) (node (lf 11745419399) (lf 774708756574732316) (lf 9445561709443177447444) (lf 11745419399)) (node (lf 4362592287) (lf 17046896766) (lf 4362592287) (lf 4362592287)) (node (lf 9298167940976408625308) (lf 7896071254737473241142) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 9597722763) (lf 3514795) (lf 1130534360165761072) (lf 9597722763)) (node (lf 34637904994343) (lf 131953073610798) (lf 9445795912016963928112) (lf 34637904994343)) (node (lf 12027736542807803314182) (lf 9371864809538799108124) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6778560549) (lf 1080987069293789256) (lf 6778560549) (lf 6778560549))) (node (node (lf 86321931657363) (lf 3473719) (lf 1130531063778312272) (lf 86321931657363)) (node (lf 31339638464533) (lf 954875284275494988) (lf 9076897092324469669996) (lf 31339638464533)) (node (lf 121510062301381) (lf 1080980469405351966) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127639725) (lf 91269867290632) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1302683) (lf 3309929) (lf 1062939679260966920) (lf 1302683)) (node (lf 12953526455) (lf 131951999778846) (lf 12953526455) (lf 12953526455)) (node (lf 135804116164807) (lf 8264952088618760306734) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329415221) (lf 891797947900542990) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 1597587) (lf 2089087) (lf 1130533259848810532) (lf 1597587)) (node (lf 15637880997) (lf 810737553727979550) (lf 1153003976569585686) (lf 15637880997)) (node (lf 17114325167) (lf 6420241642551826022428) (lf 17114325167) (lf 17114325167)) (node (lf 6510338137) (lf 7896161326730020814902) (lf 6510338137) (lf 6510338137))) (node (node (lf 95118293049483) (lf 3277079) (lf 1130531062167699512) (lf 95118293049483)) (node (lf 131403384971407) (lf 1008905279020490804) (lf 7674737355146901635140) (lf 131403384971407)) (node (lf 57730333745223) (lf 1144046257217454108) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274535) (lf 1080981572004003916) (lf 7047274535) (lf 7047274535))) (node (node (lf 7822122132367603810436) (lf 3547567) (lf 138004682096728) (lf 7822122132367603810436)) (node (lf 134702322458773) (lf 1966147) (lf 134702322458773) (lf 134702322458773)) (node (lf 184723389907016) (lf 7379508371979579588652) (lf 184723389907016) (lf 184723389907016)) (node (lf 1957999) (lf 129752774836232) (lf 1957999) (lf 1957999))) (node (node (lf 86441664369572064459407374) (lf 3187075) (lf 891820483057057800) (lf 86441664369572064459407374)) (node (lf 499739) (lf 918829991696367662) (lf 499739) (lf 499739)) (node (lf 1549287205854937160) (lf 8265042160611307880494) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16443547829) (lf 792718756500865044) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13221601413) (lf 70927023841345) (lf 936839992360697894) (lf 13221601413)) (node (lf 15772000427) (lf 1134993975838007326) (lf 8707800041680603316260) (lf 15772000427)) (node (lf 1153027620231151800) (lf 8264925057125391384604) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876645) (lf 9298077853035035983936) (lf 876645) (lf 876645))) (node (node (lf 1215997189164187654) (lf 3309861) (lf 107762542116932) (lf 1215997189164187654)) (node (lf 106114751783085) (lf 900825483422752832) (lf 1107993268392230980) (lf 106114751783085)) (node (lf 128107132035269) (lf 7527082316872943042590) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 16913399932) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615582834835) (lf 3244369) (lf 1130538761970434152) (lf 100615582834835)) (node (lf 65425170161703) (lf 1135030262339436640) (lf 65425170161703) (lf 65425170161703)) (node (lf 1744981) (lf 7896071249239915102252) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983726) (lf 698140415009931276) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 303139) (lf 3342721) (lf 114355115524104) (lf 303139)) (node (lf 1466539) (lf 900819991233364022) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 9371909855430677545006) (lf 1810587) (lf 1810587)) (node (lf 16577880279) (lf 1130534358286712852) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 10134610055) (lf 17249050817) (lf 828759098861748272) (lf 10134610055)) (node (lf 90673421238059478307651596) (lf 13087637548) (lf 9076861025044543668262) (lf 90673421238059478307651596)) (node (lf 97926681115943860034904130) (lf 105563585773596) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990891) (lf 1080987068756918336) (lf 1990891) (lf 1990891))) (node (node (lf 13960085644) (lf 3408175) (lf 108862053744710) (lf 13960085644)) (node (lf 1974449) (lf 918844286085726280) (lf 9076861042636729712710) (lf 1974449)) (node (lf 51132727140421) (lf 109961766567966) (lf 51132727140421) (lf 51132727140421)) (node (lf 1925227) (lf 1144052859924365436) (lf 1925227) (lf 1925227))) (node (node (lf 7896026202252887867526) (lf 3440987) (lf 1153055655428358260) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 10470227996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 116559775957036) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419314353) (lf 1130533258238197772) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11611185285) (lf 1335448) (lf 9445471633052583362572) (lf 11611185285)) (node (lf 8389107757) (lf 13423018056) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 112162266251316) (lf 6241820749) (lf 6241820749)) (node (lf 17249001705) (lf 891797948437413910) (lf 17249001705) (lf 17249001705))))) (node (node (node (node (lf 1138821) (lf 2072701) (lf 1130504672546062372) (lf 1138821)) (node (lf 15503515783) (lf 864776894858919964) (lf 9445669795834234535956) (lf 15503515783)) (node (lf 8523341879) (lf 1135024764043100246) (lf 8523341879) (lf 8523341879)) (node (lf 6510338079) (lf 7822320307239519846454) (lf 6510338079) (lf 6510338079))) (node (node (lf 13624270987) (lf 3227913) (lf 1130538758212337712) (lf 13624270987)) (node (lf 25841409253391) (lf 819754099167117364) (lf 8560172056890246201400) (lf 25841409253391)) (node (lf 963880284776317062) (lf 16107405340) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241445) (lf 1144046260170244168) (lf 15638241445) (lf 15638241445))) (node (node (lf 117108525670547) (lf 3309881) (lf 1130534362313244752) (lf 117108525670547)) (node (lf 93091568025198314593337364) (lf 1008918479804039244) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130306960629957) (lf 9371909846634584522782) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091597) (lf 101165472088072) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1946329101) (lf 3244397) (lf 1153012772662198280) (lf 1946329101)) (node (lf 1515703) (lf 810742501127651372) (lf 1515703) (lf 1515703)) (node (lf 135804116066455) (lf 7822239238048180518958) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724936101522781798452) (lf 137998239465486) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 1409359877) (lf 115457138711704186097745982) (lf 1130537657895387172) (lf 1409359877)) (node (lf 127555161342116) (lf 918823944785068062) (lf 7674638258362913259556) (lf 127555161342116)) (node (lf 8657575999) (lf 94568469331996) (lf 8657575999) (lf 8657575999)) (node (lf 6510288977) (lf 9371909859828724056118) (lf 6510288977) (lf 6510288977))) (node (node (lf 13758472325) (lf 3440925) (lf 1130534360702631992) (lf 13758472325)) (node (lf 131404458745999) (lf 1144013269854871604) (lf 8781541999571487998020) (lf 131404458745999)) (node (lf 57729796874309) (lf 7527046288075924013086) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798663) (lf 1144046260438679628) (lf 7986798663) (lf 7986798663))) (node (node (lf 7822230220957885309060) (lf 3293509) (lf 138005219033176) (lf 7822230220957885309060)) (node (lf 9002839869819446395028) (lf 17046683715) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16174948557) (lf 8264952087519248678956) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735787) (lf 134150821412872) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 999903581552459926) (lf 3416479) (lf 1062957271447273480) (lf 999903581552459926)) (node (lf 516123) (lf 1144009973065302062) (lf 516123) (lf 516123)) (node (lf 761931) (lf 116559910174766) (lf 761931) (lf 761931)) (node (lf 139104664330421) (lf 882790749048438804) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 882795696851353733) (lf 1729453183866765376) (lf 1044926383417786406) (lf 882795696851353733)) (node (lf 8633859947400709554314) (lf 878297596391964716) (lf 9445669804630327558180) (lf 8633859947400709554314)) (node (lf 565315) (lf 98966515908636) (lf 565315) (lf 565315)) (node (lf 843843) (lf 123158187999296) (lf 843843) (lf 843843))) (node (node (lf 11745222791) (lf 3227943) (lf 1062957274601717828) (lf 11745222791)) (node (lf 1450159) (lf 12885450816) (lf 9445831951809099235396) (lf 1450159)) (node (lf 127557309112518) (lf 1080962877219045406) (lf 127557309112518) (lf 127557309112518)) (node (lf 1621353597059760200) (lf 9298122900026426048596) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 118208171548823) (lf 3473749) (lf 1130537662727225452) (lf 118208171548823)) (node (lf 93696104730989123407855638) (lf 138554572562556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610181) (lf 9371810775139363586092) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192107185) (lf 1130494775330652172) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1351843) (lf 86871619690526) (lf 127550328864776) (lf 1351843)) (node (lf 2056363) (lf 131953610391606) (lf 2056363) (lf 2056363)) (node (lf 1826971) (lf 7379517383576880857140) (lf 1826971) (lf 1826971)) (node (lf 17114783927) (lf 1130538756333289492) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13355901063) (lf 17248952513) (lf 1130511270421233712) (lf 13355901063)) (node (lf 97318390243469) (lf 1008900880973979692) (lf 9002839867066505691184) (lf 97318390243469)) (node (lf 97926681115943859833552900) (lf 9298023790048298139676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 7822338331533634011208) (lf 1990819) (lf 1990819))) (node (node (lf 12013707411) (lf 3178801) (lf 1062958374113345606) (lf 12013707411)) (node (lf 3691405331) (lf 954873085252239432) (lf 1044949469739286608) (lf 3691405331)) (node (lf 59928551661581) (lf 8265060166213724373022) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 138004682096667) (lf 15906726059) (lf 15906726059))) (node (node (lf 101165338640532) (lf 3408225) (lf 891789696731021320) (lf 101165338640532)) (node (lf 9076653869361651826838) (lf 1134992878205894684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098995421161226388) (lf 138550008840236) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445818464107209818288) (lf 1107970729880502284) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 99517413499013) (lf 116561320018004) (lf 9445561705045130936332) (lf 99517413499013)) (node (lf 12953559197) (lf 1144024266716463176) (lf 12953559197) (lf 12953559197)) (node (lf 6241755165) (lf 123157382692916) (lf 6241755165) (lf 6241755165)) (node (lf 17248985273) (lf 137998776336406) (lf 17248985273) (lf 17248985273))))) (node (node (node (node (lf 1138823) (lf 114852675792889672121417788) (lf 1130512369127571492) (lf 1138823)) (node (lf 11879637157) (lf 963856087936163868) (lf 7674584207470803320854) (lf 11879637157)) (node (lf 12953575607) (lf 1144052854018785404) (lf 12953575607) (lf 12953575607)) (node (lf 15101321431) (lf 112162400469046) (lf 15101321431) (lf 15101321431))) (node (node (lf 42334217674757) (lf 3195149) (lf 882806692436803640) (lf 42334217674757)) (node (lf 91276186993368266130636814) (lf 900818886352986164) (lf 8560181064089500958776) (lf 91276186993368266130636814)) (node (lf 1646665) (lf 9298113862040845713436) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 123158993305676) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516071190661) (lf 3473723) (lf 1153035864219058256) (lf 99516071190661)) (node (lf 99517816152213) (lf 1144026466477916236) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707800064226900869260) (lf 1144046257351671838) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590573) (lf 108862053597192) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 846763051944411276) (lf 3482023) (lf 1044931877552914440) (lf 846763051944411276)) (node (lf 12953526453) (lf 11543969836) (lf 12953526453) (lf 12953526453)) (node (lf 1108003719927611542) (lf 9371765740242601426990) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443662549) (lf 1071941932995690510) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 2483134469) (lf 140204310388959) (lf 792724797103849499) (lf 2483134469)) (node (lf 1400875) (lf 954852741804097566) (lf 7674728330355460833316) (lf 1400875)) (node (lf 70922862534705) (lf 9371720694350722990108) (lf 70922862534705) (lf 70922862534705)) (node (lf 141302345490641) (lf 1144046258962284598) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 95118293049477) (lf 3359007) (lf 1153059505665212472) (lf 95118293049477)) (node (lf 8781505959783715651726) (lf 12214362166) (lf 936856480538820676) (lf 8781505959783715651726)) (node (lf 57729259970569) (lf 6715398556030482104350) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 139652204838996) (lf 16577798375) (lf 16577798375))) (node (node (lf 47832447049751) (lf 3260743) (lf 140754333728856) (lf 47832447049751)) (node (lf 31339772796967) (lf 1135023662652096579) (lf 31339772796967) (lf 31339772796967)) (node (lf 1080987069898653896) (lf 7084369473998944649260) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 140203907735727) (lf 140746078511112) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 6509813789) (lf 3539325) (lf 1153029265336860680) (lf 6509813789)) (node (lf 1548467) (lf 918833290231250996) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 138550143057966) (lf 778315) (lf 778315)) (node (lf 69826975260727) (lf 1130517865612050452) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 2617319431) (lf 141304359002305) (lf 1071947981182058534) (lf 2617319431)) (node (lf 33538393350181) (lf 864785690951942188) (lf 9445561719338782097446) (lf 33538393350181)) (node (lf 1614019) (lf 7527091322972686172188) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 7896161332227578953792) (lf 1925349) (lf 1925349))) (node (node (lf 14026924173) (lf 3162411) (lf 1130537660042870852) (lf 14026924173)) (node (lf 12953460909) (lf 1008911880586788928) (lf 1044943972181147718) (lf 12953460909)) (node (lf 13758980235) (lf 7822239229252087496734) (lf 13758980235) (lf 13758980235)) (node (lf 16175145191) (lf 1144046260975550548) (lf 16175145191) (lf 16175145191))) (node (node (lf 100615985488019) (lf 3408215) (lf 1130538762238869612) (lf 100615985488019)) (node (lf 135802505339063) (lf 1144052852273938499) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632900) (lf 8265042159511796252716) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363537) (lf 882790748511567884) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1351717) (lf 98966986489908) (lf 1062977062656868360) (lf 1351717)) (node (lf 4362575925) (lf 918839887301017664) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 7896071253637961613364) (lf 2056395) (lf 2056395)) (node (lf 140204310421719) (lf 738675561106538518) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1188989884648439812) (lf 3187075) (lf 1130517867491098672) (lf 1188989884648439812)) (node (lf 6936768500368374268044) (lf 131954482970668) (lf 8560172052492199690288) (lf 6936768500368374268044)) (node (lf 8412670172896167502018) (lf 8265042150715703230492) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 7896161336625625464904) (lf 7852597349) (lf 7852597349))) (node (node (lf 7748434236364146507923) (lf 3391797) (lf 1098987171132375110) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 131954818441288) (lf 9445831958406169002064) (lf 12282388627)) (node (lf 100344827939109294114947084) (lf 116558836432926) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 85221680726024) (lf 1941613) (lf 1941613))) (node (node (lf 12349284502) (lf 3162467) (lf 1153002877057400840) (lf 12349284502)) (node (lf 1405158271937331252) (lf 810734804546256926) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 65426915254343) (lf 1080981569856520236) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577896691) (lf 698139315632504846) (lf 16577896691) (lf 16577896691))) (node (node (lf 1368103) (lf 16107462808) (lf 9445831921022773657612) (lf 1368103)) (node (lf 16980091061) (lf 131955086786636) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 1080980470881746996) (lf 16980386013) (lf 16980386013)) (node (lf 1153056760913526968) (lf 1130533258909286422) (lf 1153056760913526968) (lf 1153056760913526968)))))) (node (node (node (node (node (lf 155653) (lf 2056315) (lf 1153059503383511062) (lf 155653)) (node (lf 10847144907794593103878) (lf 139648916717694) (lf 1152999578523074574) (lf 10847144907794593103878)) (node (lf 1564735) (lf 15033630816) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 9372080995515052818484) (lf 16980353229) (lf 16980353229))) (node (node (lf 1138699) (lf 3350935) (lf 1062946279485440048) (lf 1138699)) (node (lf 8707709976289488437388) (lf 13087653934) (lf 1044931877553242160) (lf 8707709976289488437388)) (node (lf 1630279) (lf 8265060165114212745244) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 8265105225299742343240) (lf 7315693605) (lf 7315693605))) (node (node (lf 10182981059645553156114) (lf 3359031) (lf 1153059506604736582) (lf 10182981059645553156114)) (node (lf 31339638579221) (lf 13690830915) (lf 1153055653616320600) (lf 31339638579221)) (node (lf 130305886871749) (lf 139648580960286) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 137998775795720) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 221203) (lf 3211625) (lf 891802890870751240) (lf 221203)) (node (lf 12416639157) (lf 10604445726) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215151174) (lf 1144046258291195948) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9224480056519836713138) (lf 792718756098211854) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1335435) (lf 9445872513900345000124) (lf 1044925283906158628) (lf 1335435)) (node (lf 15637880999) (lf 774706001822973982) (lf 9445615753738217619478) (lf 15637880999)) (node (lf 12819292319) (lf 1080950782456741916) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 16107618358) (lf 17114587295) (lf 17114587295))) (node (node (lf 10537246859) (lf 3195157) (lf 1130517868027969592) (lf 10537246859)) (node (lf 131404458762415) (lf 954862082686738484) (lf 9445795916415010439224) (lf 131404458762415)) (node (lf 48933703852103) (lf 1080987066340999196) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449944167) (lf 1080980472492359756) (lf 7449944167) (lf 7449944167))) (node (node (lf 117110136348821) (lf 3408193) (lf 129752774836312) (lf 117110136348821)) (node (lf 134702591025301) (lf 15033172035) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750395977) (lf 8264925065921484406828) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368015970476) (lf 16845045768) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1302559) (lf 3277175) (lf 1044936275599491080) (lf 1302559)) (node (lf 1581241) (lf 1144008873553674284) (lf 1581241) (lf 1581241)) (node (lf 53332287348809) (lf 9298023799943902789678) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980549845) (lf 1130493676355878932) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 78582687194285503361908741) (lf 9408965512754617893054) (lf 1130511269750145062) (lf 78582687194285503361908741)) (node (lf 90068884478223274941366282) (lf 131951998820382) (lf 9445624768634053771300) (lf 90068884478223274941366282)) (node (lf 141300197695665) (lf 95667980976156) (lf 141300197695665) (lf 141300197695665)) (node (lf 140752589668560) (lf 112163071557696) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1171471) (lf 3195173) (lf 936856485035114564) (lf 1171471)) (node (lf 1369129474381430828) (lf 131953610481718) (lf 1062957271447437380) (lf 1369129474381430828)) (node (lf 114912455614661) (lf 1080959578684112926) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 16107962464) (lf 16040911015) (lf 16040911015))) (node (node (lf 10256777044238822162438) (lf 3490125) (lf 1099005862830047336) (lf 10256777044238822162438)) (node (lf 65424767508503) (lf 1144031961552699459) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309215443) (lf 7527136367765052981292) (lf 16309215443) (lf 16309215443)) (node (lf 1080995317913796782) (lf 698139315498287116) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 158336117375006) (lf 3473791) (lf 1071965570347876360) (lf 158336117375006)) (node (lf 1564843) (lf 1135006072345428020) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 9371900848231422787630) (lf 1810643) (lf 1810643)) (node (lf 13798732086116386390070) (lf 1062934734143586324) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 2617434119) (lf 141304358772929) (lf 1130538757541249062) (lf 2617434119)) (node (lf 59926403915789) (lf 918841537910636588) (lf 9445624769733565399078) (lf 59926403915789)) (node (lf 46734412161093) (lf 9371765730346996776988) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 1080981571198697536) (lf 1990887) (lf 1990887))) (node (node (lf 114361021612172) (lf 3506477) (lf 1153059506470518852) (lf 114361021612172)) (node (lf 16174686381) (lf 1135012667535679552) (lf 1153030364848652358) (lf 16174686381)) (node (lf 59928820162635) (lf 1080969474288910366) (lf 59928820162635) (lf 59928820162635)) (node (lf 1974505) (lf 9372081014206750490710) (lf 1974505) (lf 1974505))) (node (node (lf 6715326495144419672198) (lf 3342681) (lf 1153059509289091182) (lf 6715326495144419672198)) (node (lf 135801968418967) (lf 864776900563173404) (lf 135801968418967) (lf 135801968418967)) (node (lf 117112149942421) (lf 8265060173910305767468) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419347153) (lf 1044920335097200652) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10773348927598900822020) (lf 107215269855296) (lf 1153055653616320520) (lf 10773348927598900822020)) (node (lf 4094074909) (lf 131954281480256) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 8265042163909842763828) (lf 6510321741) (lf 6510321741)) (node (lf 17249001717) (lf 1130504671606538262) (lf 17249001717) (lf 17249001717))))) (node (node (node (node (lf 155659) (lf 2089211) (lf 792723704772952100) (lf 155659)) (node (lf 15503581351) (lf 878296495806578716) (lf 882786896731209748) (lf 15503581351)) (node (lf 8523358271) (lf 131955623657556) (lf 8523358271) (lf 8523358271)) (node (lf 1826911) (lf 1080969475899523126) (lf 1826911) (lf 1826911))) (node (node (lf 11476770955) (lf 3547567) (lf 1098975076504469552) (lf 11476770955)) (node (lf 26941189316623) (lf 131954482987054) (lf 7305793459875714990136) (lf 26941189316623)) (node (lf 98531217821732469624815622) (lf 116558702215196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 9298167929425630068808) (lf 15906709733) (lf 15906709733))) (node (node (lf 99516071190675) (lf 3178809) (lf 1062963871671484496) (lf 99516071190675)) (node (lf 64325255864357) (lf 963882476215304259) (lf 9445840980998586548332) (lf 64325255864357)) (node (lf 130306155323589) (lf 9298113863140357341214) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091621) (lf 137999849668616) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1269907) (lf 3342697) (lf 1153011673150554120) (lf 1269907)) (node (lf 106115288719513) (lf 1134993977717522462) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116164759) (lf 7084369475098456277038) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329300533) (lf 1130512367651176462) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 7158066364012550996100) (lf 70927023792239) (lf 1071946881670430756) (lf 7158066364012550996100)) (node (lf 15637881009) (lf 810734798842003486) (lf 9076861016248450646038) (lf 15637881009)) (node (lf 17114325151) (lf 6715389547731715719196) (lf 17114325151) (lf 17114325151)) (node (lf 6510338129) (lf 8265096208204882935862) (lf 6510338129) (lf 6510338129))) (node (node (lf 112710479093899) (lf 3326231) (lf 1062950677531951160) (lf 112710479093899)) (node (lf 105015105872015) (lf 131953476263988) (lf 891820484265033796) (lf 105015105872015)) (node (lf 48933166964745) (lf 9372080982320913285148) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986864231) (lf 9371909871923351961676) (lf 7986864231) (lf 7986864231))) (node (node (lf 7822230220957885309074) (lf 3178821) (lf 134150821412952) (lf 7822230220957885309074)) (node (lf 6936804533563976614036) (lf 1966275) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1513262256791060552) (lf 7527082324569524437036) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 69826438324271) (lf 138004547862536) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 122606218043535) (lf 3219847) (lf 936856480001851400) (lf 122606218043535)) (node (lf 1007677) (lf 11678187566) (lf 1007677) (lf 1007677)) (node (lf 1549291054346977352) (lf 1080973873409228846) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16443416757) (lf 828747553519894548) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11074183301) (lf 70927023611969) (lf 1130517866820010022) (lf 11074183301)) (node (lf 11745452171) (lf 1144003926154002462) (lf 8781587017975575740452) (lf 11745452171)) (node (lf 1153027620231151792) (lf 1080959578549895196) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 942181) (lf 9371864829330008408128) (lf 942181) (lf 942181))) (node (node (lf 10671480971) (lf 3326245) (lf 138001863344196) (lf 10671480971)) (node (lf 11879702701) (lf 900827140743299136) (lf 1153029265337024580) (lf 11879702701)) (node (lf 114362699792580) (lf 98966650126366) (lf 114362699792580) (lf 114362699792580)) (node (lf 1908841) (lf 17047617662) (lf 1908841) (lf 1908841))) (node (node (lf 118207768879251) (lf 3375445) (lf 1153059508886437992) (lf 118207768879251)) (node (lf 65424633159703) (lf 1135030259721961539) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972369477) (lf 8265006130714777223212) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507192107241) (lf 738675560435449868) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 319523) (lf 10939990083) (lf 1044949469739221000) (lf 319523)) (node (lf 1466523) (lf 918834389742878774) (lf 1466523) (lf 1466523)) (node (lf 1827027) (lf 1135039059170656302) (lf 1827027) (lf 1827027)) (node (lf 16577880247) (lf 1098963531162615828) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11208351879) (lf 141304224686273) (lf 828759096714264624) (lf 11208351879)) (node (lf 90673421238057828838834188) (lf 954857684640227372) (lf 7231952435987167510576) (lf 90673421238057828838834188)) (node (lf 97926090784102505085681668) (lf 7822284264148849655836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925315) (lf 1135039060378615872) (lf 1925315) (lf 1925315))) (node (node (lf 1543675923) (lf 3440943) (lf 138001997561926) (lf 1543675923)) (node (lf 16174817457) (lf 13422362691) (lf 9445795924111591833670) (lf 16174817457)) (node (lf 59928820162629) (lf 112160789856286) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 107762542403652) (lf 7449976939) (lf 7449976939))) (node (node (lf 7896026205551489900678) (lf 3473755) (lf 1153059509691744372) (lf 7896026205551489900678)) (node (lf 9076653869361651925158) (lf 963856092365504540) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364932) (lf 117659287601196) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419117745) (lf 1071941932861472780) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 15369347237) (lf 1245251) (lf 9445480640251838119948) (lf 15369347237)) (node (lf 8389107741) (lf 963880281621315656) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 1080976072835170356) (lf 8389369941) (lf 8389369941)) (node (lf 17249001657) (lf 1130512368188047382) (lf 17249001657) (lf 17249001657))))) (node (node (node (node (lf 1204357) (lf 70926889558125) (lf 882795697320525860) (lf 1204357)) (node (lf 100617059360903) (lf 900827138327379996) (lf 1153002877057957908) (lf 100617059360903)) (node (lf 4228243487) (lf 1144031963297857622) (lf 4228243487) (lf 4228243487)) (node (lf 8523604055) (lf 7896107283534492270646) (lf 8523604055) (lf 8523604055))) (node (node (lf 13624500363) (lf 3260681) (lf 1153018272033013808) (lf 13624500363)) (node (lf 61026049810471) (lf 819754092724666420) (lf 8707746009480191049784) (lf 61026049810471)) (node (lf 1035937878814244998) (lf 138548935098396) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443613413) (lf 9372081006510169096264) (lf 16443613413) (lf 16443613413))) (node (node (lf 86321931657349) (lf 3359035) (lf 1130537660848177232) (lf 86321931657349)) (node (lf 93091568025196665124454420) (lf 131955086876748) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 130305886822541) (lf 1080987066475216926) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091565) (lf 138001057775624) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 85837127663780156267462668) (lf 3309933) (lf 882802288551657480) (lf 85837127663780156267462668)) (node (lf 12416639129) (lf 819749700382408748) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553951430) (lf 8264961095818015064110) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13724904574675183108148) (lf 1044920335231418382) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2483101701) (lf 115457101795695841518534718) (lf 1130538757407031332) (lf 2483101701)) (node (lf 127555698213028) (lf 918821190502998046) (lf 7674674287159932289060) (lf 127555698213028)) (node (lf 35738222010417) (lf 8264916049926136627228) (lf 35738222010417) (lf 35738222010417)) (node (lf 8657838169) (lf 1080987068085829686) (lf 8657838169) (lf 8657838169))) (node (node (lf 11611119757) (lf 3473693) (lf 1130537659237564472) (lf 11611119757)) (node (lf 7010555477762724118670) (lf 900819991971561526) (lf 9002902928456405270596) (lf 7010555477762724118670)) (node (lf 44535120437257) (lf 94568603549726) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798631) (lf 117661971955796) (lf 7986798631) (lf 7986798631))) (node (node (lf 1237015) (lf 3342661) (lf 140746079010843) (lf 1237015)) (node (lf 9002857884217955877012) (lf 1008922875703066708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206729) (lf 1080962878158569516) (lf 15101206729) (lf 15101206729)) (node (lf 132507192090799) (lf 138005084798984) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 999903581552459918) (lf 3441021) (lf 1071964470836232200) (lf 999903581552459918)) (node (lf 417835) (lf 819754098428919860) (lf 417835) (lf 417835)) (node (lf 1007709) (lf 117659421818926) (lf 1007709) (lf 1007709)) (node (lf 9298262528114529304756) (lf 891797948303196180) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1105927) (lf 17249067261) (lf 1130531060959739942) (lf 1105927)) (node (lf 1417261) (lf 810742501865848876) (lf 1153011673150980132) (lf 1417261)) (node (lf 581699) (lf 8264952078723155656732) (lf 581699) (lf 581699)) (node (lf 942187) (lf 16107700288) (lf 942187) (lf 942187))) (node (node (lf 11745353871) (lf 3260711) (lf 1130533261996294212) (lf 11745353871)) (node (lf 16174686383) (lf 13087801408) (lf 936857580050448454) (lf 16174686383)) (node (lf 127557309112516) (lf 9297969747952281223198) (lf 127557309112516) (lf 127557309112516)) (node (lf 1621353597059760200) (lf 1080987070099095636) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 100615582834823) (lf 3490133) (lf 1108015258624950299) (lf 100615582834823)) (node (lf 93696104730988573316399126) (lf 139654084190334) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48933972254741) (lf 7527172396562072010796) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419363561) (lf 792718755963994124) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1368227) (lf 94568939978796) (lf 129749620555784) (lf 1368227)) (node (lf 2056347) (lf 1135007171857055798) (lf 2056347) (lf 2056347)) (node (lf 1728715) (lf 100067638165556) (lf 1728715) (lf 1728715)) (node (lf 16577781975) (lf 1153006726691160084) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13356032135) (lf 17248821441) (lf 891809493645049904) (lf 13356032135)) (node (lf 130304007577765) (lf 1008913530458210348) (lf 9445561724836340236336) (lf 130304007577765)) (node (lf 117111747322053) (lf 9371810766343270563868) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 8265060189303468556360) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14161191059) (lf 3211569) (lf 1130533262130511942) (lf 14161191059)) (node (lf 12282405043) (lf 963880284506996808) (lf 1062963868517204048) (lf 12282405043)) (node (lf 100344827939109294114947140) (lf 1080976071358775326) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 138005084799003) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268885140) (lf 3490145) (lf 76971719622664) (lf 10268885140)) (node (lf 9076653868811560468630) (lf 1144000077460652060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 139649520484396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445818464106941382832) (lf 1153006726154289164) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 125906229502117) (lf 117657945423939) (lf 9445624755439914237964) (lf 125906229502117)) (node (lf 16980123837) (lf 13691453516) (lf 16980123837) (lf 16980123837)) (node (lf 8389369885) (lf 16107601972) (lf 8389369885) (lf 8389369885)) (node (lf 16443580601) (lf 1044920335768289302) (lf 16443580601) (lf 16443580601))))) (node (node (node (node (lf 1204359) (lf 114852565098911132447113276) (lf 936838892849070116) (lf 1204359)) (node (lf 12416508069) (lf 1008895937198424092) (lf 7305658333195195957270) (lf 12416508069)) (node (lf 12953575599) (lf 6346391615862070296604) (lf 12953575599) (lf 12953575599)) (node (lf 17114603743) (lf 7896125297933001785398) (lf 17114603743) (lf 17114603743))) (node (node (lf 42334217805837) (lf 3244301) (lf 1130511270958104632) (lf 42334217805837)) (node (lf 91277957943850287122169894) (lf 900827139937992756) (lf 9445624779629170049080) (lf 91277957943850287122169894)) (node (lf 44535120453701) (lf 9371900838335818137628) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 16107798604) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108257235077) (lf 3506491) (lf 1153059507275825232) (lf 117108257235077)) (node (lf 134702322573461) (lf 1144026463994478659) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854109071898132620) (lf 9372080983420424912926) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 138001997414408) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 990878240020267148) (lf 3195253) (lf 1153018270220419080) (lf 990878240020267148)) (node (lf 12416622745) (lf 954857689203769388) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568553853078) (lf 7527136368864564609070) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443662517) (lf 1130534357884059662) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4630618117) (lf 9445881521099734106334) (lf 792724804284579878) (lf 4630618117)) (node (lf 3154485291) (lf 954849988058832926) (lf 882795692824231972) (lf 3154485291)) (node (lf 8657575993) (lf 6715398554930970476572) (lf 8657575993) (lf 8657575993)) (node (lf 141302345474257) (lf 109964048269376) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 112710479093893) (lf 3211553) (lf 891820483057057819) (lf 112710479093893)) (node (lf 8781505959783715618958) (lf 954863182198366262) (lf 8560226106682844512324) (lf 8781505959783715618958)) (node (lf 57730333810761) (lf 95668115193886) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257863) (lf 123159664394326) (lf 15638257863) (lf 15638257863))) (node (node (lf 47832446984199) (lf 3293511) (lf 1062977065811017832) (lf 47832446984199)) (node (lf 31339772796951) (lf 1144030864524427348) (lf 31339772796951) (lf 31339772796951)) (node (lf 5839167571) (lf 100067101294636) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485231) (lf 140747891277832) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6510092319) (lf 3359103) (lf 936857579513495560) (lf 6510092319)) (node (lf 1548459) (lf 12080840756) (lf 1548459) (lf 1548459)) (node (lf 778267) (lf 139649654702126) (lf 778267) (lf 778267)) (node (lf 69826975162455) (lf 85222083985428) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 4764803079) (lf 17249067249) (lf 1130534359494672422) (lf 4764803079)) (node (lf 26941055082509) (lf 878307491996762156) (lf 7305793449980110340134) (lf 26941055082509)) (node (lf 1630403) (lf 100066027552796) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 8265096213702441074752) (lf 1990885) (lf 1990885))) (node (node (lf 14027202703) (lf 3375405) (lf 1107993270875504708) (lf 14027202703)) (node (lf 1450157) (lf 1008911876090257472) (lf 1062958370959065158) (lf 1450157)) (node (lf 15772246155) (lf 8264961087021922041886) (lf 15772246155) (lf 15772246155)) (node (lf 1908967) (lf 9372081013107238862932) (lf 1908967) (lf 1908967))) (node (node (lf 118208171532435) (lf 3424599) (lf 1153059509154873452) (lf 118208171532435)) (node (lf 101717107859607) (lf 711654513232298012) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762089264516544363790356) (lf 1080973873275011116) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363505) (lf 891797947766325260) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 29140078338053) (lf 100066498117686) (lf 1153049056546455560) (lf 29140078338053)) (node (lf 4362575917) (lf 12886147136) (lf 4362575917) (lf 4362575917)) (node (lf 1663131) (lf 1080969475765305396) (lf 1663131) (lf 1663131)) (node (lf 140204310421687) (lf 1130493676490096662) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1188989884648439812) (lf 3195139) (lf 96767425839152) (lf 1188989884648439812)) (node (lf 8707709976289488486564) (lf 1144008871808360492) (lf 9445615768031868780592) (lf 8707709976289488486564)) (node (lf 7822338331541218279556) (lf 1080973872201269276) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 8265096218100487585864) (lf 7047258181) (lf 7047258181))) (node (node (lf 1220629) (lf 3424565) (lf 1130537660177088582) (lf 1220629)) (node (lf 16308953267) (lf 131954817695811) (lf 1062977062656868440) (lf 16308953267)) (node (lf 100344827939107644646129676) (lf 117658348077086) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792478765) (lf 137998238859272) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12349284500) (lf 3195235) (lf 747680004065902600) (lf 12349284500)) (node (lf 171527639580724) (lf 819742003801014302) (lf 171527639580724) (lf 171527639580724)) (node (lf 48934106488855) (lf 9298122878036193493036) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662547) (lf 738675560569667598) (lf 16443662547) (lf 16443662547))) (node (node (lf 30239724199943) (lf 16107372611) (lf 7674584203072756809742) (lf 30239724199943)) (node (lf 12684992669) (lf 1135019266484961356) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 1080981570393391156) (lf 15101304989) (lf 15101304989)) (node (lf 140753999134904) (lf 1130534358420930582) (lf 140753999134904) (lf 140753999134904)))))) (node (node (node (node (node (lf 90119) (lf 1024123) (lf 747687708499165220) (lf 90119)) (node (lf 10847144912192639614982) (lf 139648178307139) (lf 9076861011850404134926) (lf 10847144912192639614982)) (node (lf 4362592311) (lf 1966232) (lf 4362592311) (lf 4362592311)) (node (lf 14832738461) (lf 105565330604086) (lf 14832738461) (lf 14832738461))) (node (node (lf 1006739467) (lf 3449251) (lf 1130533260654116912) (lf 1006739467)) (node (lf 1433647) (lf 1008901984982138926) (lf 1153018270220746800) (lf 1433647)) (node (lf 12027736550504451858498) (lf 1080976071224557596) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7852564549) (lf 9298122893429356281928) (lf 7852564549) (lf 7852564549))) (node (node (lf 10182981059645083369476) (lf 3408183) (lf 114359611883600) (lf 10182981059645083369476)) (node (lf 29140480991253) (lf 13691805772) (lf 9076861061328427384936) (lf 29140480991253)) (node (lf 112713566560397) (lf 7896161313535881281566) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873069) (lf 90170355646472) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 221195) (lf 3228009) (lf 936838887815544840) (lf 221195)) (node (lf 101717107974297) (lf 963857191877132318) (lf 101717107974297) (lf 101717107974297)) (node (lf 103366625961301253300994070) (lf 98967723868206) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007157) (lf 882790748645785614) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597579) (lf 9445872513899808129212) (lf 1130531060825522212) (lf 1597579)) (node (lf 12416589989) (lf 878296495940796446) (lf 9445624760937472376854) (lf 12416589989)) (node (lf 17114325175) (lf 9297870667660967264284) (lf 17114325175) (lf 17114325175)) (node (lf 1144037465621446814) (lf 138550679928886) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 11610988683) (lf 3277077) (lf 101165472350264) (lf 11610988683)) (node (lf 131403519221903) (lf 963869282075697204) (lf 9445831945212029468728) (lf 131403519221903)) (node (lf 57729796874311) (lf 9298167905236374257692) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986815079) (lf 9298113888429124780108) (lf 7986815079) (lf 7986815079))) (node (node (lf 117110136283269) (lf 3440961) (lf 138004547862616) (lf 117110136283269)) (node (lf 103915996881045) (lf 15033983072) (lf 103915996881045) (lf 103915996881045)) (node (lf 1513262256791060552) (lf 9297942734051098345516) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 9298226494919463764140) (lf 127553751547912) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2080563215) (lf 3342711) (lf 1062950674377408520) (lf 2080563215)) (node (lf 12953526425) (lf 819750799894036526) (lf 12953526425) (lf 12953526425)) (node (lf 53332287332425) (lf 9371810776238875213870) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980549813) (lf 747682760227078164) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 10000375941) (lf 2105473) (lf 891803996086911014) (lf 10000375941)) (node (lf 11745468587) (lf 131951999082526) (lf 936838888352776228) (lf 11745468587)) (node (lf 869299194305118384) (lf 7822203199355556839452) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140752589652176) (lf 7822338327135587500096) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 25840603750411) (lf 3227941) (lf 1130517868833275972) (lf 25840603750411)) (node (lf 167129056133164) (lf 1135007169977540662) (lf 1071964470836396100) (lf 167129056133164)) (node (lf 128106595147973) (lf 9297942726354516951070) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 138553498501216) (lf 16577781959) (lf 16577781959))) (node (node (lf 10256777044239291965446) (lf 3539277) (lf 1130537662458789992) (lf 10256777044239291965446)) (node (lf 30239992635415) (lf 131956429054048) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134419) (lf 105564659515436) (lf 14430134419) (lf 14430134419)) (node (lf 1144046262788374702) (lf 666609718919331852) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 158336117375004) (lf 3506559) (lf 1098987168514752520) (lf 158336117375004)) (node (lf 1564827) (lf 1144013271600185396) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 1080981569990737966) (lf 1810635) (lf 1810635)) (node (lf 13798700558169410289718) (lf 1130533258775068692) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4764917767) (lf 17249050865) (lf 1153012774474874918) (lf 4764917767)) (node (lf 90671650296583557193433100) (lf 11544059948) (lf 9445669805729839185958) (lf 90671650296583557193433100)) (node (lf 55531042086981) (lf 7379562406379015110684) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892547) (lf 9298122889031309770816) (lf 1892547) (lf 1892547))) (node (node (lf 114361021612172) (lf 3522861) (lf 936857584546742342) (lf 114361021612172)) (node (lf 1581233) (lf 1144019869408149568) (lf 8707908146763358076998) (lf 1581233)) (node (lf 42336231399437) (lf 9298023791147809767454) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145161) (lf 1135039062526099552) (lf 16175145161) (lf 16175145161))) (node (node (lf 7895918115861830975622) (lf 3359067) (lf 1130538762775740532) (lf 7895918115861830975622)) (node (lf 105015642742935) (lf 900805697582202908) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470319253) (lf 1080976072298299436) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303419347121) (lf 1130531059214909452) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 88255274414894044026257412) (lf 109961363914819) (lf 9445408582657800060940) (lf 88255274414894044026257412)) (node (lf 8389107765) (lf 1135012669415194688) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 1080973873811882036) (lf 8389402717) (lf 8389402717)) (node (lf 16577896681) (lf 882790749182656534) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056435) (lf 1130500274499485732) (lf 77978150488493595035746308)) (node (lf 12282290311) (lf 878297595318222876) (lf 891794095985967124) (lf 12282290311)) (node (lf 4228309039) (lf 1144030863786229844) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 9298023804341949300790) (lf 6510338135) (lf 6510338135))) (node (node (lf 13624254603) (lf 3178761) (lf 1130537658700693552) (lf 13624254603)) (node (lf 61026184060967) (lf 1135014320159031342) (lf 7674728341350577111096) (lf 61026184060967)) (node (lf 118210990497927) (lf 117658213859356) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443580645) (lf 9371954905720602493000) (lf 16443580645) (lf 16443580645))) (node (node (lf 117108257235091) (lf 3211577) (lf 1130533262801600592) (lf 117108257235091)) (node (lf 64325255864341) (lf 1008918477656555596) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912724033677) (lf 1080981568916996126) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057823949) (lf 96767425511432) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1269899) (lf 3178861) (lf 891803990382395400) (lf 1269899)) (node (lf 12953526455) (lf 1144001176972279838) (lf 12953526455) (lf 12953526455)) (node (lf 135804653068487) (lf 7379517380278345973806) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329169461) (lf 936833944174329870) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1089541) (lf 115457138711704186634747966) (lf 1130534359360454692) (lf 1089541)) (node (lf 101166882275492) (lf 819744752982736926) (lf 7674593222366639472676) (lf 101166882275492)) (node (lf 9371810785588483047582) (lf 7084324429206577840156) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6510321753) (lf 9298113876334496874550) (lf 6510321753) (lf 6510321753))) (node (node (lf 10537246853) (lf 3375389) (lf 1130533261190987832) (lf 10537246853)) (node (lf 131404458746023) (lf 131953475477556) (lf 8560181070686570725444) (lf 131404458746023)) (node (lf 57729259986953) (lf 6420241643651337650206) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927751) (lf 1080987069562224716) (lf 7449927751) (lf 7449927751))) (node (node (lf 7822230218758660702340) (lf 3195205) (lf 138005084799064) (lf 7822230218758660702340)) (node (lf 9002857885867424759972) (lf 16912449571) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432137) (lf 98967589650476) (lf 14027432137) (lf 14027432137)) (node (lf 13503584176538450182190) (lf 130852286480392) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 855771350710796430) (lf 3375485) (lf 107758045659144) (lf 855771350710796430)) (node (lf 516147) (lf 963865987970154542) (lf 516147) (lf 516147)) (node (lf 1549291054346960968) (lf 112161863598126) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 139104664461525) (lf 1130504671472320532) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13221666949) (lf 70926889394241) (lf 91269867700262) (lf 13221666949)) (node (lf 15772016811) (lf 1144001175226966046) (lf 9002947946860493013028) (lf 15772016811)) (node (lf 1153027620231119024) (lf 9297942725255005323292) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 827427) (lf 116561118134336) (lf 827427) (lf 827427))) (node (node (lf 11745222795) (lf 3162407) (lf 1044942876092203076) (lf 11745222795)) (node (lf 132503030849709) (lf 918839882200670272) (lf 9445777908613570691140) (lf 132503030849709)) (node (lf 1044949476249747652) (lf 7822230222052832739358) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1621353597059760200) (lf 139654889193596) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 87421443301511) (lf 3391829) (lf 1071986464089030764) (lf 87421443301511)) (node (lf 93694038668630720082395158) (lf 1144037461594194016) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 46734814781461) (lf 1080969475228434476) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419363565) (lf 1130493675819008012) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 352291) (lf 89620667891740) (lf 1062963868517138440) (lf 352291)) (node (lf 2056371) (lf 12215058486) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 1144046258425413678) (lf 1827019) (lf 1827019)) (node (lf 17114783975) (lf 1130537656821645332) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13355835527) (lf 141304224555201) (lf 1130504673351368752) (lf 13355835527)) (node (lf 97318390292621) (lf 963864884029186092) (lf 7674674293757002055728) (lf 97318390292621)) (node (lf 97926681079912863791333380) (lf 7896071240443822080028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 1144046259633373248) (lf 1925283) (lf 1925283))) (node (node (lf 82814444134824463330082835) (lf 3457327) (lf 1044943975603830854) (lf 82814444134824463330082835)) (node (lf 1466419) (lf 13423370312) (lf 9445804931310846591046) (lf 1466419)) (node (lf 44535388872717) (lf 7822338308443889827870) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 138004279394331) (lf 16040960235) (lf 16040960235))) (node (node (lf 7896026205551422750854) (lf 3318163) (lf 1153059509825962102) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 1008892088639291420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990909030104334484) (lf 123156845821996) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445818464107210014896) (lf 1098963530625744908) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12148056197) (lf 116559172534356) (lf 6789194529629104635916) (lf 12148056197)) (node (lf 12953559221) (lf 1008916277895102536) (lf 12953559221) (lf 12953559221)) (node (lf 6241820701) (lf 9371864822732938641460) (lf 6241820701) (lf 6241820701)) (node (lf 16577798329) (lf 936833944711200790) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 1335429) (lf 114852675792889672658419772) (lf 1130511269615927332) (lf 1335429)) (node (lf 127005338427527) (lf 10940022812) (lf 9076861015148939018260) (lf 127005338427527)) (node (lf 8523341871) (lf 138554572472444) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 8265042165009354391606) (lf 6376054815) (lf 6376054815))) (node (node (lf 7453250302387237781643) (lf 3293449) (lf 1153018270221033520) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 864790088998453300) (lf 9445615772429915291704) (lf 34637770711055)) (node (lf 8486466154191170060422) (lf 139648446742556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 116561923440716) (lf 15906676933) (lf 15906676933))) (node (node (lf 99516339658901) (lf 3391803) (lf 1130538760359821392) (lf 99516339658901)) (node (lf 93091568025198314593222676) (lf 131955086164035) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8707854109071898132676) (lf 9298167906335885885470) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057627309) (lf 107762541953032) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 103914386137229) (lf 3162479) (lf 891809487940616200) (lf 103914386137229)) (node (lf 12953526453) (lf 864785696656195628) (lf 12953526453) (lf 12953526453)) (node (lf 999917328870719638) (lf 1080963977804431406) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 112434676543674628493180980) (lf 1130531059349127182) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 4630585349) (lf 141304358953199) (lf 1153011674963247140) (lf 4630585349)) (node (lf 127555698294950) (lf 10940039198) (lf 9445561718239270469668) (lf 127555698294950)) (node (lf 4362575929) (lf 1080958479038251036) (lf 4362575929) (lf 4362575929)) (node (lf 8657838161) (lf 9371954895824997842998) (lf 8657838161) (lf 8657838161))) (node (node (lf 13758603405) (lf 3490077) (lf 1130538758749208632) (lf 13758603405)) (node (lf 8781505959783715651750) (lf 900827140072210486) (lf 9076689904751377694788) (lf 8781505959783715651750)) (node (lf 57730333745221) (lf 8264916051025648255006) (lf 57730333745221) (lf 57730333745221)) (node (lf 6912794663) (lf 123159530176596) (lf 6912794663) (lf 6912794663))) (node (node (lf 30238650327059) (lf 3162439) (lf 140747891277912) (lf 30238650327059)) (node (lf 9002857885867424645268) (lf 1008922871206674499) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16174948553) (lf 9297969755648862617644) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735783) (lf 135250333057032) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 8191210140077751713934) (lf 3473789) (lf 1098986069003108360) (lf 8191210140077751713934)) (node (lf 94905178124558540946620442) (lf 864790094702706740) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761883) (lf 123156980039726) (lf 761883) (lf 761883)) (node (lf 2023543) (lf 1130512368053829652) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1006706695) (lf 141304359002353) (lf 1062940781927301158) (lf 1006706695)) (node (lf 26941055131685) (lf 810742495423397932) (lf 9076861023945032040484) (lf 26941055131685)) (node (lf 614467) (lf 1080962877084827676) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 138551351017536) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 783713206178758790) (lf 3309863) (lf 1071964473856475204) (lf 783713206178758790)) (node (lf 12953460911) (lf 954868679756505152) (lf 8560226107782356140102) (lf 12953460911)) (node (lf 1663051) (lf 7527091324072197799966) (lf 1663051) (lf 1663051)) (node (lf 197919140266056) (lf 9371954912317672259668) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 118207768879239) (lf 3539285) (lf 1108015261108060268) (lf 118207768879239)) (node (lf 135802102669491) (lf 139654084452478) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327403610133) (lf 109962706092076) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192074449) (lf 828747552983023628) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1400995) (lf 94568201084972) (lf 134148203937800) (lf 1400995)) (node (lf 9224227824150015983770) (lf 1144014371111813174) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056403) (lf 1080963978207084596) (lf 2056403) (lf 2056403)) (node (lf 16577781943) (lf 1153002877058244628) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 891803995751956615) (lf 9482770506746634698944) (lf 1130512369932877872) (lf 891803995751956615)) (node (lf 103915728511117) (lf 131952939393068) (lf 7305793455477668479024) (lf 103915728511117)) (node (lf 112713432342661) (lf 109961632350236) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 123158724870216) (lf 1876069) (lf 1876069))) (node (node (lf 12013723795) (lf 3244337) (lf 1071965573368102982) (lf 12013723795)) (node (lf 12148170899) (lf 1008916280780783688) (lf 1153035862406791248) (lf 12148170899)) (node (lf 100344237589254090412032012) (lf 9298077834343338311710) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 85221546491912) (lf 16040943787) (lf 16040943787))) (node (node (lf 101165338640532) (lf 3514795) (lf 1152998479010824200) (lf 101165338640532)) (node (lf 1515577) (lf 774706007527227422) (lf 1515577) (lf 1515577)) (node (lf 1098999269653250196) (lf 8265096202707324796972) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9445818463007429755056) (lf 1152998479011733516) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 125905692565637) (lf 123156242301024) (lf 1152998479011446796) (lf 125905692565637)) (node (lf 12685058221) (lf 954875281389813836) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 138550545711156) (lf 15101305045) (lf 15101305045)) (node (lf 17248886969) (lf 1130531059885998102) (lf 17248886969) (lf 17248886969))))) (node (node (node (node (lf 1335431) (lf 141304224719085) (lf 1130517866685792292) (lf 1335431)) (node (lf 15637733541) (lf 131951864864796) (lf 9445525681745670045718) (lf 15637733541)) (node (lf 12953575583) (lf 86871887822876) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 116560447045686) (lf 15101321375) (lf 15101321375))) (node (node (lf 9887652997285959254020) (lf 3162383) (lf 891813891691561016) (lf 9887652997285959254020)) (node (lf 91277957943850287122169870) (lf 918833285130903604) (lf 9445669815625443835960) (lf 91277957943850287122169870)) (node (lf 48933166964805) (lf 1080981568782778396) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369543845) (lf 138552156323916) (lf 15369543845) (lf 15369543845))) (node (node (lf 117110136316053) (lf 3522875) (lf 127553751547992) (lf 117110136316053)) (node (lf 103916265447589) (lf 14227767363) (lf 103916265447589) (lf 103916265447589)) (node (lf 8707854107422429315212) (lf 6641611587432091074604) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167116) (lf 114359611817992) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 990895282651873428) (lf 3277173) (lf 882806686598234120) (lf 990895282651873428)) (node (lf 1515701) (lf 963864888458526764) (lf 1515701) (lf 1515701)) (node (lf 9076798001593970114710) (lf 105564793733166) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664576213) (lf 1153006726288506894) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2483200005) (lf 9445881521099734106302) (lf 1130500274633703462) (lf 2483200005)) (node (lf 3020251147) (lf 963857187447791646) (lf 9445615761434799013924) (lf 3020251147)) (node (lf 8657575985) (lf 7084333436405832597532) (lf 8657575985) (lf 8657575985)) (node (lf 1153045214564942032) (lf 7822320312737077985344) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 112711552835717) (lf 3244321) (lf 891820488761327684) (lf 112711552835717)) (node (lf 8781505959233624260750) (lf 954870335600754742) (lf 8707800059272789360708) (lf 8781505959233624260750)) (node (lf 48933703852041) (lf 7822203200455068467230) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257831) (lf 16107880534) (lf 15638257831) (lf 15638257831))) (node (node (lf 10256632915856606773254) (lf 3342663) (lf 1130533264412213352) (lf 10256632915856606773254)) (node (lf 34638441930791) (lf 1144030862041055299) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430150867) (lf 7896026213243641315372) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452463) (lf 140746079297544) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6510092317) (lf 3383707) (lf 108857557303304) (lf 6510092317)) (node (lf 1548443) (lf 954862087250280500) (lf 1548443) (lf 1548443)) (node (lf 680011) (lf 7896161322331974303790) (lf 680011) (lf 680011)) (node (lf 69826975162423) (lf 137998642118676) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 1543626759) (lf 17249067233) (lf 1098969578946330662) (lf 1543626759)) (node (lf 59926672416805) (lf 900814494413422636) (lf 882796792335859750) (lf 59926672416805)) (node (lf 1663171) (lf 7896026204447548293148) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 1080980471687053376) (lf 1876163) (lf 1876163))) (node (node (lf 14027202701) (lf 3391789) (lf 1130538759554515012) (lf 14027202701)) (node (lf 16174686381) (lf 1008913531800387648) (lf 1071965570348023878) (lf 16174686381)) (node (lf 1053954476615417994) (lf 9297978755151535980574) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16175145189) (lf 1080987070233313366) (lf 16175145189) (lf 16175145189))) (node (node (lf 100615985488007) (lf 3490135) (lf 1130537662861443182) (lf 100615985488007)) (node (lf 135802102669479) (lf 774704908015599644) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632852) (lf 9371846803936382615596) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507191877809) (lf 1130512367516958732) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 55528894341157) (lf 100065759223862) (lf 1099008059235991560) (lf 55528894341157)) (node (lf 4362575901) (lf 954868684320047168) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956932425629850) (lf 9298023803242437673012) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310323383) (lf 747682760361295894) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1188989884648439812) (lf 3219847) (lf 138000521166896) (lf 1188989884648439812)) (node (lf 8707655931444491223180) (lf 819750800632234030) (lf 891809489148756016) (lf 8707655931444491223180)) (node (lf 8412634141899923931268) (lf 9371846795140289593372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 1080980472223924296) (lf 7047258149) (lf 7047258149))) (node (node (lf 46732801122323) (lf 3473717) (lf 1107994370387132486) (lf 46732801122323)) (node (lf 8929043885775664726162) (lf 131954818703432) (lf 1153049056546455640) (lf 8929043885775664726162)) (node (lf 100344827939109294114897932) (lf 123155906297886) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 85222083428360) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1269787) (lf 3309923) (lf 891795194289242120) (lf 1269787)) (node (lf 171528109367350) (lf 864778000074801182) (lf 171528109367350) (lf 171528109367350)) (node (lf 65426915254295) (lf 9371909854331165917228) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662515) (lf 1130493675953225742) (lf 16443662515) (lf 16443662515))) (node (node (lf 56628540203047) (lf 16107724952) (lf 9445561706144642564110) (lf 56628540203047)) (node (lf 16980091053) (lf 1144026465739718732) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 1080987067951611956) (lf 14832804045) (lf 14832804045)) (node (lf 135256306679992) (lf 1130537656955863062) (lf 135256306679992) (lf 135256306679992)))))))
set_option maxRecDepth 524288 in
private def p36408 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x145aa3fc6790da951f635b84ad282551ee44c8921127e122aa3cc6c10fc619ac3a554778daa51d69eb8982a8e70a3c102459d88a61a1c2a984708b37166c2e6859ca8e301d49bd546f8ef61a6c33a546d8aaa11c2990c45b264151ae02c9469828a001403f5459869a5162a33c921131a1b42a32c6b30b061232a31d44500ba262c03f837392de225a1b8c37107860dca0a0c05f034e05029e5c1cb279551660e69458a8c307341a1820727e61b5aa2fc8d31143268c450545d839a0814a2dd3fd00fd51663558065040d515e22e8490a8ab07340768341040e051446a9453933222aa19bc06f09290cce19b83bb066551462fb944f8c361902a26c1530c4616626efc1190c0615c2694d44d1bbe0fac694544d87c20f6c1ee8d3682db17242e18427108105a60b6801d02d1512e3e993a8a89303c409447298bee1902392c7290cb61c92a23c9b711c7266c47148e79256239aa22c6a90da9510e11e829ea8831a7c0fc543f8aca177aa1ec6ef0e850d6e3a5877086af0d6c1ab83d6a87710942148218a8732dfc5bd837916f950de4388644a86b03c40b3543392422632a18c6ab00d250be36a942d930626ac49b848a83c7072c01d826503c550ae078812ea8530bc49efc3b727be26ba99ec18b267a177aa13c1d5284b1b2410c44ff883a13faa11c3a5089d191e16d844c8c8b191c2e18644923f0edc495891ea8430d4ca0fc9c3121326a448441a183120682a0ec3a5088d506e2a08784a83326b44ce5417906e1d02a0ac1d7049200b2a09c48b28234fb4040540f80ba4fc2a06c343040d502e20e8446a813007c33a54078d6e122e22a848a8f2f1154034848c83cf1a240f38797280b23244cfc999133d500e1df83d104f550060ea86c50ce94ffe10393fd8e92223a9fdc07d118b23149fcc9ad11214fde4c388f7934623da9fac6d3040a4fce3a4898291e726ac4794949a7ae25229f8c45509164fbe03e93ed926e26ac44753eb8982129c78e53e9848e0ad27e7d0b506163f3a9f3c55b27cb26d44a8c9a912a11e0633a880f0f02177a9f1c04f09014f861db892327bf26fc48a53dd8812110240bc3e1102d4f6e229846ea7b3115424353d7935624da9eac5cb0bba14629e9c1cb03c5205e4038816a7a30ad43a253cf900e0f9c40b477d901e1df29e6c4530cfa12cc237477d8efa177a9e5c30b0cfe00fc0f253c98cfa12dc36a53c786fa4f1646789ab12191ece3d98824a78718942168842a647109499153c18bfe11d428c47e1901a18843f088408f5f108440687c910c221023cfc7af0f3e19d29dfc3eb0dfe206a0d9c18b0365209e40684210c3a219442086c107ea17ec41386ef02654ee630e93b889ff091c16582ba89f313e42d984fea77b178c2d38638a777202c30087a510514ee64068865276f10844214e6b9cd63ba44258ee688a31814413413390162094413877b0d2a19d2096c12d002a04ca227c4510772113a43fc04f08f921f6007887f10f94ed637a84de893301cc24c53b3901a1f2442085cd0f094d161659344893311742c986c709314ec6348847aa75f020c2d5938911294eb633f81e2a7570e5440053a9884e20fa9d3c6a50dad4e963e3864d0da94e2e005800127154e8e17e83d6a743117426486bd092d4e7e17a836c92c74e4448748819102258c2d5539d81e205aa422c80d108924464cc8910a737116c0e9805100594e662a585aaa72f131c46648a5935a22924cbc9ab132d4e567ce8f9b0bbd4e4e34f805108fd24ce4b78932a72326b4462538f8af216aa9c6c4c9119b1af49c24885910a233204bc18f012d4e2e33e86d526aa11c29c4c99912c54e1e22e8492a70b117424a53838d960ada9bdc45d26f54e060f5802ca6ff1a64391537d901a086436286c910894dee3658494a6f3075410c537781e205929bac3fd033d4dce091811300594dc6087811d0059067e301819ea6df0454016536d88ba12629b5c45d0d9612629aec18926b94da60ea86cb04314d9e1f9844ca6cb24c444ec9a311394d8e1fa844ca6b7180c08c8576932706249ad48a79332229a481c9a3132522364468902a6c3202c413535f935a24ba4acc9bf12b1237e4d988de92bf25644df89ae92bb25dc4af4887910e25729a9c18926a54d76303935b87e606829acc93312de232a060c60701814d5e0a9817aa6a718249a9483f901a20fa9aac92f135a26129a9c40103414d463778720a69f0b449a1534d91fa26a44da534b8cca19ac3a053498cb2196c3a05347937a26ba9a2c3f1088d4d0e1d18446a6270e64989534183ae07641eb532b848e0a02993c807264d236e203932a916326cc458487ba6621102122c87b11b6091299fc1e907ee09ea99ec0f903654cee49288fb936623ea99cc45f08c2177a99bc53d0b114cd622e86c3266701cc24a533193622492997c3f9022e4c3a996c29f076a0d4a995c2f106a54ca61c8817aa64f17d440c5325823e05f2991c18b02a206ca990c69b09014c7e46187499356233a3a3c7470cc61d2298ec9c9088224a6446892892f721ec4bd8656a6370e440aa817a91df266c47748e9937e23a298cc0f1005906d60c581b4a62f14fc2b849b1936626c245dc9bf117526f64df89bca62b0e5c989c3ef088d4c4632b8983135625ea060c18901820ff40d0488b911622da0cfc1890232067a987c189033d) (ReplayFast.packedGroup 6 0x120423f85ff0922162c2c787cb0bbe136433a4491a48211749248081093612422bbc05b0d6a15daa60d2410102126c4669248a96f492492086bd08ba020424d8494a907117424ac075092951a621d837ea49b0c3c9194991935a2642920d2410102491c2569186a4670d0c9e3948ca3fb032c44fc9ab113d24de130868309e6520a479c8f3058d245601180d6919f0734a5b48ad919e26ac486899c828326fc48a83b6810349240408055028201d4039922f2436461c49b87ef0fea491c928924f069a1ad42bf87790f8e26944d38999124222544569468926f01d491781cd230e01cc90d8055246a0d0449b807300ea48bc8c3923500aa01bc8fe921b0042524c35a92510682494c91986b1249a1d6414387470fa21ba4248c6bd092152f63708674a4a70734146893781064ff410042198842218c2264141a49202040a09241230e1fdc3f7924724a64944a59857b126e26ac4b08218a9231bdc3a2547d839a52420a0c141245e4904923918700aa51f2455c57d2979050691a805500e201b490d91fd2482491c2be9187115649443f59253298e00140a08635115a53042d654c78afa01ec44c892112ca0862a62c68d29871bbc3a687228913115424454bd88aa52f2455c345115552f635b94bd295f0d04a4b40818102461a2bbd48d0ef21f1ca5788d88ae715cc2e28576a94701a4a5154c192422592a5fc45b090152f69ff848ca977122c450c0cb114224e2a5cc603033952de10282c911e723cc46748a9935622a2327c64f0c9252a61a08206925f116c025892ea947521c9ff948ca93f0174a4ed4a300fd52360e694a8a9071bb4380543d808e4c62a08c6670cd200b2a06c455069a5194a4b93ffa90624f2925c45d0d1a012c263892f8a2a11fa3e1c58b0bbd11be357848a81034924040846e843318d42d640818c9e1934324940d249624bc9288219245e016c9ff92350fee1fd4a469253249e117435e80810d0e226444b923b124225bc26389a711ae125c1028579050e1f0c415882d249a1d34a1e53ff80b60d0c9ff53af919e26ac447808284334ebca089241248e020c44c8897124225bc4b2891311f20862a4ac15902f5086610c82232465086635f81d50cee527419c82190dd20a1ca4f924f0fe252549295411925e50429f1d3ed010524be33b86bb0fce491c9278687010648ec44c892112ca24bc92084c7293d24be0418649125e48bc02d947a925f491c3f792350106225c4b788f91132248449f87eb24a61aec0ea892f248201749f154b58e82526e3e48674a81b193c32686490d021a0c927923b0fce1fd43f8845b248e494491a92530106226444b892112de24fc4d388d711f252cc92084c7293648bc02d940ca9371afc24b85790f8e0ce4a4d9368a9670174a4354b18e9a5282455c6b3115552be49089a692fb26b44be8656934326ac4d054ada3d201ea455c05d08aa15f42468937127626ac4cc888f115651a2429c023018511be924846f295a214aa4fc45d092e527c9c754ada48e020c44c892112ca1af422e868d0dd2125c2bc85ab0b5a527c92787f10c6a494aa4fc54b293d52761bf8223087248ca497c1d50106225c4b788f9112226b449787eb293a5094a4d9252a957073402d94a98d6a5032a53c6ef0e45020e040800101055296229803708e1528e44c8921127e501aa50c6ef0e894e760b8939ca7c74f8c10c949b84460a1ca4a9232a7c7521c928845506d2486c2be8488933b10e41bf47918e9a1d12237d2492496214c22e924708de48bc02d949b246a020444889ad133a1fdc3f787f524a649449278779102a1e442a585530aae48ec9f19208a937016c92386bd08ba02044488897135a25bc497899d11ae244ca5083410686486c9288593293552860e6845d040e0df432886b524a21fac3f39253249e205418787912412152c2a9923b27c7131c34893e288df11bc9d7c225246911be92592470d7a1174237936904460a1c91986e10dd2125c2bc93af000200bc01b80812476226424089210a9625942d553af81064ebc44b854b12de23e4a4a92530fe2493ca4fc5530aae48ec9f19208a7f3093c1eb446fa48e075435e845d0672527c90d836306ce11bc91d84c7092911be01b846f010647a69fc892e88df407c80e8453006e11c423785550106152c2799209112e47a4078896f008e244c016837d011a0c041eb8197832e04c2a4fc339248e016404088911132225c44789ad124225bc4d5892f12ca244c454837f293a49442bf85ad037a051aa4ec6bd08ba1f64a4dc7e7092e493c263923b293300dc2ce485390a64922a4bc1cd0d6e081aa4ac43b0591524e0e6834127ff4ffc0405491851a0812429c8530fde5232a47c28701ad52369209411a48e01749289411290d522649e94830409214e9209489245e1adc0e6924700ba115491a80811132225c490896f127e272c46b9487091a081c10292510af20ce4143948d24660a3c9269479106e20ac929843b0c6a214aa46d23505ce1fac3749253248e191431a843d1c81522611286bf03aa491c920805d246a020444c8897124225bc49f896511f2521c928948924360da410c8223050e48cca45c439059152269209247290e49442be85ad0c6a1fac929548788aa1acc2bd848ca90b10b4a33c625036509dea3388d884df09dc13783d6a90725bc46b54818b9e)) (q (ReplayFast.packedGroup 6 0x54e63cc867484e30e34223408d84e21bcc046553791c62222450c06308de0a44450553585ea0cb2a99c2fd2835093e1278674aa634d5436b46cf930a1b3aa97c56b090554b6331871eaa571bdc046c08d04a554a63f58644aa4f138c48b5525a6aa1b3aa91c41f0899548635c94a0a6cb1a0c043803d04c2028c9b293da929313b49e64529a80e2524294446d8aaa11b2a8fd389127553e6a43857b29f154769a587e2aa370ef40d0547b80ca51eaa8cc3250ad9545e361936ca9cb53949995515aa2a1b5a36cc6d9266554564c19513a7ae501a36cc7490db15446216950f8c4a06d2a86c339040d542e9c485ae92ef1bbc4bb5509a6be26149e45477807a51daa83c68708e153ee29586d309c253eaa82c67d137d540e14680caaa03069c5be54ff87e64c3aa7ec41f035d53ee33b847ea9f324ec9c485aca7ff0d049ff54f785ee03eaa7ac64927b553ce2b785d50a3153c62fc851929df173c32046d993061b5e36c86490dad4c862b59320836f18940db54ed89b6025aa75d0192036177aa74c4ef27b5539e9aa94aea9cb4fcca5754e3811e141c9da54d9a95e19f4020898526be11c2999c0612665532e3558204a95f19f436953ffa80e4ffca4b547789de4f32a37c8030ef620025f1c06317c52e265c49406a8cb1a5c23f546390e6113aa30c0a50059517e30f81b4a84b21d4227540d90be19129fac5fd03394efe14c80cb8196517c1024be3a80e1adc1468b89927e23641024b6f97c62e240dc8b6ea7731fc422744978d96125a9d6c6bd092d4df6063887c8efb4ce43be524d8d565182920c05b28b948ce257946283cf072c0f349bf8d564fd24d9c6ab0dad26b635594ca93571abca1249a980b648ca455c069115526960ea937c9347116ca3b499b895649024ccc057266515de1a185769303016c926497f80b651f2327c0650c9d25de22d946e92eb01a4a06496f88aa51924b6c069295d25ae0e593ac92d3201c9df47b390161eca413c82727712076403881c83c3072c0f041e5839607920cac181032911ae229846a88db114c236447388a611ca46dc37911b506ae0c181aa84030734100448d88aa1232102c1cd0409080e0e68202905f20244174835901220d2418c8091061206640388189037201c40d4833901220ca495c4b729b122e649588b892ab25dc4ba494592ee2552490c9771289230649088c09133248444c488392de220a49ec96f127901164cd80449287266c4a140ef935203ba47ec9a911f9228e4d988a290f326cc43c4917937e245a482c9bf1209259e4cc89a49297268c4a548bf934622fa44dc9ad1135003e4d5800e8caf260432b491b92fe195a2e0c96b0b8124664b685c0922f259c2e048a392d217021dbc919076d222648d83b690f3245c1db40ef914603ba022c8890089003e43c800e9107220c00754b9831252e2237c06308dd525e0349496a96712b4a59433788ba0cdaa1dc1d5287551060e99440a837203ca0d41e38d0a078aa03c069280d4ed622f93b488a3202c228487f88b621fa9a2c41d26894ede40693b6a763116c9d840fb831a03ea3c2c80f0f09094e0eb8252907b203441e4841901a2102421c80d1085137e22f84de833706240cd419d831206720d1c189034507e60e981f888fb116c23e448388b6120a37cc8110df1209640588249047202c41148219016208224bc45d092d0bfe0ec82fe8a9311842a441b1831606c20dbc18b036d06be0c581ae9053202c414532787da4c9a23fc45b08fd11ee22d847aa03f1b1c80f47e1884e1f829e1c80d27854da603a9368a727116c9c954778a1e11fa243c6a908aa51dc24354e1829200b2a6fc0cd0059533625b94cc863b19f4103c6ab039a53241034285863a0f5a13fc27f077a0a12a36c4b728d953763639384892711742bc8492a9b7021c06554d9808251b2a6bc6c3270924be377871e923b1a5c49748b7916e0edc4bb891ca9ab1b143a78740a9a70c0409748d992422362a68c5c50b294fd60e6828f27e9533e3778674a99b01049e4935528d9532ea4694c9a7e61b52a63c973129f26cc4a7546d88a619f4a3654c19316225e4b78897010552de0ea8234a82f1154a0b477d8efa177c07c8548a6d701d49b554a981ea177aa1fc569287d2636353898c88e3114c2385489839a081aa3dc1cd0d5652a2a39c6a9091550960e6846f053252229d2c6a928f5491e36094a0a30f01c40ea8369284926364c689a7274902068c38081248d515649088990105020604084c301060204261889912422634a2a86490db1515636b8080a86700cc03f54178afa12329e2c1cd28e54cce355947ca4a3023c2ef524f80de4db2924c67d0d4a1b4a920c67b288948ee3779416a4131bc42ef4495913250cc3694481a8662262040d2410102126c92486bd08ba482424092490fea493c3f792510ef2125435a9247039a01942bf834d0f8e26944cc88d5040d48d69fe80788f87163c3e1522f8d7a486e24d9384a4134ccc90d501f88ba01cc2c98496892b492492086bd08ba020424d8495245d407603294548b1717fc2b84491a78a0dfa240d4b7245e48d4920845d0102126c924918700b65304008807324360d0424892510d6a491c2bf84b90aee515491d924f24121a442b584808923530400f8011230e492492086bd08ba020424d901f203a491c25c923b0d22) (q (ReplayFast.packedGroup 6 0x1a3caee83010616485c078930108720b140ef825d23f257a496884b908e2152c0cb83d70eff1dfc17f55e9808e116c2b5802d090602b409855dda3c200d402b807911224e44aca930b112a24443f8930d292310ec1c04363a74a4c1c11292a3240e0ce41b195ad23c2015c01a8079112a0d9e488837c86c70d8c1b395dd05921b148ad91572bd20f5c1549490abd3052c19c91e12a824a249d29307240e015caf492d1006e01e444a8911044a267495155e9877a0c049d29307044a4a8c03881d508b61a4410f9257061a0c2c9859217009e15ac0cb802d29da120aaf3c895122226720cbc047032d520e16486c529064782af2c95b0b094e969d295e525d5578e025847ca74b47849038057095e4e94ae355dda3c25774af292eb095e578aaf2c2c90d8a01d490d95e3aab6571aaf0c67f2ad9577e34f805109054ed604793b4abbb1b9498355dbaab6020aaecd55b00f9575e47b82c6abab1aa425780352ba719fcadd55d184a60f5aae5c6f704a55506aa082c90d8a481c8f095cb2ba2520e24d84af29064baaae8d1e100ae086c92b95cf806a01f2ae6c03700fd572eae5821b24ad572e16486c50cfe572497580752436556e1b9955a8fc30b249b687450e8e15e4335865b0fc24c042d5854b10aa1ed2ae4c373131647842579444ab7f19fc35286cf2ad9125624a93098062015c03e42c9ab920dcc4c595bf26120b249d39306ab9356fcae3c08323c1571602894beab87223c9eb94172601570601886a52b7556fe8f082c9260e130c98055bda9821b4aaddc49500fd56e627093daab6f020c1b9898b274d56d614c94caab6713149cb55b18ad64c044cd930aa85f1a94a1755938d1655329dfc69109964e5a164d1e105924bacac8930905924bac9df92892b262e249355593a6120b2497586af23c2087c92b8035281d50f60279320a72f012c4d151fd806e503a164d1fd23c2563497c82c90002016402d922d24d64c0425f808311224e5c9af939125a256b4ac692f923c24c0425f81d500de1174a74959323f2485c045943c85934c249df928923c20b2490b803300f2223c3a493c524d622449c891fd272e4b44ad69593a3c200cc34581e52ad60c44ac9539780de4e5a164d1fd2b1a4be403791e12b3a0b2401b95afa72e4b42aced59d23c10b269df9289261247f4ac692f900de11748f0807d1122223c449935f0e9223dc9e2926b03aa56bc8fc808b008e0b2401680f1245956be46684c725a253a4ad6c21f24ad50ee348957a859304d498493bf25124f1493581d523fa01bc35e845d0116011c1649379005a0bec112836f2876035a9e2c6b127890b269df9289050e0b2421c843f25461fdc98651fda77e4a2498491e1240e47f495195ad0e92568c112926aab5b47f4951959f23c2015c4478078ab57560496855a9ab3e1a44027822b08fe495c270825d01455696ac091e0ab3f478401a822b24ad47f68f093bf25124c248fe91f92b3e00bc01a803724ae4b4434993012b4a223c041849b097e268c97c55a5a3c21d249eb95a32b4a49ac97595a780ea4e5aad2d54908dd568e358897eab2b0c34aca559fa77e4a24984829123c2015cac2889311ee522aac4c7f1261947f68f093bf25124c2414880570062021c8fe958580f247829dfd3092b1656248fc822324d61ac4ac2959f240e021c9df55a180e62332acfd1e12b364bacac692f92b3b12fc980559ba3c256462569300ab0b4c24111926b23c256248fc80312b16561497c9583240e5634ac892eaab331384acbc68b27b5564698486b127e34fc48f0558d8d7a55f2ac1c6b10062560aac2d309044649ac358822924ae4784ac491f900625644ac295772b19565634481e4ab23126c8f0958923f200c4ac5930900fa22449af94e92b224b42a74c68b29d1564e98587f525455646263957925d5563e17a836eab1b4bac90386bd066d258e4b1837cab17478402d822324d55626984822324d61ac48f0805b0452495cac48205053203649035589a3c200d491a5549a3c25524251804b25a1561e344957eab0b1ac402d958385325172ac0c4b9260155fe3fa930aaafb132419b51fda3fa223aabdc4c708fd55e6357957780ba00c49f85549a3c2126c25484a32a9155d602b93ef08dd55ce25386d2aae3252c295556faa4a4f6aa81c0612a0555b601d825d27a555ae020830b03c955a603283412911540e0439502aacf01a4355867d094250baab2c9510b81558e21c8380aabb010c250955d03c94fde16393f70dad55862e18598aabf053407d46cfa7221b3aaaed391130a5112aadc98b0dad55662e686408a37148c96881db251247e413f851b04ba13bc5cc555780861a2caa6830b2aab24d444281e4aaa710e40e3555184ba5512aa7c911070155362aa8470aa97152c0975549a5f24b4434889a2aa8f15f4252848caa8b1a2c9e9935908e1550e1f88447078a0a02440c881127555061119306aa7f0d0418e553d822e0fe4303930ea9a7010c23881e50a96534aa72c6ab29c954ee448888f27221d240f293d3040a52241f18307047a103c43c94fb920e0d4a290c05b2865146e28d85c70a412e2635b8069051e2e22236c04108d924e635484a7091624e49eb894b130653eaa6fc2b10d8a4de2a1ac0f129be50d2a73d4e728ed50b6354942c827f03b409f551faa3e4f62a0bc067282d) (ReplayFast.packedGroup 6 0x16b40d2857902dd031e0ef926b027e4b442b491e1240e015c01b807d06e6262c18e930711224d7c2ce930b076e11c42a68893117e223c3a48453013e03f40e6915522b2081414980c70c6a5622063c1c3038e031c21b80ee863b1aac9e442a5813e15a48f0920700ae04fc968803700fa22449af93010b3a4c2c1db9581264203c4152888f0e92077c935915b22ae525c18e92eb260e11740398197271a038a0cbc047032e04c49a094608eb305ec95181df24d648b41a082a5240e06bca8042a5a54615a48f0920700ae04fc968803700fa223c3a481df24d60b249d28759054a48b41a081a70402494c5be828725120bac21687468eb347842b4920700ae04fc968803700fa223c3a481df24d60b2419c8423084e522492986ab25124c1c3ac8746a74b0a940bd48398af2515a152d3a5254615a48f0920700ae04fc968803700fa224c45f889126be027c0ef926b01e24c042ce930b076e4c84ac0883926fa071c0e1843d034a4c341528339063a1fc4983537d813e0644a348130854b0b240e39553087a4a2498682a526f920e68f0813f25a200dc2b4920700ae01f4448935f0b3a4c2c447874903be49ac16486330c6a4be4986875b10721d1c14387f129964c1aa69d30b0b3a4c02990c3b70ad247849038057027e4b4401b807d11224e4404f8301264151a68f0813f25a200dc2b4920700ae01f4448935f27b64e4404f804d008e495c8fc809d27a54e96951856923c2481c02b813f25a200dc03e888f0e92077c93582e7251203a4146933309124c1a1dbc56923c2481c02b813f25a200dc03e888f0e92077c93586490d1619f4a3e9257260e08a494440ef876e03bc43e532183ca0cac92b4569a3c256ac09fc13f26010a5e33f80350d56015c448888f27221d244b581e51332532ca4482f107c60a4c14b82af82822374135413f827e47e42b49307277e4be4ace82ae8ad3478426182afab8e077c93591e1240e015c44783730e92262c99093070d56130c4cc82af29124a249d2856925454c8644a9389111e4f5c09f91f9013e013c0ef926b05921ae434893bf25f25674a0392eb098e52fc2a5938f28ad0abe1b9898b03be49ac8f086ab09861b5209fc09f009e077c935920723c204fc98386ab055e4c84985867b2602130c24a42af83be49ac8f0813f260e1aac903849b2612223c3a4805729120dcc4c58569055e4a8a2b4c1df24d61aac04f804f068248b436a80f10cee19fc33d925726160cac2b581f92bbe030409842af83be49ac8f09207027e4c1c3559309111e1d244bf9469251104fe8f0803103be49ac980813f25d61adc256940e827f1a4404f82c90d72013c26394bf0aca04fc2e788cd28ae01cc2cc413f813e1a4402784c7297e15a4abd82c90d72481c8f080870062026402b915b22ae1474a1f875728ae18843a3828705a601e49448891111e226c3a495a909124a8a04fc1df24d647849038057242e00cc15792a300f2224409f935f245a027c32486b70d564bac9838073260256bc290c0330972553204fc1df24d6478415792a3242e00cc903805700f2223c3a4947d2512027c9838891272208a492b959526165504050c7f1087a4c3204fd1e1240e485c15792a303be49ac02b803300f2223c3a4948928fa4a2444893912796495cabf92d1013e4be4260955a813f1a7c02891e10066015c03c889512222244452889b01be47e40c98087013e028412a84e10a42120c1bc94d2aaff478490b8033240e015c03c8373131655fa9bec839085d04fe44788a90e9222440e69569068203b4329820126fa04faabfc4bb295d148602885212881550644a891106160e02a69c54b02111486180838083c30c2c0f0448983be49ac8f0920700ae081410086b706824bac91684c92b410abe8f09217055e4c1c244928903be49ac98084c30a421aaca34c37313161b549d2c67f044e495a429c69f2b8912260ef926b23c200cc9038057246a4cca1b1c37300f10abe8f0822b24ae00cc90380572afe0aa6344831100f223140f241dfa74a4c1c15481df274a4c1c8f092072a824a2402b836324ae00d4ac2889111264d7c45f82af245a1224aee92d106020c2c34592172b02214c09653778d16534a157c36324ae481c16486c52a824a249d293072bba0c2c90b80f100e2478401a80572b0a22449c895952616225448881df0fe24c34a34833926f24ddc0b582af2b4b188c0da4363a74a087c98341dfa74a4c1c90395412512077c916836325a2089495195ad091347843488057006a57741859585061a485c447930b0ad6013c9eb9301297e126c26392eb0afa12221b1d3a5260e4784903805706c64c2c15491e1006e561444893912b2a56b21b1d3a5260e481caa092890fea4a8c10f92572bba478401b920700ae550494493a5260e569403d88912722087c92b868b2ada0d8c8fc48538322069c21c81c086c74e9498383630d1656b21b1c30123c200dc9038057274a4c1cad2807b112622fc448939126be11c49ed854b09c24c04aa69217008e087c92b93d304aa0d8c4298130ab03478401b854b2b0211c21b1d54125124e9498381df245a481c0c881a7038210e4154c2252545077e9d2930723c2481caa0928905921b140ea805722b6455c038822525460d8c9bc821f050e0abc1549257006a01e4448889326be4e4447b95952616)))) (q (q (ReplayFast.packedGroup 6 0x209e3d388248cd74554712853110ca17ec43783f5104a4d8434a87230cda19bc413866b1d9948b64a8855a8cd7219443783f50a6a14c48aa85fb104a4d8434a87230cd619b433788271d3a198c916847b243a1f8c75f87c11cf23ae423285a3259548b643283f510de17ec8fcc7a51049258e16b841d0899219629888651d3922ae3e0883090cb35c429885350a4639e46fa8ecb07c617c437f88651d7211943c7881d136e250c27c809912c622aa432d15510ca35c476585310e4a148c8fc83f3033e301a8fccdf507c638941788c93115621d42fb91f9243b186c32151f9830217dc7128ecd08261bfc2f888071d7e1f0404f92890b9a47e43c387e9103a113c4d782d7028208f46dc51f98ada15c423180fd243a13e2432cd710a6214d4291861d10ca48b473c8e9d192622ac6fa8ecb0dfe47e49448eb8a3f3119497591f909f14bae1f185eb013a4b460808194a5470354a2f52898bee190a935c3a324af0b9c227522d90ca10842fe83f30342037c226521da3f2065290bc0d5057547e64a188b4a3c325744e3518f924226e28bfc0b5034145f62b8856d22b7013ca3251598cd61c7a8aac2e7071e50924b1c5fd132522ae6b88e9d013a324a444c5fd03411df603993868eb3106c1c6844a8c6f18dc3ac806900ce45f23acc637231e01948bf463780b2016c02e921c8acf016c25686b700fe4fb424642c98d1655b2149d595061a258a12cc05700f1077e153956a838b010caca93590b3906662e285670ef902860238131031206642ef409f8592027c12c9307067e4bac0ef86b724d6088c1129289014207120efd25711560b2404f9307067e4bac14993f0838b027c8f0829324ae22ac8aa8889245a077c944851b23f2022c0ed825905924a8c117806d056201fc06b8893034a036c45f92f90eb210e40e287550c6e4c320efc2c9013e4c1c19f92eb04b2088c11681df24d64a8c447874912d90286164809f260e0cfc97581df111e1d249d2889127224d7c050921701e201ac8aa92571112076c455829304b247848ad91570582146c8fc808b008e035c0d6915925a24ddc0b88151240e08ba8acc0470d22538ca3451558142485c44493070d161a24968943d2615077e92b95c68143222445582c9013e4c1c19f92eb052609648f0915522b2495c05092a3044a49ac35b81df260254ec03f530181424a8c444958704b1077e164809f260e0cfc975825901424a8c112926b0d6e495c455829303be4782050d257111222ac149825923c20c2c03f8891112a4e444889595261602841c052578592027c983833f2b364baa444c2c9013e4c1c19f92eb23c2564412c92570592027c983833f25d6087c93588ab052603bc44448ab8592027c983833f25d609648f0802f006a00dc01980312b3e495c968921723f24a8c0e9821f08b6022caa4926b260222ac916931980d64c62a34d43f297d4e96149809f05920a1c158926b26fb1adc10253078dd209623acc2b1240e1d1c06b842728cd146e9fd956c85270b2412c86b9013e478402a805900b60174ac5922d24d64bac158821f26d20cfc26484c724ae4db43ac92f902b2022c28d4259813e0b248f0930704b2495c149805b00ba49ac975821d0562086ca41936925464a2419c95e7010547a607982fe852747a497582c90d86027c037921b23c20a4c968803700fe0dcc4c5930705921b0c04f806f24361b5a149d1e10592027c03786c32436020c44a9389067e131497c936d260215e414951e984b2495c98391e1090a47a40178037006600c4968921723f21a7c9be95b1297e577c28784d2a6fb4c1c8f09321895e5302929d5cb07ad481e03694dea3d34c1c35491e1095e4fc248ac06b122a05ba444c07d23c11f8633f80351122223c9c8874912d60794a6583e3047a15a212cd30704b24bac8f084af010619fcae44359806a4fecaf0425983b6027c16486c300de4db412c91f90116036411c823329be0ac43ac835901ae188c0d94759a9be0ac40b180d684b34c1c16486c3013e01bc90d91e1006a076c12c82c12bc208e411988cb29be0dcc1ae807d00b248b212cc2c90d86027c037921b23c20964153c8971195098e02d807c84b30b2404f9289260e1b0c037921b0cfe478401a81e5060209649358221254656549858263112a020a131c09f059201bca6f82a70d86486c9c482eb0fc1096698391e1006a25ac12c82630cfe0794164809f018a1cac8aa915900b6516c2b4c6ab00b6532ca4482f1081e153614f88ef1111122635584378cfe1b4a1dbc61d10810cfe03794d6867700dca56859c854b00cca1991e928d90a4e31985ac83bf570c03f41c78ab2541a09fc037246503bea89888e818f1aac36a409f8ad247849038057027e4b4401b807d06e6262c077809f295e4c1a04fd1e1240e015c2b4813f25a200dc03e809f11224d7c06340ef813e15a48f0920700ae04fc968803700fa22449af81df24d61aac98380c7a3c200dc3fa94d2813f077c04f8339054a0dc204fc09f0eb203c409a92a30ad247849038057027e4b4401b807d11224d7c0ef926b2602167498583b7264256049be82a5067e0cec063856923c2481c02b813f25a200dc03e8893117e22449af859d26160edc04f80f12b024c849be81df24d60dcc4c5831d260e22549c4888f0e921adc0ff92eb091201cc97c86330386) (ReplayFast.packedGroup 6 0x2994b258f5b1eba010cb278f650d521284b28c6cf12d5593e2e585dd08b6147c12f8a652c963d6c276964f1ec1592e12f845b007613cc27890c52c96433cb27c75714f5593602e851aac97097c22e845b217e1a14354964992d6591e9c889850da1298622e845b2c8e098453284f309e2431480a90bf043e3c5c86784af14c214dc53d56479eb63d747a68683043e3bdc09f8f64ac8b1aa4add56439eda3da433c83bf07a20a047aa818d078e063c7a882b7051e294c12f8f4d03a64e6c0168f5b08ba3d7403484a1137d294e0c6818f14a62944016564184be3d323d9c60107f61eca440c57b1102521ab1fc209072208dab1ec3a90dca05e402682388e0b1c143878674ac77118422e8596ac731a5c34a856cac6f219c200860919d64d843cc87b0ac6b204437a85deac67075c0ea82b4ac634d4c0238dac82c305740b0802cac5f184440481810bd2228ab16c53f0add58ae195960eac53093415d562788b6117c28b47b18e1a1c0c33a47a18f421ec433a4163884a188c0b181b2ac4b183c3088e68ac47135426686bd26d958862128151035d587e31181530361587631181530365586e212815f035d586695e91cd09464b5aa53c751294d4c4698886d2ac2f1bc426f560185a603a2675c40110490c5e18b8ceb2c02585aac4c6092b11560617595809b5b18246d656179c7a06f473b560787ba0b0cb0356158c1210044338824ac270bac07556118c1210044339360ac1f1a740fc52718c1249c2b06c7d10dca2002107c391041e08ba2dfc5bf09c61572b05c42b057b1f44310884085730af41e282b8ac130464a5c55e787f2579a4b4c5e5274a25a2b03c23d04d5581639d95f8ac0704642b75601a9be39e2affc15702f557f634981f8abf7187442f95f98856210aafbc5fd265d57ce4e18830a4e3045c6d64e8b816e4d4a6d6c401261d31f605b819c97e30b4c06d82ba862f0c5c6758bf1074631f4a318d5c98fb0e8c6d6946324e20e8c7458de7037631f4a14c11702f936b69388dad108e49aa6d6d5f32bee0e8c6d695f51d260b9c21084469b5b57ccafb81bb0746060c404841928c64d3c1f195c718fa36b4173886b033e08f41388e911cfe38642f3942924dd57de0dd83f318fa57d6439926aabe70e8c745946385d2518aaf8c3a710d6112a9a7c41d269d56a61d395a89237246c4da55ef8832186441955ed8c3a190aaf5c42110b6112aaf4c41d05ae111aaf3c117033549c61739270a627107498955dd87d24bac3c788b91376562aa0fc41b088d47a63c191e8906b507c41a4bf1ab862fc2ae4c39b0895571e1739422ab8b1f4c42055c390e60bb4a1155b1860e0652ad7c5f7243956b627d85bb0c7156ae07e819aab530fcc225559f91d20a7aacec2e9089d566e34e86991051564605b935ca6270b5c989558b8dfe17c440e558988024d82ac3c61d10be190aa83c5f112d10ec6200819e875f0f74a83892508820ec41d7826b062623f4470550791be23eca83536f875205ec070817d01e201ac067936eab0b217439d944aab030ea43728238aaf703f42ae5553873a05f2a83c26b076a0c4aa12c869104d4a2634a94a6923725442af48839106246a383c7110e0e19d2939c40d106109c620d8270a4e30e9ca12486f90e621ba937c3e70f1e206218bc31719d53a360f482f706592fae435844e84330b8c10c431797d60c5c71e4e7d80e605ea720c5310bf2190270bc0b1014e00b26f2c2dd03d208ba6d5c4e30ab50c5e0dc831717d655ec7204bef8a322e0634b94be862f2e045f594d3062d2bde43d8818862f03041fe81bd081606e40c18af72a0e2fbc73a81a126a6066c9ba85c30b92178474680fd022e0454085887f1cfa201c1f08de50f1e49bc40c89af136a22ec4de88e911fa0c5c21c83791c2e0b7407080c51b56050418a823b251136ae1fe8189076a0bbc93883d70846109c6d58e8f0536186441881fb03561edc09a8370862f0f8440c89bb125226d447e9257062e110417782f103b60b0470b827b24e30f14a0a8155041e0daa937ce7d1d1a37943c78847109610f421f8e8f1d160b94939926d23de13bc279926f24e21c443a887b50ef620f25c0d553037a2e04abfc3a917dd2e065f583a929a62e02abdd4d318ed554e5f58e3ca31f463c27a5549a83e20c2a6fc87129bd216630e88590c85495e1f392571031534e1fe94d2aa77150c07d54df8a721912a69c5fd22fd39067208c67037a31ea57bcacd037a2bda9e7c3a302f52fae5f594d317d6537c1f888472a920e9c4398e911d160b840dd844718fa0f1420d819f016a0a0413d8e191cfe066c37d81db01fa045c6f382f107ce1e3ca9d93ceaa9321b474581bb18fa550605a9352aa7726d447e8314aa3b02d40cd5507816a31eaa80c2e329c721cc9f8466b8a7219aaa6fcbeb10ea534e1d3948385b6113aa34c5fb2439517ea77851ca2b301b4016465d8cba45629f8c3a7089d242e477890aa7db1c549b0444d90e611329d2c9b912aa18e29a6c6c12a390e3e20d838f088d2e065b38bd903722e02986c61f264539060dd81b91c814c2ea238268a60f106c1c7844aa6030fd44b152a388524a8a97cc6c728ad4a260ed827a8cd721d433582e1089e0e9c6035257a69a0c4a335c8750cd50496092930ea2ab1bfc654486f8736113a335c66b0736495a432c6ff1ae1)) (q (ReplayFast.packedGroup 6 0x4f4c7a640079322283401783bf07a20a0400380eb14ce017424a8a271f2a598c14382b120a61adc102945d11a2128c9c890cf03c601448124a2780ba19e42579644892b01740178495144e433c028902503c60d8e1b188ca944f128c51344958cf212bc354849494cf00bc533826121de29ec44888f5058e0a1cb3182591f1529ee33c85dd031a174c2e585d9031e4d7c9c881e329d64e6c85f84f309764f6a533c2610bba06242e5818f03161b0c9c2849b098a147c5338a7b01ae0ac429a8f4309e630c46598d65837635927a1d0cf066a410a53dc2611f0e13cc29b8d6694cf289c8678815aab64c22278c8c711ee0b1c143966301c90cd602d86ab28b9001e4c88a0d005e2054342956d11960dcc5338d3114f600bc003849b01ca0cfc19a40078d0a55b44658373118e2274130851b2612001c05184f12cc23e3c87384c7067d299e40a86852ada232c1b98991141a00bc0c7818b271a3d0c28d930900ba016c7c58a67208d3d0e53d86852ada232c1b9802f066a34c602e8078866b0efc13083d1050243ec0ed83bf0b960f342ec90eb097242fc02783351f6a15c418885571a6129ee342956d11960dcc463889d04c200bc53d8d838146001c03c4d699ad2439c25f90ea9ad312a4256910694f71a1401783bf07a20a042788a7b009e35a424d84cb098e146c02e90e69ad313c4342956d11960dcc1308a8f220e020c12c84ad1f1e0cfc8734a8f89c24ec41df85d3078e1d5c3f887f50f5a1f9c9dd8449108234d454790b91b06353c4258d84951f29d41858fd494f713cc13083bf078e59843ab87f10fea1124871909b14eb10ec6a7481593220984506802f077e0f4414085dd031a172c0c78a75102a4e6c02681ef0456147c53d8a8f09e6426c821805b00f2223c3a4948d0fce4372583c5cb0bb22c1a547c189186234b42e585d9151e2c1e080856f1ac52a3e7d986e91aaa12e47de4a7b8b96177428f83bf03121764414857514f634b46188d691ac62a0e3c781011f9929ee2799661213643647d98757061e34d240ac261077e0f4414085cb0bb208bc3fa88292062205427084f3202a1ba402785712761205640a875707522e8240ac5dd0b9614746b488151ace1d5481b4a7593220384535c18f0316299e15880d6944f13cc9b24995932a24cc9ed4991941e0a1c5068a271e5e264477b4a65a72223d24c8c261058e23d44c89391126e078c529cf1700a23c1a513c3d1078e283c15b82bb050e28340178a532c82289c34293d32bae231a529c3d1078e283c15b82bb141a01340c7818d27360a1c0178a5314ce299413082c706c623e2532cf5b09462992533c18f031a4e6c533807c94a7063c0c6939b14a6020c533c89111264d7c47b82c704c229867ad8f450d0614847b14a5380ba126c5328a6114a643da532c49b14a63d72530c261058e23d44c88937217e294e3658336944f00bc2ee85d30b961764b208a27058e23e41b9808300f2126c02e833729d5289e35186cb0d7e4064812805d0cf212bcadd4a0f831e062c06b80e0941b0efc1e882810bba06341e385cb031e2a3c50681d303b64e6c7a1802d0a3e11745338a0f04c229847b68f5b1eba3d44b2182b7051e3d9454686e71dee128c5404a0f88ba172c2ee851f07a206241e38f69229e434c8798a27056e415c1478a83013a283a513c6af007a087c795913d09460174b294a0d951e0efc1e88281031a0f1c0c7965b160e59045328a53056e0754016845b14d659840c48a0d0316289c53d8539037629d2535cf692c9a40a2529d64114a6063c0c580d7031a063cb3281d514d55906b3396411ed12c1eb2d8a8f077e0f4414085dd031a0f1c2e5818f0a3e116c01681d5056e598cb328a532cce2c1c7b4566784ba09848145665acca0a44146905aaccb17742e985cb0bb23e041479394acc7063c0c580d6acb72a3c1df83d1050217740c683c70b96063c0c590851eaa4224806965b04ca147c22d802d03aa0adc81e8a530532597e06b8f84951f0efc1e882810bba06342e5818f151e42147aa8f43201a0994b2d965f0a3d596e8068265031a063c53284f109e641e4838845b005a0754330847f099608ca7a1cf55210a06340c781d3273600b4838845d09e61a0c01e90751e86592e9ed89351e1e2264b274f4389463c3a583cf511e863d34146825f14a52a3eb2d83bf07a20a04b2585dd031a172c0c78a6704be09847a681d3273600b428f8a8f2cc22c1a547c26108ba3d740c7818d04be3d349cd8f5b0b96177428f8f5107a20f1cb3182b51e862a3c14686ff1505598e03486b71dee00dc251945c951f19b43338f5107a20efc1e385cb056a3d0c3a2828d0eb64d84547545d831e062c06b828728b9299e1df83d10502299a532c18d031e298c532802cacc3598427884ed1eb559867b084f32189299e0c6818f14ce29ae535802cacbf116c533802cacb70efc1e88281031a063c7b4965b005a074c814825d14cd59762638232acb70efc1e882812c963da482b845d21e601a435b845b21a600f40c7818b1e56128c03e888f0e9251f4b2cc205291e3e62b25c18d031e0754016845b08ba592c7b490d321e600f4b269029043e3cac89e96578976595602e86a92ca719f4add564d88b6434c345803d08ba43cc79584a32c99593e02e807cac97172c2ee845b0a3e1174530825f0d0a) (q (ReplayFast.packedGroup 6 0x41f4093908100ce40f45518b0789863c3a551c6ab151e1b544c5837301063c3a033c06720ea1b2c840802f1fc6174c2ec8f0f09862a8c8388b070b324db2583c08311224d7c2ce87e921192a8e02c84c3151e00bc028804f201a3eaca19889106e64e444c581e50622423453d87e92121019e0178fe321021aa4255941700ce24fc44c807b1e1d2a3e33e867f20e201448064a7b8d4e1b52530c051009e40349e58faa925b143423f41279eaa001c2ee818d0b96063c093892d005a116c8388a6120f21464277907d08b641c4336868d0b96176453d87610e3e207c846856d0aa62c2a53dd0790ba6172c84a863f0c622c4a530cf55031e0634093892d005a116c838803d08ba41d433680070d1a0f441df876320fa127c530827b201a1c8c34584e12c95298622e907508b641c483e803d093e087c81e8f0f00d22836506807e925b41f47aa81d3201a00ec1df83d104f619bc0ea8127000e1a3453d849b0dce1c8c270892d27aa597483a8f0f00ba2984447807c925b126c0e9900d0996132483890750d16298449693da94f7075481e81d3201a0efc1e8827b0cde1a340c68189078e172c1e68a7b0ec61c8c390850d151e20943fa87e70f4a1e9c835836d212204c41a18fab06162a4a547d07103a640341df85cb079a17643f887f7211a15b4835832f0aa60c345514a7b83aa40f40e9900d077e0f4413d866f0d1a0f1c2e583cd0dca1c8c39093d5297e1e9484688250fee1fac835836d065e42441868343152529860ea903d00d21adc0c6818b0e924f5ca0b848d1fc615e40b78339292d294e0c6818f2821283625c8891111e4d7c9eb9499296642343f390908d9f198c39341279e1e283435c80070d1a005c00c86ef0cea1d3483e812720e212e4367938d20ea020c02e84b91122223c9af93d72932521c846877b21211b3e83e90711eaa41e49ea8a530d9d283683e812720e23d5478784b9141a41e42778a531f5614b42364a53897200bc026900d0a5a53a2506c12720e241f478784b9211200bc0038f5507a20efc0c485d3078e1d8c506804d04f64034345808311224d7c9c8949927b64f4c84684e1013a1c9440f909510861f9c848882d0dd231fa506c0070ec6049c838907d1e1e12e4844802f0d1a3d541e883c71f56014c041889126be1484236864909c2087c0f5903d056e1c8c9208a0d0cc60a6483a957d1f092836034818f0316128cac1965e8d9f014c0f58722824f001c7aa83d1077e014413d86cf024d26462bd85668d9f3c3c346849b08ee131c83a957929864222093cf0f009e172c2ec81270ec614349d881e18e4a1e942b84127a0fa41e425f8334800f283400390851eaa049c8388f0f20fa1b3c24d84ad09860782367cf0f00a24034153c2a703c5049e0038f55210a2834341812704ca40340268f0f1f5641f425c852d0a4107863679080824f172c2ee84630a3e001c7aa908509e628341df83d10502049c02681e103de34b20f0cfab031230c42318b06824f172c2ee84630a3e001c7aa908509e6283401783bf07a20a048068f0f00a626440f08127064a358c846855320f92646787900d09e61a0c0f188cb047224cc9ed849b09461b3e466907483c313cc34181e102e241f47f184b900b21256a5693da83c313cc3418189025a152c2398935110a078a003c00703c23caa19ac18b062d078600383bf07a20a0450681e121a63da401786cf205201347e28495227a12ec4c8833514a6453a19ad66305620cd482b4a538d4a53642aa91249323001c1df83d1050228340f090d3005e3da43679029009a125489e84bb1f8a3e6402b82a52249125686984950936128c46690f2892b434c3679029092a2244447935f0e92294c53090f31322299e0c7818b0d6e25fcb2c4a619f8a434c0c485cb0bb244942b7846d0aaa13bc88684c91ab2027463c4a5380b6264610f90568d9f0b244658373132244f436790f300ba128c03e49918592232c1b984bb261201f4adf8f9900b6453cb3182b120ad1b3e16488cb12660dcc917930929d23e64ac6910c83c300bc028804f2c8240a47958fc503c2125624a912489e3016403c44958106096425684bf09863e64879910d2b1a44f20f0cf6911224e449e995e103c21a2489e90ad0fea4542003c3bf07a20a045068991000e3bdc1308f2301d613c4a6b8f1b092a13cc5298f170d0a013c0f19391130a1b3c79386a909561b4a367c4e10b9617649d88a8f0ae112560038991141a0efc1e882811dee13c4a6b8f1b1e46098436784948eab021c05146cf8bba172c231849f0a3e3552278ca0d000e3bdc07585dd0b961b3c23184f30a3e13c2367c49b14a63c5c34284cb098a3c9c78d86a90d9e078a278c007077e0f441408ef701d609840c58cb3031230c429a8d64892b3c5c0278eff04c206240c98c32800f2644506802f000e29847ae86c309e23d9433c8755092a4e449c2898509361b5a3aac02f031a063c9cd804d1eb63d1425d8f6328da14b6a2a893489e326440038a611eba1b0c506802f0bba06342e5818f271a14747b084f1273601347ad96611e8a1a0c25a93db1262252c296936d2c5a3d8c31885551eea1d5475244f1800e283401796411e9a1a14278849494c3001c5068a61095a3d8a530c02f00ba01f4448935f272229847a68685092929860c6818f273601345304495ac82) (ReplayFast.packedGroup 6 0x79e01880371eb507861df83d103c209ec095818f07a20f1c0c580d7043e0ada0f0c12b000e07840f386e907a20f1c50781ef057515666a68c2f037632c2239c6af281d07be0c5958d1f7a0c5a0f0c7630d1a172c2ec850d0996456c0f0847a83cf04ac7978ef700ce0f441e381e71e160adc35896632a063bea0f3c0670256001c34687631dee079c39287210dd6063c0c6866f0cda00b40f782251dee019c10f8f0704ba1fc453a41ef9e2e3cbc1e883c703de11cc77d82bb05221562239c4e12b1a3c6c3578225043e3c4c7998687007a114c1df83cd1e0e0cbc0e5825d061a55b469b88c3119625ec499878908e5156679983bf079a087c1128f071e260cbc12e830d1a3d07be78b8f330d0e3cbc1e883bf078e172c1e685d91e160adc14796631df601840f7804d04563bfc2ba83310ab23c4a0f7cf0b1e0e55b498f93c483cf3c5c79783d1078e079c10f82b704561d8c10f8f0b051e2a3440f81ee951b3c4c1df83c71e7a112421d8da283df3c4c0e98f170b9617647998a8d009a07bc77f85750ab3156454ec30f1b112a363b1818d031e2a3401641e79e5e32bc3b1868d1e0e2a7427087230dd61a2c12e81cb102600f422983bf079a0b2446182251e2629d440f93811e660cbc4bd830d0d5e079c78d8465099234aa53acf13077e0f1c79e844914e94e0640f8f330ef21fac79b4caf9e0e097479783d103120f1c0c58f0b056e0a3c1648caf1856231c47b81b905892a763458a9d2ad92c1e3fb87f510492a76345825d007a231c465889d12661d549ed8efb2b1a4e0c78d412b800e1bbc3a8812b160e2a727a6c03500623d32583c68d0e421ae41df85d3078e172c3a08855104a1f9c4204a9d800e04ac6598a6100ce3d9479390cf00622a7481282c90d16232c1b98b070a364c2402d8f9514d6414a583c49b0946535c8774a9da7aa1a6454e94a696030134b154a9d831614bc18b47db8e9225fc7ca412b800e29841e883bf04f650440958f650dde1d4434c93d5031e06349cd803103a6062c54e87db15e7134418b47db8d8211749b686750fb61d0254ed11f031e06340e99149150643bc22e9380950701749f794b2942b1d44a50412b8d72001c3778751077e0f4413d93d50ba60f1c0958b070bb21ae40c7818d077e0f4413d939b000e1a640e987510dde172c1e687f10ada1e1433a874100321fc41e88855267e2852095c6b9000e1bbc3a883bf07a209ec34c93d5031e06349cd81d30b960f342ec818b0fd61fbc3f3856d104a51b40168a15066204ac3a0817b0fa21f4c0b74a15831a062409886e915e62c0454e8a83142951b635c81d3003252d2a08ca61077e0f4413d93d51e4e1ba419a53d5831e06349cd849b29ae3ef478d8f172707127c7914fbd9f7a128c25c90ea9f7b42fc25690ca94c3001c1e8818d077e063c5308fbd27064f549cd827b19654f5624d94d71e863c6c2508f16a70729849c18f1f097a3c8a9c1d38314c14eee9dd84bb098243129ddcf1f09663c5a9c1c4c30982441a7deca610936019c7de9383098612bc7b193650d9a45829b2c5dd0ba6172c2ec94eb26ca43da9c1cfbd00ce3bdc7978f0726cb1a9433f96472bc13ef6530818d031e4e6c7de8f17096e3c8a7dec18f031a4e6c7a1c4c30976432a6b2c3d1078e063c0c580d727060cda530cf431aca29847de818f031a4e6ca609241a25249248655131a98249227a1c00714c235947a18fbd24824d940c7818d2736432c33e90eb0d8648ec898937b8d4e56f29b2c6ef0d32074c2e983c721d61174361867526da1d043ed8840a48329847de818f031a4e6c8658d6514c23d8c018965499671a5c6594fbd80ce35945308f631f7a40828b0d37b0465440e26783169fc700c47e64fd5a17e3d1480a4fcd8d52503a7a1cd6500ce29847a18f63031a063c8838fbd20424e6c865852d28ed3ef61ac95bf00b6015c894904f14d63e427a2c05d2ba93d0e0c58537062d35965308f229ac701a44df48a1810e22826acc06329752c1e420874094c3019c0c6818f14c2576c77b8f1727363c1caf09391160d32ce28694a694c329840334c7998f21b14360906298f34584364905a96270174246412b831a0624026812a94c319f40c6818914c21b54a66898513164d7c9c8837301063bdc77f803d059211c42ce8f070a963ccc0268b0b865604c2530ca61160f261436b4a618d561aa40c6818f26be4e4449586d713160dcc0418ef71e363c2c77f82c903aa3c1c026845d005927ce3779400824f43fc88187e521f5019e0038f55024e420483e806720d63c3c01884c3010622441b9935f2722262c4f9845b08ba41c483a86a9279127ce4f990710cfa167418e93c914f6423481e86a30d4a424434a877b03aa533c84449f3831a063c9cd8a61201a00b433f81d50daa1aac81e423183a60754118498d88b611742684067875241f40939081000e06340c5806702ce059419c835d06c240f44c68b07151e081c02d8f0e931b17642e9859508ba42443558579031a063c0c58b0b005a074c806867f040e263403088d91f0a523c1014067a0fa06340c7806713e6116c589802d03aa40f24f9c18d0b9617640c7907118f23eac2b7855513e627bc0164c79831a06242e585d9025654640944b13824e07ec0c6818f273608ca585c49b096e12f4551d07120f224b634b892c80cf))))) (q (q (q (ReplayFast.packedGroup 6 0x72c0658f691de205fc0c4818f1e5612d402b807d09122244449825526be4e4445f80c32b2e11c40f2804709d6138c1f18fc50a9e0c1c08080ff10fa022407482c1055e09ac0d488dd038618b448b44898d16010c1acd3fb27a50a860658f6906b204ac0658f690a4617741e8818d077e06242e5818f058209f41508f2b0fc201bc6a680c3005a145c0ea9057026e016c0959029006a062c18b807d098e0dcc89e898b09113536095902901963da4795804b008e434c7e284b50d16020c448935f0a4244923f0c12b2052032c7b4852307a20efc160827d1e560a840c6818f031643cc25483170fc2415c0ea806d005a012c02390d3099e3f1434581df044a42b23f0c0cb1ed2148c1e8812b077e0b0413e8f2b0952062c18b9029006a17740c485cb031e01a435b945d00fa0044447837301861d249eb898b0a2e539c244913c854306242e5818f0032589c061412b81963da40c6818f03a6012409590572aa20a849cd802d21a6117487980690d6e1f84795803728b91f860658f69031e01240c485230b9617740c682a12736145c0618273210a074c016812b20ae0f441e38f99056a3532150d5510256415c15090f31e564f8ca03435981b24212150c0552aa204ac82b80cb1ed2012429185dd0312172c0c7806f00e63cac7cc8ff90542434c28b8037018609cc842828d29ca01f489e888f0e92081410086b50682455c3f790ac854301cc0378f2b00aa3e647fc95510256415c0658f6900920a8489e86ab292642b41139085051a266446988d711ee0dcc163807d04aa00cca2083211f890a867fc8f9920ae0f441e383cd098e08a41159085056a42b41b5828d0682363a095cf2b025606340c784a9096a43cc8698075273504ae095805500ea3cac879821f227a1aa4a09412b81963da402481d30a4606340c7939b005a1174577821f099d032e04c80cb1f32554409582a120ad04ae0958f2b01963e64291809906b244f43f08229000d1f8602d81fb00de01ac1158ef686b33cac018805b00fa22449af812b01963e6429185dd0b96026428e818d031e1b34a3b90d327364e4c03784d282573cac01880cb1de205fc814812b227a130433f94cf20ae016cae0807d06b21f82a67c0cb1f320264150c06d000e0a84a67412b81963e6404c812b20ae088c0368066825740a409590d329d2554609b8f2aa9d33cac02d803101963e640c5807d111e1d249eb831729cf062c26390f3224a1adca4b9547091a081419c8ff90af20a1c48a412b9e5600c425a812b29d2421449a82231132098c82b46538966539a09bc4bf2249032e06280990a46038a064c2990d62032a007c1cd113e1d2410282010192194c09b800eaa3301bcb3154d98022035aa67c18f031601b406b54c3a776594c86254bba0f244449e2904aa91f17d41f6881aa8db42042579074a82328dc56881bd16454f5625495789def415c7fc90f3215a443435b84a92925233ea0886e500ce4f5477d806d1e1601ac781941128da08ac78983411dee3c3c4678f2b04c20efc1e88281079a0f1c1b58d42a8db019c9ea8efb00da50444678f2b1dee01bc78d8f0b00d63c0c783822f03c6230c3a49497069a1fbc79b4d97a47604ca467d41100ce4f5477d806f1e3601b478586b700d63c0c77b8f0f00aa174c1e383cd0bb251b412e8f0704563c4c1b58341119e1d3479185970afa38c2467cf0b1e1e0f441e38f2f056e0a3c4678d9708761d8479e546da822019c9ea8efb00da3c2c787805511e63cbc35c86ef01a61e42479c28f11e64f12a08c0eb00ce4f5477d806d1e163c3c77b948f051e3cbc1438f2700d63c0c0378f1b07a20efc0c5946d05023cac13094bb28220c5aa5dc189031614dc29a8cb9186e06ec6c0546d9e3651b4377875112ea1d143608f36a91f3bec0368f0b1e4e01bc78d86b700d63c0c02a820511ae24f4a3694171e4551b678d941189563c8a9f7d3930a1a0a029eac0c501c14e3e3e88594a70715f42b3538188762b32984c7d906dd486e2ee85d30b9617647ae825d29d53d6e803828d1ef9362680393332049359642a88249a9b0a345424b07877e172c583822e9a6f01f4448935f1a6d019e03380ea9a6f29d49ed4d1f843e411a657c03100f929d6324940e94c31e64412412b896a04aa529c7990f091e263c490cb096a441a3c4c4b9097e43122bac07d27fa4f120f0c05b246a4f12095c2c926b253a2033ca6100ce04ac0f08f6522823c9c01885750f1232bc829805b278a234446b939106e601f424d8d651f2a29d4529804f009a433c1649024995f11740c6818f03aa1b2c016804f009a433c81282c911960dcc53a8f951aca126c0414a75a4364c223c4c57514c20784793812b0f1235940704a0f8972447a3c4cfc10b961764262856f00ce3d9424d84c5219e447c2aa8789204a06240418891112a4d7c9c4846d141e027429b8c98941f063c0c6845d03a600b488f849b2282019c50796631f2a0a440f58d22941f0f441e382b70d964e3c9b64789806255422baca6103c23c9c0338f6502560f440c683c7031e43bc02e8575050e0adc0ea878908b64e6c0169025009e09747e0911f095a50ccaeb88928f13450487786af1e4e00c486784a3281d15d653081e11e4e04ac8a080671eca063c0c5911f095a228406b8f9483df3d4482d904711423e020f0c1e101c1) (ReplayFast.packedGroup 6 0x153c003862d113e32cc03580550d56363c0188f551eba3d2c7cc8f6d1ac6524c33d8f570fd23dba6c7c6ab00ce015403e888f0e92532c6c7828f281e41d26c7c6ab281e43da659c06700aa42047b29053228200c42ba454f8c5a001c2a7889f9966363c79590ee8a9f084c44f80070dde019c035806d0c5a01542a78f9b1eba411c7f5803100fa223c3a494cb28b20a1c04490fe9f37019c02a862d042601b403580070dde227c2a78fe31f32034c044454fa1de3d948298ff500621adc4ba807d2292223c2a780889f333d947a58f511ee612bc4ba489f800e1d44075481580621304aec42138c5a001c109889f21de3e2c7ae8f2b10293da67a18ef102653d0e2e983c7079a17643c2881f10813cae26090e7093612ec15090be913f019c02a889f0d5212bca0948a18cfa4f6a44fc06700aa42047b28f950062363c03e888f0e92227c7fa807120a61adc4bf489f800e42047ca8f6500ce363c45091410dde0154018807d111e4f5c10986990c5a008409a896f00ee45243629401113e0a1c3e4874a9de31bbc41b874f0e85227e6c78055006201f4447889f29b5084e316806700aa001c7a68cb300fa22449c882131de13bde10582b49de343bc83a921b12d64062109cf4d000e18b46598fcd00ce08cc109807100aa3d34003862d196601f444793d711224e4400f9081204a3d947ca8ff50592146c450896f219e1a248a0914912ef25dc8a24cb3a80651b46c790ef1eba130425d90e7217e32cc9b24d8f895e12b488f4d4d9efa11bc816462d80ce01d43168232961713144964a67a10212ec83848bf8d624f1410282991f0918b61e3806700de0f4403a82b500aa001c316893b134622fc8449071207a3e148408f550976560a45fc8bf14ce3e6c7ca8f812a0a3e1a533c083111e0dcc3a4898b141e2664ad19140941f414c82d92492085268e26282a092771bbc36187510e8922fe003849b05423d0c3f0ca0f219d18b603384eb80de0392152cf8f1fde3d8482580830062021c14684ea854314349c941ef8dde1d34a5a41c383de40f209bc69708b6408426181d50bba06342e985cb0bb2063c02781a9005a53ac03886a91fb615f4a0b893b27124e645c084830a1a134a096c6c5294103fe1df85cb0e4a1c8c34a8824819706340c7866d0cde00b2044c6c10e89001e79580ff21a6032c24d812d11224d7c44793d7000e43cc892808909a104b600390f300ba03fc86981c32052010c15280ca81135264a598136800f03fc86981c32052010c065849b000e01fc1508fc5038640a4044910d0196132489e912501fe434c345804309360624448837326be4e444c5949908e2079453d91510a960c048ab812d09321fa40bd400785423f1422e8089221a015402d805720ae3e640d4804701ba001a150c1c32052032c89280ff21a61a2c021849b0a5a55320e1c0ff21a6032c24d8089221a070c0268f2b1f8a0a8487984c9224a44f4296892a85430a8489242a5893601f2150c1c31e56017401780cb093601ec0e180cb090a03fc26890d3009a3f142aa8f2b00ba00bc24d889126be071c1529150838703fc86980cb0936022488681c3227a1324795912521e600dc02e8229043e01fc8429057111e0a843a48a66854b1f9c440809e83873cac07f90d30cfa074c065849b031a06240c78037038643cc22e802d224a01541528fc500fe22449af84712932152c58591508387032c07f86a90386434a2a7c2870a9d070e24d91fc81ff032c24d8089221a0f440c683bf0312063c26584c5227a43cc8928f2b0d5203fc7b4850f0096030c06d80df1f32421413e939b0106223c3a493d72666505c82b80711ff103fe044910d01963cac89281c301fe40a40c7818d273600c426290f300ba132c89e86a90936062c03f888f0e924f5c58994170af23fe403580711f32415c9999497210a0ce4113817d02d1070e07f902900a2022488680cb1e5600c426290f300ba4494265913d093606340c4807f06e6262c4cd91510ad62c2a07fc089221a032c7958031099644f433f84c5246643ca065c0cb066a070c7cc806f01fd070e19a80cb03863fe403980fe8387070c86980cb00220224886862d1e5600d401890291ed21a7c4d1462d8c5a070c86980cb0022022488687e1277e268c06f869f04651f8606580551e5601e444788a9034e18b409a80c500ee415c19a8f6901c2021c0078299229e1b0ca2b8579028e0d04856822d224a130c89e462d866a032c03a80ffa1e603fc795454f8e920812275c00f111d0a8602a86b727063fe40358f9928b625fa0e1c18b062e3cac25c912482570a341a0825927fa0802065c0cb227a062c795831709864492065c089221a4e348798f2b0196088c114905720521adc01a940f01ff12b489240cb81124434795938d21e6062c03393bf21a6128c18b408981963da4044804b08b60a847cc812b20523bc40bf8f2b006a015c27581a920ae03fc856955100fa2244447829727221d2489e9595291a04de8a887e722ad03fe79581370112116c0658f69009613ac0d490571e56070c1508f9900ae04ac81480351de205fc03e829701fd13ae79590f30952070c0959029006a503c35486b7227a088c82b41c38542148c07441a9831a063c0ea8075005903fe116913c811304ac81490d30d16010c22985230b96177428b82a11f32)) (q (ReplayFast.packedGroup 6 0x3e1a09bc0ff00224e3407f801100ce012409b84cf009600bc36c82250fc2020c448889526be4e44488854f2136564c808454f8022019c02580470092153c2ec85cb0ade00bc49590150aaa071c81887f1077e174c1e385cb089218fc81b843b0c623972495c30b0fb6565486c87f12922438a3f0d0cb2042429c0efc68b03bd1f6e345956a8db303fc0088067026e133c19a80470db208947d646d98022019c02480471f46012c7d9868b005e03fc00380831122224c9af939111ee565c9e984e104aa53140088067008e3f241e883c70db20aec7bd82910dce36e236cc18f0316035c143948a8a9f43147dc80812146555c88344cf826e00440338049008e012c01790431f4e401c345808311224d7caa6904e842700440338049031a174c2ec818b274208bc1d487ef072605942cc4137802248bc07fc007042603fc24d891d14ce04dc25784c109764eec79590bf099e00440249160899f11740038189031e06a4061904301b6095413c86ab1f0e40544bf8035263e25aa09bc0ff0426001c24d891d0fc103fe10980ff210204dc86780370db2414c49590ef099e1adc02d807d0a9e1f6c44744cf81fe1b64829805b0426420409b90cf006e001c267807d204a224434c827903f24d7c11b832106463f040e39144925703fc36c905300b6084c8408137219e00dc0038189031e24ac008806f099e3e5403e90251122223c13c935f0e92030ca3e897789c253d2495c45d01fe084c0c6818f125640940e98049005924ae6c486d981fe084c8408137219e1b6422e81a9008e01247e090250d16020c88f889126be148236cc137000e06240c7818b21de1b6481282790092030c28891028db3017409b90cf099e011c7e0868b00ba00dc03e889126be553488f44cf826e433c14bc68b006e06240c7817f80fa1224448825526be56e40614137800e06340c4818f08b6012c28a891d0186095413c9025006a04dc82981d5035200b4877805500da01c403e8f951fea2244447939127ae4f4c237896f0d1245048a48c7912ed04de01a805b00fa224444793910e924f4c324897f040a3e5414380db2a32134a07fc213000e06240c7813708ba1b6407f802f006e00d401981a91e56133c061893b1ea103fe36c81370426001c07f817f052e3df40bf80071e5611740d48a6b0096011c0248f87218a3ecc80a805700fa224415493911ede436214bc213026e03fc22e82970352012c0248a8e852f084c09b86d901fe05fc003818d031e0a5c9cd893b0102444483c904b0cfe3d5a14bd0431256016c14b807c92771a5cad94297a0e25994507417f800e3cac04c817f0312063c008805500ea01bc061899904f22c2c80a807d1dda410c14b8f8681ff1b6409b8213000e0f440c483c7031e118c07f8d8f0022015403782b51332144449d80c304aa09e403e8489201a3d6c5074999a0f226648254d8f81fe1b6409b8213000e363c7becf8f2096016c7be4f8f87a20f1c49d80db05693df67cc86ab1efa51744cccf8f28b626627bec00707a20f1c7be4f99800e0f441e3903d20f2016c3558f7d9276517415a4d8f81fe19f423186d9026e11741098d8f207a41e402d8f7d009208ca7bec0070a2206340c4818f005a030c0e98255091240326c7c92b2cca363c02b807d141f223c1b987491316532c5074d8f9f02363c7abc05b137d24ae0628d8f01b61a94825805b298503fe109813708ba06a402480470d9601d433e86d9000e53044958fa31f7249242888fc90dde29ac3a88f7b00ae29ec2448fd104aa48ec07f492b826e11740d482130092530403a86d9000e020c448935f27223f540e3892b1eae29ac0748007204244b47b7c96b0d2a0954a534f5788c649026c7c5dd0ba6172c2ec939501b64442547d0150cfe435c35295bc8db31b64109804b0a46062c26a83168db31b6409b845d0426001c0c6818f03522a3c27085151eae3dbc03e8891111e4d7c3a48f7d279a405482181d3133200b40378d8e9edf06340c7805500b600b40e990069eaf04dc22e81a91b13076c1194a8f826e11740d48213000e06240c780c304f208ca36cc13708ba084c0038189031e00bc01b8035006632cc0d484cf0a2a030c12a8279200e1b649fb8d8f050e5462267d0151f661a6413c81f9064208da09bc213000e062c5478f6f005e00dc01a8033113e04dc29184cf0312063c06182791f36405209bc0070312063c7958f57018609e480a8fa30d2e120c2b59021026e40c46c493f313353dbe7cc8f6f1f9a3f127eac4e111423caa7e2c0070312063c873851101b6030c7c5825504f2015c80c807d118a25aa7cccf990a46001c7cdc4d312393e66291818b22053dbe024804700963dbc44880829edf3f549af8fcd1f6a24ac8754a8f800e06240c7907500ba32cc03e889106e64d7c9c8898b1ede3df40618a8f28893df627085110a2a41e49e690709edf001c12a827912d64032659c189031e32ca7b2c25501853d5e7958189031e363c06180db1ea309e40404f2b8a221454862489f8bba06242e985cb0bb2063ca75889f217d363e0c4818f1f0e227c7be4cb3805e00dc01a9071201a227e28a862d84f2030a2a7c05b002200bca2e44cf862e14542674213800e019c02a862d042601b4035854f113e32cc6c78f51208e3f7c01886a900fa223c9eb9417209d363e033821300da) (q (ReplayFast.packedGroup 6 0x224c9af88f728ba546432482870c824f6c27080c304aa0b142189410826f04dc821473183a606242e985cb0316016c825904f0d5f1904325c633066b27dc50e8a41045e06e41d18ada854b117405f81a9054a016c02b8f80854b0f1c22e80bf03520f4415a817f031e0634316802d03a6032c0f380ff000e492c35e8791054904de0c4818f200e0cd409b84888c5b079c07f80072496117405f81a902fe0f440c483c7031e0154039806f056a13acb3282a504f208ac06184e10c5a00dc03e8891111e4d7c3a4899727b61924102905b0c961cc2316cfe72086435c84d86b1292513ae35e94b0854b13ac15290c5297614ae01b945a89d706240c7902d21ae00d4244807d04aa2244061935f2b310a960c4818f054a095406184e1066a4f14ab888d2866b401c8218035295a565a152c8f3200e122482141e780ce13ac05f817f0386019c15281e700aa007c010800701fe1a347ae803100fa223c3a480e500da411c9e290f70dde1d3435c87e0854b015401090e7035201cc03782a483cf138403384eb00ce01540e18f5d006201f4ab88892838702fc07f8007066a00c4267862d03ce3d347b080831126252c0e195df09c214aa0e1c0ff0c5a0cd40188f6300ba020c44793d7290e3dcc35d889527121d2400380bf099e3d84033817f0a9616ac2d7857d0c623d2c7ba806b00e21d8491d81c28c5b001c07f80bf066a133c01a80370d1a18b404090150a2a4084241854b0d5d1f863a0871f0fb619d2357c6330106542c44a462d800e03fc05f8335099e12140c4818f031609e406185151331133e01a80370312063c36c81e7202a1444316433580ba02fc07f80070312063c26787e1066a1b6428880db0186095413c807d111e4f5c6a684891f0e11bc86b43358fc2133c02e80bf01fe0cd410f881f00fa223c9eb8d4d00ba01f4448935f000e06240c7940f14ce1abc12a80c309c21454acb90d6903f0754242818d031e01b4016845b099a2bba3f0c4cf000e03fc34686ef0e9a1f8438f872109c2145412a8279103e017469b90148fc303fc35c80070e9a1bbc267805d090a1a341e883c70a9e01f4448888f11264e443a488f70e8a0a1c9be87e1056a500441bc6e915dd207e02e807d11224e4453a93d28fc30a1c00380bf02fe036c15887e104aa09e41629007087e4f4c8338689103e417a3f0c18b062e06240c780c30a2a1332338c0212811153e35c874d0dde19c4339854e8fb71bbc1df85cb1e8620dc09944cf80ce001c07f84cf03de01ac036801f0d1a1ae401086ef0cea1d3402e807d111e4f5c3a487450e820a1c9be8fdf12de1f2483141ef8d721bbc3a683d1078e4f44033801f0d1a1ae401086ef0cea1d341e685d903de1e143cc821f28061c820f7c01f0d1a1ae401081ee899f017403e888f27ae1d240bf80ff099e070ca0786490d5e3db428d821f1a99133e033806d0669070e24281c32cca4df219ad49f099d05fe003817f0669077e9ed935927a505fe3ed8007017e05fc83a81df01fe1a3483e84cd08b61f840338f55003e00c4abc8a8321124244377874d0d7252d23f0c007017e05fc83a81df00ba03fc0c4818f19661454061825504f2403403e8a83112242449c893d30d121f9c84647db800e02fc0bf907503be03fc36c907120fa00dc83a805d14190cd605f817f20ea077c19a46d9899624b20efc49b094612a4551417f817e001c0bf907d097e12e483c8b0b20e105fe0bf806f1f0a0f1c22e80bf03520f4415a903d00b603fc35e80070db23d54ac181de8db305fc1e3845d017e06a41e8806f056a40f402d80ff0d7a001c659807f111e1d2445f81dfa96242220bfc45d017e06a481e805b01fe001c0c68189031e019c0168cb32496074c838900d0d16077c0bf413789c23d9205fc01100ce012c05f9071026e077e25c907c826f00440338047017e3eac024900d009641c407f8137044a41acaab907c826f02fc0088067009641c4024900d0d16011c7d5802f207a016c03e889126be148483e40bf8022019c0248047009600bc07f8137017e1b643f08a0f044a077c02e8a6b151e2d7403f87db111e4f5c6a64b5da1ae55d47c34a8f8022019c023802f08e63f22535c47321611f6e9fd87da83bf42fc7da901903be427a533c891111e4e449eb848b0c921abc9e9902c941f0044033804b026e1f840c580db1333133418b497f837e06f45ae492b83762d923f0c01100ce012c7de46d981fe02fc35f801100ce0064003868d0dde1d3436c9400817f02fc09b801100ce005c00c800701fe1a343f0801100ce012c8219047094600bc267c47320b502fe0088067009604dc7de81fb0092001c07f868d099e1bbc3a68b07017d1f86377874d0d7219d436cc0bf0dde005c00c854f877e172c3a08d971e85133e017805b00fa223c3a493d7278a501c87b41378022019c07f813703f6084c02d86bd0092011c025802f002e004400c80070d1a1e24267854f1f4601f42448891111e09549af87492b2e4f1427094c51f91153e025878900b60124017800700fa2244447935f0e924f142a7852127b6408489484e109120954a62454f8092001c324868b040a40b4143801700321a341df85cb0dde1d3433a87431ed202fe38f80bf0e41133e3c4805b000e3ecc80a943303c20aa444790d721b21d2437786750ef6437435a897f28ba) (ReplayFast.packedGroup 6 0x18949e188410e6e526a0dbc42d036d133e024827903f1132628285130bbd0f3634a89f2878f00dcb2b43ad8dda1cba19ac3ad07562462163c5570622041a152c05b29950a5e33e952529310a469af939126ed084e027952e83df1b0c3a041e785a64de20efc31103c9070e034942e835300449c2418f8a1a1c920bfd4c9040904de3a087d125f104b61a082068197143438f40c980d6035a001c137000603a202ac255058d000e09b8003119e001c1e883c700aa032c15a82bb0ea204b4793817f1e3611740d4893b29ae032478b417f800604b47938137078e032cb1980551e46233c0c58485095605fc0258af282ff06340c7818b005a263418b412d800e04dc1e883c701960aec3a886ef056a015400188cf0a223c8c1ea85dd031a174c2ec868d043e4efc9c694c50e3e3c1c78b8f1b04aa010c24f95450a96154c2aa8f331dfe1e9c05040cb80aa04dc0018007019604b43b186bf043e52841128f13119e4efc78b8f0703aa3bec7918f0f031a063c7978291151a05fc78d849f150a555c01680471dfd05fe78993bf1e2e3c8c1df85cb079a176422e81a9008e1fc477f856f065a3ccc2aa8a9c825b032c0ea8055000604dc77d8f231e1e233c0038f27025a3cbc14886a502fe3c6c22e81a91276011c78b94cd1dfd05fe0c6818f090a12ac5428da9005a012c268412d8196001c3628a148197015400181371df63c8c78780071e160a3403080cb1e364df446b893d025a3c9c25589ab290e3cbc79b8751248d04b600180071e46015409b8efb1e1601840658f1b119e1d8c9df8f17093e26aca908f2e81973c2c46785111e1e24ec7c78f171e5e04b40658f26825b19f425b89be819711740c6818f0d1a1d8c10980cb005a1c7c0e98b0680ab000c46780070a2204dc7918f0f07a206241e3818f0042004402a80c304aa09e4783812d0936247478b849f096e02fc78d8f27118606a43a48f0b056a4f142758f2e825b000c46780070022063c2888189018609e4010818b062e14dc0968f1b03521324119412d826e0f441e38ef7000e000c78781371df604b402a8f2302fe01c478589ab26fa3cbc46b86ef127a0224a438f3682ff121479185d30bb2062c78185970afa069c660412d850e0a441468f2f025a3c2a09bc003119e036c001813700de3c6c791806b1e0615f40368f0b0d6e174c2ec859700aa3c3c00385cb1e3e12945c4954712ea3cbc49f893d1e6e23644c586c126fa25b41438f131de21fa431f8f3d1e6618c44cd8e850dd23c9a09bc0031e46233c2e985cb0316036c78f86410c6604dc78b84b1062e133426a845d02fe06a410f8225008e3c1c78995571dfd05fe22e818b1e463c5c25883170c6606340c4818f0dce070c0168a1d148206e40bf89f683873c5c79188cf0b9617640238eff0ade155476a417f83a62b6c1d1822e826f06340c4818f0316116c025939b005a075419a40ff8d1603fa093c0b90e3d03fe02181de81cb01a44d540c98006233c06d8efb0cfa001c2888f0f09360f441e3802f008e01240588eff1e0e03247998695294e3cbc15d82911b7103260e383112aa902fe021868b27a5000e00380ff017e049c0018fbd0db235a2001c00300ce01bc072845d017e06a400380ff024e1b6406490430972413a064c0ff02fe049c22e80bf0352000c033807300de001c1e383d1056a13ac36c84cf0d7a126c06480550ba6176409b87ef0b32515a09bc1c3097204da0e1cff10256429a064cf8709723e42001c127093603fc00180551199000e093849b000e247407f80032b1a1e22001c00708ba02fc0d480ff07a20f1c15a84eb08ba02fc0d481270936001c48e81c3000600dc8218f870192435a0e1c1270936001c48e8789024e126c003891d08ba02fc0d4817f0312063c28880c304aa070c25c904f11e644a20e1d043026f078486b412781fe062c093813709920c5a09bc00701fe02fc09384cf0db21d8c0e1817f0d1a42fc09b80670042007c02a807d1122223c9af874903ce01b482393c521ee1bbc35c87410cea1d143ed82870e3e25dc10241e78ba6070c2e585dd0bb2001c07f80bf024e1b6485f81371eba05fc267806700aa01f44489391059253ac447874903de43dc45f8d1e826f001c0c4818f0a22036c0618f8b04f2015c14b9018824f070c0bf80bf01fe06341df818f0316079c09b812703aa087c80c8035054a43dc2a790bf052e015402b802d1f16035c11295e9213e0c5c21c86e715c1153e0ea8007031a06240c7845b0a2a00b4061805500da095403e8f8b11260a44aeb42a5826e070c00380ff03ce049c35f81d50d1a1bbc3a682a5217e116c28a86750a9e1c7a152c18b08c62662093c17f038604dc0f380bf000e03fc34683bf03120f1c0c7904700b60a940e981db04f2227c11580c3006e427c270807d1122223c9af874927b64f14a46868721ee43fc87d81270dde1d3435c877b0fca10ec33a844915c10a9609b81c3208e016c0bf81e7017e001c07f868d203200d403e888f0e924f1487b86ef0e9a1ae414b90bf0a2a1c7c22d854f0cea439c05f800701fe1a340c485d30316145424187290c9643aa09bc1e702fe02fc07f8007031a06242e985cb031e062c22e81a9249618b401681d3054a1cc409b90c50d5e432a09bc45d0352063c0c6802d03a604dc0c485d30b96062c01b807d1122)))) (q (q (ReplayFast.packedGroup 6 0x5622858c6950e4542b69b8817ca0c718043cf882484df09bc83150a785e241aa4ccc6031331428e34e87b4a13f1a640fc509b80e24de27c8c7e103f21a6428b436586ca0f5a225c3f30842112a17dc02305f6494a7adc42d0312203420093411f2123b605d8115033516d62168f5b057a05aa1b2c3650b6909be32583f31f1610b431281b306c23dcca8893c3031220342da83d7012209bc0cd82bd27391c6e38d87a38f46208a3c1c69303f201340be45b581ee15363c182fe853f0bc41f28181047a103c14f854d11d623b42da88b111be24240ca826706160d4a846c3e5211942461d4817aa11b17bc96850898302060c61150858d2a1ed205ec607022a02f2840d31d0ef541f61f08379119e36a699893dc860b188c6d4430383020c0c182819487eb0fd4821431387b60c4a417c04d04f502f605e819c8b7b26f440485bd105d41e61f0881aa0eb1f2c2a28594a0e346648cd84ab232d1c1e3e587d50e0d1e063638780a0d708f41f18878a0c70fcca91481d87ce207282fc6270bbd416e6d69631025d415e46f8879061209a2757c5b7103524be9a4892e88970e942254d819dce3abc6c0451387fe144a530c3ff14c1414e1ff83d6a09f0e44324504b87521b9411b483592ce1f1216dc413106a0d520a3c39307e20b6ca0f4143828e00240a1504783d608e25a5c78b12f91f663ec880095b72b6c5a550438c0247e281ec41f268540c61c9836ca0531814814502d8f4a1ff2814c719204b1e8c41050218c0a114441287090e3254e280cc6bd0ce9405629e855ca0231e94410430586160c14a9b826686070f8c181471d85d21c72183c30704cd40363748236a00f218442042ab90ba3d6a048c2ab01210c0e45788b50282238c1da830304cd3fe60ed82389feb104c3e094210ef53fc617d83d69fdf1e6ca0d4feb8a7e51327f3c7a90ce93f8e230845b0ad9209e1fd88269fbf173c0da4fdb87f63e542254b078e7a2c1a7eac3ef2bd134de33386c11a6e00b2757c6ff1d5d3f4634a87209f9b01c415c4adb95b6212c5a74fc983ae075415b4fc5a88e09b27e0c6990e413ee640893f89f6b198c390415f82be056c0164cc1901e33026b2c3fb0f4e35927cacf95103d024604895ca9f2318240c495891f221bbc9e14fb38f4e215440f4af3884e5712441c6151d7907fe17a8af283fb07fc0fe8882905f103c4de8905105e05027d6c6bf26f13eae37188029f4f17fc28b4fa38dca1dda7cdc181116d3e6639b883e9f2b0c946d64f919016192c9e186250d823cba7c7c6670cda1d027c5c41f08953e1e362874285f315143e5879d05f13e160a9859a9f031b244004f7d894246f27bdc46525993dce0d9806b03693dbe4d78f6d937a1dea7b4c9c10ef53d962a485de86370c6c1eb4f63920a22ba7b0c6e904693d762a496349eb71f4c32541f58e2207d23dfc7bb0f7e4c427abd4050f2901b6312842d00d93d5631293c30c9606cc0da872b0f6e04d4062932c9ea30f8440c4f4d8f4e58522dec5bd10610dc60fd83709e970fec4338f1e9e870f7c1ee8c349def1c54433863e905f3bdc417411f8f5a047c1994f378dc6134a799c6fb04d513ae9e1873309d53cbe99c81329e570f141414f2783f63c8e062829a9e3f1c4c2284f13809615ba084c6e910050416084800502093c3e372876e9e1707646a64f078e764f0a781c14f29c11f7e11e87de9dff0524a9d4efb8a7e377a77bc3b5052a0d42778c8472a0d3bb60ed832c9d0b18949914e5d822204840164da982c206ca4d2d18702f501b64d2806d2a1d365e1e583bd07a2093a6c7c3cb077a0cba6c4c10d005935a60d9933d02d52d2617a8b4885f30be43c24b4984120db25a3cb47169219d26a6c2f700592a762ff8475153a15b23efd59f115d1f763ef87dc9a6f093415f424fa682093c1eb4ceb881233aa68fc6e310ba1dd2675c4071b29330617c83d69967087413e4c798096120a5b2c02302d52d76325808927850c6618c83d6908b18942168844960f1cfc33a47dd8fba19d23c4c6030f112bce21283d69547238cb03412587f2049254ec5d50a2d2a3e08f8572951b0b542df876e853b1cac14e47d788ea15ca3e6c7cd0fae19d2542c92111c92a0e1fc930e94eb07a411c41f587ee0b3c0fa824704f916fe39a87390ce906662ea8198855300fc15442c7807e0b1a14bc4c3052d070e25381c28257016c09545b38b6616fa535c4ad2c9d299e2568a82942b129ca174a0f8d165572506c6a92ae5191e20f86468d5f183c35749bf8cf629ea0efc68903bd26ae1fa95f0933314fcb01498d81a65802278c03309e125de02d95b492df010caa2493b80c251f2122c1cf04891dee209877a8c7f0fec31f492d8086565a48cc06926f9233e2f6926e917f0fd4af541c789725262020c041038d22ae1f5958a913f0ff48bf41258c06049242cc5fb10b1224e1f9819e899f1a6426742138d36084a40fc60919d5125e03a84968fc30144a2047db883e58723c8c61f0c851e2698781a101164dca3bdc61511551d3630e842710811cc605a95e68e5f02dcb04472990ba4f0a38ec86d26c51abe2d093368c97189421688408c930544212836a8c7f1e9c411463187ea107caf8462d836a0c5a2eec2b70576022c8ac45d380da509a2a7c6070341144e38e84508a2310ac39d883e8a0b1f3ca4d44eb885a) (ReplayFast.packedGroup 6 0x9140f283390682230c46388c923021d2444e88a7123204149d8847f0a96013c076917a820b00ec270850d23c609943aa8501050e3cf47a09179020a45ec02794bf287e16440d68914820b155c076c193020900e68c986b722ee476424d822f233a0a84429939323c6152c270850b0a0209840a1918101da45ec2c5931700720c3c2a182450672041c8bc806b02fa05aa083c93b0eaa2274469400d8072098444d88a5020e00340514245a78e525a076cf3d1e8203b4a1f41438afa25b41a088d528a624449c4814306fe06f42d440eda33a03c42c8843901da01ac0d6816f06721244a4b40eda2ee467435b950322f100269df849b043e088c28d85290012013ca5f847f0db2152c27080ed006a565446388cb113a0dcc6988035250647d412e8d8281db0c34344919d22ee478c0f1825d118e2324481899f0f2a195438040098a0e0914004917b22ee00e40ef8293119203b4aa74009806a0024aca4245a3b24b9490a805d055103b620388c9133e229c461868903f61edc0048f3b1e7e46748bd9177086a155c163825d0f2a003407682f30caa46041aa9187120e0a1c12288788013232c1b988c9114e29ac90882c700120aa2294d30523ca12b497841e1a50649940f092ee8a3b147429492e509524bda294c4ad097e4b6228ed1d923a212948e4451ba31a495425692448a0f0c2c186921889e312e401b9269250e04ac91544cba57212e497244c9a40a12e490044c7898e46ec8ec84b123a1131e26384bf09724b02263d2cd096a4bda043c035052501ee03d91d909464b3203dc49f095a46ea007c07b093626543f787e70fd64a9c95086e1001e013c028920b246e46a40ef84ad11964a741b9901f09e24882007c49b235212fc256929f253a56cc585958d203e569c8f992a523fe488492d803100ae021c03c8891111e4e4400781e3051a141a03dc7ef0fd646a43f587ef132a4a84265922100f64a743f392a70dc21ba428d939d28aa259203dc7eb0fde26543f384cb2442131c294943b09c2016437084c9253e56cc585958d23e64a948ff8031010e01ec448889b014609941308507a46e08a493a44c98fd61aec3f387ef0dc2265426584c70a5250ec2918961297e42e485d84c90a0e32bca1f44c9932a1b8426387eb0fce1fbc2658529297e1aeca1d89610aca17fc85c90bb0a3a1324657c58f28ad147637086bb0a3a4be446684d90f9619c24b0c529297e17fc2d7d31728ad14a6953804f00a20ccc0bc920b246e0c445dc451b8a96155ca5f804f2415132e4ca87ef0fd6132c94e84c7203d132e4ca87ef0fce1fac95392a10dc2017428d925b0b5e152c2ab920b009e120ca5f84e109964a7c95086330a5116be3f587ef00ba146c92d85af2a2625822d7c7eb0fde017428d85af24b5146e4ca87ef0fce1fac95386e10dd2088c372821f24ea48dc34480350a3647cc025891d08fe4a9412f80b91ab916be4ca87ef0fd64a84077805d0b5e18cc94f93bf195e47ca9cec57d0b5526563f587ef252e4a843f392a72352071c49a8899006e4e7403e805d00b24a7491086e9203d1e5e35b8796926f13cc01e8995126d4e763f787eb252e4e7495046518f2a1944ab453a1a5324a3425c91a0a73b12e48d45399a32a127c8cb5395a33e127c8d0537da306127c8c253778baa171c2b64d799af21bfc75253658bfe15b29acc5f70ada4d0e2e68642860b107c18253398bee4c5a904d6390e3e204490451518f4e454299bc71326214cc61bc844087eb21ac1fa532d885620fa98fc6bd28ad4c764338512a623219c808491b919e1e3c48d52d1883206aa8fcd1f9097612bc93b4fe787520422535c03514d50fb61ef83ec8e370ffc38d4fc988223f9a441c61111053e2e1f98f8a9dff043c77f41df807e077a323c3f10c8d17761e880030df60efc140405f9f921772007c05f001d4a6e0359434a527104c6c65289881a10242038d9aa4df46bc25991d2a4a750f4196524b87d62062923c1bd13c14906a838c2e87db0fa41f6405383e6014a08fc3a1023d48ee00d801101850bde08682f69a271844309860f1a2548be3658674a437012c23f4c798a2a31e2128c2510df147f68cf84a1234147e693d84a3250145fe94984a3253545864928440a2b344a4896d1af225a474a8abd19b232a12848cb515187f620a28a7c3c307720cba89ec1d3227945263048828a28b0fbca0543ed87da35428a0c4bb257507fe0c581fe9a0f16946835129a2524b0c25192daa27b075c13e512d894246fa894c4af09764ab2892c6fb00050bde2a382f6a23f4e4c23d887f0d360cca888c68f0d260cba886c691297d441e209954906a9320e2f485e50bc6320a881c6050a2d43fe1fc8f0b06620cbc0e98e5ca1f70bac07450f783a652da873c1d321cd43ce23f80170ce943be059802ca1d71984337872685ef0bdcaaf46cf8cb21b3a64dc5e70bd2178c64d4d89808e3622873c1d5045d25fe96a92f3095e472a495c97f125625fc5bf50e38d2e11ea63cc69718f1014e08d8052a1bb13cc6aa431f87be0f741f08c3886330c7c18c4e4b8bce17947254d4d87f206249a08d4d07ad153e05b854ea1b3101c1a850d78bce17942f18ea6a1a7183c2c24b6580362d92867c603113d432e00e801102613f9e30b813b03551e6e3cd8fe6a023180480850c58772210285fc81f2512)) (q (ReplayFast.packedGroup 6 0x22448908507a6be071a263c4c709b34344264c4b92241131e26184bb219904ae1aa8229079e0f241b584c7048a10d431b812b09923ca4786953f1e31132609584d9099104ae407880d1fee40047f68fe9035a1f8c2bc848d28ea04aa26cc34109b225b4a3d90f089b3203c40688d511ae514c1b9946b00fe15e401b87e321bd132682a9049078e4112263c35504521a8c26390551e1a3f8482484af09b2132444744d9895e020a264d3d7282e4142263c3550452131c360914b1e72400488084af275e51ea263c63706aa08a41e783c906d6131c1a08f051fee3fb4257942d0991131e2e885d70b2e1a8ca448749130608a426384d88a0319e436844d9a1e243e49d38f1d0997130c87644c78d4652243a4898311ae0dcc46a89110cb208a426484c705be132c26c84f19e5212ac24844d9895e0df40bf83010fc1132e36b8f2906fa01fc180802f03f113267828ff71ffa12bc9d344c7898e126c9ff44c79c3238c42be8491a24212bc7924355846e1b741aa446ba1ca128c7a0435583a60f3c1e4836b046e1a4c1aa8811101e091433a845d086a1ba42e885d708ba167c1e783c906d6203455b8af516061f0485b90650682400221ac4351e4a43b425190cc886b10d478c84ad218510d624f84b91e390d56408880f0ba2203435d87e32c7619d2179c2f3219a12cc88442f3896e12f486342c792562dba154c57f20a10a3636385930fc50966361874a8083204440781d3048a19d4868869d0082451a122c811101e074c22d869f0ce90786340855309da11aa0d6c6a90d5641220d4c1a91f1a3e0c6b18f9c83534f5c3a4933320ba11bc824417fa1e243442518f28828b19f433d90da82874d0c2b8406380c651ca09bc84d24e504ae33e84a12889041e1f9819a820b1ae4362823281db12742768683091600049ed407b8d5605fa01cc1b3062d00361fd85fb284900262109006800b1fac00480a3098e01ec002800f0fce00e4006822324d212e48c940a380f6132c8e4400d8fd61f9c0078009000a01ec26380392b1a028c09b91e5233a4634021800c814700dc25c84c9260a49a412c821f112249549c8959480734b4c93091bb2572087cac6923f240200d412c88c52b2900163f587e7001e002424d80a325a60014114807b237648fc95c8035203e03b4149400580724b0424d927d020a4804030828d00f646ec95c901f244a0d040958201000a2354a2981450af24be2082d58d00f64ae2076c3412449028e3f587e7001e002401c80a3093612e424f80ed203e4722076c7eb0fce003c00480390146127c25c810501da08a4263918123924674ac6834100ca45e4146820111aa24441bf8439233904163f587e7001e002401c80a309724792076c7eb0fce003c00480390146154c25c80ed061a041c8c040ed8fd64632051c1fb09364b3498292f700f647649728037203e563491584c9068213c4149822924a900e629184c680131fac004803901da028c93440ed81da041428e4137843e464a082c4bf2b4e464a076d2670147569c28e403980121fac28e80090fd600e488d9137097e3cf201cc7eb0fce002401c81370146126c80f8105001e1b8435d814324aa074c42993930a96041c18780ed2429050e3f587e7001200e409b80a30936407c082800f0dc21aec0a184bf0102074c42993930a96041c187921301db515c22d80ec828700e43f587e7001204dc051849b203e041422d800f0dc21aec8c681d310a64e4c2a58107061e45eca2b80ed8f96163c0768674820f0d041be890d020e1d243274137a60a4bec25f91e48147003c3f580090936407c08283410dc20c3434480a3297e152c1be8107921e2434a0c87490ca10416914922b097e4602076c4d9287d028e0178292807300243f5913b223a12fc7a0400988b61b9424d86e10d761fac9df80092b1a028c01c83c90782203c1e988111f4204dc33a90f322ca074c0ea850d050640e483482bf22ba099414c8a508073028c004958d0936407c00787e70fd600e48b590031f3e569c8338f3d068200c40958293212a08a481b40398936002401c800909361aec0d440a380124efc3f580a32b4e47b2051d3bf0fd6003c24d8009203e479c7ba87e723f63de41a08039005e014414991ea807300e437087e70d7652fc23f850b0a0250fc2d740398b1e4be2006c30d2b2a2324488956280131fac3f386e1001e00249df8039020a016c0a18031246a00e43f593bf02861f9c370800f0dca0024082805b0146003419c87d3292e522410086b1050e1d1c97740a38062041402d85290936214c28d808586c65652006c0390fd64efc0a180310fce1b8400786e500120414076850d0a02138402d85290d7611e400680791122225444d93911222565428d8229020e558c18081f904aa17743aa80a3010a0784256891912da44ec9159205050e50fc03581ad01ad078602d910503c250fc41d934b0fc61d1c2c88287244e0d04100400d8a961fac3f38529001e0914018805b055212b400692ec855300c4981800d80f20c3c01888912722565428d800d0452041a122d215095a48420a1d1f7095a47d2083d287095a4a0a076c529093611fc9c9802f0a365654465837301d9041693484ad24c903b6017805b00f100e63f587e70a521b840078009277e126c3f791d922ee464c8e480390452146c18686890076) (q (ReplayFast.packedGroup 6 0x1b741228f1908c606b4408880f0cea04b479c84351e220f041e487eb0dd211249c08f40825b3c447868811079220341e787b706860db413b8ab7068a1b9c096427788c610d20d6c811101e117480c408383de04ac3668237010606b47868f1904ee018477e86ab0552037479042a98ca6036477c4277aace3c74355880f101a09dc4c18749291a522479c8339051909de18e8f24835b06b40e1c4af26421b5a0d6c08303de04ac0e981ad208a016c0e1924d098643320e1d0c3101e203486f81c30b261b1c80f86770fc6126ca8641ad83de04ac33e84bb05520d9c13b935f130a1b5406381ad0932419213bc2a9097619f413b83731316031c1aa4277855209dc1aa4367897619f435386d5130a260c9af874929560d5683081c720a10aa625d867d26f61a7425d867d1022176c40783d50ba217240e982a908ba19d43c086a30daa262c1b98354855312ec33e80372092031c4c58373055243b21aad06504ef016c26341c39022176c1ea85d10b92437c861845d0f01020e0f786cd046e020c13b850b038612bc1aa83670062556c131450b838615ac28d43678d9a08dc1b38245101619e433d8f7122a609cc28a86ce86cf07bc3668237010609dc0e18355095e50c21aac4af20a20d540188f5304e62c0483094c113350d56285923304ea19ec5809060838712bc02e81c31f52556ca1941c3895e017424282450d9a0d9c269949d095e00cc1aa8fbf1f762474a518fc71fa619e436081c31f950d9e1b380df06a9146e242869f00a21b3424188530a5e134a285ca2720b10d9e257949e86ab00c40198f4884ef020c7868f2509565452041c69f08b61b3411b81ef1022176c1ea85d1079217241e781d301063c3478e878106da3ce41a182771c4a091435182df0ece1f8479683010a020d9c4c442778ba21a7c0e9845b0b9220442ed83d50f022002041c2450d9a08dc405808304ee412487a805b04ea142c36787690a2a43a440a8f5e84ef020c0f786cd046e1a7c22d88110bb60f542e885c903a61e0413b850b0ece200213bd059013e449c02d84c32499020e0f78083048a174434f81d308b6172440885db07aa1e0433c86a306aa09dc36890511316130c44b4355848a1a8c89984c3298251fa041c35513160dcc04190ec86ab0914351850084ef09dca5542a98986098a0f7cf15055242741aa90a1048a1af485581ef13160dcc85480838986020a0f7c2450d7a42ac35186d7098242944d181ee86ab0aa484e824506aa1b7485543559e2a4104257951485530aa485083552156124e1e38f1486ab3c5415490a1094641040e982290d2641bc1aa86b909250d5683790411022203c33a835509272e2485943558dca20347c7434587a60f24395828f056e1ba454042a99022203c0e9845d055242ac3499018855341040e9812b1e2a016c15490b70d6a12eca57805b0a350aa622e88110bb6203c1ea85d10b92203480f85930d8e1e0424d87e30cee1b8419c8207215504ae1aa822902563c5482090ab1fca016c35582a9216e0d14249909d295e146e4c58373098d124e78a822921560d1402d88110bb60f542e885c903a6116c34f8781214250b42e881d308b6172440885db07aa1a7c3c090a11e2a08a485583450d56146c85a849304ea51fc857451b933642a2249c5d103a6116c2e488110bb60f5434f878121422c047d78033270642a21a2c4bb095e427485086c704890aa60958f152082016c7f28355045242aca2c88d70e920dcc4c182a9068a130c8544345937e42d458094331f5d0aa61aa8229025642ac8208fe528b21d244c186ab04ea07be28090ae82570d54114812b0a3607bc82a8ff700b61ad4a5588d706e60aa4868803700fe126c0bf89a906020d1416e960f03f2451c32c88390aed0d16008804d1f86124c80e42a98452415416e854283df0d54095851b03de0d14285857120b219e415484c320a115c61a2850b0d4e146c02d94ab11ae1d241b989830a0226a41808571098e43522b8c50b0fc209cc7b5837d806201e21a2c6a70a360b7c1a286d70da2130425d84af0c9a19e41be8343295623544b387c5105a150c863876d21c9150e3f0830113510df682690452092268c82c4345930626244c5874912220dcca558fe100b20d141be84c706021f8482241ef82561a9c1aa851b0f6e08a40f782df0a863f8482e80590ebe1d743a9904d20b2130433c86d30ff6262c580837328663ea20f7c50b03de19e42a1905883df1a9c36889830e920aa4a5581ef20b90aa635386d10552016c4d642a993160dcc4c188a91fc20d14154946a83df12bc0f790488a172044405850a8a87016ca4688d706e6020c02d948d11ae0dcc26384c3095e14a20f7c811101a07ba294d0ed219a44ac36182448a3708a47948f0d0a363c1228ec4ab1e49146ea2c8749130623544b383430d561b4432687c70afe3c92285c2751f81141e33e86d0825b1d04798412b86aa08a4095812d1e523c347828f390d5651ec3638749048a260c78c93c91e4904b622e88110bb60f542e885c903a604b482a8fe120ca01643638781048a1a748229061098e41442838890825b04b4363914b200251ec46b83730106130c89944c789765732096c05b08ba204440781d3048a19d433b869d098e142c355805b025a1b547f48fff1fe6141c4c2450b898e43448a3803700fe) (ReplayFast.packedGroup 6 0x2bfc7498af9280219d479882110d921bb470c87bf1e7104ae7928f290d523c4436b898327ae505c78294cd1e0203c4790848508c6134433e83c107921d6c798846f126e3bf477c808b005a113421c8acc81071d9404140ed9e2a3c44408880f07820f242248f4108762b347c08674810720444058fc10e3e09e42708ef9007a2282028c031043e0154794867d00ca1aa45068653130a260c77c935f27ae03b402886991e5901463548811101651cc07680011e5a228413c805080cb00c410f84f100ab00c410f81c3063a4f8c02a82450d4601742454055890a01740e18031043e434401b8055111e4f5c448935f0436087484190ab1022203c1e083c903a6448426881c72966451c8a5869d0fca1b2433a84492702453202ac031043e0d12028c4e10e4d0106407880d0d920da43f140318106010402a8f0d0062411402883c720910146828845d097620442ed83d50ba217240e9805120ca1e0434e90612a62071a028c4bb0cfa00dc407880b0d4e29eca6689851f524d7c19083670b3a152c8519060806301547868083044e01041e983c10d3e00c48248051209a268cad9812a80a3130412286c32b6e4172018c05100aa3c3404180410456121402e803109a624e4826403180aa020c0208227207e3c3482884af090a0914351805108b6074c032803100663d4c7d4850f0426418433d899b13064f5c58994b3282e15e48328fe10d8205c494d81a880cb01540208f0d20a212bc02e824514ce01f483283730d82262c9d3905c80ab010409680551e3a1474096814513061d2404182271e22015478e8069278a3cc448c828700ca1b0479c93d7290e3c92032c811101a1d2a02ac12d008205144c187490d56204440781d308ba09d479280550d8609641228675050e3c6434e82052716154c79a405580821aac0968083044e3c440a289830e92080c19c880f101a3cc49e280651e0a01541468f3880ab04b479880551e82020c1138f11028a260c3a493c500020a3c02083d307920adc13a89970d5608ac40687b7105a1fe41d68dcf03e23cb43ba89a31e3101560418227025a3c440a289830e924f14000828f073e09d4792898711ee26149af87f31e6a167478c80550fc109d60968083044e01041cf8f2509360f4c1e084b7097a3c64790869f2b664fbc3f042038406525c143828f1e3a0964798414580821b5c09681451e320104355849b0da219e479682a104e73c8425e8f24828b01043558506825b010409687491306051425789b2828b04b43a4898311a24d7c020808304e605142318277221214a426093a684e709d40a2c323028a09ca191c80f10160c8c34e87b50a960d541b3c67d097652921aad0cd04ef130c4d9427584e619e436b849b09860a8489342738d561b42096c05b0082020c113812d098612ec257907f278a14a212cc811101a09620f8c67d101e202c191869d0f6a152c2389355018d07be369817f8902098a096d5db008104ae140839f0fc103be36190f081cb20441e983c9101a1b0c19f82b50e950106041822b20aa3ca4113839f00823fdc077812b21a21f84072831d21e104ae2648f2881df0e7c1158f2900b6089c8418811101e074c07790d1006e01f4448888f26be1d249e29143025643c422e86c30cea19dc34e94a5228e154c890412ba7064482077c05b210609143f080e504aa43c44ba80ef229501060418393073e0ea411590551e52089c841812b21a200dc09684c904c61174794805b1022203c0e98891111e4d7c3a493c522861b0c33a80410cee07c47e194a501e2552a096cf2921a200dc82a90f102fe04b435b803700b62034131888f0e924f5c1028797050e15e4a3c914b29664482096d05500b6420c2ba91428257415402d9083048a1f8412a812b01df1b04077412ba0aa0394878914b025a3d9c018812a825b0394878869f00a2116c02d81d3025a4e5c28791210936577c2a58880825b420c88584a917c63e5c035808b005a03c47e180330257299c89040ef91e6450a072c2450d86450c12a805b11e6420a041c12b03de020c0968277046e4154072914b04ea0144139820101de3f0a139d14b2956235c1b9805b04e60df47b3427581ca434401b914b2956235c1b9805b099201fa100cb010ffd03be4c089a9228e0c04b0740e58ba208040e985c91022176c1ea827521a2116c3c090f1063a09d486882450d82450c2e8820103a6172440885db07aa116c3c090f101de03947cb806b048a1a8c078939b011655dc7b340ef80b63f0c077943284eb08042318037092a0d9c890826311224d7c13a913f0d060d542908b011f8509d6408880b04ea1c9c58084e108da3f0a1b3c46306ce125624d901f02fd0d9e8a3803706ce071c890436780b652b21aac03700b609cc7b384f30929080602d880f101a196434f90d1006e0804878817f0d6e14aca4483390fc615e42b391208403434402d8811101e203480f859309361f8c19c852b29120804358828722861d0c3af84d4868b43c403e831d895a448213bc6dd03a61a4c0d68229025a07bc408880f048a19d413b90c3006e10d418e907707820f243f586e908924e04882431da0924404154d4ab11ae0dcc131427784ee128c41b427784ee437c83983c107921fac374844921ca10d49c04277a08a52ac46b893d29664332096c08303de074c79482290d26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x861f882188033116c22e822b04ee1b9422d845d045609dc122828d01461fc43f5801910560084111802b10c210e4570402b840608ac22e845b004f49e4251927e8043080c115845d08b6009c97192e124c61de4a5583430d6a0082013c4a325964b2492f86b30ef252ac1a18021906a235200cc45b08ba08ac13b80a30fd61fc4122828d040607440138021006e128c97192e10d0e1de400c9263043e021c921401988ba4b843bc94ab0686260446888d5241e5064488801906021e4c1bd8813086221da00cc02b0032116c23081f08043116c22e822b04ee1fac3f8828d040600ac010801908c24ab496592c9038648f410f925f0aee26042bc8583241a488c0b58167084a4e7c0f8c22d025d070e101845b08ba08ac13b87eb25961fc49648779051a074401a8087ab2a0c3414988c91026244443b84310701009e22d845d045609dc24d80a30fe2070c0e8802703e214ea013c45b08ba08ac13b80a30fd61fc44238245051a09e410181d1004e21dc4098087054200dc25192e325c21de41499243043e498c02d923529550a86101845b08ba08ac13b81c30a464ab496592c90ef20a4c91e821f0546497c18783430aee2afc30785810bc64ef4a63855c852700d4aca8689061a23244cf8792810f116c22e822b04ee028c3f587f1048a0a34101833905264b24150808724790a8622d92c90cbe00ac00c821f05460c0418781f9241a550409842938672116c22e822b04ee028c3f587f1048a0a34101803709464b8c9708293248608a410f927f24c622b4a55402788b61174115827701461fac3f88245051a080c218802706720dfc487890d27221d24150803709464b8c97094ab2b2a498c10f92428543117422d92ad2592525c92f821f247a00d4aca4027893609140e181d102fa009c20f802b003214ec1739591262a04c2013c43108b6117411582770cce126c05187eb048a0a3410181c303a200ac0108019004e14ec173959102620c048a2838126f2035c489837305420a8e96589a924bd0a8601b84a300f2498c03092028147571c22e845b01460914146843d15c1091613c845b08ba08ac13b87f7074a028c1228ae1109a2d5a122c45d08b608ac13b87f701460ea41d287f50fde09e4325892b103e0912146c2030456117422d929909464a4213cc1d1164d080e22d845d045609dc0e884ad09720a349d08203014600143f892b7256a2c9c3bc84b9095a117422d85a50b4e15dc92e821f247200d43449595061a3d5a101c22b08b61174256828d274209e40e888470542080c93589fe840716945708b43109a080c5ab42a1908e27e4935843d15bd0a3613c83a913fd09e622d845d04561b9413bd129095a130c25c92ae84572cb41158b2d0dca117422d827704b3127c25591b0845b15b4301812884571b9411641c3838608aa122c3a9074a280c42789e4845b117422d912c8407188410141d188b6117421a866d0cbe09140e18259093e12ac2568f17236207440518279051a14c41509195045a08a416e80df233e4df43919171087a46cc1328a5c854309140e1828d04b2127c256845b08ba10d478b81d1014610fc56a428d848a096424f84ad08b6117421a81c31e2e0744ae34279848a14e40e14277a35609d625b91c084b309140e1853908ba09d422d8435048a070c78d81d10146096422e845b235612dc8e0843d087e4e54116919684eb09140e1845b08ba10d47de84c30972074495c92af04b210f421f93a1045a49da12cd5c715c109161158539165908ae22e845b045646bc8df849d239508ae22e845b045612a425a92ac8457117422d92bb09464b52113c4290369074622f84610c7618f42ef41c38386117422d81d0843b12ec7be41d183a246ac25291ac83a312c424f91bc838712e40e141cf839e074443c421b90ba16d2101c45d08c24e3a0f8c5ff1fc507be22e845b0dd213420f0c8b312a215720e1c45d08b612fc25692aa80fb1964331872280af015c260807c8353017401a8358828b47e48ab412d808611c2095c6c90ffd0426320887681db43e48b1857b2255039635581ee810707849af898528fd00f6a38803c80eb54242ce4065902220341518f8680a34fac79084af21d100f6408880d0d8603943af8740806300c401e849b28e200f40288031043e3c7426590f0807b0144018821f007a0194aed90f080cb00c410f803d03a6015434e80652bb600dc8a391210a5a1672032c065007a00c410f95db21a1019601e80510062087c408880f03a6116c34f940100aa43e4adb90f080ab2044407845d245d00f60288031043a086c10f8811101e074c7948f1d08ba1b2c12286750d321a747968f151e6a1b5c4c48911130a4d7c78c80750d963c940f0859d1e4200f477c806500aa3cc2032c811101a535c3a0875b021101567908f110e5601549bc8339133901561e983c917e10146018821f00aa3ca435480651e4a1b5c4c193d700a23c6412286c91e7215ec9ec4051806201547928065043e3ca4354821b043a3c5436b898327ae505c7828071090a17242eb81d308c60144a6684d11e02013404186990d3a3cb479a856d0aa639fc095880281070154018821f1e521aa4792821d1e2a5334780804d00a23c84242846309a219f4032821b0dae260c9eb94171e0a01c44c2935f08aa2044407880d03a603b40418f2d0256) (ReplayFast.packedGroup 6 0x442201bc005044a020c07284b310222034082803702fe5354798417f80623c24021881110161a949248449130a13849c880bf04aa1c9c34a8f3500ea3c9201bc005044a020c072810503aa12cc33e80310bb617442e485d7006e05fc130874f205e4924239898529d64d7c02a94a50d2a1202130c4b31cf105fe0028225020a12cc73c8f4509661d3c898947121f1041616080ef806208ca072c031202e19fc78c84c1006a03947a2817f2089020e11280050062020c07787f30d4103be86882f3003200c480b90d504be0f4c16083c104fa20444078d5d14be1dc40828674810717242ed851705820894002803104c21a0c19286a106be03bc041808108da010cb24408381de00c425982912066020c81140ef803200c41e982c1078209f4408880f204e442c12f84ed1aaa359c531849d0ee203bc33a435f803217242ed851700620f4c16083c104fa204440786a30cea0d7c813910b04be13b4531435f83aa1aac179904d09da2baa192c7f300090a46341804304be5942130d10f227e12cc3f98019227e00c4408880f0d42454c13086a30d5619d40ea905884c300c4815804300ea449a112c7f7000905fea3890c280d309847a7400582fe4414002913b095a3d02002c069229a05fc8828005044a1fbc8b7857b22750896034914d02fe44140028031207208948348f410f2e00d449f889904c501a60bf9105006240e433f913b095601a48b782658af6121a034c06922ca05fc882913b000a12ac3548031207219fc3f486d522da26144c1939127ae077ca0b846f1fb240147d0817101e20d84035816b0af22c4c7a0406982fe441489d84ab0d520014407880d00d241a4362826506be1fa43f18f4122da15e458994751335099600c880f102205fc882913b00d241a4a0086c503aa12ac366800506ee174440585d722de16542bd8e870ff21eac3c3879b0d36378c73d90e50aa2155492b82f107263852034c4ab006240e433f806904ca45bc53d9475290d09960348031207212ac354867f018e081c4c1833927ae15c20bfd13b08d645bc2e883c9079e175c0bf90e504ca40142cc857f092e41a41ba834d1c2a12e47a0426582fe11ac8b782652b424532132c031207243943458043000a203c40586a7096e01d4a6693c922da3f644c2832501e205c49af8291025a011c2a5908504c905fe23886bd229a160423584710d961af4834817f1e8111c6235916f0aee453401890390cfe160c53d8985272200147a0803512d605fc83481d500aa088434b847082ff00c481c916f229a19fc53d803502fd160e2bb914d0b03130c7a045779022203c34885758ce24e12235c5d10792407c01c846b229a44ec36394dd1022203c3388f410d2212e4872446b9e8244ec80f9005006240e401a84c300b201fc1b9898b0cfe031ca389068800b00c481c8005229a3d0423594711e8a4412235c00506d700c411a4005800a1ff400c800522de3d0489d8031207200d4408880f0d1e0dac33a81ad0d7e44144c8906886d700148b78f41217644ec1b5803120720754834834313522ad418584b91fb250f48724005803242ec01890391022203c1e083cf0d761b843f380050cea45b4197830d15310dae2ba836b08d6441424b83c9079e4c2480f88008aeb0dac0ea846b220a015485d803120723d0401a868f0d2245b48729595119624cc0e3913a88d700641b581d5217600c481c881107a6203c1e083cf0aea453435f86750d1e1a443469111044645b4235915d213209f4186825f1a5515d601890391e8a3d021b5c339006240e47a083c9079e41a41b6836b203e4414a4b88d706e629ac89d45718d82203c40687e30af2123425580052299147e4c280c684cb43948ae803120720f4c2ed83c10b923de4141851f04ca43722acc0f5267a0ee498745298a52156461a81b9196d15ae39286970a31150e00c80a921dd14b600c80af28c114ae00c869913e514a629481bb037a30ba294cc1d037e32c2290c2470a0d146e06a96208a2b0354214850b848e0b3415d45078852485a279c623044d13c630e883c8707106c1c142e385c621b49f844cb85c64fc2264c0b504f5122e29b848a898f2124a8343838706563a168c2d1075912861cd8fd489370e8c5f54495884220fa245c6e30ee912161f98270890300c481190170aa640ca238d15d04be4262236c0310102097c83d43d587a60f52230c4a7098246aa22fc0d701d111767a6905a889b21cc226445b908e571a226c3992b3910d68dd84352391112633e80432add089e06a8226888f216c9b14435894247721eac03104f907c616581f0875b0fcc223438181aa54421bfc8612b8d0dee210837a86fb12bc8d6437b90c256a21b4c84f1ea10a8e21582a286cf10b415e4359884e18940d9864b06c2113a1aac7b7084a0544ac743458f5a2a3a150c54f2a820a82191c46524f90c861ff871510450b261ff93ec848b09148bf91a4856f0bb443742a38e760aea150c7232b11068e20081a2852710b4b0e428d8c0e31f213cc7a707f60cc2122d1fd095e12ec946422d874e05f2115c3e115ed087e1f3887b119d086620f95c883df1b8c3bb4019803207bc57741378c2204da101c41f2b4900ae12e802b059107c620e93e8838710f40e141d18bfa190a0e1c43f24d9059e08c87b4814710a4b0e40878b864c3a015ca650589)) (q (ReplayFast.packedGroup 6 0x17441e49557038a3f0c8a380f10d2a44fc153803a80af00c48138f29006a42ac878805d00a201fc448888f27224f5caca914722421f94a43914a80a343c418e8f2880773d9c0238037805a022c316400b800a089400580371e5200c4813880b101a00d401d9083088a1db443b91210fda18a48a5805121e200f48a186ad0442415402d8079111e1d24102829901ba3e5a028c05d095a53e201dc1050fda452ca3890f1224200c4813803514cd00de01b803b044a041201dc00500621fb4a38803b1e123ce478e867f0d4e0144a228f25130615ec9eb93d8807751c401d80050fda015c2e885d7075216545f640578792174401c835d0c5a481c00287ed2b6e03b2028c51d1e3900ee26184af21d900de11280050076014481f8f110fda00dc849907f098629ec4c193d7296651c483b4051806207ec119403b800a002c01d80370eda1fcc0288e7900ae1aac26184af006a12ec87690cd007a44ac030897701ba3e4a030c80b11a21d249c8898327a6140412a818f224d015e35580050eda20444058f351e4a12ac25b8f1d1e32015c9c889850a023cb434b80ca80af077c780804f16163cb40f180df1df10146002844510162034005876d10ee18a43f6803b006e014402b822120a1015e26182211e1901462e883c90c5a00e4110806b20a241947868f4514f641244c49389270e15e42d6403b8062403c811803b0062130c784403b8ba20f2406e862c8017001403a800b006f1fcc032400b8076001401b8051044a01a403180750016016c0188057018e262c1b987ed2b9e40d202bc075000a00dc028822500d2018c01d800b0a3e020c0308075000a00dc028822500d2018c01d800b0d5607349c8805712f9020e0318aec80c3001401b8051044a01a4031807500760184005834906961aac1bb8805101620343bc87bb0daa3a544c187f3074a1d2477a915f1c860a9414a83e127c2110202bc005006e0144112806900c601d401d806100160d241a5837700622014405880d00ae3a5411984451c860f842208923124a26c403d8d5f05be3a4a03dc2410dfa3abc0a040578d5600c440286d51306262c3a48373054a1cb41219113205e3bcc01a81e512d6015c1f18568801700c4405880d2012413482e903f039619fc01a80e50d4a111421b800b130a261c9c8894b0fda25ac832825500f625f437690590ece1c9443b84e10c52149a03dc7790fe64182030c03b00ea018c002822500a201a40188061205e417433f805b040d018601d807500c60014018807b00b6020c03087ed206901ee03a86a50076018c0288037000a00c440885db0b92202c804904d207e00d421b898513164e441b9896b00ae09540778f5303c601ec82c40ef80a23e0c01b80d9207d03960189009006a1a94ae940838d4a00c402d94890e92260c4df80610fe640ca030c67f040d00ee03a8063000a089401b805100d200c47888f0d1e623c24355867f086e26149c880611dfa03640188f091022176c2e4880b1df200ec0f1896b1e5a095403dc7670ad61c82030c29900c201ea03ac22500c6448488585d10b921904319957e80c70894031910b224212fc794406981de17442e4880b101a11143ae810880cb00c433f867b2065018e13984c109864422028c037044a001403180510eba0192028c5d10792420c83d80510c5a130478840518ba20f2419f920700a20d7401c4063844a00dc110908320f6422c03190770062403c33f8a1500ba3c42031c031201e072c84590830d4a19fc83d806303aa202c02a84371e2226149c88069006a0794839869b0d2e423c84387710dda3a4457e8b4a80d300c4807867f008655bc27690870d2a423c14b907e80c70884a388051a10641ec2539076806f0b0401b8075044a0014018808300d203940288081204e40ac784901b0982357433c8a0d0ee2260c11993d700c605fc7bf405181fe014436b898513064e449eb896b000200d4a398f1c81ff442c89f8f2921e21a1425481a881cb01a416080751022202c34b891d0e421d3c072910b1e523d9c87893d5228503960288d5680d30b0403a80311022202c0348697123a1c843a780e501023c2480d8f4f27aa40ba072c25d1ece3be47a28f5e80d30b0401880e501fe01a4815913f1e8a43d2034c0ff00d2012c018825f204e406c02e893882ff204440686c505621d2a07fc0311e12097c7964083844a020a072c46d221d020ea38810480d300c404180692055020e12f825d1ed501d601883d3078209ec48e83d4806f08940188037204e442c868868b00ea095479484b5091206a402d90f128e2415203ac225006e434488580750962448203ac225006e434401890272216020c408880b00ea039439384e1125a55c449840e5844a448401890270d16010c77788050b92202c40685d70d2a1c3cb1c91470b3a154c49a896f1ce63a04741888504ae096ca8381e5135e0c240a084130726384a03ad1211022172440585d70e423f44b1c91470aa639fa01bc083000a00c4408880b006e0204863804301ca444c35280ff05e6112427087270d2a445403a910881ff00c404090c7008609544b59391130a0bcc92440e5a18e00c4040881110161d3c79084bb01ca09543928fd109c24454496935f130a26fc3f6911681cb12ec3a780310102010c408880b01fe25ac27088cb0e3e24cc34a9115038e) (q (ReplayFast.packedGroup 6 0x6ba154c7cf0e7e4cb2153c2c327b9098e42f8262854b186c43486428533187c09f80d103610a5e6d58916852b033400c4291874a0b42139c2470a160b3415a932b0a5609ea0bbc3a102ed09963049589103e090485842638bfa57b2130d5950ef2230c4d087c684b720942e185cb10824d04072408b8116011c00c4257836a093e1dc81a084830ffc530871b26c21c2c01d42258fa61d32110c06f270d0846821931107760ee49d9883f0e6e01a2103c7d32755081629e860f0b0d07960a581550a85078e0258c7909061a6c41441df8de2023c26f401980324c620e6c0190609071e00c90fe838b006478541ad803242b20d4c0191a99065e00c9062831f00646c4417f803239720b0c0190f35057e00c815e827f0064781413380321c1a096c019204104ae00c8b068213006412741058032365a07fc01909d503be00c87dc81db00643c4405f8032017a072c0190a09032e00c89f2818f00641e640bf803216fa042c0191519020e00c87cc80ff00640b0407980324dc203ac0192c6d01a600c87b080cb0064382406380321e82030c01926e5017600c819680b7006470b405780324dba02ac0192535014600c941480870064a00404180321e7a01fc019026500ee00c8674805b006401640398c421f4441e40378a7a00d62f6891a8017153c163400580b651c400c8035000a017402d81d500721b3400580311022176c40785d10b92175c01b94eb0d5200ec01f830100821b2433a8677288a260c9eb8b131e1101062eb85db006217442e494eb0076203c40587ff0d361ed42a5951f0b5500fe02d8035006e175c2ed80310ba21724a75803b001600e4002805d0d9a0f041e7803f0f6e16546f192530ffd00fe00c805b006a00dc2eb85db006217442e494eb007600e402e81d51022203c81a86c90cea19dc243403b806215e42bd857d206a01047ee40378032002c01c805b000a01740ea80311022203c1e085d1101a0f3c2eb867f006e1a6ca1e8675065a1a8c36486d50b2a26149c8803b1bd2378c0f28211007e374c3e08fd28077006401c867f0016016c02e880f1022075400280370d3619d4a1e86c9006a00ec13290a106163eda01dc03b216d00de00c80390016016c00281d50d9a204440780370d2e04ac33a4037801600e433f805b006a01743668037215e43d48a986a9288a0c344c2898327224f5c3ff81e5282e00047fd848d0af2010201bc019001600e433f805b006a001402e81d50ba20f24021805100aa1aa4a22804f130a260c4c5939127ae0dcc0f1941700ae3d647f2807101e200da02bc30d14d63cd2021c031079e0f04005832f00ba00c46f39581177100d6002805d0072002c0189023215219fc03090ed288a26149c893cb1f7e50f48979595006a3c92002c05d00b600e4005800500c64334a3880312046010c33f880f101643b450794450602015c4c2935f272204b449680bf0a961ed434a912704be252437f907f00ea4422031c05d0072002c002806100c619fc03290c3288a262c1b98a6b1e31019603284932141019633f81c500d20f1c87e8065008619fc407880b26be4e44096892d017e07942a583010f6a1a5487a825f12921bfc83b90e900eb1db474840698cfe203c2e8880b0bae3c7479a8a0f288a0c044c2935f272204b449680bf0a961ed434a87e51e5a165479c86ff0af63a1a032c98514f61f9488040638062176c2e885c90bae405ca75867d006204fc7844061a8e2016a02ec03900b60174a3886cd092243b202ec4c3095651c478e405b80721b34005836a80b314348ad4057a1520c348974051a1fa0c34850403d9c0234d437f8dec807300e40028057001600f411180510fe23cd2028cf0d00623c2478a8811101e0f041e483cf0f0e0c3419780510fd63ce2028c0190f6e0d0c1b68a9300a100f601c8057000a002c111803100b2408c01e806100b640ca01ec0312012404c1e983c9079e12fc25c84ad0102405c80d958d007a1a443f581ad1efe0afc817836d206a0a641a18a7e80b700c4804805b2026176c2e885c90bae0cec80b869100ba53aca5187eb20690176018900920260f241e787eb035a0db481a83431569016601c8057000a002c111803500b201843f5807500ba42dc032906480bb00d402e87eb00ea0f3c1e4836d00620f0419780632152414418683431ba5018e35e8031079e0f04197806300d20c344d44075a16a4184154916680d3418418681c51532411434881ac80c700d43b590b52082016c031889100fd018e00c8811101e4d7c2ce909d0d222bec33a405d806a018c854912f21da565402e93fa80c700d403190a12082159c2bd87eb216d018e01a806321fa4124032d595118a098a031c03500ba29ac448888f27224f5caca94870fd6459a030c0390fe2001202cc03900ae0014005822300b21fc401a8061215244bc876959500ba0d8a030c035095a43f485090492b2a016c1b1405980721b8440786bd102215d202bc039101e002c408801921ce014202ac03100aa404c819830f1f4901567e7830d06223eba028c6dd297900ee018903506163f4a01cc0310016001411a85d1079200ec01c8f290076014426c81d500aa42ac7fb80590062409c01a869b010a451a01dc1d51e5201c402b901f00aa448401d84b900c100ee855912100760186868869b0ffd00ee00c8031204e) (ReplayFast.packedGroup 6 0x1f444224127802e049c0b241c9802e07240b383248393009419684d880f701ec19289e0838f14bc075416582ce0724187412782ce00a4243831d0752117202fc5fd289d00960b38165051e0ba200bc167002e017c0b281c6802f059c1a58017064a0d8200bc16702ca0fc40938017050e074c0eb827d0696075400f802504661d8c22f434b82ce07540e984eb02ca107c1a583f10c8e0f040938761046513ae0e3816785d6059a26cc4d91482491c4fb436987f2153a0b3c2e702cd0a86200835e82cf0cb44f58167282219bc334833b07021d1442287eb09d5059e4f58ad102ce285c0df8185865a2c8a0b3c32d16460cb40de8a37075213ac0c2887702ce0da4334867302f61ff40a987e282cf1984339817d2852059a0c2c2a10fe20612150c401054113ae1d490f689b3491c4e844c987d6541c37f930a84bf097c56d421b803e00a410d44b38bce4e94467425f84be2b9c4248ae2892f01342b944938eea1bbc3bb44918dca0b5411b4087810e06ca246d471046d122630087a510ce4c443868703104a1fe41dd86db283600ea243c7a52c2912062009148849f06c40d785c3049d11ce00a801102d511c63ad8876861b21344248be684e703f40ca42158846091c15a821510160ffc139805b031a3fc2139c3ff1016108c12385dd274609ca108c855061a1e94108434588460f2c17e80ca85d3017c1a242058b420812148c41d052108661f7821884b312b412c421d896608720ccc5cd03310a3e174828e8613215c18443d58c324b42082c3c50209089642f822483bf14240ef43c187820f52237c40f1ea911b61f1905686070fa4181446b9ee635a2224c80b1e5d0f4e20785bc879f1b2469b405785a6015a17dc18d05f506662ec8198863300c418c43c7872a1f62082c3d3020903fe42e80fe86bf215482142958842218415e41d9a8ce0a54a88405f879e076200bc01700520d7c4b1841d00be0f1a1afd50113b107661ff835f03b10f3e1ff83ce83b3075c0ec81c9088b202c829444387fa1322093c66f0cc2075c0e9827b024e44f20e4c4370392071e19681c68393110c1dc866f0cc21824aa0854f0e46072441441c7864a071a1b0c9e106c2273a221c3b9064a0cb41508437038f071c4f041858c1255040c2443790d6571a1a5c34b02c90cee337866906750a86337866105410c4e1bc82f106250f3e38a913c878f1074165834a872f1d443b482b8870b21243bd436b8fa60daa1b4c1d503b2413a1b0c1b913a10d7e892913c84630e145a4422b8a620d220fec61f1c8101ee192807b065a071a0e4c7f10fe608c20e3c9cf037e27da03dc017003e009403d839f07f208c40e3854f0dca1fc43d381fd21d610e40e492a483fb43ac94581c986c2275203dc3c70c060da4196835f030a280403d89da830b19bc330881f0802219c414854f0e4501ee1cb83770726201c0ea81c903a627744ea89cd13ee101c17881bd0bce27441ae89d9058608f49ee822b124624943c6878b028226c40c281872076402c03d81dd03f90f1e196802920b60e5c1bb83931402276c4ee89d513ee27bc20381bd043e2744161835d13b10e5e11886e513f50dae0ea81d9084e40c21b4d0e70fea07540e9823286c7179c1b4435d83aa075c214835c86bf0f6c1ee8a5485131844419425f909e21345ac41a38c12068a0b2c1d903a60d7c1dc816507360cbc9dc836282cb0d7c20d8165051e2b120b2c3cf04be05941af841d084210141478b5515160cb40c18a77155a0bc41f388070cde19a43308673047a247c4dd8289168d0a3e1d2831c8513179c424924a84bf0d7c20f825f1492126c4e8425f80520cb412f8a0113ee27ec1fa81bb08ba273a12fd3f129c621ac5a9416586d6059450094e316a505961af8421078e05949f88a0482cb0f1c1af816527e210744ec4165872e21241e78613078e179c1af841b083e101400f8029086e20c4af7844327e205944ee83e703aa0bc412f9259069a487a12fc183100e07540e9828f051248c448f89bb13aa097c40d4443878e110a21bc3cf078e10dc221d3f113b510de403835f083610dc9f889dc886f27040c1835f080a0bc483593f113a90f3e1af841f146d0f3611e93de878f21cc5944397865a19bc33486610ce6571c4398b4686d70cb43c3835f083a106c210841f080a0ee443583f5104a207c302836b14e22d3c5608a87155228748448b35161e2024178823d07c60dd645b92ea86d71e1c435881f002e00941af83b9104a1814061802907ea04c420e841b0842107c202836b06ea2ac45648a4d15222c6c5108b3d07c60bc40c1823d25d6027408088af1e8e05021bac375145606ec508437590120f8c1ba8a33147628bc5148a0925d60bc411e8f9a86eb06ec9f889ce86d70d7c20f8a230376282a1b1c39704610d865a986ff16290d7ea11941d0886439a1aec0d505690d2e0eb81d907e244f489283d6869317e4a2f43458cde198406083fd0e3e44f219fc3a902f90cee1c0874527850cb6a6f8b28864b0ea4873431d8dca08c2188c86928d10c3e0c4880b08024d02186c7cf0f9201a498843098e060c2442185c30b9e4d841de86f886130ee41e293610b8e1be2182c0ef27510aee0f5822e81970aec06582b485e709648d5405f80620f4c1ea827b0e9e017a08fc3452726047a14cc01b00220a62168c42901aa)))) (q (q (ReplayFast.packedGroup 6 0x115c403832d0aba25344a9895712b2250c446845f013202d41e08a350ad228921e0c0b5014a0264278857f027e53f41b0838307822c4222fc1170216045407e84f108be290c5558581049e14243c78ac302e2211c1898f8b15b9117e08b810b022a03f422a8205026a093c2b6884f109228c41bd8a4e849f15fc127432d89e22cdc51e857f0b02544455e856b167e1f041d9400989e2116422a8009166e2cec51e8b090c1e0cb4083819b004a2b5c1fe8135109e29b42c3895f2a0d0cb605780a5065a0d82004c4f100122d345888a4308be02bc05283c1065a2b7222fc4f108a61164af3819b15560ff43c78a730ab64f9445543c189e2114c22b8099015e029405a813f14e60b4437f8a8909fa2a14b03400980122cc4307845908aa0d84af3819b07fa0f044ad8587026a00945188a2d109e14221e0c45308b2253c4d8855b0f1e2a7c54b8a57109e541a1b0c099015e029405a834b027e52145828a6908a6115c37f84fd128626dca8384c7109e2ba21a5c45308ae28c45128a35109e117a004c45308b2115422b94ff020e170c04c80af014a02d41968a4b144a28d437f84fd1282250c4ac89b721a6131c3db8009149d0cb609f801e834f27b41b7832d06962cc41b0848508a611649a98dad03c603f4147855d034e25321a5c3c106de27b41b08485065a114c22b8b3b0a5a4d4c6d681e301320a3c0d3894109fa1bec1a5886d2b11069e30b818308b2115422b8959122e069c2c343c186de27b41b083c1090b178c2f28b08878327b41b78361065a12144a68b3108a611646d680fd0aba06f41e0448586c20cb430b818308b2115422b8959122e161c24293530af512162428dad0af5121614781a703c62cc20d3c45308aa069a1b0c32d0c2e060c278845308b2115422b8b4d166e2c449a98dad03c617ac14780fd0aba25344ac89170b0e069e86081a700de3e22196c617030613c4229845908ae201c196932f2bce1cc42f08099122e13b42448941135e1edc09a813b06c20e0c0de8a730ad22c421c1c45308ae296c2b48ace86c30e0c9358ab91de22962196c813100e185c0c1845308b2115c2be90d70aee245c24483f3129a26bc09d84850aba0cb407e8a95153e066c98395f5016a211c1b0448587e62a941f38abd0eb2121442382ed05c2160e6bc881a8afb13c459b832d15550dbe4f686070e5e564405b932f03424d4c14680bd07760ee408585550aa203f42be836f1462213c2b6455583420ee42bf81af04ae053c2aa813e8aff03442bf4581ac4215c42bfc0cd005915b622c8a3d006a28b21b7c60f01fa114c22c845514962cec57281d90bc615745ad856d129a20241d989590f6e1f042c38ac7026a0e541b7457d8c1e15dc2bdc1bd15c915de0c181bd15ae0cb454b45098bda1422196c80708a6116422b85ed0f1e0cb2275c45308b2115c2f184ea8aeb04fca4245738ae2109430181af036a056c2e781ad053215622b8c0d12c350ece307845908aa434c2768887076657ca2b6c84f109a2d6a2b5cb3b10922cfa2b4c6ff09f9159e29395108ab30184a5c45558b9e0a62293c0d10a4d078e200860903c6068c027821309061a5c240401f883e007ca7f4219843209ba2a9c2ed26cd15462788b248a8752149a98dad01165442276c45908aa13b2296cb09112627a2295c45308ae17c48c795068913116422a84888a4f0334030828c8a3f01e401684790add00a605e80288a3b1dcc3cc80848a1b00142ef450ba8ae4e1c32c801108fd14262298459119e14163c793e68a0351342cb87d5066d13c6a6f8b2a89db0c3caf244ebaaca157226cc153289a1fb40bd4489861e256c2c3445faa0e1bfc224c9b7128613f2166c5352819079616681e4879f2c347458a1a8783278c56b83b114250dae2fe864086c3201c22c84570be2245c4d7950714f10d76569829516410d3629a864486972ce408c8a1e867703f40be432da45a1702192c325259e128c9744325897612bc95c42cf859e0214787431d8e2a215cac4430f88ae116445143058bfe1e949bb856d1f4e1504384803a85d301bc9d64299835a546c04b428f821606b2132c1512c4205cc06680d100f1097e0c485590bbd090637d88472b1108ce934834d245501f6aa08e8b00fa562210dc85f09e1085634a86f10075005e00b84888423005c10841e5802e08520ecc01703b1022e00b808a83af005c14c41d5802e0c120e9c01703c9073600b82408393005c13241ad802e14b20cbc0170a85006600b8018831f005c0e64185802e06b20bfc017032d059e00b818e82cb005c0bf4161802e05820afc01702bd04fe00b813e8267005c099412d802e04b2095c017079d049e00b812a81ff005c07f40ef802e03ba076c0170891039600b80ec817f005c0724085802e02fa041c017010901fe00b808280f7005c03f4079802e01e203ac01700e901a600b806880cb005c0324063802e018a030c01700c1016e00b805a80af005c02b4055802e0152020c017008100fe00b803e8077005c01d402d802e00b2014c5f90c82173c39780b717de08aa012c19b033a0ee400fc5c30365005e0b381d7002e074c2218185024e07240128325003e00a419d821b290900a6314816704be01ea00fc16703a618a401281d5003e21dc3728232803f059c192835d0cde19a400f8029290a0dac42e816b0e8a) (ReplayFast.packedGroup 6 0x3caa0bbc3350c5618d431985550bce0f2437d802509c2060c0d3855702ee060c0d395df0c6a0a0c02580ab09061a44199857514790cce2f38635075620643c385a1119e13b408b83328aaf29b453e8a250b420a4c53743358c5618d431985550bce0094403845308b2115c2b5809909ee25044a18917066a20643c3935b0306155c0bbcb3f149e16844678b4502ee2aca2abc45321c2113408b8fb10aae1cc4536444d889a233c2b4456b8c5618d431985550bce009422996092bce15840ec85a7119e2a6c55785690a6e4b020ecd60914da2ce41fe802103362b5c08a81bd147a10b40ec45558bce0f2437d802509c2201c229845908ae26bc4db8917128613dc04c96092bce158414190e1089a114c87085e70ad2155407e819b10ba0ff453c456990ba2aba141d6092bbe0a0a2b0cb3f156615a453e4283abce060c2f382830ac22894516856987fa56ac2aa45618b4210b4b0e8aa71682217407f878f0d3645a2141d60914da28f41fe8283290a066c1248115027d0cce1d083328aab114c22c878f119e154e9f2856089db2a9c55787d110ba1fe2226c85d167102b622680ad052613b43098295146113b614986210bce201c229845908ae0a5456b8acf1462181c060953d0306296c54b89170fa20fac3c7894d135e158440c80fd108e431498740ad889a2c745748607017a4d74a7f80ad02160e9c275d5ff005911361b7837b168a168459f434b80120d2c22644cb9642168458f444d964211344f685a50b42212431984cb09d606f4276852b004a069c5788a6d016a0b94296c53701d5069e9ba819f2c12069c512452b961228d4284c19f2c12069e1dd83b9015e02940d344ed90922c140128a79219e2ce2265c89309962ce2275cad7159e4dd40128a5a8997224c296802510e6132c536444d964216942d09591016e13ac22681bd15ae58244f144eb8a9e0ee405b844913e2279c293852f1fbe4f02224c28d016e181c224444d878258244e94449817a042c2aa43c988a6116422b84f5128626dc19a881a878328fc2d08a3c86df2b642d08ad6869727b442486110bce201c22c84570696067c77d83b907b21e1cb0e836f10310d2e4f68b1f09fa0d2a1b7c9af122e060c51c434b909218442f3834b06de0e0e08b82f72bce05d40ab81ac86df212430885e7100e116422b835d122e26bc4678a97037a28b21aec45308b2060c51688cf0f1e26d44a8856101fa0cfa1a5c80708b2115c101834b122e060cafa8a46869726bc46795f5155d080e1cc9428831f06f427e8a3c8247188c29f8603031206c40da825700f60f2492840258dfe14aa004c00914320d742a884eb004a2c82089c3fd2a39009608989ed051a179c42486111012116422b80250246060c0de8917135e063c1ec83fd07e6206c52d86ff159d063e42480250246179c22b84590c2220240c18917135e25040de828d0336067c04c80b50706063c5848509153e113458b418f898e29a2091c28d0bce2124091819b013202d40c7834a82470a341f983f9078228b42848a3c804b054cb0e961f004a0f0c1dc855282272124308880901fa080c091804f0226112428484ed030627b408b810b06de28b2089c603022604642b5412381fa15a422486031332044c091856b93c606f44e984898c4615fc0d8848904ad15a622990c909d9112656b89f1037a04540858a3d06df15fcb0f420381fa179c308880908b2115cac8818f0306245c27689af0a5a131c101836f13e257d459c436f93320dba101d5910426013c1018efb06df433c4eb4203ab22120caef8a6d0d2e0b8405a827e831f179c22984572b22080c0838099016a02bc0c74203ab22179c22984570406026402380b5031f02940c78a35144a1bfc22484c68407264c51c86030b86212420f82031ee603340b2836e89d727b41ae85511432002459085690ad6046407e86111012060c2758b1e8ad736b459845698c22202422984fd149636b41d88e8b01fa28f40f190c909d513f60a9961d2c3e0f0c1dc84fd004a154e98780af0b8a03ec2bf44fd822a042c2bf420f85d6083a276c45908ae17b4ab2845308b217b42ae4489814a01ea1e0c6030bce433c0ce809906950ece21088630aa50d760048b3306ba13c459281bd16421f4451c864b10ba2caa1b7caa10a122c7a0bbc153022e05da1b0d507058636a20aec54702ba0444a7b432d8e6e00e2004ca1906de27b4278800911260ec49ba819f2c120eec1dc80af014a069c1968361163217945a6436189e2179c2f88b10865b0264278845308b2115c1968b4d1622290c53988070306185c37f8917128213f2196c09908b2115c307832d030615ec40381bd122e25041c1415582e6052c0aa81ac865b0d8452541a79dfe15fc09f81ae801327b41b781a700124d4c6d69631014a042c19683c1091228f42a1857f0b0204fc59f94fd157a202456b87c1109a0eca244cdad01fa114c22c84550aba25344ac90d31472117e6d6810b2c62150c2c08b330f822aea1e0cdad021603f4b1884f108a6116422a8b37148615742a18581129a2d4456189590c2a1f042c2432d89e2121459b85eb1621002627880090bc216c42db90d7265e15f45a6400989e2114c22c8455001203f408a810b065a292c5a68b3b0afe16042ae9511158e25345ad89590f82434a196c0090216045407e845308b2)) (q (ReplayFast.packedGroup 6 0x96e433825a87cb04b4735437187b60f920ecc85503b10cb642e832c82db215c0b6431987de0dc2118c423046106662eb819885974d14123841d059617741f8831888df10b423741438bee050a22ec48708b9102e204840d081633222edc1bd1709176672285251c791726a838b9680c70fec03188248b3f2134605455790aa00e224bd393092d097e2f285e317ed07be11e837483930724988415d8a6e07ba03dcbdd037a2e145d68bf517ba137412f85570b3e188c604815d0246034406680e50ab20ee4057807b036505760ae81630b922f3c1bc8bbc8b930d845e78bbd18022e6c3c782f107fa02d4ad592568aaf211c426884f06ce306a12fc6231016097a26ecbdd091306fc5b542a787ba0a9a1b0c3e106c1048e3018623024602bc12b415d8c46057424480af014a15fc03d81b08913188c0ae8121049e01ec2bf84dc84bf18249a996310aae0294244807b04be151c0ef84810fca16621bac3e903020bc41ba412187f204840cd45578c46202cac4860926a658c40ef825f091113760da83c50aae095a128c4dd04a1068e0fc804d0092068a2e0c31f07ca34a213dc05104f513fe1d1823683e30b2c12383f109fe07c43a78cb286330c6413d45bf8b8652022dec3cb01f601422dbd207046d16d68c385968b6305f410984d08b3b20042ce88028b5f1964a9645ad8efe15343ff45ab83d2363c99f45a9a6d2509c2cd459f8bce17945fe459d8d3a069a055c02d0156025a2c8d3690fd61afc84d859a87cb0f9c1f28c728a27144c72c458f898612dc8d6458b865a02b401d4587909e2134767412d825a21344278eea8b0b213c765412d9cde212473640ed825a03b22bec5e90bc631b22bdc5990b2a055ca6b43c78dca0f1a280c1530c4614022bbc715262115d637a809309bd15b62e2956086631f943f68330863700c418d437dac3208741be92aa8ad7103420b9292886b2f5c1bc8bc683ef07dc13f4325864a10d22abc5c7012d04be009812f034502ee0ab8556815702ac05d45698bc6179467745678f1e33ba2b0c5252779155e0a6802c8aab346c4248d188aa316e401a452b9832212460b45139092395a226c885089913c60ef905e89db03bc28840f3804603ccae844cbac1e133c240430987fe410a07bc0f705690c1e42b8306859f219c38a83210e361e6416743078e760c24b0285c30a221f3c3e4830700d24092262c71b017d0c1e05f932c839b237c1ed8409047a0c1c83540bb817600b2093c8550e36073453081270f9e4cb2247c7c9024d0eb637283a928de0eb440044858d921f8a23cc20b209511de37283a9208d021e0a4810b010d11b62fc9586878310341e0445f87fa23b222cd347119d115e37287fa88ab203c9d1445390963b8a004c00912f911360048656888f00244bd441b801221f21ecc5ed0f1e20721e7d5e310fe4fd21e4c9b1100e41e440b85b708d90f062048dca875b08dc36482090fc50e7e1cf8802875721244278e6886e3108443095c885370dc414d421990c208621c5c5fb10d21e421b7c421088d0d7620d838b07590d2e7ca844e82d71bec19781db04d903de07b816a866b215c7ad416b80e205aa199c4772c450c3e2ff819708f253ca0dbc6c7036d0bf60f4958085f30ffc289847b21c61a6c4114009801215440df8ad313da57d45954283883e1c72137c601008220820dbd36d093201bc0db416d8fa62bcc2e6826f02da512c39b873300d2409401d426f85fa294a12dc2f90c7e1e9c1d080690faa1ff20ecc80b1aca18fc1fd87a70b8a170c386870304b602fc1e18785107a1cdc03441c9802e1c3438181a78faa1f2c01d41698df64c42096c6f126c102b63998308801313c40048b24804b4cec18940099432009459889ed015a00240968dad26a6069c1b7828f10d60e9c73e8168834f4d4c0c7cdad051e05de0ab9090825b02b4004812d099636b49a984fd051e069c0c7412d825a184440480ad0012114c22c845508ae05dc9a98e8b013212140f190bd061e245c31981bd1382250427b83c1026e117c1e74177a6a60264200862f0c6606f42a786111012114c22c845508ae078c85e830f122e27044a0813709ee1edc7c28a34825b2ccc0048025015a2cc40bb84cb10aa00e4ac486c30259069e2d3848f062d04b62008855007204b403a86ef039105de42a8169ab12114c22a935318f218d495c40ad804a2cc41d889ec804b00241a580ad004a05a450389f1052a16844fa4169804a281c4f189f10b4227d40b481bd13a505a63e8864b10ba27f2012c635004a0fcc092845308aa18cc503829510c227d413793070b4a0c5c4e989df02d204ec9129227098a48a2012c633140e278c0de89d3219e159c4eb802513d102b61a585e7100e002422c84570c5618d40bb80ad135e245c0c181d9034e54f4141844906b907662f3845708b2201c004862b069602b44d78917030605dc2a581d8815b05dc31a85e7015a224c0cf811907b220643c38efb06662b3c56c87d70b4a2b2a199c0ad0a9605dc0de81d98e5e14aa056c1770c6a02b40de81a72a7a0a0c46781d915650a0e2248a3c83b316844678aa7052628b20d3cb1d146a2c2414985a1161905de31986350c56179c403845308b2115c270802507921bec2aa833502ee245c4a084f701325824af395df0ac211340ec85a1119e2a9c52b82bd07fa) (q (ReplayFast.packedGroup 6 0xe8431f86fb04d60abc47282ef111609cc13c41cd866a0b0c1378c5507f6219c1d087a720863eac63d911f05d61b948259369028905a66b78301009210243498ec502da0b0c11e84cf0be602740b48809039a0c0c4758925054e211c1d4829c82d302740c0823d05860f6c2048ec50d2638dc17883790d960dd415781691dad1b2e17583a920d919b603c8174899f324418083c987924d4a133c313048308f416188ff11f6238c492826b04820a9a024c6931d8a05b40248267099d115e4338456899f219c22b8df2853f0334086817284cf099c6b7420f90ce083a133c3010be61024161823d013a099c4048303039a23ac49282a7108e0e5414ec2eb2b021b948f7904b099e07ec14e876e839b0b0c1ef8181116207340ca4267858608f404e83df10ce083c1338ed684cb0e4413240498d263b14024829e866b30d49388d32853f1a4c648826fa4e237ca024c0491921083e1ca93110cda40b2024c3010c12100498793530092083c147416d9b6e35bc19a816d19d609bc14f81d91be50a7e11e82c307ba215c648809d087a06e410886cb053e3424133d2eb116a238c1d782668d973374716951127864bac062872b0fbd0a7e3129511290a10b432580c5026a1edc14f46c591b6242ca21452983f61a9a1d7c1db2b0109be42b860924e21004ac4930f103e4d4c37d80fd0f0e0264b0388e111fa37cc1898e2281df02b442b826f00821c340778068866b215c0b68529075e330c6ca8d25066a52143258c4b026a1edc1088dc10d8a07646c546c591b63d8c97543af83b205b429483af19a21b0603686a785d6412a1d7c85702da14a41d78f4319d61a9c65b8d4100da0de423782c120951a9e161823d0d4e17cc04e86c5124a0a9c36083028d8b060416188b1032a1b040e646a7984631841bc846e875f18242a1927108025624987881f26a632dc66e8cd10df603f43c3809906f20eba294c5290d4e215c9389631103e583cac045298d7e14a40ec81b918a914a60b68ceb0d7e3d0c0c181a510ae06e42948c61058608f41bc82f127ba248c0a086c185d6425a35fd35324e20f260249580875f0b0c1d7424f87c20de41e4916080a302d42bf824f029e0142329c3fd08be02d40cd869d0216194a0cec11503391ade05380bb02f51036206908083db1b840f682388d63582408c81548d570b4406a8149029e016c34e46a9994a06e468a46a78372312a352c117067d1a861d09324824f10ac42a81268d3f1ba429d429f8586236c14f89090e56249c4218847054d1a7616980e08d3706e467f410d821a046c0164477a942512a093c1270b8657e4420873d08ed03be07795328d2f211c90e4693980a537c603467d8dfe19f4a83452d85d614b2347c2eb24d91a2e4a288e48d0f3dbca83430b89920c2c01a467d954626da237d3dd124623a4482846e8cc7030c071457385b2034c4c6820b0eb60ae2046c85b011913b65d387c1175d11565e787c11805112e5b187c116d9111636f87110eed04461fc8a83022206b40d0442792ba23c2198c671035d0c7607b844485e74af497984b92399086e19b80e8838b456413b82f28353135435e84cc825f1f4410d4063ab121c3418e8609015a10040c4880d084e018c276812e82cb0fe4406842d0c4a19f4a428f732a222d9423981c50352059404893c306622112090d4850ae254440ad81ad024215fa031c857015a018c0eac6590e6e0752210c8af12b21aba046c4211fb6023217dc8470895094e1f9896282ff0ecc670412f83aa1cdc17d817f00d21154a95812f04a511760b087f882bf01d43318401101610940c4815f1b5a03cc22e415f81aa0b6433a40e58ae215cc06680e50ab201841dd80af035a057ca9d40c78dca0bac1c987750eee124c386807f0ff61e64063823688af1e9c31f83890e1a1c0c03f84568b6722bc45985b3122d1a161fe80b505ca04840cd81110d0715fc07046818756399a276c0ad10ae13b438693608cfb0ff405a867c892b02b442b82c90642170c38d84770f3220f439b803a86af35e476c408d87660fcc2108189101a216cac48dad26a64c0445f807d2942023424a83d706ae47a233fd24118e519f6a42951108e601540cd41ff8c12202c1fc8f4d0f4e45440ff83890de64dfc6c74673936219ca248c393041212422d9c9510b6519e633c8dc886bb0b9c1ae467b937a19da33cc3f51b7d19d62128675035d19de3bd8c5c8ceb15c40ad81ad01c119c620088671e9a410cb1886708ce7395ca838d468ce350ac6d6466f998202120f8c0d50c8e07c49a2466d8e1a1c0c03f46698c1e3b0a333c3dd07b634b2330cc19109a2f9232fc6111cb101ee32f8623044e01ea32fcb85037a2f7403d82910c0d195e0de8bdc8a8b151452946378c6e213c656465599721bfc68c4217842e0ae2329c0cf01a600b2328c39305a60824806464f99ca213468d464d909a3b3231bcc73109231d2317cc2d2a0e318a316c9b1098d18ae2f28955124256b203dcc072b8601ea30ecb6103762dea30bc5a70965181e0dd8b6a8bd71bfc77545dd882e202485345d78c2234122dacd192a0e32e22c5c4cf0ee10e3e173838e89974e4c19244c59742541c60b447985ce4c52055c5b50b29014602880aa864f215c2c5431b864e0c6a024c049099511de42a84c4883b0fdc74642d585aa11e216fc2df08ed) (ReplayFast.packedGroup 6 0x8f47d58e450df638f42ec809d02d5059e36980fb02ce589414f81af10ce0e84350834706820d520d7c6d301f6059cb12829f0d420cf40d78ef7068f17a47038e4f1c8a395c3bd853d0b4227044e3962f13622554a4784e50c710cf61d0829f082e20242f481811c0e393c6a387c10ef616841f4823d1382270c4e38879110e25543578639068e0cf429192a924b6174c87d46d382ce394207dc0fb18d505ae23284f91282251c0a088e702d51b4677b85128d9f16842d28e3e8d9b0da463546cb8ef62f2234ec12117ba181620f8478875f058c72841218242361c090869d075e3a1403686a71be9022642a86050111163e42e86c9017e13262018090875f04846fa81210b1e1b2c34e8121037e0eba22fc5371e6d0ebe1d78c531b5a0144b0a8b012b010ebe6298deb1bee014469782c3047a0ebc26440518226227c22f810b0b8e01421afc53310ce0d7a365c69d089204840df8c528d9314cc05c9612861f03440668eff00f20c3c2bf462d8c5a270234ec12117791a16389835e824304845d680fb037e31120ffc611192d04860ff81210c6f5444066842d0c4a3dcc2f0c10d2aa50486364807b024212220b2c84f182d0486090816484d70b0c61b42698c1e300a0ffc26b04d207fc0df95411925102664785a1191909a677b81ff83fe09a42044455837e32aa204d271064706fc649426983fe49c4134884d076909a60ff8f4b037e49c443387a707421a847d5911f1866219c1618c81191a31dc175832283ff10c40ff884d04d219820ffc1ff183209a60df8f4d16e907fe13481bf0f4e102403d8b7103fe12049a986fb01322e84b038c111c4a3db446e44099d162daa134c1bf08ae3d2c4338f4d00f618fc5af8b6316da1bec1ee82c3047a1dec20689c106ee237c37282eb1ff209a2135c26b037e102417e80fb192510260df826b180e1a145b5431f8cee323a0d7c0b907ee1c5c17281ae84d710c40df826b109a213c31b80fb183509ae0df826b01f60c7c64b43b5837e325a1a0c0cd01a2043434e8197029205ca18fc26b037e0c7c07d8c32863f06fc135845501f60c7c0b383a10d420d021aac53321f50d0611e82c30bce184407d81bf0812323c64685a106aa270c4e289c71392221c4778955125218e49ee8c930a460d0462e82f50bc258821a0c23d058610243e086af06820ed21aac13706aa19da22ac0fb192909ae6058c0917361b2424483f9024a01ec11e82c307ba179c3088bf518063004a8386ff06c213242d0853d135e26d44db837703b625a44de895111c604dc135845509de55eca9a46c986d2122207dd32f2bce02bc05280fa82cf059c08d868e8d3b14ccb09468f82a605d2324c3dd1865178679386488b7b1f043bd91e10d5d16c626393470709163e4268df88b030b4406a96010d3a05240cb853b0dd216c43ff44ff87464de4068814f29f902460c5880d085a4f0c3259511012252121d1c3a309fe1e0c117457381d2038429980c2899f17d440383e3013a133ca8389af1372050444595b089230bc4207906b29f5109629980b701cd07e60a88173021604542c040f389220e4c212818b26460544ac085d102e601342c081f90cb603ca2b8c533016e584a28fc53709a9147629b84d28a0317fc28f435990c60d62267c6ff013a3f14a8341238a4e048a24dc0491d8d092621d8248802b0054008816e86cb0374a88409181220d9221dc43b0b1e0bca21dc4b1097a12fc8d842e3a39a25fc25591bc849349bc8e5404f809e11fa0f9c2eb1d89004e00994d883870b741758724836711cca24404980923b1498e80491d8a1a4c17180491d8a3bdc0e141af84fe0a040f983c5049204fc0d981af0b9a034408685bc8387394c6f981c31d35052e0a5932885ef0b8424d427185c209c20b3d61f05ee15fa07dc13f0b8a170c0d981b1078603442bf816701f50ed679190fa853f58840a88571070e0a7a1d6c03f0d920ae21cbc53701d10126762886700920dd6389853306bf0bac7d140bf8c0a219c38988210f323c7c1dc9029015a02fc7cc803a818f219c06340499d8a1a4cafa8e530d263b14afa80491d350d1691d80c300f23c4a0eac0cf2c51069e381870d00d2069c2a240cb90ce0b6430287130a6640a428e882080ff219c211931120861c0c3868345077a01fc7f780ca81df215c05681d501dd018e42b8062866b588c03984cc86130e54a4a43038a5e2a72118c6dd0075022632593c30f9202241188f5c855f12643ff429d829e0524137c1970d3908c642a902906be1e9480883bb07724ecc38480bf007620fc35c87f8839b01fc11841a388021824acd81a283870124762871505ca1a4c433830902ba0b2419085c50b8617843c381c3037209bc75b81011c4633fc1898901128a073413cc5012c3d09be9918cfe839b39dc75e84650a7a168c2ad41c3aa823242024c0491d8a1a4c18388672b021b941d481c30b3a51bc32d87030105070e16c83ac82d70bbc1da83fb02d6208a01fc0ad0a2258142e1803e82db1824200930f26a60a3c0698573131a082c1cb958882d30b64372963e809336dc3498ec5009205a40b68d3307f6219c1d087a720863eac6bb8d5b223e11940e182eb0dca412c9b4814508760c920e1d2970d1e0b040e1416d8d263b140248169039a0f7c2f9818102da3b244048409058608f404e88671be6))))) (q (q (q (ReplayFast.packedGroup 6 0x22408b81bf043e0a4c14e8e4e843f044404480fb022e06fc6cf8e55043e393c0b1829d837e040472b8e51006f168401b421f81f60dc40df821f2c3e03440a985a90d4d087e7278181043e09bc6a3421f9ce238446a98807119e103c0dbc2f10799045e6358089022e324c0b5c085080603ca08bc089022203ec0428c9302d6325c08b8c8d192a30cc62e82c320f9046e1bc82a6822f02140b5928903fe14cc07d8c4f188e30f44678379135e087c4de82c1023606dc0cb9612811302240df8116850b398c80a8e68822f045c72a426f9c0e39442ee8f68822f1c4c1af40898222045c05f9485052605240444117810a045c99185cf192614cc389910302571f84ac0411798d604446498533192e0d54b0980d1032e045c62282c31865046e33b92730236312208bd28901f6045c62e83db05e20de4206844112460f4c647811b8f6e151ca26411781f60f6c3898c3d06f21034624961d0772219c228411185a2035414e40858236055408b83eb0602046c15b82270b8603541688381085204ac16c81550c5209bc1988111042e143c074808508e21d5c1cf426f8236055426e423f81aa0b4416c81e788e62d942b9412b980e046e180823f01f60b4406a814f029209bc1d0823f060203ec168814f0852062c08d817d021a093418d9580823718a411f830101f60c641d082d10292053c11385d10a3603541c084292c3a062c0aa887702fa046c086824d050a1ff49a6812b03ce58a218cc6a101aa5804105c2270b86209c433820b0a75079e0f382be847f1a9411f426d8a4a33b2102c20519d1082e1d0817b02fa0b4c80686e9041608e4086832b019e0abc194423f822e055431b4205837e30a2101cc25037e33920e6cce7037e309a0d5c60519c50556180815509420ada0aac3ef060205549a780fa82ab57d46808117837a045c5ee86a5037a06ec6358117863206f41018bdd071e04941018369039a06f408b8155070606ac6a48e471cc238242d88e5a83570e3c0e68203022e0e0c0aa81bd1ca217247034117abce02641d08117024a0da41fc81bd0c26060c7388d531c9a398c40381550706541c7088e69135e26e4208813b0b4214f445d895912aa0fa413681ab040a16242b0823f0d6635621c7c1bd037631ac101c30107de0e6c1cc820307de0c041cd838f073357a415b438fabea06ec3508c9906024c4c0b983ef071e38940dd85c9195507360e68fb3039a0e640de81bb03b231c21ccc301117e216c1cc9301056d07360de8301086e163c1b49271024a0adc5f4807b17be07345f08bc90b9304ec2de458f886e161e0de85d2870f337c68e877b1a2105561c381548abb342c2d08d0e875b1cec42b83ad2659145e3c386e50ffd05e629b81788a27168467d450f80d63f32202c6130bad0ca626884d32bbe143c202428586520a1226dce2f0ef63b72211c8250eca20a21fdc62f18b50e264278c08865f30544268be0861b17245ed42f5861a2e3c7b78b7c839b1e9c240818907f6108c17a8389065e3ee434c81cc861b2e0c5c6950716ed09de12680cf09b602a404b42758b0e144a12cc30d181501962ff936526ee019428b4077841601da032c54100c907168ac81c504ee096413a45078c2219a2042c2d90f561e7408280850a0d155625492da8a434d1c09b44798d962fa20fac4290316091c0fa83f70cde148210bc739042d0f2e9b58479057103de1e580f688f30ad49a593490d8604120d7c073035d101612694ec856f03ec20282b7180d101632b83eb8bb62dfa177c6e9047109ce2d08c0082cb05945f2417382e6163c07d8cfd0376300c1018c8e82e7163c2ae80fb05de1b44270807b073209cc270807b02e61b4a1f4c23d04d909ce270807b073209cca4183ef05c209c46f2859114e909ce21b84e100f60e640b983ef052a309465c8273080a11e2139c1810aaa179411e809d07d216d468c89b9100e222c139826daa0e0fac37f826c8da31384afa807a85df163c17786d12bea06ec36a8c87073205ca36ad53d0da706ec6494173822e579c05280af017605ca368c2ef0b1e01ecac8860685df163c07d82ef2bea3402366c08b02f50bbe2c780fb2b862e2a136c9af136e050447182ef1dda09b2055d36901551a764278ec082f31b8c2698801093205e22dbc5b70ee918de31b8ce08c7f161472a460b837a06ec6374605837e30822c7c58f01f633f40de8e508b1f03ec2c78605037a182c31bc1bf183d182e1c1807a8c0b06f40df8369183d163e07d8ce10b1e01ec1c185d3837631aa2c7c0fb19c206ec366457599ca0b0c65c455d8aea361a019c469006615722bacbad01f632f40dd86a51889139669383f51a450e9662783f5188d055608b81552bcd0d1e62086e30a3a4da4353434184a200ea19ec369058d04861fd8f1e81f7048407d8d870c0a367a10cd485029218942168f732a2220340c5821910c21ebc1d38631276e06142ba860b1ec90226312818b011105aea4281490c4a10b47b984490a66065c07582ed0b1d03ee07d816b1be90a7e173903c836f006c00880d10ae505ae09080fb1bb20e9407d812128c6376207dc0fb0c6e05aa0d7c1b72a2e21120b5c0fb02420c645ee40fb82421a743028e5501f639620b3c6e309a605ec24c880081f703ec0b386a10da2211c20b880903020e842898e4f1a8e1e9c7a5863f07d2) (ReplayFast.packedGroup 6 0x112400f811101f6099401a80651d8604f4afa8d6d013606fc728409b863e31bc04d89c8827b007c01a80651d7d040e00f8065006a04446da4065827a14bc0f74035803e099401a811101f611240c381ff020657d40328d3d039f31740c08579037e09ba032c5332bea105c1f385e7100e138404282f10ef627044d8881b10321e1c3c6878b046630cc0c081cf10f2090c380898f088e1a8c095806484671dec4e085dd030204dc63541038206007c1328e248207007c22480850222099401a818719261dec4e089b1264e1e1c081823304830e9c17389a5074508ce1d387ff0dba0b9c27f41ff8222112462281ff2bea06fc6cf41ff822236e20c3c1871d9a0776afa81a9837e39620c3c449192d046e1ed80a3037e09aa076c6c701d900d6224801f010a00d407d811b030e06a4afa85330b8207bc72b81dd037e32820f7d61d2c3e0f0c18741dd83ba06fc61c813718c507760df8cac8353046c76541a59afa1f6c6a8419d98e61f6c6504187806a36ea08dc01f07ea4cdc08d81031d7e04f629f82788207007c01a80fb0892040c7128e55027a06fc61b413d87b60b0c05183b482730f6c0514103803e00d422481031b3d046e3d2830308ea14bc0d487190609040e0df8c4c806b089c16882770b9a053c0a48500803f00d400f9485029254442bf8115067d026e494811a803f00d427e801f1ad63ad401a819d003e05ac04480fb08920f8c04d8ebb020607bc4d741038206131c76c95f51cc1040e86b8e471d4e57d42c1409b833a007c3188e4e803f067400f8d47010f57d46b8401f833a00d427e801f1ca20116afa8ebe806707fc733401f833a00d40b5801f0066381c1f9829e806714f42d085e3011203ec2248191034a021c119877b0b7a27044e2813d0272253c4d885dd0382233c0c388bd165e3a7c20d81dd020611a404d8033008908ce72c822dabea3b32043c53d0b42178c6d6863101fa39643bd89c1129e157c3c396151ca9007e01a816b011236440ce80350112367c1f9841f010e36f42de8135003e53f408a857e833b00d40ce8d6b02d6022407d844909fa08cc7158dbf1d460de411683611da508ce0b5808901f6112411982411c3e0b0c1ed837901463b741b08ea8848302240b580fb1b5a4d4c07e809903f2387a119d28907b637146c9877b0f82028c178837913860b044848dc306a208660fd904a833b00d427e819d1ada05ac04480fb1a7a08646ba8d7308b21dea10cc085034656046b8419d806a05ac04480fb09fa067410c822d1c420b0c83e8ec0845b02240b580fb09fa36b49a980fd013207e47104219811213f46da419d82d6022407d84490b4214f40ce82c3047a08641168e1b1c4e0c2c1b0422d85860f6c051907d1d9d08662f1808901f605ac6d6935301fa02640fc8e252c2a58443c386fb0abe1a2cb0341f9847a0b0c1ed837904820a9c18989250f0e237c7998480833b05ac04484491b7206746de8daf1b2236ec316877a833b14f42d085e302d6022407d8dad2c2a03f43c3855f12ae22341898d9082d70e540fc4089844e0b4406a85c30b9e053c0a481ad05320674016405d8c62325201ac089006a544414980cd00ba05ac0df86290432393a10fc23d081e133a0b5cc8d00bb00d4044805d037e0e04a8880cd1d0a01b4149862904321a9c72a405d806a5444066838105260224742862900ba0864635405d81f60f6c02e8c3318ba31141bc82c306c211bc42a8c9480bb03ec1ed8c431862316c161837920fa11bc6448857192500d60b581bf030200d404480851d763a5c727841f00ba03ec6b58db3082e08f4afa89ab099e3b2a0f7c9bd0ef6387a0b5c035191904de16180a386f2103201ac089190604dc0df80a30fb600d40b581ef0c6207fcaee8d6c83ff57d477041ef8fb63a620b5c7db02a302146f840358b4214f40a88101006a18c4afa8eca82a316843ed8507083e021407d82d101aa146c16b813501d2148c0a885bd1ba905460428d391bde25a44d58e048147054472c80a3075e02140b58e451a8e15ac4048e0703de367a051c0a31ca105ae07d80a31bb505460a880851bb20404404853d0b42183c0c0816b1c8a351c2d992ea82d718e44b98e451a8e22c497541518a7a16843078579030202147268d531bc24bacaee8101115e22cc4588e7112a225cc142863909c6245c7378867227104de14e813680bb107c0c5822705a2035416b85d1029e0524070805d045904de0448c83043e07fc0b18c93191e588406293230c1a054464b8c33026e148c640852502d631dc1ca886702cd04de2d0863912e226f447481370f6e311420b823d18d60b0c1ca829a83ff087c0428c531926325c0ff86330b4e0d1c6198c5d05e215ac40483e3047a0d7c4918925028226c44678c77192a14dc433911883ff3174619856b065207fc4918925137a26c441888cf0f6e0c7c1198c9486bf046c635423382a6166c433936904650ca61f18c6b188a0ca462e432b87c6310c6348c5b06530b0c1bc93dc843f022405180d50a36323c0ff8c830b42324c16c80e90a4618e44b889bd0cee325a048c40310ba024209bc13718d5022604483290c6257d475c821f01f61f6c195433182a24ca2195c32b1d7e040429e80351d950cae2d08ebe8653022414ed5f51925087e16880d505ae053c0a48117832e0382044c11101f6)) (q (ReplayFast.packedGroup 6 0x2140f18d191a1616d466988070f1e1bfc29e89af136a2544891829683c725a468141dd880e4cc203ac1510392007c04381e310aa4d4cac480990df634040b680750db6147c18b826d0b4a18ac4729607197905460e48150834b152482f40a3810e072400f8085037a06940ee8119076207bc05182192a0e26bc4de8cfd1a0a0e1466c4219999633c467c8cd705e20de47fa813502e9028e1ee8d1d1a2233541c38cdf13860bc41bc80a30f822424160821921b107be1ca86b083bb06940ee81c9003e021c04281bd1a260f7410f81ef062e14dc371851d0a3e14b405784830cb24db4927807301d205ec16082d906ee0e542058441124624944de89b103fe0e1a10fc9731362340c0ffd50706c6159c66541ef8ad209b49de8d070c71077600f80870c5207566d6810b26a6182440581892c2201d431381df0cca3d920e4c0870ae207220e7c78f119e4f942b141c99caa021c2b881a48357007c68141a5837a067600f8d00832706f4681418d810a340c40c8d0b0f1e334a0c3c0f10261058635382b102070bac081961282a3007c676413d803e32d2095c6e30256147a08dc5751989044615183bd0759040eac086e50b15021e00f808681db04c40c694a88137182c0d5408780ba01960de863680bb31ac0dd8636808b0bc41bc8ff4806b04643018ddf0ade1ea490d40339fae064c7bb401f80665444066842d0c4a3dcc00f83a9030900ce043805d008a00cc01a801f00f214241988e1d1c6634fc62f80650205021e02e801f00f214240df8c8e80bb021c019805d008a00d4198809b01da386c0818d3b2bea350a081c0fb020657d47124103830215ac0888d8c81db06fc043409b837e38ecafa8e10810f00cc0228035003e204c284833118ca0fec33d89ae80bb0174032c2270b86173428d80d50852011401a801f00f21424314810300ca06fc703405d808a017400f4045803e01e401a8033010e026c07d8509191e03b40228d7b2bea06fc6a540458826060407d81bf0236133c11e80451b41046e72495f51d5503b60c08d7f1d5a087c6e5409b810e007c2848151037e0672043c03301da03ec08d877b138226c420982f1013604f4a83808701da03ec019811b0ef6270404d82f1082604f44098672827b00cc40380fb07ce007c2848035136204f40c0887902c257d46d8823d1ac105866a2906b1b3904f6409813d0cfe541cafa8c36827b31a4afa8c86823703b407d809b006600d400f8509192e08b40c08d531c9a087c6d34111847a133a076c13d01360ce401a801f044e170c2e680d5085201e428486290206019472c409b867200cc2f38035003e142421883e1013603ec178837901da1f043bd89c1138627240df89b1121224a440d90d903f6044437f86a7186d04461958c3081db0de40df8c3b19160d84628409b803e00d42848429044e035409e85cd0b86040c22a4079ac3e034406680790d1d00ce00f80330662026c07681612bea383c0e48e0a81db06fc04d801f00660cc42848c5f030e318a04dc331006634f401a80330222026c0c08579003e0cc431481bf01da03ec08d81612bea09ba0b0ce3907ea383208dcd9907ea3632076c3310a1210a411380d50b9a170c08180651c0d026e00f83310a1230b404d8c6307ea316204dc01f0a1210c402e80fb0662073c61e405d8a12146c62e4033803e0174019809b034a0fd40c38d4a813706fc00f8509186500ce02e80ed0c22046c209801f013606040df819d02c217744e088310f6e3fac01983f5002e39920b0c54b03aa1f6cb0e853f09b205846d241d58cf236820cec339006a007c2848629085213cc11380d50b9a170c08180651ca1026e02e801f0a12026c0ce83f518de061eb0e853f09b205861dc904281370174076811b07c60bc400f850906f2058404d82a712460f4c3db8c93002e32520b0c50902a1026e284818b1892026c627415189e6323a08dc0fb09e60542076c01f00ba03b408d81612bea39a40e48e708237007c02e81bf01db14240c58ca3195a026e311961d02a614fc2cb944d09b2202c30083b901da177a02ec01f0a12026c14380fb0222017408d81bf1a8e107c4d58d7282371dec4e189090f820bc42078c3907ea30bc1bc811b0a520d4202ec1110ef62704404801f0a12026c14380fb05e2103c1f1906b026e060402e95f518e6219c89a85a50c66319c29b911880bb007c284809b081e0a1c07d82f102221dec4e0880920d606041f1813700ba31c2088c01f022207740b0c1bf1cde107c4d58ece8223142464b409b813604f400f854b022230ac27281bf1a41044604d813d0222007c0428161013606fc09e8d9f083e26ac6dd416187c61dec4e189090f82152c62783a5187e028c46d82c1189a04d4988963d213e560209ec11105e21dec4e189090f82104c00f860f08520b4406a8135029e0d4c883837703f6061412682d30569044619c8579006a007c042862901f610a411380d5011217342e1810300ca314c0df8dd8813715e404d81110662366a088c51b1c51026e00f809b1ba20fd41d88da7037e314204dc035003e10a411380d5011217342e1809b02070b6407480e1068a075439c87350eb61d5c1d481611005026e0448c97067218a40d4806585a2053c06a842905ae0e9c81e83cb01d203841de8581269a2fc201ac01f04ca00d40328e210206) (q (ReplayFast.packedGroup 6 0x101430b8cfa82670e74086841c81af002403282e501ae21740a08087072e14dc37184d30916057424980eb00de1cdca8b8c79026611720b0c2e501fe5444a4280d1019a1c440a4813f00b607da06bc00900ca0b940b08141010e0e5c29b86e308be03ac03780b90162029c02d80d7029205d4087818d890631e432c865b06b50516122843902890586032800905ca05041cb853705fa05820a0c00900ca0b9435382df075207b437286c928e211fc0e28c7680cb0024314806505c205046499591016a194c075853b05c202d40709591031a0e9caa1817b0b5e01ac9bc900c8283002417b806580120194aa080b50e62194c1fe819b26ea03f40e78dd90392060c72f8da31cda00dc20a8e6503ba233c4da88fd135e0f9c403878f05e20c540a081db04760b7422141c9839233840e7c065001202d41fe819b01fa4dd43989541039206f40e78d191a16233c3c78037136a343c47e831303bb0c24712413d8b4e04f20e7c1bd199901966358065039300240288c92815f183c05741ab80f62f820a8c01b02a1068e17281f480ef034c03b419d80f62fe201fc857007d065e1768358831f097c349418d87e209c20bbc7cb0a8905ce18082b682b30c040b9415180460a62014c531005100960de81cc80130094afa81510376002401288931925054601295f503390296b09808b21f5002605280091ae104f62a884b2814b57d4012407585fe0422004c0252bea002200fc6cd02f9002675c801f004a0e9c0be8115021600241f995e9010a168475f84eb061202944c985c50b8602ac17383a2803f01d400f81bb1919007e00f8cfb00eb007c00485a7062e01d40128085074e05f49e7814d0262013417382ee80eb01d400481bb081101d600f855d001300940048295004a57d401280750356002404283a706ba49ac17383a3067e09042c88201047101d60048025010a18a403a83a705ce424419f814d0262011c02680eb0d3e08e203ac025001201d464d813d0c260b9c8488135029a055c0cb80eb01c2148c062863912e2054445d83d482a306ec655413d827a0f8c00480751936009400f82e7212205340ab81970bae03ac291863912e626c40c6413d810a05640a84009804a57d4012817706f60024309818f02ee04f42f280250356073ca838969135e26f40d18ed11db60e140e441a3aa0e26bc403818307c6068c29e8ee31b8e106411e814105e20d7471841cf804a01d40bb80091dd63b8476c85c903930d747124009831e05dc03a813d004a007c1bd81910bca10c468981ab1a32541c4d78d1b1a1e29146858cc5137a14f40e0841710620a2411688bd0f721ef439684670011063e0bb802506f6021400f8cd302ee00940c78dfa83570fcc9a7418f810a37f470185c906ba375a0bbc085027a01d400f8177031e06ec64c81bb0c26060c2f28ca912d2068c29e8c9e8347541c4d788072a4e08b20c7cc251a325774685417782b2334a09ec0252bea009409e959100ea05dc7558085004a063cac88ea5004a0dec012959103460e3474f833b006d068e01295911c4a1724750418fab2237b20bbc025027a564400f8cf4827b0094afa80750da604f20acc1bb18ad04f600f8151027a340a0a8c01f010a334a09ecc251a1e342c0808036825703c40b74075886e009603a80251a8d02be2928158810f1b8c28f4075810e01d40f18025027a393a03ac0af010e01d4012801f010a054409e812b02ee0c5c29289690b4a020472d41778c1e184c67141598b4a25a209ec07502a2541c4dc8955136e250c37f80af003e0214103821e815f021c09e802500ea02bc00f808519ca3774736818307c6201ca8389af0612383420882f1028208f4848833f1b46055c147805682a302bc0128e56827b021c04080251cca0094727860f004a01d405785e5003e02142d0853d19ca060c6ee8e6d045a201ca8389692a4e26ba08dc6ff1cd902be0438085034656040128e5480eb00940e48e44804b06f409e81bd2122021400f808700ea05440c78ccd029a055c0d69609004a3434a8389af120a07fa012c07502ae021c0a681ad02b202bc042801f02a233341ee81770f1e06ac1b0833f0a5a015c07e811b004a32ea0d5c085003e01d4666815906f233620bbc18f035502be042801f00ea333418b817700ea021c0e780af014a0a3c0ee41cf80ea063c0438151003e58240e78d0d2a0e26bc48281ff04320d8402b8cbe84330ddc0bd41ff826a056466d840705e20de41a785291a15073e0439609031e05442f281c9003e021423285a7043208ccb04897312f226c449481ff039e0a9c02b8cc6839f4ca40e742198b4e05442328075031e17940e4801f026a056410c82338ac216e4681822d8a0a541a0e7c37706f2337c19d81ce8433007c042897112e624144d881ff19be101c1788379069e14a42da42078a4a179423285610b7613d20c7c08726a6063c03a41e382322664a5c804b014a077605d817482a306f40a840a38aae215485f4025804a077203ac08700ea020608c833e80eb06f403a801f19f901d605181510392007c1ee808500ea086442e81e30c6616842d28ccf1a1a0c5c0ff86ff0a6e1b8c4db89bb0a3e081c4a1892908c61f8466d84f9010209740ee41e3803e02140f18525043f04ac18b41e38c1e078a10cc0a3003e144c03a81c90e4a0544307801f0ad2) (ReplayFast.packedGroup 6 0x47a46d6403f8802144416c873b022200fc35d877501b64d4a01ac035109e01040c94035908e094c72a884704a62f7403688472c0a173c2e185cd0a221edc39d82d90082094c329932f00fe395c6ec8ce11c8a351c37f95850916381c01a813b1c9e1abc4af83d880ff02dc299872f017a071c28c8b810ee500d601a960880db0104423825300da01fc0de864e80ff01fc036884d02da302a036c06d00ff211c129827480db01b4423825302da2f72036c8472b12207c20086091016010412981890af218a4330819f0f3201f46d6821502160692020c84704a602241c082d10cc219c412c4037806e0102032ce8b004101860048bdc806f0084004803700c25644032806d0c3a055405c82ca80db05cc03c81bb16c10196004803700c203ec0f880851779018601080090c52018419e8b7b037a2eda030c0210a66002407d82d901aa1094073806d0172021201bd5c300420194299803700122f7400485da806f008414680fd016e0024030803701c6149c60040619d163022010c06106fe0184004807b0042570c608402180c202bc148807f001205cc5e1807f00122fec057807f0012024460c80ad0042060c00488090832305c1f380c301a22f4c5d081b7098903465c88687174d030e1ae8060812302bc03f80ad00c200840048147219e02d408380fd0122306c01b8c0e815f00840048606815b10dc030409197a61724606407fab86018600486570043010417580412b8600840048b8480430084004807b01220e0411380d505a2170c09a80650cea227c2398085285636b4056806100fd02b603d8bbf17822f1c2de8bb481230084032800900f6300c0048079012202b40048bf5001201ec134818f1812030c0578bad173630045ee867d0a7a13bc11640c3801209ca057c4b312d22e72056c009022603f460480371801024600493531b5a550404c80fd180e00240af8bad17362f740fc8bce80ff01ec6088be5183201160228e2480430084020c009180d00ce5f081bf16d90086ae18021001201ec31480330e760e041638b83170e433c1508b77171a02bc18b85371a3d00ce010800900f618a401982c717062e1c8678b77090e2e3417a80af0ca20c5a019c021001201ec0c582270852035416885c30b9e04d401990cf024a03940a880f7008201845e28bbb178e2f045c9868717690186004807b00fe01845fc8bff17b601145e64061801201ec03083971806541c4d789bd015e2f2c3bd8bf280ff2f5460d8be7008a304a030cba5173e2e5c0228b94808310046d68fb900c203a410b8041084500ce06a8009006601fc1cb8091037e2f6c0d58be7172e02bc5ec409180f62da45b68b5f16e602bc5b3407f85a204d4113860d01aa10a400482470346145415a872b03f601c403f815b00da01ec05681bf17d206ac5e487c1012102b65ba8b630896024617882da80ff016c070406d96c206fc5db4033801201ec0c5842901aa0b4401981e701aa01fa019c24703ca0c72010c00900f204dc0488b8510c6113c1bb802106de0ecc004817300f6065ca8894850c9601b40d98473019a04d43db80c3175a00cc40380ad17322da45e68181092102b65b58181173608f404e84cf23da0a2c8f8403397462f545b9818100661242048c1370122002403d90cf054202b45bf8b8316ee2e1c5bc8b8d0cfa02bc04c852d062d02b6301880d290a0394a888625085a2d94068846b0ab24ed43944091801205cc03d892b2a2203340568b6b037e0244004892b00f652140d7951101fe217438886df088a057406d8bd9099609fa056c42d0c4a203430080ef015a137c2354137ab8604f4032800900f22e14004817301ca121c09b8bff174a2ecc5f48c1b086a0d8209bc009028205cc0bc8bab17322f6c3338137179905e6004814102f206340ce8479268e0c320cec3e700122e6c09b8bce831b2e8c5ea8be707ba04da0bcc07b17522ec45c884ed0a42541a0a0c07b175e2f845cf8c13033a0f045e8823d0dfe0b0c127413da19e019400488730c8e2e1203cc17301f62dea032c4dd001301940dd80792bea002417083f1207a3402099c0872bbe560203cc07903760192076c85d01d901e603c82dd001101e600480790d5604f203cc07902663952076c0ed1f5501e603c800902c204f60998ce081db021c109817880f301e417e800880f30024364813d028204cc670800900f2021c371853701d60724058818c80f300140048065032201e407641cf8ad6369c2078e1081db176432f85e901da18e471e85a51ca103b64b889bd039d01e613c961d2c3e188c03c868f0b8a17542a383b9078a0344076805b105d073e72c8e571ca20e1470341c981d203ac06680d1016204fc33641418266219c004871502ba15dc17c86a70dca51c41928e3c827b04cc1988ce0826706fc03240d7804604ca032c1410c2604f400480d726ea02d403282e501d614dc29195410e62014418b95c3039100e63e8857b0071072672b8e4f0c2e37620a0c13d00ca002406b80512b86338209ec00900ca0b9406b80b501d6148c0de83fd0a9e4dd40cd853710fe55043988051062e050442e813d19960724667413d8012035c02887312a8202d41fe819b26ea153c03282e501d614dc43f8523037a03f40a0885d039e04f400480d7037a01449ba8cfa839f33dc68681c98b4e3dea0a0cccd1a06)))) (q (q (ReplayFast.packedGroup 6 0x7cc030c00907be012419f9091075203f4087811d0afe04fc0708099014e065445788b9137a26ec0308ee9072e00e474740618012212c4419273291e4c9c3db85171b010176004849a802f06e400b4039a1225604372877d0071014619f80a5212101160048c91007f00dc42f95870bee172c42c8225101a537c02892a3085a521432593c316ba05242a686f707ae00fc2014037806e537c75f40418efa4e1c8658174807f4a8c0eb8331067e0b7484883a9008a052409882bb1f5a411a01bc03700820e2c01f4051867e010c8484041a9be01440208ecc808b075c19f82dd212203c408e805b0d050106a6f8df500820cc4a6f9091026a0112028c03f006d01064258eca807f537c0dc8d00806f537c649400b820214f446789af1372245c445800b211900d6124843b006a0bcc25a92c2806b13048a04033801239da012cf6f103100866c6877b1b4d005e0048cfe801717b43c784e709d2154c1ec4009804a06fc0048b6b006e002c0108009004a06f41b4801700f200d45bd4017806e002401281bd0066002c010803f002e030401b8009004a2eb46018b9b0586048c0b18c0120fa2f3a01fc0090bb6009200bc0170012302201bc00b006d009601295c3180e00260058008806b13cc5e04033970a13cc60140258016018200bc0650017116c01a800b0c9a211c012801706ce00d400580331d1600fa019c847004a005c00583670066324c0dd8d00807f06f4101403580163952019c609113e028a00bc01700163afa012c63f0017002c01a803f109a00cc0658041004a01ec12d8df8808300d401980cb108e0144020807a80a30c04005803500660b3c01f884d002e0cbc35383a92b021b940b482d5041a1f84719936d010e0de41228e88807f00d400b8033019606ac01a8033108e00fc020c6a707525604372820d28de1674034865b010500e69c981c4806b002c4238025006a01ec299868504b100d64238025078e00cc01a82c90b8a170c05586a6806b211c00b8159004a0f1c35383a92b021b944008803284e0044b074033801609d2012c017001600fc426832f004a01440df8ca2804b0eac340884d1dc9002e423800b002e582c18380348017005c4238025001601745f081bd0066150c5c3400b804a211c314803900f60d9c15e83b9001500e600b8034804b005c42380410072009404d805d865a0af41e183b902ee069c3d18326804b00e4020805d109e009202ec04100ba00e600b8159007255041e44039802e211c036884f0072153c1dc82bd1d8100e601c8ec080db15c44238039007f005c7284039a1220af41dc8621029a055c0d681a1033617140b880ed007100d634e8e50802f116c00b8035064600fa021c015030d00fe72a801788b601b400b80350af218a422b8ef7007e05cc11f82c6807f005c423806d024200fc02181a9109a06ec67083010c520c6407d4043806a010c4268c6a8087211c03680170f4e1ecc01a8121007e31d464e8b7519160e847d5911f18fe149423283a1108e1ecc1808629037a10f4102928f041603ea00bc017109a00fc01a83b4802f2f74423806d00861e947f3804300da005c988820f0f4a4cdc300803f0af245f42a084850d4d010e423806d06ea04cc01a806d108e01f40dd808105d61a9c372807f0e360ffc190871505920b7c3cc876f0b86010c1258281014e036c31b8085827e06c203fc6cf006a15f47278e3d1a8e01fc722408180da211c17583a9018e1b942db90fa80ff14f42328dd902020784975407d806a31aa037d207020501b613a803f807e00d42448bdd007f00fc01a8586807f01b401f8035042212541838847087e06fc21986370c964f0ca8894850f6e1cac0628135191a30cc62286af084e510a036c82b007e204c42889cb1182084405f849503b2211c0e08e4519c2351c7278dd90c96521497587b7026a108201fc03f037a00d42e9803f908e00fc783803519c2213c0e6406380de038201fc847006a00fc670884f1a0500fe07d81610602132201ac8472b8e018c03f8661007e00d403f817300c6211caa0807d00d901fe031803f2a8200d41d89271108e01f4036881f2b121e6410a8dad02164d4c40585790a9202843c386290c4e03ec0b58e55109a38ec0408dce80db211cac4881f0f0e3d6c23b8e551c4a06f46628cb919a60de403f4063908e00fcac48609101606242bc862900c60bb404682830696264ca7f808907ea416c07a84f080c7018c036859f010902261d881d4810b01b45ee408186f201fc6ba406380da195c01f88471eb601b401a817300c61824164881f0f0e2dec5bf8b7716f22df4a1c807f87b64d4c6d6809901fa099a036c03f00a3211c30482c90d7d00fe028803f0a5600fc02882fb02c9014601f884700a249ac096405186f600fc2c28e55007f00fc02895c304b10146afa8275007f15c401f8389007e0ecc5ee403f807e213c0c9803f109e00d442380fb0e520aaca42864b00a2544439581350f6e0314219843f1b7635cc3628e26807f00d401f804185561b0201fc17f0d4a211c01f85370752059a01fc317010218d41d98e4b108e395c6ec8e451c9e1e3c232853d0ab625344a888bb136a22ac6a3889f05ca02d42e180e115e603147e48e06806b01b401a8e8b108e00fcac4881f0d2a1004215880d03123ecc15481270f32042485f932d2896) (q (ReplayFast.packedGroup 6 0x2440b786910426006c03580c50cc500f60008045007a010e04e817b018201cc095403d808a00240608001013a05ec09a82d305d60b9c16e80430e4a017c03d811904c600c4712811b00ca01a4024803d0306202442580c706f21f046b884911b99017e16e872505ce029401886a100b302c472a404985ba0b04034811b007a389409c8ebe80030004022403190fe037a003ce9d10ca3b2a000c00905d6027416e8311000e046c03082dd013a002418882eb000e019405680690c32046c00080dd05ce0b4c024817b02ae04d4060861b0bfa07441c181150d2e00f405d81510baa02ac02c823516021ffc3db88311386242446d8e24800f000406e80090a6a0b7417583110e4a05ec0ab80c10c360b4c00385fd03a2078c08a83cf017605442ea80ab00b208d458087ff0b26017c8e191d501f6476a003c2dd05d600241888725000e000429a809d05a60b9c056842f02f605340ab861b013e17dc35081852b5e14fc20180ab00b208d42d68031012a177a04fc0c110fe027c06fc05f2386475407791b2813f020c9b48499040208d202fc05f258a03fc958405f806603cc96e400185ba0bac00483110e4a030430d857905a6514402f8645011a02ac061887f01be08a43f587f101ca027c00091cf25ea00cc95f4001822604bc8c8918b0002477a097c109020e4b12089d1a702124a52072c2eb014b027416e80a481bf030443f803480b34e343f585948087002404e8869001a19141a680df00b205ec06093530085029608d806180ca06e4030409d85d604bc089800905ce0b7474e85f3026e301c1c5833f07524d5c1f680fd1ae202740ca88af117226f44dd80a50c8a503442395071dc23bac3bd8e38814b044c0978e9d0be60b741738009180e0e2c1f6833f01fa0ea49ab8d71013a065445a8943115e26f40eb81370322187c291853501be03741b28133036a02c408f83c5021a025c26b80a101ca13dc4238ee1014a136a09bc009261a0112099c2e71ca904be0fe800882270bac0898c9282370b9c16e8d4f02363a72096c3df0c91047e08f80b0824f46640799278824b03fc077919482470ea411c4121a3ba042c8dd4117a2e245cc0779174811f023c28184de816b0ea40224053844203a200ec2dd07ee07a41ce801d0136447c02980b48227002430f836b001217f430f80df01ba095a061c6e90185044630d85f70c864ce43f980c0818f031c73240e5813a1bfc27d40a18b8e0282044c08901c902d616e80b4806712e4019410f897600ca085c4b70065042625a8032820f12fc01941038b4600ca080c4af006503fe256803281f712ac01940f7895200ca07ac4a5006503ce251803281df127c01940ed893a00ca073c4c300650206218808081cb14c4a78406f821601ba058c431001500ee058803a81af0ea47b0401d803a035a024d289039d0036006804881ab02c435b40d180220cca063c4531dc101e6348804e804f00cc01393b100f102b605680c6819712c401940c7807e00941d4885d2c1902b6097885f0fa2487405682cd266a15b2062c535011a017c6ef811509060cd2061c53502f605f404884d504260aba056c61b015903060be8044817f03d407c80b8817b21a402440b982ea0112049c1df09be024c07040b580b609ea00fc01f01d500d601a84d5006502462698091006501fe03f8032815f071401940a588ca00ca051c53f241100ce73c94df006502862e7864280b321a43d2901102864d6402c8644813714d40524095812a0f5a048c0910142026c05191be814b029400f80e880031ad400040ada9a2190a052c53501d5028e05084a723a50286048809b097a12948e0409b898212fc2aa409185c625fc26184ad25ad02362e2955881132e0411540878ef2113203fc07f06fa08742304083919a568400e801102f605d41d08130810317ec00682a5001501fe1be807f096a12748e0407fa36212a4957407d8b8e53ba03dd5f70089009e01393992331009e01384b9095a49da03cd07100f249fc261928080f312b4257928480df075c30f85fd051e04542bf825680db19647da40699b0a17ac75940658caa33d2030cc3722aa321a02ec7ff2a661b8411840538162014a000c3430ef209843e38001134e2364a464009801207ca024c009009101160048692807f0024602403b85ba03aa01cc80f102200ea00bc85f002e10ac1db4017891e57ea005c009007e32440308009001600fc0248017004b0024762401790ba0584264400b801200fc024800b002e329c7738eb1004a06e468b40258012012402e401780120f840058017007e01240228039194a3b7c6ff83e51dd23b542fa878f004a0cc471a405d8d92100c02e4039807e1a9c9b5803880bb1b2429986a701e601bc1aa4045801200fc3548009007e005c0f983a92b021a9c372936b08be214c022400b8012005c01f804900ba3b9c6528edf1bfe0f947748ed5100e17c40c086150015017601f8017001213840f983a92b021a9c37295df26d6021c0a28e76808b051418b40178012005c01f804900ba3b9c0228eb080bb002400b803f03e60172030c009007e1a6a02ec05d00c206e403240618bea0cfc08e810f212201840a7857f022d01960048d15008a33ca01cc00900a2117c29980391ce901760048ca5190a01162998050802f00fc02e8009007e011400b85f309c2) (ReplayFast.packedGroup 6 0x11ec027847f0172030405b801a800f001400080a5004a0384067806d0012002c0228003800a000407080a1014a0cfc84883a9000e061403c8019004e00f40f5843f006e000c13f400b800a000405280250dc200e407080cf00da002403380b3008a015c19f90910752043404080f100ca002c20182ad041202b483a8074801300042878076800f02840528001067e01e421c800c800b02940038009015a001498f8093005300440008029001900960218024800b001c0498004800f001c04a80ab01120024052802b005e00c4008402f8166001c01580ab01120294017803181060112017c00900860294000800d087e3952015c095000b0024052800500be018497f810f25990016052800900020014014c043087e00960598e54803b02ec0224007814a008c04c87f7000e56840244007803a008c04c87f700d202f40048043014a000400680df1caa10e401e80450086395405080c1008e05ec00380db0142010c0528c93037234040428153014e3afc08f810306ad001e05780068047011405080a50175007605280a100060262004d3bf014a02840008009002b00540224009a72e196c0478659123a4e4caf193850a1602b405a853f001206241df83d104fa48ea00ac0a1014a0092009c0a1014a004c00180de80270294008c037259a00c48ec40038152000a002c07d24f64a14019919a800702f437d8847000a00ec04a80110082004c00187f7004a005400dc39308e5000e05e865d00761bec0008003012601ec00480410046004c2a48725015e01a406081990036125c0f480590251006e06080af000208bc038805b01c216ac00d805900a9006e08e8044802700ec37d80010006024c03d80090082008c4238005017a0254008809f125e1c94057825501461634871802700c61a343fb87f10e3e030401486eb008a4d5c0ab80d5003a03840988013005e07ac143804b00e6006c0158033256e4a3491c86ad007d00ae08b91ab2342461421c802a80e703fc07791b92306467c359803e809700f421c82c511ea23e49c883732b2a490c69891888047024c01180f92c2e0022020c847000a02f401d80950022024c37d80010006197403d8009017e01042a480b9009615943468062809702e402780630fee01260bd80448083211c00280bd0076025400886fb0002000c051859b21c61fac03140118df600040018725015e16bca2b938500f6028c00880730f8601140bd81750742010201dc0bd000216bc10d8049007601fa024c04928c900ee05e87250d1a00ec23f80218042012c01080c3235e03b48df40c580020ba4074401ba5be006c01991c48187008407b81092559028e05680ab014502ee01283a900021232020c041026202b405f8598804b00040319393024500260048024816f0444012401d803a009204dc09b004902060408024811b0234012406f80de009200bc017004902d6ad78024816719ac01240afa9a60092056c61b004902ae2fb8024815321c401240a58a6a0092050c5310049027e42f8024813b191401240998c86009204bc6410049025631e8024812718ec01240898bfa0092043c5f9004901f603e9279021e466203ec0e70216465203dc6f1012501b635e9471066e0ae2034c8750049018e26880ae80a31b0c9c2800100c500fe0e58689010e5652006c00d007e049493b403f801a04940199196804b009401f804300a10126000804880cb08bc11b804d2bf901860738033259d017e09091d88097041c07a80cb2355012602580ea8087010c2998537008a1b94ac09393015d010e29b9471000214e4825803e805b00040754029805a00a201ed1a3252203cc94c4037806e03fc01992b8806f472407791ba805b00b48db80ef238d00c607992e4805b03fc01992b480534b2497080f323ad008601092bb235a03fc9554021804200cc07992d4804346f407791ca801b049c93f4009908e18f42864001801a002400080210a62191405b83490ece301a010c09d001a2e140068b6b037200f2006c009000200a403d80090a62390400685bf009202a405986a100620244374910c801b0024298846d0c8a00b4350804918f200d434682dd0fe208a437d80d90132010c42385f9289e0b9c1d0800d02f6453c6c793510446074c15f80211382237c4d8803700be311201bc1b9291e395a010c2e702fa03f404e82dd006e00840dc8c44806f017c472888b1caa04b401b8c9280bf35c4b038e54804300847284049801214c401686a10bf2513c04e82dd0692038c024801301121ba400684d300da493a024c0090a62038c13b80d30bc1010e016809d1a0100c6aa9839d1cfa0432016c0090a6250da014c009000214c43228871001200042fc853105ba01f4014944f01a23e44374809126d6035a014c0090a6217e4a278029016204ca00ac0af28ca0052000c001005a002403d80450722030c994955307224c9418482eb0efa00340e180a5006100de0ca81b90bde33ea016c009000208940228001007a0e44004931b02964ca418480c1006e07bc0d681150086222423e802d0efa0eec1dc83bd015e088c1b6952901ba025c3f580a08087030c004403d85d604ca00dd2c7256603fc8da4015802a006c07d810123a9006e8e180e725b900568ed92fd01fe4b9a000c0b50012011404e82dd000200f429a817d02f6010c0788015099a))) (q (ReplayFast.packedGroup 3 0x1e0018034800b000c0008097015a014a001c02300060284052869100f20cfc00440038006002c05280288007010c003800b001a00543fb86e10d72005c9a58105004a001400080e10182034c06782b10566019c11780450636013400195fc801b001c0218747014a002c04f80288017001c00280a500a1001e0508007014a0072003c6dd0dc2001c02180a501660014050800101c25634022833f21220ea403c806b001a395421f84390026003c008803d0df6024c3f880bd00163afc081801900de033408680b080331bec05980431caa02846808915019206e41288c9300ba02bc1ab400ba6ae41d41a080c88013) (q (ReplayFast.packedGroup 1 0x3a40038003005a00240028091013a00043fb801f0089002605580872bc5001e0018001000e0274046802101d200b406280ad0fd61fdc2cc808b0181) (ReplayFast.packedGroup 0 0x450752000404d80030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36408 : (runProg 6 (evenMask 217) (s36408,get4 s36408 0) p36408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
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
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h39 h56 h68 h72 h80 h84 h103 h108 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36408 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 (R Z3103 u108 108) 124),Z6288,(R u1 Z3 1)⟩,⟨(R Z957 u20 20),(R Z4114 u12 12),Z7136,(R Z957 u20 20)⟩,⟨(R u93 Z1536 93),(R (R (R Z5029 u12 12) u39 39) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2361 109),(R Z5648 u56 56),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3324,Z6470,(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1145,Z4384,Z7654,Z1145⟩,⟨Z1762,(R (R Z5157 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u49 Z2527 49),Z5772,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z478,Z3569,Z6596,Z478⟩,⟨Z1307,Z4584,(R Z7825 u108 108),Z1307⟩,⟨Z1951,(R (R (R Z5288 u39 39) u56 56) u103 103),Z1951,Z1951⟩,⟨(R Z2757 u56 56),(R Z5964 u68 68),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3774,(R Z6778 u68 68),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R Z4927 u12 12),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨Z2203,(R Z5499 u56 56),Z2203,Z2203⟩,⟨(R u113 Z2933 113),Z6118,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3205,(R Z6374 u108 108),(R u65 Z27 65)⟩,⟨(R u84 Z1020 84),Z4186,Z7352,(R u84 Z1020 84)⟩,⟨(R u93 Z1583 93),Z5067,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2420 109),(R (R Z5681 u39 39) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z269 u8 8),Z3385,Z6500,(R Z269 u8 8)⟩,⟨Z1180,(R (R Z4439 u39 39) u103 103),(R Z7717 u108 108),Z1180⟩,⟨Z1821,Z5181,Z1821,Z1821⟩,⟨Z2574,(R (R Z5795 u39 39) u103 103),Z2574,Z2574⟩⟩,⟨⟨Z502,Z3613,(R Z6632 u108 108),Z502⟩,⟨Z1347,(R (R Z4627 u39 39) u103 103),Z1347,Z1347⟩,⟨Z1976,Z5420,Z1976,Z1976⟩,⟨Z2782,(R Z6000 u68 68),Z2782,Z2782⟩⟩,⟨⟨(R Z721 u80 80),Z3850,(R Z6830 u68 68),(R Z721 u80 80)⟩,⟨(R u124 Z1455 124),(R (R Z4962 u12 12) u56 56),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2243,Z5536,Z2243,Z2243⟩,⟨Z2979,Z6168,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3260,Z6408,(R u1 Z44 1)⟩,⟨(R u29 Z1051 29),Z4234,Z7531,(R u29 Z1051 29)⟩,⟨Z1628,Z5105,Z1628,Z1628⟩,⟨(R (R Z2483 u80 80) u108 108),Z5712,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z293,Z3475,Z6535,Z293⟩,⟨Z1201,Z4494,Z7747,Z1201⟩,⟨Z1837,Z5229,Z1837,Z1837⟩,⟨(R u113 Z2612 113),(R (R Z5826 u39 39) u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z534 u12 12),Z3671,Z6658,(R Z534 u12 12)⟩,⟨Z1368,(R Z4679 u56 56),Z1368,Z1368⟩,⟨(R u109 Z2115 109),Z5449,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2834 u103 103),(R Z6028 u68 68),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),Z3882,(R Z6850 u68 68),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨(R u93 Z1488 93),(R Z4985 u12 12),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2312 45),Z5567,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3018,Z6210,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u124 Z3297 124),Z6440,(R u1 Z100 1)⟩,⟨Z1111,Z4332,Z7596,Z1111⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5133,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),Z5736,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),Z3530,Z6565,(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨(R u72 Z1241 72),(R Z4540 u56 56),(R Z7779 u108 108),(R u72 Z1241 72)⟩,⟨Z1924,(R (R Z5260 u39 39) u103 103),Z1924,Z1924⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z5858 u56 56),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z556,Z3725,Z6694,Z556⟩,⟨Z1396,(R Z4908 u12 12),Z1396,Z1396⟩,⟨Z2161,(R (R Z5473 u39 39) u103 103),Z2161,Z2161⟩,⟨Z2877,Z6070,Z2877,Z2877⟩⟩,⟨⟨(R Z904 u20 20),(R Z4078 u12 12),(R Z6876 u68 68),(R Z904 u20 20)⟩,⟨(R u29 Z1504 29),(R Z5006 u12 12),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2329,Z5607,Z2329,Z2329⟩,⟨Z3044,Z6244,Z3044,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u45 (R u29 Z3121 29) 45),Z6352,(R u1 Z9 1)⟩,⟨(R u84 Z967 84),Z4122,Z7207,(R u84 Z967 84)⟩,⟨(R u29 Z1555 29),(R (R (R Z5034 u12 12) u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2365 109),Z5656,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3334,Z6478,(R u1 Z206 1)⟩,⟨Z1152,Z4403,Z7680,Z1152⟩,⟨(R Z1787 u39 39),Z5163,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2531 49),Z5778,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z485 u12 12),Z3575,(R Z6604 u108 108),(R Z485 u12 12)⟩,⟨Z1316,Z4595,Z7844,Z1316⟩,⟨Z1960,Z5293,Z1960,Z1960⟩,⟨Z2768,(R Z5976 u68 68),Z2768,Z2768⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3797,(R (R Z6799 u68 68) u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 Z1443 124),(R Z4932 u12 12),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2212,Z5514,Z2212,Z2212⟩,⟨Z2952,Z6131,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3209,Z6382,(R u65 Z31 65)⟩,⟨(R u84 Z1028 84),Z4198,Z7376,(R u84 Z1028 84)⟩,⟨(R u93 Z1593 93),Z5072,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,(R (R Z5686 u39 39) u103 103),Z2435,Z2435⟩⟩,⟨⟨(R u72 Z277 72),Z3422,(R Z6508 u108 108),(R u72 Z277 72)⟩,⟨Z1187,Z4450,Z7732,Z1187⟩,⟨Z1825,(R Z5188 u56 56),Z1825,Z1825⟩,⟨(R u49 Z2578 49),Z5801,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z506,Z3619,(R Z6638 u108 108),Z506⟩,⟨Z1352,(R (R (R Z4634 u39 39) u56 56) u103 103),Z1352,Z1352⟩,⟨(R (R Z2052 u8 8) u39 39),Z5432,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2786,(R Z6008 u68 68),Z2786,Z2786⟩⟩,⟨⟨(R u16 Z732 16),Z3861,(R Z6838 u68 68),(R u16 Z732 16)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z4968 u12 12),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R (R Z2265 u12 12) u60 60),(R (R Z5543 u39 39) u103 103),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u124 Z2986 124),Z6184,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3267,Z6416,(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),Z4246,Z7540,(R u93 Z1076 93)⟩,⟨Z1654,Z5109,Z1654,Z1654⟩,⟨(R u49 Z2490 49),Z5719,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3493,(R Z6541 u108 108),(R Z321 u8 8)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z4510,(R Z7751 u108 108),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z1850,Z5234,Z1850,Z1850⟩,⟨(R u113 Z2616 113),(R (R Z5831 u39 39) u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z539,Z3689,Z6666,Z539⟩,⟨Z1375,(R Z4696 u56 56),Z1375,Z1375⟩,⟨Z2133,Z5457,Z2133,Z2133⟩,⟨(R Z2838 u103 103),Z6036,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z830,Z3886,(R Z6855 u68 68),Z830⟩,⟨(R u93 Z1492 93),(R Z4991 u12 12),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),Z5575,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3026 124),Z6218,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u124 Z3302 124),Z6448,(R u1 Z104 1)⟩,⟨Z1117,(R (R Z4339 u39 39) u103 103),(R Z7617 u108 108),Z1117⟩,⟨Z1730,Z5139,Z1730,Z1730⟩,⟨(R u113 Z2514 113),Z5742,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R u72 (R Z404 u68 68) 72) u80 80),Z3536,Z6572,(R (R u72 (R Z404 u68 68) 72) u80 80)⟩,⟨(R u84 Z1245 84),Z4551,Z7786,(R u84 Z1245 84)⟩,⟨Z1934,Z5267,Z1934,Z1934⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z5865 u56 56),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z561,Z3735,Z6705,Z561⟩,⟨Z1406,(R Z4912 u12 12),Z1406,Z1406⟩,⟨Z2180,Z5479,Z2180,Z2180⟩,⟨Z2882,Z6082,Z2882,Z2882⟩⟩,⟨⟨(R u84 Z920 84),(R Z4087 u12 12),Z6951,(R u84 Z920 84)⟩,⟨(R u29 Z1508 29),(R Z5011 u12 12),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),Z5616,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3082 124),Z6256,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 (R u93 Z3151 93) 109),Z6358,(R u65 Z19 65)⟩,⟨(R u84 Z971 84),Z4138,Z7264,(R u84 Z971 84)⟩,⟨(R u29 Z1565 29),(R (R Z5043 u12 12) u56 56),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2385 45),Z5662,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3352,Z6486,(R u65 Z232 65)⟩,⟨Z1158,Z4418,(R Z7690 u108 108),Z1158⟩,⟨(R Z1812 u103 103),(R (R Z5167 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2551 113),(R Z5784 u56 56),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z491,Z3585,Z6614,Z491⟩,⟨Z1327,Z4603,Z1327,Z1327⟩,⟨Z1966,Z5301,Z1966,Z1966⟩,⟨Z2773,(R Z5984 u68 68),Z2773,Z2773⟩⟩,⟨⟨Z671,Z3811,(R Z6813 u68 68),Z671⟩,⟨(R u84 Z1447 84),(R Z4952 u12 12),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2234,(R (R Z5524 u39 39) u103 103),Z2234,Z2234⟩,⟨(R Z2967 u60 60),(R Z6142 u108 108),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3234,Z6390,(R u1 Z36 1)⟩,⟨(R u84 Z1037 84),Z4211,Z7500,(R u84 Z1037 84)⟩,⟨Z1606,Z5093,Z1606,Z1606⟩,⟨Z2452,(R Z5694 u56 56),Z2452,Z2452⟩⟩,⟨⟨(R u72 Z285 72),Z3452,Z6518,(R u72 Z285 72)⟩,⟨Z1193,Z4466,Z7736,Z1193⟩,⟨Z1829,Z5211,Z1829,Z1829⟩,⟨(R u49 Z2588 49),Z5809,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z510,Z3635,(R Z6646 u108 108),Z510⟩,⟨Z1356,(R (R Z4643 u39 39) u103 103),Z1356,Z1356⟩,⟨(R u72 Z2071 72),Z5436,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6016 u68 68),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z772 u80 80),Z3874,(R Z6842 u68 68),(R Z772 u80 80)⟩,⟨(R u29 Z1474 29),(R Z4977 u12 12),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2297 45),(R Z5555 u56 56),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2990,Z6193,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3286 u56 56) u60 60),(R Z6424 u108 108),(R u65 Z71 65)⟩,⟨(R u93 Z1088 93),Z4314,Z7544,(R u93 Z1088 93)⟩,⟨(R Z1658 u80 80),Z5114,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2496 49),(R (R Z5726 u39 39) u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u72 Z331 72),Z3500,Z6548,(R u72 Z331 72)⟩,⟨(R u84 Z1232 84),(R (R Z4522 u39 39) u103 103),Z7761,(R u84 Z1232 84)⟩,⟨(R (R Z1868 u68 68) u108 108),Z5242,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z5839 u56 56),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z544,Z3710,Z6678,Z544⟩,⟨Z1382,Z4707,Z1382,Z1382⟩,⟨Z2147,Z5462,Z2147,Z2147⟩,⟨Z2869,Z6050,Z2869,Z2869⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4054 u12 12),(R Z6862 u68 68),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1496 93),(R Z4996 u12 12),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2320 109),Z5586,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3031 124),Z6226,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u124 Z3307 124),Z6454,(R u65 Z128 65)⟩,⟨Z1131,Z4350,Z7638,Z1131⟩,⟨Z1736,(R Z5144 u56 56),Z1736,Z1736⟩,⟨(R u113 Z2518 113),Z5752,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3542,Z6580,(R u65 Z434 65)⟩,⟨(R u29 Z1255 29),Z4563,Z7795,(R u29 Z1255 29)⟩,⟨Z1940,Z5279,Z1940,Z1940⟩,⟨(R u113 Z2713 113),Z5935,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z594,Z3758,(R Z6721 u68 68),Z594⟩,⟨Z1410,(R (R Z4917 u12 12) u56 56),Z1410,Z1410⟩,⟨(R Z2185 u108 108),(R (R (R Z5484 u39 39) u56 56) u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2889,Z6092,Z2889,Z2889⟩⟩,⟨⟨(R u84 Z925 84),(R Z4095 u12 12),Z6981,(R u84 Z925 84)⟩,⟨(R u93 Z1528 93),(R (R Z5017 u12 12) u56 56),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2337 45),(R (R Z5626 u39 39) u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3089 124),(R Z6266 u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3181,Z6366,(R u65 Z23 65)⟩,⟨Z988,(R (R Z4159 u39 39) u103 103),Z7291,Z988⟩,⟨(R u29 Z1569 29),(R (R Z5053 u12 12) u56 56),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2398 45),(R Z5668 u56 56),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z247,Z3359,Z6492,Z247⟩,⟨Z1167,Z4430,(R Z7698 u108 108),Z1167⟩,⟨(R Z1817 u103 103),(R Z5174 u56 56),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2555 113),(R (R Z5790 u39 39) u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z498,Z3593,Z6625,Z498⟩,⟨Z1335,Z4615,Z1335,Z1335⟩,⟨Z1972,(R Z5308 u56 56),Z1972,Z1972⟩,⟨Z2777,(R Z5992 u68 68),Z2777,Z2777⟩⟩,⟨⟨Z715,Z3823,(R (R Z6822 u68 68) u108 108),Z715⟩,⟨Z1451,(R Z4957 u12 12),Z1451,Z1451⟩,⟨(R Z2238 u108 108),Z5530,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z2973 124),Z6150,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3246,Z6400,(R u1 Z40 1)⟩,⟨(R u84 (R Z1041 u68 68) 84),(R (R Z4223 u39 39) u103 103),Z7522,(R u84 (R Z1041 u68 68) 84)⟩,⟨(R u16 Z1623 16),Z5100,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2456,(R Z5703 u56 56),Z2456,Z2456⟩⟩,⟨⟨(R u72 Z289 72),Z3458,Z6530,(R u72 Z289 72)⟩,⟨Z1197,Z4479,Z7740,Z1197⟩,⟨Z1833,(R Z5218 u56 56),Z1833,Z1833⟩,⟨(R u113 Z2602 113),(R (R (R Z5819 u39 39) u56 56) u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z528,Z3645,(R Z6651 u108 108),Z528⟩,⟨Z1360,(R Z4659 u56 56),Z1360,Z1360⟩,⟨(R u72 Z2076 72),Z5442,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2820,(R Z6024 u68 68),Z2820,Z2820⟩⟩,⟨⟨(R u16 Z780 16),Z3878,(R Z6846 u68 68),(R u16 Z780 16)⟩,⟨(R u93 Z1484 93),(R Z4981 u12 12),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2302 45),(R (R (R Z5562 u39 39) u56 56) u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3011,Z6202,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3293,Z6432,(R u1 Z90 1)⟩,⟨Z1101,Z4323,Z7577,Z1101⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5127,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),(R (R Z5731 u39 39) u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z382 72),Z3506,Z6558,(R u72 Z382 72)⟩,⟨(R u72 Z1237 72),Z4531,Z7775,(R u72 Z1237 72)⟩,⟨(R u109 Z1905 109),(R (R Z5250 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z5848 u56 56),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z548,Z3716,Z6683,Z548⟩,⟨Z1391,Z4730,Z1391,Z1391⟩,⟨Z2156,Z5466,Z2156,Z2156⟩,⟨Z2873,Z6060,Z2873,Z2873⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4066 u12 12),(R (R Z6868 u68 68) u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1500,(R Z5002 u12 12),Z1500,Z1500⟩,⟨(R u109 Z2324 109),(R (R Z5600 u39 39) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3035 124),Z6232,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3317,Z6462,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1140,(R Z4355 u56 56),(R Z7645 u108 108),Z1140⟩,⟨Z1756,Z5150,Z1756,Z1756⟩,⟨(R u49 Z2523 49),(R (R (R Z5764 u39 39) u56 56) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3550,Z6588,(R u65 Z447 65)⟩,⟨(R u93 Z1287 93),(R Z4573 u56 56),Z7810,(R u93 Z1287 93)⟩,⟨Z1947,Z5284,Z1947,Z1947⟩,⟨Z2731,(R Z5956 u68 68),Z2731,Z2731⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3764,(R Z6747 u68 68),(R (R Z615 u68 68) u108 108)⟩,⟨Z1414,(R Z4923 u12 12),Z1414,Z1414⟩,⟨Z2189,(R Z5490 u56 56),Z2189,Z2189⟩,⟨(R u49 Z2895 49),Z6100,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z934,(R Z4104 u12 12),Z7029,Z934⟩,⟨(R u93 Z1532 93),(R Z5023 u12 12),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2357 109),(R (R Z5631 u39 39) u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6274,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 (R Z3104 u108 108) 124),Z6290,(R u1 Z4 1)⟩,⟨(R Z958 u20 20),(R Z4116 u12 12),(R Z7138 u108 108),(R Z958 u20 20)⟩,⟨Z1552,(R (R (R Z5030 u12 12) u39 39) u103 103),Z1552,Z1552⟩,⟨(R u109 Z2362 109),(R Z5649 u56 56),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3325,Z6472,(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1146,Z4388,Z7659,Z1146⟩,⟨Z1763,Z5158,Z1763,Z1763⟩,⟨(R u49 Z2528 49),Z5773,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z479,Z3570,Z6598,Z479⟩,⟨Z1309,Z4588,(R Z7826 u108 108),Z1309⟩,⟨Z1954,(R (R Z5290 u39 39) u103 103),Z1954,Z1954⟩,⟨Z2762,(R Z5966 u68 68),Z2762,Z2762⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3793,(R Z6796 u68 68),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1440,(R Z4928 u12 12),Z1440,Z1440⟩,⟨Z2209,(R Z5504 u56 56),Z2209,Z2209⟩,⟨(R u113 Z2934 113),Z6120,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3206,(R Z6376 u108 108),(R u65 Z28 65)⟩,⟨(R u84 Z1022 84),Z4194,(R Z7355 u108 108),(R u84 Z1022 84)⟩,⟨(R u93 Z1590 93),Z5068,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2421 109),(R (R Z5682 u39 39) u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3405,Z6502,(R Z270 u8 8)⟩,⟨Z1181,Z4442,Z7725,Z1181⟩,⟨Z1822,Z5182,Z1822,Z1822⟩,⟨Z2575,Z5796,Z2575,Z2575⟩⟩,⟨⟨Z503,Z3614,(R Z6633 u108 108),Z503⟩,⟨Z1348,(R (R Z4630 u39 39) u103 103),Z1348,Z1348⟩,⟨Z2030,Z5424,Z2030,Z2030⟩,⟨Z2783,(R (R Z6002 u68 68) u108 108),Z2783,Z2783⟩⟩,⟨⟨Z722,Z3854,(R (R Z6832 u68 68) u108 108),Z722⟩,⟨(R u84 Z1456 84),(R Z4964 u12 12),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2244,(R Z5538 u56 56),Z2244,Z2244⟩,⟨(R u124 Z2983 124),Z6178,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3261,Z6410,(R u1 Z45 1)⟩,⟨(R u29 Z1057 29),Z4235,(R Z7532 u108 108),(R u29 Z1057 29)⟩,⟨Z1645,Z5106,Z1645,Z1645⟩,⟨(R (R Z2484 u80 80) u108 108),Z5716,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z298,Z3488,Z6536,Z298⟩,⟨Z1203,Z4495,(R Z7748 u108 108),Z1203⟩,⟨Z1838,Z5230,Z1838,Z1838⟩,⟨(R u113 Z2613 113),(R (R Z5827 u39 39) u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z535 u12 12),Z3675,Z6660,(R Z535 u12 12)⟩,⟨Z1369,(R Z4680 u56 56),Z1369,Z1369⟩,⟨(R u109 Z2116 109),(R Z5450 u56 56),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2835,Z6030,Z2835,Z2835⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),Z3883,(R Z6851 u68 68),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨(R u93 Z1489 93),(R (R Z4987 u12 12) u56 56),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),(R Z5568 u56 56),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3020 u60 60),Z6212,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3299,Z6442,(R u1 Z101 1)⟩,⟨Z1112,Z4334,(R Z7598 u108 108),Z1112⟩,⟨Z1712,Z5136,Z1712,Z1712⟩,⟨(R u113 Z2511 113),Z5737,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z3531,Z6566,(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1242,Z4546,(R Z7780 u108 108),Z1242⟩,⟨Z1925,Z5262,Z1925,Z1925⟩,⟨(R u124 Z2671 124),(R Z5859 u56 56),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z557,Z3729,Z6696,Z557⟩,⟨Z1400,(R Z4909 u12 12),Z1400,Z1400⟩,⟨Z2162,Z5474,Z2162,Z2162⟩,⟨Z2878,(R Z6074 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R Z906 u20 20),(R Z4079 u12 12),(R Z6877 u68 68),(R Z906 u20 20)⟩,⟨(R u29 Z1505 29),(R Z5007 u12 12),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),Z5611,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3051,Z6246,Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u109 (R u93 Z3141 93) 109),Z6353,(R u1 Z11 1)⟩,⟨(R u84 Z968 84),Z4130,Z7247,(R u84 Z968 84)⟩,⟨(R u29 Z1556 29),(R (R (R Z5035 u12 12) u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2381,Z5657,Z2381,Z2381⟩⟩,⟨⟨(R u65 Z221 65),Z3337,Z6480,(R u65 Z221 65)⟩,⟨Z1153,(R Z4406 u56 56),Z7681,Z1153⟩,⟨(R Z1788 u39 39),Z5164,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2532 49),(R Z5779 u56 56),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z486,Z3577,Z6608,Z486⟩,⟨Z1321,Z4596,Z7846,Z1321⟩,⟨Z1961,(R Z5294 u56 56),Z1961,Z1961⟩,⟨Z2769,(R Z5978 u68 68),Z2769,Z2769⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3799,(R Z6801 u68 68),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u84 Z1444 84),(R (R Z4933 u12 12) u56 56),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2229,Z5516,Z2229,Z2229⟩,⟨Z2953,Z6134,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3211,Z6384,(R u65 Z32 65)⟩,⟨(R u84 Z1030 84),Z4202,(R Z7382 u108 108),(R u84 Z1030 84)⟩,⟨(R u93 Z1594 93),Z5088,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u16 Z2442 16),Z5687,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z281,Z3427,Z6512,Z281⟩,⟨Z1190,Z4451,Z7733,Z1190⟩,⟨Z1826,(R Z5189 u56 56),Z1826,Z1826⟩,⟨(R u49 Z2579 49),(R Z5803 u56 56),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z507,Z3620,(R Z6640 u108 108),Z507⟩,⟨Z1353,(R (R (R Z4635 u39 39) u56 56) u103 103),Z1353,Z1353⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z5433,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨Z2787,(R Z6010 u68 68),Z2787,Z2787⟩⟩,⟨⟨Z750,Z3866,(R Z6839 u68 68),Z750⟩,⟨(R u29 Z1471 29),(R Z4970 u12 12),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5546,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u124 Z2987 124),Z6186,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3268,Z6418,(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),Z4247,Z7541,(R u93 Z1077 93)⟩,⟨(R Z1655 u80 80),Z5110,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2491 49),Z5723,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3495,(R Z6542 u108 108),(R (R Z323 u8 8) u39 39)⟩,⟨Z1229,Z4515,(R Z7752 u108 108),Z1229⟩,⟨Z1856,Z5238,Z1856,Z1856⟩,⟨(R u113 Z2617 113),(R (R (R Z5833 u39 39) u56 56) u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z541,Z3691,Z6668,Z541⟩,⟨Z1378,Z4702,Z1378,Z1378⟩,⟨Z2136,Z5458,Z2136,Z2136⟩,⟨(R Z2839 u103 103),Z6038,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3892,(R (R Z6856 u68 68) u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1493 93),(R Z4992 u12 12),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),Z5576,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3028 124),Z6220,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 Z3303 124),Z6450,(R u65 Z125 65)⟩,⟨Z1119,(R (R Z4340 u39 39) u103 103),Z7625,Z1119⟩,⟨Z1733,(R (R Z5140 u39 39) u103 103),Z1733,Z1733⟩,⟨(R u113 Z2515 113),(R Z5743 u56 56),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R u72 (R Z405 u68 68) 72) u80 80),Z3538,(R Z6574 u108 108),(R (R u72 (R Z405 u68 68) 72) u80 80)⟩,⟨(R u84 (R u72 Z1246 72) 84),Z4554,Z7789,(R u84 (R u72 Z1246 72) 84)⟩,⟨Z1935,(R (R Z5269 u39 39) u103 103),Z1935,Z1935⟩,⟨Z2681,(R Z5871 u56 56),Z2681,Z2681⟩⟩,⟨⟨Z562,Z3737,Z6706,Z562⟩,⟨Z1407,(R (R (R Z4913 u12 12) u39 39) u103 103),Z1407,Z1407⟩,⟨Z2182,(R (R Z5481 u39 39) u103 103),Z2182,Z2182⟩,⟨Z2884,Z6084,Z2884,Z2884⟩⟩,⟨⟨(R u84 Z921 84),(R (R (R Z4090 u12 12) u39 39) u103 103),Z6958,(R u84 Z921 84)⟩,⟨(R u29 Z1509 29),(R (R (R Z5013 u12 12) u39 39) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2334 45),(R (R Z5617 u39 39) u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3083 124),Z6258,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3158,Z6360,(R u65 Z20 65)⟩,⟨(R u84 Z972 84),Z4147,Z7271,(R u84 Z972 84)⟩,⟨(R u29 Z1566 29),(R Z5045 u12 12),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2386 45),Z5665,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3353,Z6488,(R u65 Z233 65)⟩,⟨Z1160,Z4422,Z7691,Z1160⟩,⟨(R Z1813 u103 103),(R (R (R Z5168 u39 39) u56 56) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2552 113),(R Z5785 u56 56),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z492,Z3586,Z6616,Z492⟩,⟨Z1330,Z4604,Z1330,Z1330⟩,⟨Z1967,Z5302,Z1967,Z1967⟩,⟨Z2774,(R Z5986 u68 68),Z2774,Z2774⟩⟩,⟨⟨(R u16 Z682 16),Z3813,(R Z6817 u68 68),(R u16 Z682 16)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z4953 u12 12),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2235,Z5525,Z2235,Z2235⟩,⟨(R Z2968 u60 60),(R Z6144 u108 108),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3235,Z6392,(R u1 Z37 1)⟩,⟨(R u84 (R Z1038 u68 68) 84),Z4218,Z7504,(R u84 (R Z1038 u68 68) 84)⟩,⟨(R u16 Z1616 16),(R (R Z5094 u39 39) u103 103),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u16 Z2453 16),Z5697,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u72 Z286 72),Z3454,Z6520,(R u72 Z286 72)⟩,⟨Z1194,Z4467,Z7737,Z1194⟩,⟨Z1830,Z5213,Z1830,Z1830⟩,⟨(R u49 Z2589 49),(R Z5813 u56 56),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z511,Z3639,(R Z6648 u108 108),Z511⟩,⟨Z1357,(R (R Z4647 u39 39) u103 103),Z1357,Z1357⟩,⟨(R u72 Z2072 72),Z5438,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2815,(R Z6018 u68 68),Z2815,Z2815⟩⟩,⟨⟨(R Z773 u80 80),Z3875,(R Z6843 u68 68),(R Z773 u80 80)⟩,⟨(R u29 Z1475 29),(R Z4978 u12 12),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2299 45),(R (R Z5559 u39 39) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2991,Z6194,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z3289 u56 56) u60 60),Z6426,(R Z87 u68 68)⟩,⟨Z1091,Z4316,Z7545,Z1091⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5119 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2497 49),(R (R Z5727 u39 39) u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3501,Z6550,(R u72 Z332 72)⟩,⟨(R u84 (R u72 Z1233 72) 84),(R (R Z4523 u39 39) u103 103),Z7767,(R u84 (R u72 Z1233 72) 84)⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5243 u56 56),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R (R Z2651 u20 20) u56 56),Z5841,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z545,Z3712,Z6680,Z545⟩,⟨Z1383,(R Z4714 u56 56),Z1383,Z1383⟩,⟨Z2150,Z5463,Z2150,Z2150⟩,⟨Z2870,Z6052,Z2870,Z2870⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4055 u12 12),(R (R Z6863 u68 68) u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1497 93),(R (R Z4998 u12 12) u56 56),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),Z5588,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3032 124),Z6228,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u124 Z3308 124),Z6456,(R u65 Z129 65)⟩,⟨Z1133,Z4351,Z7640,Z1133⟩,⟨Z1737,Z5146,Z1737,Z1737⟩,⟨(R u113 Z2519 113),Z5754,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3545,Z6582,(R u65 Z440 65)⟩,⟨(R u29 Z1266 29),Z4564,(R Z7797 u108 108),(R u29 Z1266 29)⟩,⟨Z1943,Z5280,Z1943,Z1943⟩,⟨(R u113 Z2714 113),Z5938,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z3759,(R Z6722 u68 68),(R (R Z612 u68 68) u80 80)⟩,⟨Z1411,(R Z4919 u12 12),Z1411,Z1411⟩,⟨(R Z2186 u108 108),(R (R Z5486 u39 39) u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2890,Z6094,Z2890,Z2890⟩⟩,⟨⟨Z926,(R Z4096 u12 12),Z6991,Z926⟩,⟨(R u93 Z1529 93),(R Z5020 u12 12),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2338 45),(R (R Z5627 u39 39) u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3091 124),(R Z6268 u108 108),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3182,Z6368,(R u65 Z24 65)⟩,⟨(R u84 Z1016 84),Z4167,Z7312,(R u84 Z1016 84)⟩,⟨(R u93 Z1580 93),(R Z5056 u12 12),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2409 109),(R (R Z5672 u39 39) u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z266,Z3373,Z6494,Z266⟩,⟨Z1169,Z4431,Z7699,Z1169⟩,⟨Z1818,Z5176,Z1818,Z1818⟩,⟨(R u113 Z2556 113),(R (R Z5791 u39 39) u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z499,Z3594,Z6626,Z499⟩,⟨Z1341,Z4618,Z1341,Z1341⟩,⟨Z1973,(R Z5309 u56 56),Z1973,Z1973⟩,⟨Z2778,(R Z5994 u68 68),Z2778,Z2778⟩⟩,⟨⟨(R Z718 u80 80),Z3830,(R Z6823 u68 68),(R Z718 u80 80)⟩,⟨(R u124 Z1452 124),(R (R (R Z4958 u12 12) u39 39) u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2239 u108 108),Z5531,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z2975 124),Z6154,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3254,Z6401,(R u1 Z41 1)⟩,⟨Z1042,Z4226,Z7523,Z1042⟩,⟨Z1624,Z5101,Z1624,Z1624⟩,⟨Z2469,(R Z5704 u56 56),Z2469,Z2469⟩⟩,⟨⟨Z290,Z3460,Z6532,Z290⟩,⟨Z1198,(R (R Z4483 u39 39) u103 103),(R Z7741 u108 108),Z1198⟩,⟨Z1834,Z5223,Z1834,Z1834⟩,⟨(R u113 Z2603 113),(R (R Z5822 u39 39) u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z531,Z3647,(R Z6652 u108 108),Z531⟩,⟨Z1362,Z4667,Z1362,Z1362⟩,⟨(R Z2077 u103 103),Z5443,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2822,(R Z6025 u68 68),Z2822,Z2822⟩⟩,⟨⟨(R u16 Z781 16),Z3879,(R Z6847 u68 68),(R u16 Z781 16)⟩,⟨(R u93 Z1485 93),(R Z4982 u12 12),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),(R (R Z5564 u39 39) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3012,Z6204,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3294,Z6434,(R u1 Z91 1)⟩,⟨Z1106,Z4327,Z7587,Z1106⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5129,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),Z5732,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z383 72),Z3517,Z6560,(R u72 Z383 72)⟩,⟨(R u84 Z1238 84),Z4534,(R Z7776 u108 108),(R u84 Z1238 84)⟩,⟨(R u109 Z1906 109),Z5251,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2659 124),(R Z5849 u56 56),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z550,Z3718,Z6684,Z550⟩,⟨Z1393,Z4731,Z1393,Z1393⟩,⟨Z2157,Z5468,Z2157,Z2157⟩,⟨Z2874,Z6062,Z2874,Z2874⟩⟩,⟨⟨Z883,(R Z4070 u12 12),(R Z6869 u68 68),Z883⟩,⟨(R u29 Z1501 29),(R Z5003 u12 12),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),Z5602,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3037,Z6238,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3318,Z6464,(R (R Z163 u8 8) u12 12)⟩,⟨Z1142,(R Z4356 u56 56),Z7646,Z1142⟩,⟨Z1759,Z5152,Z1759,Z1759⟩,⟨(R u49 Z2524 49),Z5768,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z455,Z3564,Z6590,Z455⟩,⟨(R u93 Z1292 93),(R Z4574 u56 56),Z7816,(R u93 Z1292 93)⟩,⟨Z1948,(R (R Z5285 u39 39) u103 103),Z1948,Z1948⟩,⟨Z2734,(R Z5958 u68 68),Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z3765,(R Z6763 u68 68),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z4924 u12 12),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2197,(R Z5495 u56 56),Z2197,Z2197⟩,⟨(R u113 Z2921 113),Z6102,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z936,(R (R Z4106 u12 12) u56 56),Z7035,Z936⟩,⟨(R u93 Z1533 93),(R (R Z5025 u12 12) u56 56),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2358 109),(R Z5634 u56 56),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3100 124),Z6276,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3105,Z6292,(R u1 Z5 1)⟩,⟨(R Z959 u20 20),(R Z4118 u12 12),(R Z7157 u108 108),(R Z959 u20 20)⟩,⟨Z1553,(R (R (R Z5031 u12 12) u39 39) u103 103),Z1553,Z1553⟩,⟨(R u109 Z2363 109),Z5652,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z194,Z3328,Z6474,Z194⟩,⟨Z1147,(R (R Z4392 u39 39) u103 103),(R Z7667 u108 108),Z1147⟩,⟨Z1765,Z5160,Z1765,Z1765⟩,⟨(R u49 Z2529 49),Z5774,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z482 u12 12),Z3572,Z6600,(R Z482 u12 12)⟩,⟨Z1310,(R (R Z4591 u39 39) u103 103),(R Z7831 u108 108),Z1310⟩,⟨Z1956,(R (R Z5291 u39 39) u103 103),Z1956,Z1956⟩,⟨Z2763,(R Z5968 u68 68),Z2763,Z2763⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3794,(R Z6797 u68 68),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u84 Z1441 84),(R (R (R Z4929 u12 12) u39 39) u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2210,(R Z5505 u56 56),Z2210,Z2210⟩,⟨Z2942,Z6122,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3207,Z6378,(R u65 Z29 65)⟩,⟨(R u84 Z1024 84),Z4195,Z7361,(R u84 Z1024 84)⟩,⟨(R u93 Z1591 93),(R Z5069 u56 56),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2424 109),(R (R (R Z5683 u39 39) u56 56) u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u72 Z275 72),Z3413,Z6504,(R u72 Z275 72)⟩,⟨Z1183,Z4443,Z7726,Z1183⟩,⟨Z1823,(R Z5183 u56 56),Z1823,Z1823⟩,⟨(R u49 Z2576 49),(R Z5798 u56 56),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z504,Z3615,(R Z6634 u108 108),Z504⟩,⟨Z1349,(R (R Z4631 u39 39) u103 103),Z1349,Z1349⟩,⟨Z2041,Z5426,Z2041,Z2041⟩,⟨Z2784,(R (R Z6004 u68 68) u108 108),Z2784,Z2784⟩⟩,⟨⟨Z724,Z3855,(R Z6833 u68 68),Z724⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z4965 u12 12),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2247,Z5540,Z2247,Z2247⟩,⟨(R u124 Z2984 124),Z6180,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨Z61,Z3263,Z6412,Z61⟩,⟨Z1065,(R Z4237 u56 56),Z7538,Z1065⟩,⟨Z1650,(R (R Z5107 u39 39) u103 103),Z1650,Z1650⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z5717 u39 39) u103 103),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z300,Z3489,Z6538,Z300⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z4498 u56 56),(R Z7749 u108 108),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1845,(R Z5231 u56 56),Z1845,Z1845⟩,⟨(R u113 Z2614 113),(R (R (R Z5828 u39 39) u56 56) u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z536 u12 12),Z3677,Z6662,(R Z536 u12 12)⟩,⟨Z1370,Z4691,Z1370,Z1370⟩,⟨(R u109 Z2121 109),Z5455,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2836 u103 103),Z6034,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),Z3884,(R Z6852 u68 68),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨(R u93 Z1490 93),(R Z4989 u12 12),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),Z5571,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3021 u60 60),Z6214,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3300,Z6444,(R u1 Z102 1)⟩,⟨Z1114,Z4336,Z7604,Z1114⟩,⟨Z1723,Z5137,Z1723,Z1723⟩,⟨(R u113 Z2512 113),(R Z5739 u56 56),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 (R Z402 u68 68) 72),Z3533,Z6568,(R u72 (R Z402 u68 68) 72)⟩,⟨(R u72 Z1243 72),Z4547,(R Z7781 u108 108),(R u72 Z1243 72)⟩,⟨Z1927,(R Z5264 u56 56),Z1927,Z1927⟩,⟨(R u124 (R u84 Z2672 84) 124),Z5862,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z559,Z3732,Z6700,Z559⟩,⟨Z1402,(R Z4910 u12 12),Z1402,Z1402⟩,⟨Z2171,Z5476,Z2171,Z2171⟩,⟨Z2880,Z6078,Z2880,Z2880⟩⟩,⟨⟨(R Z907 u20 20),(R Z4080 u12 12),(R Z6882 u68 68),(R Z907 u20 20)⟩,⟨(R u29 Z1506 29),(R (R Z5008 u12 12) u56 56),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2331 45),Z5612,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3079 124),Z6252,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 (R u93 Z3147 93) 109),Z6354,(R u1 Z12 1)⟩,⟨(R u84 Z969 84),Z4132,(R Z7250 u108 108),(R u84 Z969 84)⟩,⟨(R u29 Z1557 29),(R (R Z5038 u12 12) u56 56),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2382,(R Z5659 u56 56),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z226 65),Z3339,Z6482,(R u65 Z226 65)⟩,⟨Z1154,(R Z4408 u56 56),Z7688,Z1154⟩,⟨Z1789,(R (R Z5165 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u113 Z2549 113),Z5781,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z488,Z3581,Z6610,Z488⟩,⟨Z1322,Z4599,Z7848,Z1322⟩,⟨Z1962,Z5296,Z1962,Z1962⟩,⟨Z2771,(R Z5980 u68 68),Z2771,Z2771⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3800,(R Z6805 u68 68),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1445,(R Z4935 u12 12),Z1445,Z1445⟩,⟨Z2231,Z5521,Z2231,Z2231⟩,⟨Z2964,Z6136,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3216,Z6386,(R u65 Z34 65)⟩,⟨(R u84 Z1033 84),Z4203,Z7390,(R u84 Z1033 84)⟩,⟨(R u93 Z1595 93),Z5090,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u16 Z2444 16),Z5688,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z282,Z3430,Z6514,Z282⟩,⟨Z1191,(R Z4454 u56 56),(R Z7734 u108 108),Z1191⟩,⟨Z1827,Z5192,Z1827,Z1827⟩,⟨(R u49 Z2586 49),Z5806,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z508,Z3632,(R Z6642 u108 108),Z508⟩,⟨Z1354,(R (R (R Z4636 u39 39) u56 56) u103 103),Z1354,Z1354⟩,⟨(R (R Z2056 u8 8) u56 56),Z5434,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2802,(R Z6012 u68 68),Z2802,Z2802⟩⟩,⟨⟨Z768,Z3868,(R Z6840 u68 68),Z768⟩,⟨(R u29 Z1472 29),(R (R (R Z4971 u12 12) u39 39) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z5547 u56 56),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u124 Z2988 124),Z6190,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3274,Z6420,(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),Z4250,Z7542,(R u93 Z1082 93)⟩,⟨(R Z1656 u80 80),(R Z5111 u56 56),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2492 49),Z5724,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u72 Z328 72),Z3496,(R Z6544 u108 108),(R u72 Z328 72)⟩,⟨(R u72 Z1230 72),Z4516,(R Z7753 u108 108),(R u72 Z1230 72)⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5239 u39 39) u103 103),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2628,(R (R (R Z5834 u39 39) u56 56) u103 103),Z2628,Z2628⟩⟩,⟨⟨Z542,Z3707,Z6672,Z542⟩,⟨Z1380,Z4703,Z1380,Z1380⟩,⟨Z2138,Z5459,Z2138,Z2138⟩,⟨Z2867,Z6046,Z2867,Z2867⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z3899 u12 12),(R Z6857 u68 68),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1494 93),(R Z4993 u12 12),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2318 109),(R Z5582 u56 56),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3029 124),Z6222,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3305,Z6451,(R u65 Z126 65)⟩,⟨Z1120,Z4343,Z7633,Z1120⟩,⟨Z1734,Z5141,Z1734,Z1734⟩,⟨(R u113 Z2516 113),(R Z5748 u56 56),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3539,(R Z6576 u108 108),(R u1 Z408 1)⟩,⟨(R u72 Z1247 72),(R (R Z4559 u39 39) u103 103),Z7790,(R u72 Z1247 72)⟩,⟨Z1936,(R (R Z5277 u39 39) u103 103),Z1936,Z1936⟩,⟨(R u49 Z2682 49),Z5915,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z563,Z3738,Z6708,Z563⟩,⟨Z1408,(R Z4915 u12 12),Z1408,Z1408⟩,⟨(R Z2183 u108 108),(R (R Z5482 u39 39) u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2886,Z6086,Z2886,Z2886⟩⟩,⟨⟨(R u84 Z922 84),(R (R (R Z4091 u12 12) u39 39) u103 103),Z6970,(R u84 Z922 84)⟩,⟨(R u29 Z1510 29),(R Z5015 u12 12),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2335 45),(R Z5621 u56 56),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3085 124),Z6260,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3169,Z6362,(R u65 Z21 65)⟩,⟨Z979,Z4152,(R Z7277 u108 108),Z979⟩,⟨(R u29 Z1567 29),(R Z5046 u12 12),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2394 45),Z5666,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3355,Z6490,(R u65 Z239 65)⟩,⟨Z1161,Z4423,Z7692,Z1161⟩,⟨(R Z1814 u103 103),(R (R Z5170 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2553 113),Z5788,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z496,Z3589,Z6620,Z496⟩,⟨Z1332,(R Z4606 u56 56),Z1332,Z1332⟩,⟨Z1969,(R Z5303 u56 56),Z1969,Z1969⟩,⟨Z2775,(R Z5988 u68 68),Z2775,Z2775⟩⟩,⟨⟨Z696,Z3816,(R Z6819 u68 68),Z696⟩,⟨(R u124 Z1449 124),(R Z4954 u12 12),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2236 u108 108),Z5527,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z2970 u60 60),Z6146,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3237,Z6396,(R u1 Z38 1)⟩,⟨(R u84 (R Z1039 u68 68) 84),Z4219,Z7514,(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1617,Z5097,Z1617,Z1617⟩,⟨(R u16 Z2454 16),(R Z5698 u56 56),(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R u72 Z287 72),Z3455,Z6524,(R u72 Z287 72)⟩,⟨Z1195,Z4474,Z7738,Z1195⟩,⟨Z1831,(R (R Z5214 u39 39) u103 103),Z1831,Z1831⟩,⟨(R u49 Z2590 49),(R (R Z5817 u39 39) u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z512,Z3641,(R Z6649 u108 108),Z512⟩,⟨Z1358,Z4654,Z1358,Z1358⟩,⟨(R u72 Z2074 72),(R Z5439 u56 56),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2817,(R Z6020 u68 68),Z2817,Z2817⟩⟩,⟨⟨(R Z774 u80 80),Z3876,(R Z6844 u68 68),(R Z774 u80 80)⟩,⟨(R u29 Z1477 29),(R Z4979 u12 12),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2300 45),(R (R Z5560 u39 39) u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2997,Z6198,Z2997,Z2997⟩⟩⟩,⟨⟨⟨Z88,(R u124 Z3291 124),Z6428,Z88⟩,⟨Z1095,Z4318,(R Z7551 u108 108),Z1095⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5122,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2499 49),(R (R (R Z5728 u39 39) u56 56) u103 103),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u72 Z334 72),Z3503,Z6552,(R u72 Z334 72)⟩,⟨(R u84 Z1234 84),(R (R Z4524 u39 39) u103 103),(R Z7769 u108 108),(R u84 Z1234 84)⟩,⟨(R (R Z1870 u68 68) u108 108),Z5245,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z5843 u56 56),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z546,Z3713,Z6681,Z546⟩,⟨Z1386,(R Z4718 u56 56),Z1386,Z1386⟩,⟨Z2151,Z5464,Z2151,Z2151⟩,⟨Z2871,Z6054,Z2871,Z2871⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4062 u12 12),(R (R Z6864 u68 68) u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1498 93),(R Z5000 u12 12),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),(R (R Z5590 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3033 124),Z6230,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u124 Z3309 124),Z6458,(R u65 Z130 65)⟩,⟨Z1134,Z4352,Z7642,Z1134⟩,⟨Z1749,Z5147,Z1749,Z1749⟩,⟨(R u113 Z2521 113),Z5756,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3546,Z6584,(R u65 Z441 65)⟩,⟨(R u93 Z1281 93),Z4568,(R Z7798 u108 108),(R u93 Z1281 93)⟩,⟨Z1945,(R Z5281 u56 56),Z1945,Z1945⟩,⟨(R u113 Z2719 113),Z5942,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z3762,(R (R Z6724 u68 68) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨Z1412,(R Z4920 u12 12),Z1412,Z1412⟩,⟨Z2187,(R (R Z5487 u39 39) u103 103),Z2187,Z2187⟩,⟨Z2891,Z6098,Z2891,Z2891⟩⟩,⟨⟨Z927,(R Z4099 u12 12),Z7008,Z927⟩,⟨(R u93 Z1530 93),(R (R (R Z5021 u12 12) u39 39) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2339 45),(R (R (R Z5628 u39 39) u56 56) u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3093 124),Z6270,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3183,Z6370,(R u65 Z25 65)⟩,⟨(R u84 Z1017 84),Z4170,Z7323,(R u84 Z1017 84)⟩,⟨(R u93 Z1581 93),Z5058,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2411 109),Z5674,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z267,Z3375,Z6496,Z267⟩,⟨Z1170,Z4432,Z7704,Z1170⟩,⟨Z1819,Z5177,Z1819,Z1819⟩,⟨(R u113 Z2557 113),(R (R (R Z5792 u39 39) u56 56) u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z500,Z3595,Z6628,Z500⟩,⟨Z1343,Z4619,Z1343,Z1343⟩,⟨Z1974,Z5312,Z1974,Z1974⟩,⟨Z2780,(R Z5996 u68 68),Z2780,Z2780⟩⟩,⟨⟨(R Z719 u80 80),Z3843,(R Z6828 u68 68),(R Z719 u80 80)⟩,⟨(R u84 Z1453 84),(R Z4959 u12 12),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R Z2240 u108 108),Z5533,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z2976 124),Z6156,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3258,Z6402,(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),Z4227,(R Z7524 u108 108),(R u29 Z1044 29)⟩,⟨(R u16 Z1625 16),Z5103,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2475,(R (R Z5709 u39 39) u103 103),Z2475,Z2475⟩⟩,⟨⟨Z291,Z3470,Z6533,Z291⟩,⟨Z1199,Z4487,Z7742,Z1199⟩,⟨Z1835,(R (R Z5227 u39 39) u103 103),Z1835,Z1835⟩,⟨(R u113 Z2604 113),(R (R Z5823 u39 39) u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z532,Z3649,Z6654,Z532⟩,⟨Z1363,Z4670,Z1363,Z1363⟩,⟨(R u45 Z2084 45),(R (R Z5446 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2828,(R Z6026 u68 68),Z2828,Z2828⟩⟩,⟨⟨(R u16 Z787 16),Z3880,(R Z6848 u68 68),(R u16 Z787 16)⟩,⟨(R u93 Z1486 93),(R (R (R Z4983 u12 12) u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2305 45),(R (R Z5565 u39 39) u103 103),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3016,(R Z6206 u108 108),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u124 Z3295 124),Z6436,(R u1 Z92 1)⟩,⟨Z1107,Z4328,Z7588,Z1107⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5130 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),Z5733,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u72 Z389 72),Z3527,Z6562,(R u72 Z389 72)⟩,⟨(R u84 (R u72 Z1239 72) 84),Z4535,(R Z7777 u108 108),(R u84 (R u72 Z1239 72) 84)⟩,⟨(R u109 Z1917 109),Z5253,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z5852,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z551,Z3719,Z6688,Z551⟩,⟨Z1394,(R Z4904 u12 12),Z1394,Z1394⟩,⟨Z2158,(R Z5469 u56 56),Z2158,Z2158⟩,⟨Z2875,Z6066,Z2875,Z2875⟩⟩,⟨⟨Z900,(R Z4074 u12 12),(R Z6873 u68 68),Z900⟩,⟨(R u29 Z1502 29),(R (R (R Z5004 u12 12) u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2326 109),(R Z5604 u56 56),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3038,Z6240,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3319,(R Z6466 u108 108),(R (R Z164 u8 8) u20 20)⟩,⟨Z1143,Z4367,Z7651,Z1143⟩,⟨Z1760,(R Z5153 u56 56),Z1760,Z1760⟩,⟨(R u49 Z2525 49),Z5769,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z459,Z3566,Z6592,Z459⟩,⟨(R u93 Z1293 93),(R Z4575 u56 56),(R Z7818 u108 108),(R u93 Z1293 93)⟩,⟨Z1949,(R (R Z5286 u39 39) u103 103),Z1949,Z1949⟩,⟨Z2743,(R Z5960 u68 68),Z2743,Z2743⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z3767,(R Z6766 u68 68),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z4925 u12 12),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨Z2198,Z5497,Z2198,Z2198⟩,⟨(R u113 Z2927 113),Z6114,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z953,(R (R Z4107 u12 12) u56 56),Z7087,Z953⟩,⟨(R u93 Z1534 93),(R Z5027 u12 12),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2359 109),(R Z5639 u56 56),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z6280,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u45 (R u29 Z3115 29) 45),Z6350,(R u1 Z8 1)⟩,⟨(R Z960 u20 20),(R Z4119 u12 12),Z7165,(R Z960 u20 20)⟩,⟨(R u29 Z1554 29),(R (R (R (R Z5032 u12 12) u39 39) u56 56) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2364 109),(R (R Z5655 u39 39) u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3333,Z6476,(R u1 Z195 1)⟩,⟨Z1148,Z4402,(R Z7672 u108 108),Z1148⟩,⟨(R Z1786 u39 39),(R Z5161 u56 56),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2530 49),Z5777,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z483 u12 12),Z3574,(R Z6602 u108 108),(R Z483 u12 12)⟩,⟨Z1315,(R (R Z4592 u39 39) u103 103),Z7835,Z1315⟩,⟨Z1957,Z5292,Z1957,Z1957⟩,⟨Z2764,(R Z5974 u68 68),Z2764,Z2764⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3795,(R Z6798 u68 68),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1442,(R Z4931 u12 12),Z1442,Z1442⟩,⟨Z2211,(R (R Z5513 u39 39) u103 103),Z2211,Z2211⟩,⟨Z2946,Z6130,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3208,Z6380,(R u65 Z30 65)⟩,⟨(R u84 Z1026 84),Z4196,Z7369,(R u84 Z1026 84)⟩,⟨(R u93 Z1592 93),Z5071,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2433 u103 103),(R (R Z5685 u39 39) u103 103),(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨(R u72 Z276 72),Z3417,(R Z6506 u108 108),(R u72 Z276 72)⟩,⟨Z1184,Z4447,Z7731,Z1184⟩,⟨Z1824,Z5185,Z1824,Z1824⟩,⟨(R u49 Z2577 49),Z5800,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z505,Z3616,(R Z6636 u108 108),Z505⟩,⟨Z1350,(R (R Z4632 u39 39) u103 103),Z1350,Z1350⟩,⟨(R (R Z2051 u39 39) u56 56),Z5429,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z2785,(R Z6006 u68 68),Z2785,Z2785⟩⟩,⟨⟨(R u16 Z729 16),Z3857,(R Z6834 u68 68),(R u16 Z729 16)⟩,⟨(R u124 Z1458 124),(R Z4967 u12 12),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2253,Z5541,Z2253,Z2253⟩,⟨(R u124 Z2985 124),Z6182,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3264,Z6414,(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),(R Z4239 u56 56),(R Z7539 u108 108),(R u93 Z1070 93)⟩,⟨(R Z1653 u80 80),Z5108,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2487 u80 80) u108 108),Z5718,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z314,Z3491,Z6540,Z314⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z4507,(R Z7750 u108 108),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z1847,Z5233,Z1847,Z1847⟩,⟨(R u113 Z2615 113),(R (R Z5830 u39 39) u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z537 u12 12),Z3679,Z6664,(R Z537 u12 12)⟩,⟨Z1374,(R Z4694 u56 56),Z1374,Z1374⟩,⟨(R u109 Z2122 109),(R (R Z5456 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2837 u103 103),Z6035,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),Z3885,(R Z6853 u68 68),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R u93 Z1491 93),(R Z4990 u12 12),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),(R Z5573 u56 56),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3023 u60 60),Z6216,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u124 Z3301 124),Z6446,(R u1 Z103 1)⟩,⟨Z1116,(R (R Z4338 u39 39) u103 103),Z7611,Z1116⟩,⟨Z1729,Z5138,Z1729,Z1729⟩,⟨(R u113 Z2513 113),Z5741,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3534,Z6570,(R (R u72 Z403 72) u80 80)⟩,⟨(R u84 (R u72 Z1244 72) 84),Z4550,Z7782,(R u84 (R u72 Z1244 72) 84)⟩,⟨Z1931,Z5266,Z1931,Z1931⟩,⟨(R u84 Z2673 84),(R Z5864 u56 56),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z560,Z3733,Z6704,Z560⟩,⟨Z1403,(R Z4911 u12 12),Z1403,Z1403⟩,⟨Z2172,(R Z5477 u56 56),Z2172,Z2172⟩,⟨Z2881,Z6080,Z2881,Z2881⟩⟩,⟨⟨Z908,(R Z4083 u12 12),Z6931,Z908⟩,⟨(R u29 Z1507 29),(R Z5010 u12 12),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),(R Z5613 u56 56),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3080 124),Z6254,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 (R u93 Z3150 93) 109),Z6356,(R u1 Z18 1)⟩,⟨(R u84 Z970 84),Z4136,(R Z7258 u108 108),(R u84 Z970 84)⟩,⟨(R u29 Z1564 29),(R Z5041 u12 12),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2383 45),Z5661,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3351,Z6484,(R u65 Z227 65)⟩,⟨Z1155,Z4416,Z7689,Z1155⟩,⟨Z1800,(R (R Z5166 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u113 Z2550 113),Z5782,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z489,Z3582,Z6612,Z489⟩,⟨Z1323,Z4602,Z1323,Z1323⟩,⟨Z1963,(R Z5299 u56 56),Z1963,Z1963⟩,⟨Z2772,(R Z5982 u68 68),Z2772,Z2772⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3810,(R Z6809 u68 68),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1446 124),(R Z4936 u12 12),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2232,Z5522,Z2232,Z2232⟩,⟨Z2965,Z6138,Z2965,Z2965⟩⟩⟩,⟨⟨⟨Z35,Z3233,Z6388,Z35⟩,⟨(R u84 (R Z1036 u68 68) 84),Z4206,Z7493,(R u84 (R Z1036 u68 68) 84)⟩,⟨Z1604,Z5091,Z1604,Z1604⟩,⟨(R u16 Z2448 16),Z5691,(R u16 Z2448 16),(R u16 Z2448 16)⟩⟩,⟨⟨(R u72 Z284 72),Z3451,Z6516,(R u72 Z284 72)⟩,⟨Z1192,(R Z4455 u56 56),Z7735,Z1192⟩,⟨Z1828,Z5208,Z1828,Z1828⟩,⟨(R u49 Z2587 49),(R Z5807 u56 56),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z509,Z3633,(R Z6644 u108 108),Z509⟩,⟨Z1355,(R (R Z4641 u39 39) u103 103),Z1355,Z1355⟩,⟨(R u72 Z2069 72),(R (R Z5435 u39 39) u103 103),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R Z2809 u56 56),(R Z6014 u68 68),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z771 u80 80),Z3873,(R (R Z6841 u68 68) u108 108),(R Z771 u80 80)⟩,⟨(R u29 Z1473 29),(R Z4973 u12 12),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R Z5551 u39 39) u103 103),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z2989,Z6192,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3280,(R Z6422 u108 108),(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),Z4251,Z7543,(R u93 Z1083 93)⟩,⟨(R Z1657 u80 80),Z5113,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2494 49),(R (R Z5725 u39 39) u103 103),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u72 Z329 72),Z3498,Z6546,(R u72 Z329 72)⟩,⟨Z1231,Z4519,Z7758,Z1231⟩,⟨(R Z1867 u68 68),Z5240,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z5837 u39 39) u103 103),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z543,Z3708,Z6674,Z543⟩,⟨Z1381,Z4706,Z1381,Z1381⟩,⟨Z2145,(R Z5460 u56 56),Z2145,Z2145⟩,⟨Z2868,Z6048,Z2868,Z2868⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4050 u12 12),(R Z6858 u68 68),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1495 93),(R (R (R Z4994 u12 12) u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),(R Z5583 u56 56),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3030 124),Z6224,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3306,Z6452,(R u65 Z127 65)⟩,⟨Z1124,Z4347,Z7635,Z1124⟩,⟨Z1735,Z5142,Z1735,Z1735⟩,⟨(R u113 Z2517 113),(R Z5749 u56 56),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z429,Z3540,Z6578,Z429⟩,⟨Z1254,(R (R Z4560 u39 39) u103 103),Z7793,Z1254⟩,⟨Z1937,Z5278,Z1937,Z1937⟩,⟨(R u113 Z2708 113),Z5930,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z564,Z3756,Z6712,Z564⟩,⟨Z1409,(R Z4916 u12 12),Z1409,Z1409⟩,⟨(R Z2184 u108 108),(R (R Z5483 u39 39) u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2888,Z6090,Z2888,Z2888⟩⟩,⟨⟨(R u84 Z923 84),(R Z4094 u12 12),Z6971,(R u84 Z923 84)⟩,⟨(R u93 Z1527 93),(R Z5016 u12 12),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2336 45),Z5624,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3087 124),Z6262,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3180,Z6364,(R u65 Z22 65)⟩,⟨Z981,(R (R Z4158 u39 39) u103 103),Z7285,Z981⟩,⟨(R u29 Z1568 29),(R (R Z5052 u12 12) u56 56),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2395 45),Z5667,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z244,Z3357,Z6491,Z244⟩,⟨Z1165,Z4427,Z7696,Z1165⟩,⟨Z1815,(R (R Z5171 u39 39) u103 103),Z1815,Z1815⟩,⟨(R u113 Z2554 113),(R (R Z5789 u39 39) u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z497,Z3591,Z6624,Z497⟩,⟨Z1333,(R Z4607 u56 56),Z1333,Z1333⟩,⟨Z1971,Z5305,Z1971,Z1971⟩,⟨Z2776,(R Z5990 u68 68),Z2776,Z2776⟩⟩,⟨⟨Z714,Z3818,(R Z6820 u68 68),Z714⟩,⟨(R u84 Z1450 84),(R Z4955 u12 12),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2237 u108 108),(R Z5528 u56 56),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2971,Z6148,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3242,Z6398,(R u1 Z39 1)⟩,⟨(R u84 (R Z1040 u68 68) 84),(R (R Z4222 u39 39) u103 103),Z7521,(R u84 (R Z1040 u68 68) 84)⟩,⟨(R u16 Z1618 16),(R Z5098 u56 56),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u16 Z2455 16),Z5701,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u72 Z288 72),Z3456,Z6528,(R u72 Z288 72)⟩,⟨Z1196,Z4476,Z7739,Z1196⟩,⟨Z1832,Z5217,Z1832,Z1832⟩,⟨(R u49 Z2591 49),(R (R Z5818 u39 39) u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z524,Z3642,(R Z6650 u108 108),Z524⟩,⟨Z1359,Z4655,Z1359,Z1359⟩,⟨(R u72 Z2075 72),Z5441,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2818,(R Z6022 u68 68),Z2818,Z2818⟩⟩,⟨⟨Z776,Z3877,(R Z6845 u68 68),Z776⟩,⟨(R u29 Z1483 29),(R Z4980 u12 12),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2301 45),(R (R Z5561 u39 39) u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2999,Z6200,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3292,Z6430,(R u1 Z89 1)⟩,⟨Z1096,Z4319,Z7559,Z1096⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5123 u56 56),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),(R (R Z5730 u39 39) u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3505,Z6554,(R Z352 u103 103)⟩,⟨(R u72 Z1235 72),Z4527,Z7770,(R u72 Z1235 72)⟩,⟨Z1871,Z5249,Z1871,Z1871⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z5846,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z547,Z3715,Z6682,Z547⟩,⟨Z1390,(R Z4720 u56 56),Z1390,Z1390⟩,⟨Z2152,(R (R Z5465 u39 39) u103 103),Z2152,Z2152⟩,⟨Z2872,Z6058,Z2872,Z2872⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4063 u12 12),(R (R Z6866 u68 68) u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1499 93),(R Z5001 u12 12),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),(R Z5594 u56 56),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3034 124),Z6231,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3314,Z6460,(R Z139 u68 68)⟩,⟨Z1135,(R Z4354 u56 56),Z7643,Z1135⟩,⟨Z1751,(R (R Z5149 u39 39) u103 103),Z1751,Z1751⟩,⟨Z2522,(R (R Z5763 u39 39) u103 103),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z446 65),Z3547,Z6586,(R u65 Z446 65)⟩,⟨(R u93 Z1286 93),Z4572,(R Z7802 u108 108),(R u93 Z1286 93)⟩,⟨Z1946,Z5283,Z1946,Z1946⟩,⟨(R u113 Z2720 113),(R Z5954 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3763,(R Z6730 u68 68),(R (R Z614 u80 80) u108 108)⟩,⟨Z1413,(R Z4922 u12 12),Z1413,Z1413⟩,⟨(R Z2188 u108 108),Z5489,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2892,Z6099,Z2892,Z2892⟩⟩,⟨⟨Z928,(R Z4102 u12 12),(R Z7021 u108 108),Z928⟩,⟨(R u93 Z1531 93),(R Z5022 u12 12),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2356 109),(R (R Z5630 u39 39) u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3096 124),Z6272,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3195,Z6372,(R u65 Z26 65)⟩,⟨(R u84 Z1019 84),(R Z4175 u56 56),Z7342,(R u84 Z1019 84)⟩,⟨(R u93 Z1582 93),(R (R Z5065 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2412 109),(R (R Z5680 u39 39) u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3382,Z6498,(R Z268 u8 8)⟩,⟨Z1172,Z4435,Z7711,Z1172⟩,⟨Z1820,(R Z5179 u56 56),Z1820,Z1820⟩,⟨(R u113 Z2558 113),(R (R Z5794 u39 39) u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z501,Z3596,(R Z6630 u108 108),Z501⟩,⟨Z1344,(R (R Z4623 u39 39) u103 103),Z1344,Z1344⟩,⟨Z1975,Z5418,Z1975,Z1975⟩,⟨Z2781,(R Z5998 u68 68),Z2781,Z2781⟩⟩,⟨⟨(R Z720 u80 80),Z3847,(R Z6829 u68 68),(R Z720 u80 80)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z4960 u12 12),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2241,(R (R Z5534 u39 39) u103 103),Z2241,Z2241⟩,⟨Z2978,Z6166,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3259,Z6404,(R u1 Z43 1)⟩,⟨(R u29 Z1050 29),Z4231,Z7530,(R u29 Z1050 29)⟩,⟨(R u16 Z1626 16),Z5104,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2482 u108 108),Z5710,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z292,Z3471,Z6534,Z292⟩,⟨Z1200,Z4488,Z7743,Z1200⟩,⟨Z1836,Z5228,Z1836,Z1836⟩,⟨(R u113 Z2605 113),(R (R (R Z5824 u39 39) u56 56) u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z533 u12 12),Z3651,Z6656,(R Z533 u12 12)⟩,⟨Z1365,Z4671,Z1365,Z1365⟩,⟨(R u109 Z2110 109),Z5448,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2831,(R Z6027 u68 68),Z2831,Z2831⟩⟩,⟨⟨(R u16 Z793 16),Z3881,(R (R Z6849 u68 68) u108 108),(R u16 Z793 16)⟩,⟨(R u93 Z1487 93),(R Z4984 u12 12),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2306 45),Z5566,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3017,(R Z6208 u108 108),Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u124 Z3296 124),Z6438,(R u1 Z99 1)⟩,⟨Z1108,Z4330,(R Z7590 u108 108),Z1108⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5132,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),(R Z5734 u56 56),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z395 72),Z3528,Z6564,(R u72 Z395 72)⟩,⟨(R u84 Z1240 84),Z4536,(R Z7778 u108 108),(R u84 Z1240 84)⟩,⟨(R Z1920 u103 103),Z5256,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 Z2665 124),(R Z5853 u56 56),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z555,Z3722,Z6692,Z555⟩,⟨Z1395,(R Z4906 u12 12),Z1395,Z1395⟩,⟨Z2159,Z5472,Z2159,Z2159⟩,⟨Z2876,Z6068,Z2876,Z2876⟩⟩,⟨⟨Z901,(R Z4075 u12 12),(R Z6875 u68 68),Z901⟩,⟨(R u29 Z1503 29),(R Z5005 u12 12),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2328 109),Z5606,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3043,Z6242,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3320,(R Z6468 u108 108),(R (R Z165 u12 12) u20 20)⟩,⟨Z1144,Z4374,(R Z7653 u108 108),Z1144⟩,⟨Z1761,Z5156,Z1761,Z1761⟩,⟨(R u49 Z2526 49),(R Z5770 u56 56),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z469,Z3568,Z6594,Z469⟩,⟨Z1304,(R Z4576 u56 56),(R Z7822 u108 108),Z1304⟩,⟨Z1950,(R (R Z5287 u39 39) u103 103),Z1950,Z1950⟩,⟨Z2754,(R Z5962 u68 68),Z2754,Z2754⟩⟩,⟨⟨Z618,Z3773,(R Z6770 u68 68),Z618⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R Z4926 u12 12),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨Z2199,Z5498,Z2199,Z2199⟩,⟨(R u113 Z2928 113),Z6116,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z954,(R (R Z4108 u12 12) u56 56),Z7127,Z954⟩,⟨(R u93 Z1535 93),(R Z5028 u12 12),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2360 109),(R Z5643 u56 56),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6284,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36408 ok36408)
