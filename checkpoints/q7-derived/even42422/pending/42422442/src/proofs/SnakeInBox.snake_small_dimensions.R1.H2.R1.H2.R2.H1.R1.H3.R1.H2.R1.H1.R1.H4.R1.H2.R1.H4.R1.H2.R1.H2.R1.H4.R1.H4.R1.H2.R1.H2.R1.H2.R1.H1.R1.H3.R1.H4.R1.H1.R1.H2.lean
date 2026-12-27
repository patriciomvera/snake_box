import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s14844 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116553870213174) (lf 57349) (lf 57349)) (lf 8412670170696942895236) (lf 17248952553) (lf 14362001475)) (node (node (lf 11610988677) (lf 13691240524) (lf 11610988677) (lf 11610988677)) (lf 1513271052884082760) (lf 3318163) (lf 918817891968008216)) (node (node (lf 221203) (lf 7231862344203410636812) (lf 221203) (lf 221203)) (lf 14765670602) (lf 3342663) (lf 85766202376220)) (node (node (lf 134152768102564) (lf 1098968476817162276) (lf 134152768102564) (lf 134152768102564)) (lf 15906676901) (lf 900803493190197272) (lf 8264952087519248678956))) (node (node (node (lf 4630585349) (lf 123153758814262) (lf 4630585349) (lf 4630585349)) (lf 44535120437257) (lf 69826975031351) (lf 138546921832515)) (node (node (lf 1220629) (lf 9298240000213807661152) (lf 1220629) (lf 1220629)) (lf 134704470319301) (lf 3391773) (lf 7896125281440327368728)) (node (node (lf 1368227) (lf 90165322481678) (lf 1368227) (lf 1368227)) (lf 14832804045) (lf 3539287) (lf 109961632350236)) (node (node (lf 35737953558553) (lf 1107976775717748774) (lf 35737953558553) (lf 35737953558553)) (lf 16040911015) (lf 10939269160) (lf 8855446056262632734764))) (node (node (node (lf 2617319431) (lf 1008923970718318656) (lf 2617319431) (lf 2617319431)) (lf 1044953874296242312) (lf 114852675792889672658419772) (lf 83565971046424)) (node (node (lf 6641530511650192507012) (lf 7231790284410349322248) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 14564384979) (lf 3457327) (lf 9298167903037351002136)) (node (node (lf 22542605918217) (lf 882786896194338836) (lf 22542605918217) (lf 22542605918217)) (lf 15101296856) (lf 3244399) (lf 131951865233436)) (node (node (lf 11585104750432842235930) (lf 1062950674377605176) (lf 11585104750432842235930) (lf 11585104750432842235930)) (lf 62129722466349) (lf 98966985687092) (lf 123151745286190))) (node (node (node (lf 9740205152083657170948) (lf 8265096218100487585864) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 100344827939107644646129676) (lf 70927023841377) (lf 83566507966488)) (node (node (lf 48929945329673) (lf 9445561702846107680776) (lf 48929945329673) (lf 48929945329673)) (lf 123709622509721) (lf 3522875) (lf 774704901438930972)) (node (node (lf 1974445) (lf 7969822192339821985828) (lf 1974445) (lf 1974445)) (lf 1892515) (lf 3391869) (lf 131948912050216)) (node (node (lf 614467) (lf 1044953873959813188) (lf 614467) (lf 614467)) (lf 69826572574767) (lf 548928) (lf 12080119860)))) (node (node (node (node (lf 1335429) (lf 524342) (lf 1335429) (lf 1335429)) (lf 98531217821732469624815622) (lf 16443662547) (lf 1080987068958376032)) (node (node (lf 13758734477) (lf 8855446078252865290324) (lf 13758734477) (lf 13758734477)) (lf 14430150867) (lf 3547567) (lf 1134990677303017496)) (node (node (lf 85837127663780156267462668) (lf 1044925282898968588) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 8389402717) (lf 3490125) (lf 1008892084880850972)) (node (node (lf 31339772796967) (lf 9002983975657512042532) (lf 31339772796967) (lf 31339772796967)) (lf 1892455) (lf 1008895936929988632) (lf 1008900880973873196))) (node (node (node (lf 9463472261) (lf 1008916274136809536) (lf 9463472261) (lf 9463472261)) (lf 119310502125765) (lf 13798700558169410289718) (lf 6641530511643681980440)) (node (node (lf 46732801187861) (lf 1135030259856408672) (lf 46732801187861) (lf 46732801187861)) (lf 134704738771093) (lf 3522845) (lf 7896161310237346398232)) (node (node (lf 810742502000967812) (lf 6125057704176870785044) (lf 810742502000967812) (lf 810742502000967812)) (lf 14832738461) (lf 3359067) (lf 112160655638556)) (node (node (lf 31339638497305) (lf 1062977066549215270) (lf 31339638497305) (lf 31339638497305)) (lf 1080992019110461640) (lf 548904) (lf 131952938975276))) (node (node (node (lf 4765048839) (lf 1080987063388209216) (lf 4765048839) (lf 4765048839)) (lf 1679563) (lf 141304224719085) (lf 963853888912687128)) (node (node (lf 7822230220957885309060) (lf 1044916486537379848) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1777753) (lf 3473717) (lf 138548666662936)) (node (node (lf 1333096278779002888) (lf 127553281589268) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 843877) (lf 3375473) (lf 1008900880973791272)) (node (node (lf 8389140541) (lf 9076770962947600744504) (lf 8389140541) (lf 8389140541)) (lf 139104396091597) (lf 1008905279020490804) (lf 1008918473160097838))) (node (node (node (lf 900803497552822404) (lf 123158724870216) (lf 900803497552822404) (lf 900803497552822404)) (lf 990904631520952460) (lf 70927023611969) (lf 954846689523777560)) (node (node (lf 48932092846089) (lf 1107960283043332104) (lf 48932092846089) (lf 48932092846089)) (lf 1008925627905638600) (lf 3473729) (lf 94568469331996)) (node (node (lf 31339638579237) (lf 9445561718239270469668) (lf 31339638579237) (lf 31339638579237)) (lf 8929278100447367282850) (lf 3506557) (lf 13422362664)) (node (node (lf 1663171) (lf 127557845057616) (lf 1663171) (lf 1663171)) (lf 16175194347) (lf 13422362691) (lf 7822338320538517733428)))) (node (node (node (node (lf 1204363) (lf 13690830902) (lf 1204363) (lf 1204363)) (lf 1646665) (lf 13724904574675183108148) (lf 1135030259721961539)) (node (node (lf 148435076464646) (lf 14228111444) (lf 148435076464646) (lf 148435076464646)) (lf 64327403610181) (lf 3326217) (lf 1008889885857677336)) (node (node (lf 14765236364) (lf 8707691942095406694412) (lf 14765236364) (lf 14765236364)) (lf 6241820701) (lf 3375445) (lf 963856087936139292)) (node (node (lf 11437512781245968695334) (lf 1108013062688784420) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 7986798631) (lf 89620667170844) (lf 1008900880973955116))) (node (node (node (lf 10000375941) (lf 1008918473160097856) (lf 10000375941) (lf 10000375941)) (lf 119310502125705) (lf 135805928259798) (lf 7526974227183351070744)) (node (node (lf 86321931657349) (lf 16912466044) (lf 86321931657349) (lf 86321931657349)) (lf 9003002018649834291348) (lf 3457321) (lf 954846692342661144)) (node (node (lf 30239724216359) (lf 7969732111551181389844) (lf 30239724216359) (lf 30239724216359)) (lf 8523604055) (lf 3375457) (lf 116558702215196)) (node (node (lf 1515700) (lf 9445804913718660546598) (lf 1515700) (lf 1515700)) (lf 131957033582792) (lf 1008900885470511148) (lf 12080021550))) (node (node (node (lf 1368199) (lf 16107044928) (lf 1368199) (lf 1368199)) (lf 59928820162635) (lf 139104597410012) (lf 774702702415675416)) (node (node (lf 14429659271) (lf 9445471630853560107016) (lf 14429659271) (lf 14429659271)) (lf 53332287348809) (lf 3424567) (lf 85765531172892)) (node (node (lf 11068532865973856059404) (lf 7231871364596804927524) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 106994141370981130044981282) (lf 3309941) (lf 1008905279020367912)) (node (node (lf 4094009373) (lf 1108013064030961720) (lf 4094009373) (lf 4094009373)) (lf 139104127393965) (lf 1335350) (lf 1135030259721961518))) (node (node (node (lf 1155085) (lf 8265096220299510841420) (lf 1155085) (lf 1155085)) (lf 1654982) (lf 70926084087873) (lf 10200924184)) (node (node (lf 12416393353) (lf 1153049057083523080) (lf 12416393353) (lf 12416393353)) (lf 778333) (lf 3195205) (lf 1008892084880785436)) (node (node (lf 31339638464533) (lf 1044942876695887908) (lf 31339638464533) (lf 31339638464533)) (lf 7852564549) (lf 3408255) (lf 1008923970718318632)) (node (node (lf 46734412128261) (lf 1153051262549229676) (lf 46734412128261) (lf 46734412128261)) (lf 62129856946257) (lf 13690830915) (lf 8855446060660679245876)))) (node (node (node (node (lf 1089541) (lf 14362001462) (lf 1089541) (lf 1089541)) (lf 48933703852103) (lf 1135041812513980628) (lf 16912769148)) (node (node (lf 1147016) (lf 131955757547606) (lf 1147016) (lf 1147016)) (lf 102762089264516544363790356) (lf 3162383) (lf 83571339952152)) (node (node (lf 6510092317) (lf 747687700647411726) (lf 6510092317) (lf 6510092317)) (lf 15101305045) (lf 3359063) (lf 1134992876326354972)) (node (node (lf 35737953558581) (lf 8707691956389057855526) (lf 35737953558581) (lf 35737953558581)) (lf 15638257863) (lf 10940022812) (lf 109962706092076))) (node (node (node (lf 13221666949) (lf 1008922871206674496) (lf 13221666949) (lf 13221666949)) (lf 128106595131529) (lf 1040507) (lf 8855139800492854706200)) (node (node (lf 117110136316053) (lf 1153029265336860699) (lf 117110136316053) (lf 117110136316053)) (lf 12617996333166656897094) (lf 3440941) (lf 9298122867041077215256)) (node (node (lf 11208507526) (lf 1044936278552281108) (lf 11208507526) (lf 11208507526)) (lf 8657838169) (lf 3514795) (lf 8855446047466539712540)) (node (node (lf 12416614552) (lf 9445615772429915291704) (lf 12416614552) (lf 12416614552)) (lf 15906726091) (lf 1135001675037114412) (lf 109955995140142))) (node (node (node (lf 9740205143286557491204) (lf 1032256) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 59928820162573) (lf 14093889002893577404510) (lf 8264916047727113371672)) (node (node (lf 1253401) (lf 7969822176946659196936) (lf 1253401) (lf 1253401)) (lf 53332287234073) (lf 3391803) (lf 963856087935942684)) (node (node (lf 129753983254668) (lf 8707610890496253411364) (lf 129753983254668) (lf 129753983254668)) (lf 1876131) (lf 3449251) (lf 442408)) (node (node (lf 8657575993) (lf 9445840952411284226104) (lf 8657575993) (lf 8657575993)) (lf 9298240007368015970476) (lf 123156241842240) (lf 12080037940))) (node (node (node (lf 11610988683) (lf 123158993305676) (lf 11610988683) (lf 11610988683)) (lf 53331750395977) (lf 141304157569248) (lf 7379508360984463310872)) (node (node (lf 119307280490633) (lf 6051198665889813790732) (lf 119307280490633) (lf 119307280490633)) (lf 680011) (lf 3211591) (lf 7527082315773431414812)) (node (node (lf 93091568025198314593222676) (lf 972867685371740196) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 15638241477) (lf 3539327) (lf 123153758814248)) (node (lf 125908377247941) (lf 16175194345) (lf 14227767363) (lf 131953475846196))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 117653516058678) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 8412670172895966150788) (lf 1990771) (lf 1135024762163740739)) (node (node (lf 13758472325) (lf 117661971955796) (lf 13758472325) (lf 13758472325)) (lf 1513271053890756684) (lf 3449251) (lf 963853888912801816)) (node (node (lf 221195) (lf 7305649320498383061004) (lf 221195) (lf 221195)) (lf 1810525) (lf 3490121) (lf 918820090991263772)) (node (node (lf 134152768102548) (lf 1107975676206120996) (lf 134152768102548) (lf 134152768102548)) (lf 16443547845) (lf 918817891968114712) (lf 98967589650476))) (node (node (node (lf 4630618117) (lf 16107044918) (lf 4630618117) (lf 4630618117)) (lf 48933166948361) (lf 65427854778423) (lf 702645107438092312)) (node (node (lf 29139004497941) (lf 1080987064327864416) (lf 29139004497941) (lf 29139004497941)) (lf 134705007239381) (lf 3440925) (lf 112160387203096)) (node (node (lf 1351717) (lf 972867685371379726) (lf 1351717) (lf 1351717)) (lf 16980353237) (lf 3178841) (lf 7822338307344378200092)) (node (node (lf 31339772715033) (lf 1153012772662542374) (lf 31339772715033) (lf 31339772715033)) (lf 16577781959) (lf 117658683621416) (lf 123156845821996))) (node (node (node (lf 4764803079) (lf 1080981565829988416) (lf 4764803079) (lf 4764803079)) (lf 1663051) (lf 114852675792889672658288700) (lf 810731499300388888)) (node (node (lf 7822122132367603810436) (lf 7305577260705321746440) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 135804250415303) (lf 3375413) (lf 1008889887871205400)) (node (node (lf 31338833174537) (lf 1044942875622146068) (lf 31338833174537) (lf 31338833174537)) (lf 140752589652184) (lf 3285391) (lf 138548935098396)) (node (node (lf 4362575925) (lf 1107986671322398776) (lf 4362575925) (lf 4362575925)) (lf 68726792233005) (lf 98966985769012) (lf 524334))) (node (node (node (lf 13490004103) (lf 116561655005256) (lf 13490004103) (lf 13490004103)) (lf 112713566560397) (lf 70927023841345) (lf 83567179055128)) (node (node (lf 3825410057) (lf 1044942874816839688) (lf 3825410057) (lf 3825410057)) (lf 123709622493385) (lf 3350935) (lf 7822194192156302082076)) (node (node (lf 1966252) (lf 1044936279626022948) (lf 1966252) (lf 1966252)) (lf 1990891) (lf 3416479) (lf 524328)) (node (node (lf 680003) (lf 9445795923012080205892) (lf 680003) (lf 680003)) (lf 13503584177088541573222) (lf 138549404860480) (lf 1135006070465888308)))) (node (node (node (node (lf 1138823) (lf 8456241206) (lf 1138823) (lf 1138823)) (lf 14430052551) (lf 2007157) (lf 15033720928)) (node (node (lf 95118293049477) (lf 123159530176596) (lf 95118293049477) (lf 95118293049477)) (lf 16309199059) (lf 3178761) (lf 918817891968090136)) (node (node (lf 10537304204) (lf 9445480640251838119948) (lf 10537304204) (lf 10537304204)) (lf 6510321693) (lf 3178833) (lf 10469425180)) (node (node (lf 65424767508519) (lf 9445705833427346587684) (lf 65424767508519) (lf 65424767508519)) (lf 7449927751) (lf 10939990040) (lf 11543167020))) (node (node (node (lf 10000343173) (lf 13422362688) (lf 10000343173) (lf 10000343173)) (lf 128106595147973) (lf 13798732086115580952630) (lf 702645108377616408)) (node (node (lf 86321931657363) (lf 138554572243056) (lf 86321931657363) (lf 86321931657363)) (lf 121510330671253) (lf 3227943) (lf 8855392002071987912728)) (node (node (lf 1026919682631049378) (lf 7231862348601457147924) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 16980353181) (lf 3391835) (lf 918820094346887196)) (node (node (lf 35737953443865) (lf 1071984265803972646) (lf 35737953443865) (lf 35737953443865)) (lf 131957033582820) (lf 918828892922937388) (lf 138550008840236))) (node (node (node (lf 1122439) (lf 15033172032) (lf 1122439) (lf 1122439)) (lf 1663115) (lf 1153060609204256988) (lf 1008889885857480728)) (node (node (lf 1253523) (lf 738665111048454152) (lf 1253523) (lf 1253523)) (lf 53332287348821) (lf 3522869) (lf 10201579544)) (node (node (lf 3154485291) (lf 1107966880113098772) (lf 3154485291) (lf 3154485291)) (lf 942181) (lf 3408241) (lf 123151745138728)) (node (node (lf 4094074925) (lf 9445705844422462865464) (lf 4094074925) (lf 4094074925)) (lf 139104396091565) (lf 10939269174) (lf 1008922871206674478))) (node (node (node (lf 1006739467) (lf 131954818023496) (lf 1006739467) (lf 1006739467)) (lf 1062962225558880396) (lf 70926889525345) (lf 963853888912736280)) (node (node (lf 10268876937) (lf 1152996279988125704) (lf 10268876937) (lf 10268876937)) (lf 1008925627905638552) (lf 3522881) (lf 9297933718055750565916)) (node (node (lf 31339638579221) (lf 7305793448880598712356) (lf 31339638579221) (lf 31339638579221)) (lf 1876069) (lf 3539325) (lf 1008918473160097832)) (node (node (lf 1728707) (lf 1108004263508508752) (lf 1728707) (lf 1728707)) (lf 16175194343) (lf 954875276826345539) (lf 8265060178308352278580)))) (node (node (node (node (lf 1335435) (lf 1008922871206674486) (lf 1335435) (lf 1335435)) (lf 44535120453701) (lf 139104664576213) (lf 16107462768)) (node (node (lf 1215997189164187654) (lf 8855446079352376918102) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 48933972254741) (lf 3178765) (lf 1080947480969347096)) (node (node (lf 120956816359564) (lf 9076626823570268815372) (lf 120956816359564) (lf 120956816359564)) (lf 8389369933) (lf 3391829) (lf 1008892084880932892)) (node (node (lf 1396180759429439538) (lf 1153049058962571300) (lf 1396180759429439538) (lf 1396180759429439538)) (lf 6912794663) (lf 900805692213452828) (lf 1080958476085624876))) (node (node (node (lf 11074117765) (lf 13690830912) (lf 11074117765) (lf 11074117765)) (lf 128106595147913) (lf 16577773782) (lf 7822122132363240767512)) (node (node (lf 99516339658901) (lf 828752499644497956) (lf 99516339658901) (lf 99516339658901)) (lf 1761367) (lf 3506473) (lf 8265105198911463276568)) (node (node (lf 88859811084653856798556166) (lf 1044925283435839508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1843297) (lf 3408225) (lf 954848891365916700)) (node (node (lf 12416614552) (lf 882806687403638840) (lf 12416614552) (lf 12416614552)) (lf 131957033566408) (lf 1080958479508570156) (lf 4295409710))) (node (node (node (lf 1630343) (lf 1135039055815114816) (lf 1630343) (lf 1630343)) (lf 59928551710789) (lf 70927023792239) (lf 774702703086764056)) (node (node (lf 1761427) (lf 1044926382142177288) (lf 1761427) (lf 1761427)) (lf 53332287348761) (lf 3506487) (lf 85766202261532)) (node (node (lf 11611185293) (lf 747687703466000420) (lf 11611185293) (lf 11611185293)) (lf 1892581) (lf 3252619) (lf 12080021544)) (node (node (lf 8389107757) (lf 1153049060304748600) (lf 8389107757) (lf 8389107757)) (lf 9298240007368016167116) (lf 548918) (lf 123153758814254))) (node (node (node (lf 42334217805837) (lf 9298113888429124780108) (lf 42334217805837) (lf 42334217805837)) (lf 1949898) (lf 141304224686305) (lf 1134990677302951960)) (node (node (lf 14563877001) (lf 9445804897225986129928) (lf 14563877001) (lf 14563877001)) (lf 761931) (lf 3227973) (lf 10469359644)) (node (node (lf 64325255864341) (lf 891802891542118436) (lf 64325255864341) (lf 64325255864341)) (lf 6778560549) (lf 3441023) (lf 1080987063388209192)) (node (node (lf 97926090784102505085681668) (lf 9445804952201567518828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 13577380161132323242064) (lf 1135019267223158860) (lf 123157382692916)))) (node (node (node (node (lf 872488965) (lf 1080987063388209206) (lf 872488965) (lf 872488965)) (lf 44535120453641) (lf 1135041812513849524) (lf 16912449603)) (node (node (lf 10109185075051814354963) (lf 138552827412566) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 102762974726248130400632852) (lf 3244303) (lf 7822320290746845429784)) (node (node (lf 6510092313) (lf 828752495148040206) (lf 6510092313) (lf 6510092313)) (lf 15101305037) (lf 3408215) (lf 85770363207708)) (node (node (lf 31339772813353) (lf 9445561719338782097446) (lf 31339772813353) (lf 31339772813353)) (lf 15638257831) (lf 10469531676) (lf 8265060173910305767468))) (node (node (node (lf 13221798021) (lf 1080980466318344256) (lf 13221798021) (lf 13221798021)) (lf 128107668906121) (lf 2072701) (lf 85772107743256)) (node (node (lf 99516339626117) (lf 972886377069330459) (lf 99516339626117) (lf 99516339626117)) (lf 12618104422856315822162) (lf 3457325) (lf 963853891597418520)) (node (node (lf 126455045701766) (lf 9002839851673342902292) (lf 126455045701766) (lf 126455045701766)) (lf 8657838161) (lf 3195235) (lf 123155772080156)) (node (node (lf 499763) (lf 9076689898154307928120) (lf 499763) (lf 499763)) (lf 1941613) (lf 10939269166) (lf 112155286831150))) (node (node (node (lf 9740205152082650513412) (lf 138546921832512) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 59928551661581) (lf 14093884496544902529118) (lf 94568200896536)) (node (node (lf 1677893641) (lf 1044936277746974728) (lf 1677893641) (lf 1677893641)) (lf 12691792317210304249880) (lf 3440955) (lf 1008892084880736284)) (node (node (lf 61026049777679) (lf 9445480653445977653284) (lf 61026049777679) (lf 61026049777679)) (lf 1925351) (lf 3187075) (lf 112155286831144)) (node (node (lf 1441222253865304120) (lf 1044943978355015748) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 9298226494919463764140) (lf 123151745310784) (lf 954862082686713908))) (node (node (node (lf 13758472331) (lf 9298167931624653324364) (lf 13758472331) (lf 13758472331)) (lf 62127843418185) (lf 17248944352) (lf 8264952076524132401176)) (node (node (lf 119309428007061) (lf 9076464693983683182604) (lf 119309428007061) (lf 119309428007061)) (lf 104576584825608356753915930) (lf 3227975) (lf 7822230220953321111580)) (node (node (lf 134702591025301) (lf 127554355331108) (lf 134702591025301) (lf 134702591025301)) (lf 15638241445) (lf 734172511369134104) (lf 1135039055815114792)) (node (lf 8412670172896167502018) (lf 17248952559) (lf 1135023662652096579) (lf 138550545711156))))) (node (node (node (node (node (lf 1106053) (lf 123151745286198) (lf 1106053) (lf 1106053)) (lf 1630279) (lf 7986913395) (lf 117656200593475)) (node (node (lf 11611119757) (lf 9298122900026426048596) (lf 11611119757) (lf 11611119757)) (lf 1513271053890756680) (lf 3482023) (lf 1008889885857595416)) (node (node (lf 1286173) (lf 738667310071709708) (lf 1286173) (lf 1286173)) (lf 6510321749) (lf 3391821) (lf 954848888547098652)) (node (node (lf 134152566636692) (lf 1153011673150914596) (lf 134152566636692) (lf 134152566636692)) (lf 16443547813) (lf 954846689523949592) (lf 9297969755648862617644))) (node (node (node (lf 4630683653) (lf 16912449590) (lf 4630683653) (lf 4630683653)) (lf 48933703852041) (lf 13798732086116386390102) (lf 6346382606463792283672)) (node (node (lf 46731190542357) (lf 138553498501216) (lf 46731190542357) (lf 46731190542357)) (lf 134704738771141) (lf 3473693) (lf 9298077831044803428376)) (node (node (lf 29140078370853) (lf 127554354970638) (lf 29140078370853) (lf 29140078370853)) (lf 14832803997) (lf 3211609) (lf 7896125283639350624284)) (node (node (lf 35737953542185) (lf 1044953871946547238) (lf 35737953542185) (lf 35737953542185)) (lf 16577781927) (lf 123156241842216) (lf 9298167914032467279916))) (node (node (node (lf 2617368583) (lf 14362001472) (lf 2617368583) (lf 2617368583)) (lf 7181279307) (lf 114852675792889672121417788) (lf 83567179005976)) (node (node (lf 7822230220957885309074) (lf 666607517010395144) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 14564384967) (lf 3391797) (lf 131951596797976)) (node (node (lf 31338833158153) (lf 9076680871163843870740) (lf 31338833158153) (lf 31338833158153)) (lf 17181712604) (lf 3309935) (lf 10470015004)) (node (node (lf 4362575917) (lf 1153022668267192376) (lf 4362575917) (lf 4362575917)) (lf 132507057873101) (lf 963869287243235380) (lf 8456241198))) (node (node (node (lf 10268778629) (lf 8265105225299742343240) (lf 10268778629) (lf 10268778629)) (lf 130305886822541) (lf 70927023743073) (lf 900803493190025240)) (node (node (lf 5972893705) (lf 1044943974328483848) (lf 5972893705) (lf 5972893705)) (lf 123709622493337) (lf 3375425) (lf 7895981168451274506268)) (node (node (lf 3691421747) (lf 8707691955289546227748) (lf 3691421747) (lf 3691421747)) (lf 1925283) (lf 3441021) (lf 138546787123240)) (node (node (lf 1614019) (lf 127556637032518) (lf 1614019) (lf 1614019)) (lf 110621361578709332567834670) (lf 8456241187) (lf 7822320306140008218676)))) (node (node (node (node (lf 1204359) (lf 13422362678) (lf 1204359) (lf 1204359)) (lf 15503794375) (lf 68727329415253) (lf 15033172035)) (node (node (lf 112711552966797) (lf 1008922873220038740) (lf 112711552966797) (lf 112711552966797)) (lf 8929188018558074372242) (lf 3211529) (lf 954846689523925016)) (node (node (lf 120956816359564) (lf 7231952416195958210572) (lf 120956816359564) (lf 120956816359564)) (lf 6241820749) (lf 3244369) (lf 918820090991345692)) (node (node (lf 65424633258023) (lf 1062977066414997540) (lf 65424633258023) (lf 65424633258023)) (lf 7449927719) (lf 10201096216) (lf 954857684640202796))) (node (node (node (lf 11074084997) (lf 954875276826345536) (lf 11074084997) (lf 11074084997)) (lf 110514274869385) (lf 16577872102) (lf 702645109048705048)) (node (node (lf 99516339626131) (lf 16107159664) (lf 99516339626131) (lf 99516339626131)) (lf 134704470204565) (lf 3309863) (lf 116558433779736)) (node (node (lf 1026915284114751620) (lf 7305649324896429572116) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 6510338135) (lf 3440987) (lf 7896161312436369653788)) (node (node (lf 11511025036863824265240) (lf 1153049059096789030) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1080992019110461640) (lf 954857684640227372) (lf 11543756844))) (node (node (node (lf 11208302727) (lf 1135030259721961536) (lf 11208302727) (lf 11208302727)) (lf 1679437) (lf 140754468896988) (lf 10200875032)) (node (node (lf 1253511) (lf 1044925282630533128) (lf 1253511) (lf 1253511)) (lf 48934106603593) (lf 3359031) (lf 1134990677437808664)) (node (node (lf 11068316684945203691532) (lf 9445795896623801139220) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 827459) (lf 3457393) (lf 98960341893160)) (node (node (lf 4094074909) (lf 1062977067757174840) (lf 4094074909) (lf 4094074909)) (lf 139104127590605) (lf 116553870237750) (lf 14362001454))) (node (node (node (lf 13624254603) (lf 138551887888456) (lf 13624254603) (lf 13624254603)) (lf 1062970472097464460) (lf 70926889525313) (lf 1008889885857529880)) (node (node (lf 12416393365) (lf 1044953869933281288) (lf 12416393365) (lf 12416393365)) (lf 977398781112287384) (lf 3547567) (lf 85765531222044)) (node (node (lf 29140480991253) (lf 882795692287361060) (lf 29140480991253) (lf 29140480991253)) (lf 7852630117) (lf 3359103) (lf 1008922871206674472)) (node (node (lf 46734412161093) (lf 1153056753127964752) (lf 46734412161093) (lf 46734412161093)) (lf 131957436268774) (lf 963882476215304259) (lf 112162266251316)))) (node (node (node (node (lf 1335443) (lf 14227767350) (lf 1335443) (lf 1335443)) (lf 48933166964805) (lf 139104664461525) (lf 16107044931)) (node (node (lf 148437156880390) (lf 123159664394326) (lf 148437156880390) (lf 148437156880390)) (lf 64327135043605) (lf 3244301) (lf 10201071640)) (node (node (lf 4362313753) (lf 9445561705045130936332) (lf 4362313753) (lf 4362313753)) (lf 6241755165) (lf 3424597) (lf 1080949679992602652)) (node (node (lf 1396180759429439526) (lf 9445804912619148918820) (lf 1396180759429439526) (lf 1396180759429439526)) (lf 16040927463) (lf 963856087936163868) (lf 11543248940))) (node (node (node (lf 13221601413) (lf 112158642372672) (lf 13221601413) (lf 13221601413)) (lf 128107668906181) (lf 135805928259798) (lf 7895909108658213191704)) (node (node (lf 117108525703317) (lf 891820483057057819) (lf 117108525703317) (lf 117108525703317)) (lf 65426915254343) (lf 3375405) (lf 8855401009271242670104)) (node (node (lf 88859811120682653817520134) (lf 9445480644649884631060) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 6510338137) (lf 3473761) (lf 8265105201110486532124)) (node (node (lf 12416614552) (lf 8707746009480191049784) (lf 12416614552) (lf 12416614552)) (lf 7449976939) (lf 1080958476085649452) (lf 123151745204270))) (node (node (node (lf 13356032135) (lf 131949851967552) (lf 13356032135) (lf 13356032135)) (lf 59928820162629) (lf 14093889002893577470062) (lf 7822194189957278826520)) (node (node (lf 1761415) (lf 8707610875103090622472) (lf 1761415) (lf 1761415)) (lf 53332287332377) (lf 3309881) (lf 918820090991149084)) (node (node (lf 15906218125) (lf 7969741127546529169444) (lf 15906218125) (lf 15906218125)) (lf 1925349) (lf 3309943) (lf 112155286749224)) (node (node (lf 8389107741) (lf 9445795916415010439224) (lf 8389107741) (lf 8389107741)) (lf 9298240007368016167084) (lf 138546787147830) (lf 1032238))) (node (node (node (lf 9887797112474035109892) (lf 8265105227498765598796) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 1949894) (lf 17249042672) (lf 83571339804696)) (node (node (lf 14564139161) (lf 9076897037348888281096) (lf 14564139161) (lf 14564139161)) (lf 761883) (lf 3293509) (lf 810733699129049116)) (node (node (lf 64324987297813) (lf 7969885242734605287460) (lf 64324987297813) (lf 64324987297813)) (lf 15906709733) (lf 3473791) (lf 15033172008)) (node (node (lf 97926681079912863791333380) (lf 9445831973799331790956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16175194349) (lf 1008922871206674499) (lf 9298167918430513791028)))) (node (node (node (node (lf 1409359877) (lf 15033172022) (lf 1409359877) (lf 1409359877)) (lf 48933166964745) (lf 1103514964915290292) (lf 1335422)) (node (node (lf 1220755) (lf 14362329174) (lf 1220755) (lf 1220755)) (lf 119311307530437) (lf 3391763) (lf 109961363914776)) (node (node (lf 319523) (lf 882795691481792526) (lf 319523) (lf 319523)) (lf 16980386013) (lf 3424599) (lf 7822320292945868685340)) (node (node (lf 31339772813337) (lf 9076689888258703278118) (lf 31339772813337) (lf 31339772813337)) (lf 16577847527) (lf 98966985670696) (lf 8265096202707324796972))) (node (node (node (lf 1105927) (lf 14227767360) (lf 1105927) (lf 1105927)) (lf 972888033719779464) (lf 70926889558125) (lf 9297861658262689251352)) (node (node (lf 117108525670533) (lf 1152996279987585032) (lf 117108525670533) (lf 117108525670533)) (lf 12618104422856315822150) (lf 3506477) (lf 8855446045267516456984)) (node (node (lf 126455045701766) (lf 9076626827968315326484) (lf 126455045701766) (lf 126455045701766)) (lf 106390194929471084095537232) (lf 3228003) (lf 9298167905236374257692)) (node (node (lf 499739) (lf 9445624779629170049080) (lf 499739) (lf 499739)) (lf 68727060930637) (lf 123156241842222) (lf 116553870213166))) (node (node (node (lf 79791760605869319544422404) (lf 8265060189303468556360) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 100344827939109294114947140) (lf 2105473) (lf 9297933715856727310360)) (node (node (lf 3825410069) (lf 8707691939896383438856) (lf 3825410069) (lf 3825410069)) (lf 123709622509781) (lf 3473723) (lf 10469310492)) (node (node (lf 1360112928808026126) (lf 7305739405685070168100) (lf 1360112928808026126) (lf 1360112928808026126)) (lf 1990887) (lf 3219847) (lf 116553870213160)) (node (node (lf 565315) (lf 127556502814788) (lf 565315) (lf 565315)) (lf 9298240007367613317292) (lf 131952334995520) (lf 1008905279020466228))) (node (node (node (lf 95118293049483) (lf 1008918475173527628) (lf 95118293049483) (lf 95118293049483)) (lf 62128917192781) (lf 141304157569248) (lf 98966247473176)) (node (node (lf 119309428007049) (lf 6125057699778824273932) (lf 119309428007049) (lf 119309428007049)) (lf 1810643) (lf 3260743) (lf 8264952078723155656732)) (node (node (lf 134702322458773) (lf 1062939679261327396) (lf 134702322458773) (lf 134702322458773)) (lf 16443613413) (lf 774702703288090648) (lf 138546921832488)) (node (lf 7822338331541218279556) (lf 16175177961) (lf 116556688949315) (lf 12080627764))))) (node (node (node (node (node (lf 1204357) (lf 131948912050230) (lf 1204357) (lf 1204357)) (lf 12027736542807803314182) (lf 16577896691) (lf 1080987066810892384)) (node (node (lf 13758603405) (lf 963886876946251860) (lf 13758603405) (lf 13758603405)) (lf 5839167571) (lf 3514795) (lf 10200989720)) (node (node (lf 1946329101) (lf 7969732107153134878732) (lf 1946329101) (lf 1946329101)) (lf 6510321741) (lf 3457357) (lf 963856087936057372)) (node (node (lf 1098979476296204436) (lf 1044953871812329508) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 15369543845) (lf 963853888912908312) (lf 94562295398444))) (node (node (node (lf 4630814725) (lf 1032246) (lf 4630814725) (lf 4630814725)) (lf 12101460473106039095304) (lf 13798732086116386258998) (lf 702645107840745496)) (node (node (lf 46732801155093) (lf 15033417824) (lf 46732801155093) (lf 46732801155093)) (lf 119311307415701) (lf 3490077) (lf 918817895323631640)) (node (node (lf 99517413499013) (lf 1153051255569743886) (lf 99517413499013) (lf 99517413499013)) (lf 16980353229) (lf 3277145) (lf 8265060165114212745244)) (node (node (lf 35737953542169) (lf 9445705834526858215462) (lf 35737953542169) (lf 35737953542169)) (lf 15503777959) (lf 1335336) (lf 1008900882987483180))) (node (node (node (lf 4764852231) (lf 117656200593472) (lf 4764852231) (lf 4764852231)) (lf 5167996939) (lf 114852565098911132447113276) (lf 918817891967893528)) (node (node (lf 7822230218758660702340) (lf 7969660047360073564168) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16577650887) (lf 3424565) (lf 1080947481909264408)) (node (node (lf 10920724715757726105608) (lf 891794095449096212) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 17181712600) (lf 3342703) (lf 1134992876461064220)) (node (node (lf 4362575901) (lf 1044953873154506808) (lf 4362575901) (lf 4362575901)) (lf 132507057823949) (lf 1008905283517022260) (lf 13422362670))) (node (node (node (lf 13490135177) (lf 117661166649416) (lf 13490135177) (lf 13490135177)) (lf 1062970472097464516) (lf 70927023743041) (lf 918817891967942680)) (node (node (lf 5973155865) (lf 127552476282888) (lf 5973155865) (lf 5973155865)) (lf 123709622395033) (lf 3408193) (lf 8264916049926136627228)) (node (node (lf 1482805) (lf 9076626836764408348708) (lf 1482805) (lf 1482805)) (lf 1990819) (lf 3473789) (lf 8456241192)) (node (node (lf 1630403) (lf 1107994367903793222) (lf 1630403) (lf 1630403)) (lf 13503521126143666995246) (lf 10939777088) (lf 8265042163909842763828)))) (node (node (node (node (lf 1335431) (lf 1008918473160097846) (lf 1335431) (lf 1335431)) (lf 8486466154191170060422) (lf 68727329169461) (lf 1135030262339436640)) (node (node (lf 7527046286980775231620) (lf 138552693194836) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1744981) (lf 3293449) (lf 963853888912883736)) (node (node (lf 14765236372) (lf 828739302619283468) (lf 14765236372) (lf 14765236372)) (lf 8389369941) (lf 3342673) (lf 954848888547180572)) (node (node (lf 1396146674501828646) (lf 1071984265669754916) (lf 1396146674501828646) (lf 1396146674501828646)) (lf 7986798663) (lf 89620666974236) (lf 963864884029161516))) (node (node (node (lf 13221568645) (lf 963882476215304256) (lf 13221568645) (lf 13221568645)) (lf 128107668906183) (lf 16577872086) (lf 7379400274593406222360)) (node (node (lf 117108525670547) (lf 1135039055949430896) (lf 117108525670547) (lf 117108525670547)) (lf 9002984002601856041108) (lf 3326247) (lf 9298113859841822457880)) (node (node (lf 8412526040113556504708) (lf 738671708118220820) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8523620447) (lf 3318163) (lf 8265096193911231774748)) (node (node (lf 12416614552) (lf 9445795906519405789222) (lf 12416614552) (lf 12416614552)) (lf 128108541542600) (lf 963864889196724268) (lf 1008905279020367918))) (node (node (node (lf 13355786375) (lf 123153758814272) (lf 13355786375) (lf 13355786375)) (lf 44535388921925) (lf 140754468831452) (lf 774702701878804504)) (node (node (lf 1761433) (lf 8707601867903835865096) (lf 1761433) (lf 1761433)) (lf 48934106603545) (lf 3408183) (lf 810733698323644444)) (node (node (lf 11068532865973856059428) (lf 6789149506826970382372) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 942183) (lf 3482023) (lf 954862082686615592)) (node (node (lf 8389107765) (lf 1099005864776204344) (lf 8389107765) (lf 8389107765)) (lf 139104127590573) (lf 123151745310774) (lf 15033172014))) (node (node (node (lf 13557137547) (lf 13422805064) (lf 13557137547) (lf 13557137547)) (lf 1062970472097415308) (lf 70926889394241) (lf 1080947480969199640)) (node (node (lf 14563877013) (lf 9445705818034183798792) (lf 14563877013) (lf 14563877013)) (lf 1008925627771322520) (lf 3178821) (lf 963856087935991836)) (node (node (lf 64324987412517) (lf 7969876235535350530084) (lf 64324987412517) (lf 64324987412517)) (lf 7315693637) (lf 3383707) (lf 14227767336)) (node (node (lf 55531042086981) (lf 9445840970003470270552) (lf 55531042086981) (lf 55531042086981)) (lf 1974385) (lf 1080976071694614604) (lf 117659824472116)))) (node (node (node (node (lf 7158066364012550996100) (lf 1008923970718318646) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 40136939708425) (lf 139104664330421) (lf 1135039058432458864)) (node (node (lf 1155209) (lf 9298167937122211463254) (lf 1155209) (lf 1155209)) (lf 102762974726248130400632900) (lf 3326221) (lf 1134990677303099416)) (node (node (lf 6509797401) (lf 738671705165299726) (lf 6509797401) (lf 6509797401)) (lf 8389369885) (lf 3539285) (lf 10469507100)) (node (node (lf 1515577) (lf 1044936279760240678) (lf 1515577) (lf 1515577)) (lf 16577798375) (lf 1008895937198424092) (lf 94566456229932))) (node (node (node (lf 11074183301) (lf 963886874261880896) (lf 11074183301) (lf 11074183301)) (lf 119310502109321) (lf 1024123) (lf 8264843990133075312664)) (node (node (lf 99516071190661) (lf 1107993268392067099) (lf 99516071190661) (lf 99516071190661)) (lf 103367511432038939215151174) (lf 3391789) (lf 117657945423896)) (node (node (lf 88859811120685952352403462) (lf 7969822183543728963604) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6510288977) (lf 3490145) (lf 117658213859356)) (node (node (lf 1515672) (lf 9076680890955053170744) (lf 1515672) (lf 1515672)) (lf 16040960235) (lf 11543273516) (lf 442414))) (node (node (node (lf 1122313) (lf 16912449600) (lf 1122313) (lf 1122313)) (lf 44535388872717) (lf 14093889002893577470046) (lf 7895981166252251250712)) (node (node (lf 117657945915526) (lf 9445480638052814864392) (lf 117657945915526) (lf 117657945915526)) (lf 48933972287513) (lf 3359035) (lf 954848888546983964)) (node (node (lf 130303739076749) (lf 1044926384021225508) (lf 130303739076749) (lf 130303739076749)) (lf 1990885) (lf 3342711) (lf 123151745204264)) (node (node (lf 8657575997) (lf 9445831945212029468728) (lf 8657575997) (lf 8657575997)) (lf 8855504637150434525356) (lf 116553870237760) (lf 1008905279020384308))) (node (node (node (lf 10537246859) (lf 8855446073854818779212) (lf 10537246859) (lf 10537246859)) (lf 15973564614) (lf 17249042656) (lf 810731500105793560)) (node (node (lf 101715094446217) (lf 738667307118739468) (lf 101715094446217) (lf 101715094446217)) (lf 778267) (lf 3162439) (lf 7379508363183486566428)) (node (node (lf 93091568025198314593337364) (lf 1044943976207532068) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 16443580645) (lf 3506559) (lf 1135030259721961512)) (node (lf 97926681115941660810297348) (lf 141303419363561) (lf 1080980466318344259) (lf 1008905281033994292)))) (node (node (node (node (lf 2483101701) (lf 1135030259721961526) (lf 2483101701) (lf 2483101701)) (lf 48933703852101) (lf 1135041811574325428) (lf 1032259)) (node (node (lf 1728659) (lf 131956428636256) (lf 1728659) (lf 1728659)) (lf 134704738771155) (lf 3375389) (lf 7822338305145354944536)) (node (node (lf 1351843) (lf 891802890870751246) (lf 1351843) (lf 1351843)) (lf 15101304989) (lf 3490135) (lf 8265042150715703230492)) (node (node (lf 35737953558569) (lf 127554489548838) (lf 35737953558569) (lf 35737953558569)) (lf 16040911047) (lf 10939187240) (lf 117659287601196))) (node (node (node (lf 1006706695) (lf 116556688949312) (lf 1006706695) (lf 1006706695)) (lf 1044945627757707400) (lf 114852675792889672658419804) (lf 702645113209454616)) (node (node (lf 117110136348821) (lf 6789068426640514777096) (lf 117110136348821) (lf 117110136348821)) (lf 12618104422856248672326) (lf 3359023) (lf 123155503644696)) (node (node (lf 31338833174565) (lf 7305793440084505690132) (lf 31338833174565) (lf 31338833174565)) (lf 141302345474265) (lf 3309923) (lf 1008892086894460956)) (node (node (lf 417835) (lf 127555697508408) (lf 417835) (lf 417835)) (lf 68727060930605) (lf 548910) (lf 117653516058670))) (node (node (node (lf 9740205152083657170950) (lf 112163608428616) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 100344827939109294114947084) (lf 70927023841393) (lf 774702707247513624)) (node (node (lf 5972893717) (lf 9076626821371245559816) (lf 5972893717) (lf 5972893717)) (lf 123709622509769) (lf 3506491) (lf 85770363011100)) (node (node (lf 1360147563759878182) (lf 828752496758816804) (lf 1360147563759878182) (lf 1360147563759878182)) (lf 1892547) (lf 3375485) (lf 123151745286184)) (node (node (lf 581699) (lf 1107993268392165444) (lf 581699) (lf 581699)) (lf 1957999) (lf 1335360) (lf 1080962874132135988))) (node (node (node (lf 10537246853) (lf 131955086458956) (lf 10537246853) (lf 10537246853)) (lf 1513262256791060552) (lf 3293443) (lf 83567179120664)) (node (node (lf 237595) (lf 6789140486433576091660) (lf 237595) (lf 237595)) (lf 1810635) (lf 3293511) (lf 98966515908636)) (node (node (lf 101167217803412) (lf 1071946878650286116) (lf 101167217803412) (lf 101167217803412)) (lf 15906676933) (lf 89620398735384) (lf 810742495222071340)) (node (lf 8412634141899923931268) (lf 17248952557) (lf 14362632278) (lf 112155286831158))))))
set_option maxRecDepth 524288 in
private def p14844 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8f41c784f70ab6122c0d881b701b2016400c801d003624bc13280b904050d3e0a1834f12bd0f9607a81b6869f28c41a742638a5e1552074c375072e0aaa070c48109e90086070839901d225e4201896d0042098c4c1842b12a601040a1895f07ca0eac1bb8981080a0a444fe84f509e214bc2ae8551091a104402c81670a8b03640da43e58286257c4c18391008200844be83ef08020fe44c2897f1462114c1da80590922138c2a383e50a77056c490442b88560382131c40312da00844bc842b12a601040a1895f04c613c42ae848d01ca0162201c399045606b61bc83ae81d303841cc81e7045e083c1d882c3130610041fc81ac81c325cc4be80e112be04ec4a980e906ba0d4c1ca839712fe0ed4518840289ab10144c084ad846a0a941d8841914321004064440393060e4c08e804303be0d3c4bc838f09f213dc2ae855b0a76122c1a88059080a008400e898112da24bc156817b08390d3e02182a7080503a64be84d512f2039409d89530726010c0748983071e0ad427f84f70a5e156c2a2855509160164010896d06f20eac1f7840107f226144bf83b508a60d3c09883e481d304ec4a98393023a010c0ef8a3700b2007449784ad041213e42ae853b01d210b251bc1df091a12442ae84e30a7614040748a6c89ab1354518c0d9036d1da6278855d09f228d226ac2a70276254c021840394ca0162074c35708060eac1a883f914d103860a18a7280c325ec07084d501d1017e1c88a368003017c000806089ab0ff41cc843386ea0eaa0d6c97f130a114c43740e992f610cc4a989730726010c0ef80e912be06b400e82a7125e25e42568a5f041112b6159848f81da284a074c9730726010c0ef81ad054e25e453580e900be1244271850104120acc217443392f603841cd842786ea0aae1fe83aa83eb079453841ad872628c2070c97b12fa299c53789790856254c02081ad12be0384246855d09e21da4115896d03ba00840fb81f513fa0a4c147825b130224bc482817b006203b451c426383ba109a070c39903ce017c02d80e10032008400d892f12da08ac1bc820103fe083c14482ab04c60c02213c02103ee27f41498433130205ec49741ad94de25e402080e900be12342ae84f1091e14bc25684d5035a062c4c182c7084d06b60748041023a04d42e981ad101a0e440b3822b130610cc4b6442b873204f2213c39903ce083c218822b080e25b453b8980869f10ac1a7842694ef00844fe4433804207dc4fe828f13020ddc2194a6f845e1da2533c97b12e629bc5334a75854e28c2538c03914e129be5378a738276254a537c04314de0a9e00c8021003a24bc4b682a703ca0de4538c235040129be532805a94db0824159843094cf25cc4bc813b12a6010c0728a6694d725cc4bc804313060e3c52fc4f70ab6122c52f4829930a25e41a3833903b220a2534c3b512fd299e02f8a658922138c2808a34871f077c1c782b50411298e154817b018d29861b183ec945f01444a9805312e60e4c02588cb043a00f40728a2e85830b041804a5f81ca017a52ec363083127f60ee8371052207da00fc1e513f9006e00f801b1209296e079804b00d1296614482ae94af0ddc1d744ab8956126e2a9849a94ab0b1410747e386320d023bfc7850fc6074c3bf47858392070c0e287848efb295423784690ef929563bb84630ef129460d28a5094a7047c01981288cff06a40cd81a50cfd294633e81ab0fc1107e124827081830274060441b86320b8c1a043dd883e0d5c20d43d987ba0d541ec4a4f863a11cc1a24a4d82a2292e2b384bb8a9e12ea524c387025d291e1db83ec948b0d4c521c35507d928e604e80c68867101c20e442f885e0d7421940af815e28e2520c31b068128fe0f283190636080a51ec31f068113862bc81c109da13820c9c1930ae613462ac84d0947707941c18203064a0ab40874a39864a043a517c207145e017a518c043146128de0c58134946b0e4c103c1df040d28ce04f82c1051928c60ef820700b628be27b855b091514562ac8514945b08d41d44a2b872a0eaa220c1c9088128a60ee81f4944f156c27b4441886e110221fc437087d10262048300944b105c22640c3813a030a209c41508260da2511c1d3078611122a5c313077a152a510ca21109e212422f884c94432884451846311412886233846d1151287e35e86c108da1a42064c327089d031606280070191287601c81fc943727dc2984a1986f207ea09ec1210279285e15482ea827704841cd813a942b0c841364a13813a035a508c321060112062408550941f0e1c01d81fe8a87101c21845278a86149a134c24904d10e961d2813c8a3f02f40578016816b0c9405a44cb8242147a24ac4f30aa61252244c489099515b62ae84f08a3f0e9c09e45198ade146225bc563096d147629c851e8907120c28e44d38a3e14e4269454d89e21574292408d865202322a4c32b02210ece2a483f287630ec41a983b28a9315b42b78548890b12142a64a0583a22812506c9f70abd12862b184a09417280c0ed44c58ac61312504c1e903d60c02503c2870575281618b83bf0889280e2b084e6940302cc08749ff82ca064a4fec383040127ee2bc89f983b613ae24484ea8983153c26044bf8ade12fa2a5c3f3088a152c2b0c5630ac127de2b7856c811b02340884487890e129a05ac0b5021d) (q (ReplayFast.packedGroup 6 0x81e29682fa840714a417d41ff8a560bea0e0c4db038107f626e81c083f713640e0409b893a026a001c47f000507de16e87e283d7047c52441e583d628ca024c049146907660f28a1c825f047c097412b823e04aa096c11f025904e60908138835b07940fe414983ca080a09ac1e7041d04a60f5828c81fb047c09440f983ca07fa07bc1e503f50106028804080af0e8c02b40d183ca283a023c0470092246204fc0cb002d018617f827280bf0bfc138405d894e070429c84de80ab09241364043805e08dc52d404182420e92010c5630a25006e2048301013e0a3200cc1dd03ed00064bd80190082010c46584030002084402780550732295c01080e112f20ebc497801b06ea25f44c083b10802261421e888f08960c7419c888a804300840008041008600640cb82050592089c281853909660522010c97b0002084400c83990082010c46583af009e0154497801b14ae100c01080e10edd015607b81ac8087015408e897b00320e64000821114ae100c1d883af130225b41f7836b06ae0dd41fc840103ba088c4be897f130a25e41c683b50086260c202845301a1016e029802080af079c02982c7041d015602a89528083015c020895f12f60de41ba897d12da0004108805512a60ec41fc8097080225fc482892104e6261412d815b049207643dd4057803225ec1cc805d0001010600c805300aa254c4af88cb12f600641cc81e70002084410782b300b601844c08057028601041c8805e80c30064000821112f60e640f3820f12be01544a9805b1196050c020811d06ee0ea41f783f907fa25fc4be838d076a04d425784e30a8e14ec1f34055803225ec1cc8055027901661fc83ac8033006402c804b119501664b98001043a085c4bc806112d900664b980010422016400c8979043a0854465896d005e024e078806880330004108897b07620fe41fe897f12fa01844b68217119603f407c8069012e24bc00c8921120a04ec023806b020e096c4a9807502b6124c04982018ab61262030c97b000208441d883f912fe0ff44be83b5071610044c283ef03be07941bc83af06ba0e6c1cb806112a6260c4c0811d08a613541b680d186a214f41f185530a81016602c8001042225ec1d8840107f2034207cc0f9035b00ac03440d192fe26144a9895f1242056c0ec87c280bb08441d74059827625ea00ec56f09ae0702000c00100a60072021c2c308610076000804b12f6000402181b701b225cc4658043007a03d406880ed12f224bc00e80590922138c280838f085e260a00dc37906ee006c4b640438086013403181ac8087257c4b988cb008601444a98143145e25e2021c95f007a01444a982a701c6050c02e40298692081a000c001119625ec0218028837312ac049405f80be10142148265095d010e1cc8233004225e4021895f14ae03c4201898100d225b4148802b01c2218a021c39903ce08cc10782c7130600844bc85e908060ebc4b6837713020a442028863008629640dac0eb00d1038615782fd0561010e00c802f005625b4497837102e60a540fb80e1082100a64b98001119625ec0da80290276254c021823b047225e44b68393009203640ef80df125e0274117820909f215742788097120a008c4fe81b91301010e09d895307620e4c1008042845f0acc06b402992f600044658973036a00a411c896d047625e404b8905004604ec4a98393040225fc1ca83f907560ddc4c0822f13f906e60bd81b8845f24840238768805303c4034802f005600a44b6892f120a08bc08389790c5e0a4c08683250d3508be4978905020e18bc0868325063e0bba0dac95f036a08bc06c806900560374497422f8476039c4bc42018092025c482892100d6056c1038093093613ea0dac1b512bd07d6192810c836b06d409d895300ce24840fa839512fe056c33841f5924219c40ad897f07f2290c1d541b5876204ec4a983f9080225fc490882902b603cc33241ad8762254c4af83f9080224844bf898502b607643dc4113847206b202eca6500b903a6124827280bf047402f405b8316015e163898280870fe44bf40218732079c1178a5480370a544c0400192f600841b580010732100c1d5896d07fa0dbc4be40018086260c000813b12a6050c4af804106d6015c4b9805b084e0ff41af801a80b7260c020836b06960d244be836d06de26044b6805b06ba01844bc838f09ee156c24580411462016400e892f02f603b40da406183ca12b202dc3ab075e10041fc8235130a25fc4bc8453071e0ad427f82630849010e000813b12a6050c4af804106d60d341a4839701d20ebc4be836d06de26044b6822b12e6150c1598209036206dc27b817b01b2156c497848b003a0162000c04307320002021c34912e600041cb8a7514d50006000836b055500064be836f12da100c4be836f12da07941b6898106d625cc000835d072e29ac11a82a503ea080450c8419125e00d419389050226041c3904001808625f41b7896d06da26041b5834d0692016c4bc80010922138c280838f1306101c030400181ca0002030c34d06921244271850114d9016e02181e5054e08d451682a500b6286424884e30a02082415982e9063610041a2402192f601840108375047a0e64155426589c6155a11ec02101d2260c1ba805712e6010c213835f0736254c0a1895f07fa006e1d8834f12f2) (ReplayFast.packedGroup 6 0x3261e480c8889b1ddc09887d084b7096c4d9418d831a057a04fc0cd013d111e25d84a4888b1dd40cf881c88870b3c445443d8832060a218c0ad0176005a1d0c81d03421afa1a1c6070c120da20c2c3bf0f35055e18983170e4d04ee0ab8184827300cc09d40118022035a026c04d02710bce25d83e680d700cc03542a5877a0e82127c3e907d60da20fec2f3049d040619684308137040404d4027804e07f205fc30f054901d619280be804b0e0c012403b807601d217bc32b089907ae01d81ea85630b941a142638662098a0c6c9f7051a0ac417b818d003910c61658a0686530ca4088442b87a20322012c039004904ce190824902650e06025809d01d6035a0abc0330702055c096442987fa0dd41eb43a9862e0754148412f86ea0f5c1ad83a8806f00dc09744278ff6118c3fe43c7864628921e2c3c5078e0da2212c54900620fda0bec0d301aa005a097c17d025d1046196832f108d101e1ae8353083910164ee88e7042e2792201c32b089d0fde195810e87cf07141c9412f870a04ba1f1c32b1401093e17c824f05310b1e1838293058d0f2e2b982aa876b021c2a443b3881e05da1d6c14b078201cc0a843a7829604c40af429b853615921d2c0b302150a3e13e828e8587074411d840f04da15ac16143a386ba29821d0c31305210e6e028813887330e040954397863e0d121cac4bd090e04221c5c12b070a0e042284179871605e21c9c14b02a10b0e1e1831305850e4618982c6871f0924133438b844e12e21c4c3dd13ad0a6e28a829a870f092c03742a5839e103c15242bb84720aea17dc3e105f50dce040837286ff06940ed437987c20a321b9c079002d0dc650582a486df076c5018290846708cc12e436b88e60d1a1b1c31f04590d3609889ac85b702142a4419182620642156c08502150a7e18e8344852f0f2c22742938ad2099419e428f87660a32144ca4b029d0a06260815e817f02fc087427f84720aba137c515052d09ae14f830084c71084155423d82ca007211dc1cb061a01cc0548108847314742bb423384c615a2116c085022108ae00e84b502a10866019812c806b00d40d64211870e00ec0a4420f86c60d5420e401f8072007a07cc37901f107f61b98a2881f308ac07c41f38a2a081a049c04b012504ee1bd812c82670a24180411d86420152070c39506d501d61c3812c80d7054c09640638652043a024c26b05fe09ba023c4bb03f9009615681488033009400c804d01c20106102827480530d6c1e9402580320134012813b12ed009602684ca80470d341404019808208b41198025123e011c00080410476248c19b8239123a08cc48f82110096006404b88f70046095c01480e701be246c24789168053012c01482931426245a014c2db0a9a07ca00cc0d901d6006448b402580820124116823b12aa08e44a88001066e019c108804b012e23f4099806b0046284c08e823c8033009414982db0a4a148c2b68a2700520062024c22d00ea0104108804909f6126c022823b00c6025c147890680c7000402080450422012427d849b0432019c0318097009213f429384fb041e0cdc13f825706de037c50988f886df284c19b827f05b6095c14988f8843308e404b828f120101d6020822d047208cc11d8211000225d44b5806700c6025c481806b04ae284c4818023125a08641498075092a07ca116c92512ae01041168211008a25dc02484fb0936025c484828f80d60242116c957124a0104118898700820844000822d06de025c022828f121108b6020822d12e108f613f8075047a143a147c257004601ac1bf8371051e0a4c249893300ea00ac08280c286ff01ac12b837109de07ca1b8c20101210dbe033804086db0c6c133436b87ee0ea202cc37500b10d7e02680e0869b083c27942199206041c496401f855a007a0b9c4010761044e1ca811280830104003804b01ae0194020413391fa095c4a84057869a25da020c05700960004099834900d2296c07882fd12c2257419b821910ca0ad44b3804102e6253a1abc39f026904ce02b804b0126258a04ac133095602521a6c21312e10d2e1bf80f8850b01dc00b41b9863e0442086c31f021905ce02484fb041e0a141f783b0827b01841a040578096015c1a5827501c30e8409e40578096025c03480eb14b6065c000805704ea0bf402f810d037201641bc837506ee09bc0c380e1069a0d5c19b8931120e262408381730ded0d5e38f885d0fce218405488f904ae24aa1a6c34d12ea084c4b7434d843e08644b541b9930e0cdc1a6871f1266041c484411d9252041c47e4057840a04d41a48389073e24944ab890900ae263c022806b02b606e408e435186320d121a7c63902321a4a1a6c21912ed0d2e1d3813486930e6409a405792ae25dc0c5805713210bf602f83408037282400d42fb886e152a07dc0fb14c501661ca805885df0fec1f642c7886e288a161c437088d042607f810883e707740f94137833227fa08ec11d026d04ce08e8132856310e422a42af8872116a155c43908ad0a9e21b8a04854b10dc2214291886e1112146c43908b109b627684a884cb14e429b42638a72142211ec4e3092d000e2978002846b153c283422f8a9e12c2113c559098d07fe2b181fe83f7158c0fd409b8ac6026a10ec5630a09080e2b78202842b15bc266420f8aa61432104c53f06a1))) (q (ReplayFast.packedGroup 6 0x6320eac1d5076515ee0cb84f88adf16842c781190b49154e2a985de8adb0d84007813d019e0b9c245c13504e91076195845106b20d9c245841d03651566173834681c71564071857e8ad3177c30984710a72182a296c36506b214b20bbc19902ca05da297c32b0a5d156e21484010805066e0cd85c3033e170214ec2df0681079614e81e4830f0d941b082ef023e15a40ac8085012e11ec1b083590242061c2dd85a10bba172c2f3813107c20eac4d5418786c20d64090811f0ab60c741a083ab07ca061a2b4c15506ca0d84177856586c2003c00a809904ea158c06b80670269158e004800f019e082c034455b8ac6156a2a7c54f0c39158e06785628ab7156c2c545638ac617440cf85a68ac718742a785630bfe098c2e845638a9e15e42758599038e076a2aec2e50681156e08a85988ab3038c2bd81190b11155e234861c851b0cbc14645558872052c1f0818c8aa71864236861280bb017411d40e781ce16e42d983bd0b55039e0738617078217ca073c3c3077e17ba071c0e30236045c2c840e38b2e04542ec40df81c6037c07280e7117d038e07188d901ba231a071c0e301b624da2a8c5510aa6251c110893e8aa7085c10d89408aa3230c46082131189066e0cd81a50b95153e23186188a9b014c02f43eb8416107a005c00b000a027a1e6c437061e07fa0bcc12502f10a8619383cd036a0a2c1248273083e0fac1b482a108a10fae1248273083e0da41f5454b8b4616bc09285c48a870f4c1ea815504d114de29b85430ec211ac3b2454388e211bc3bd45378eee1dcc236875e86d30edc1cf836884ff0cc413f82be8a3f01240f5800088630a1c19682b883cf079c21844bd83ce12f204fc1e7013d0f160f383c4849f079c127417d83ce05f2239c1e70a3d0dce0f383728827079c209436983ce0da200bc1e7002d0dae239853706d50a6e143830f053506b601781ac810712a4273407b83ce01ec041428583ce01fc14245278c9a1d4c0d387628a4b149c29244ff89fe150a2a3c88108d220ca2a1c83910820b3c348437f83860dfa2a0c32f06f114fe23083908a7b23c40a089ac8a7723ac0a089a28a73117414f453785ee0aa41fb452d810e0b6c296452f85ee0ffc228452d87ae100a295c13113410dc60e483708a27073c50580be84e30cbc28941e994360cf20f3c1e703d209c2294c4a30a2a0a621adc35306b60f5a293c0a701461b5a292c74f0d9e029432140d181a2022401d4171876e05c41e945238efa1d9c3af84610ec9148604e80ef01ad144e23482aa8a1f0c6c1a241b584922842025c04b005606d2243c487028604fc468450d8b3e16840cc859c8a13054c09c4145828a233c46e813f11a90516284814502862562284c96502822662283c165032510560cc81da879b0f3420a845089c310e40a584e106f10a6e05f840f0535114e234845282af0c240ab42b186320ac2282c2c503b1099e1248266816f02dc093817e8707002c002808e82930e0c0a441d980a604d2048c4e703b500fe01f8090830f13e42d340f781a203dc0ec8383030d0df61be8a5d07b50dee1bb837b0301140e21088448a03071c0e286e889ff13fc34682d3106d13fe16a82cb0d1d13f627e86af05a6221227ec2d505961ae216cc30b060e0c143914267864e099a168c031011d020e041801685470b4416982d910cd09ae151826a84b7096c4e044fb838e07140e486ea89f313e427d813f028a234a27dc9970282236a27cc96312ae050c46644f7930e23b40a089a4887b13cc35b82cb0d590ca621e8844810f021c19444f586120c1c1828872887b0b2c41e42d18d6e0b4434e4385870a10f2279c2d305aa220a278c32d056d13be16988448023002c00844ed864a08b2271c2490112285226fc4b7029d1376529804889b70de450682a489b30594254441d816a1072240c8490902213226bc08b016302c408544d5824a1dd2023c9fb04c5007607f801d008e0422266c1a51095132e038854882d705ac3f94177838605da263c1c9052112f606680168953052c0e581fa82df12dc0fd816f029d06160c2887b0f4a0f04450418589520ef40c244a989521e820b6c84b02da2072258c4b110390abe19882ae806700cc3fa417186a60fb20b6c1990fe505ae42581a70d7d011e0b8816b008e053200ec1cb003905a60b6814c803b127c252801d097606fc0b4814c832710840c98262876702a41d940338fba118c3fb4031806600c40bf44b9903a12ce45384b1884222521dcc3b904ed04b6061812c895f10bc4ec44ad882e0c8c228426d84da1482255c12d005a05fa254c3c310ed129e23187a6825b05fc1c2812c855f1084157417b82f60bda24ec8a5114e118c425449b87d209d215dc3310842098c1678287057508661c2821902fd0e160bf838503050fa602980d6878b092413983e90789126619383c908a1063625f818c892f052c0a6402784aa009a1f5c32104cd0f1613983eb06d20f141c18266892b114c453417b82f60fda245c32b07ee05ec22843a187421d7c245881c892701f4037420d841a09d2248c0bb0116042a247c55f13ee098a246c57104c5122e0d186be890f266c46b814512b512061de8830885b012c06b439d873a0e8c216447f89a2065222dc33106f111661678a0688af10840ca444d889a207a22ac1c7038a1b9a229c467113d) (q (ReplayFast.packedGroup 6 0xe1a137c325053907ce05081f304de02f619280bd053b07d408841f38876019c0ee81f308ee22e2137c0cf0b09099e05986010c3608cc2cd41f383c6078418781f303ba078c187829884bb02d42c642338656081e088842503eb01dc02241d784fa075a059c59b03ea02d40fa80870166066e1fb854900ee109412e40b380ce02cc18182f105ea13d4500819b0c2102ce03381dd03c6077c13380a1016618442fd82990baa14443108519084213c2059c267014207740f182070532144428b8519091202cc05080670466172420785cf02ee176a119c1df0861081e03385f50b9a081c2fe84210465099e085824f80fe01dc04f419b80ce17d42e4843703ba078c0f0830f081e066a0fac1f50b1908ce19681e303be13c424183ca840f17ec23085fc83eb06e40f3c11b0bc1008e01181f48373019c306419582620652086c1dd03c20c4c119839080cf178430f80670be2021c08682c90872078c0ef81e10b3603fc13382e1049e18041888331040e120c15c410d80ce29042f8406780ce0c640f3834080cf17e40dc830d00ce093430f80cf0219019e2fc80670bd20a74033826e853b033c166860084df17a416b858c83cf187c0f382e1037306e430a826706c60c7c527834508ba163430d85b703920e442e9856b034227e20f3c2c9049a079c2fc830d021b17e430083310872019c0ee81e303be078421785d308420adc28d802103fe0a6407f88b70142166c01a810c83cf06e430a82e50b1a04542cd81e700ea0dac1b1861b0f0a16dc231826994160e42133c2670b35093e17285f883af07740f0824e8373075c2cd81b90a92109403b804504d1097605580e28373186c0eb806703ba07841de846d062607241528567046a0974130827b00e206e42c941d7822a09a4067858c80cf019c15981d704d3187c2df83e104dd019e0eb85e1053a0c0c18d831f063a019c16f826880cf07740f086050bda16543018467077a071c1528567022a08d42c3826100ce01c404c429d853a1802142c2df053a0d1c13fc31d08e909a610582fc83af09a430f85e104fe0b7c30d85d30c020cc40eb851d08c615dc131427f827a0bf41ef820b04df078c0ef85d30c02108413f4269949e1852127c1c906260ef4236824e84cf04542c6424f84660a920f3c1ab0b51075e0f181df08420afa0cec0670131066e1378206830f12740c3846f08d222c20c3c49d030e215a09dc4ad082e04ea0c3c46110b105f6528852682f305e40ce81a10fc105e633e81990d29056e18e8450828b02ac07541218776117420140938a82024a08fc11f024218bc054869a8243028c053871c823f1bdc33c80a50fc903ee1db83b880130024150400b8012002a076c00906d103ae004828480f7002403d40e78012079a071c0090979027e004809e812b00241e2405b8012093a022c00902f9008e0048472802f00241b940158012104a009c009002d003e20083fd08050026004800f008a177a004c013001e11741ac8009147e0d12009c00f07e20054133800f08ba0054011840302c20024009808f00b501162ab860a8047003c2b48553001d005600a8161001e0d941b0835906ce15a404a83d30afe0c6c2ef860f08da0d0a00ac5a7008a008c00a4095801e0d941ac85690a85008e07483f50045005604b80710776003c22e836506b204840048015023e004c1eb842907b6023c527857b09f20fdc297817b014203ec20584f7067217642d885bd0b8e0f9c0eb8178808b0d941ac804507ae0f6c02dc549149e003c22e855b01c501161b2835904d20c9c03083f507a9008e1b2836101d9003e075800f0a1e016c043856e801f016c01180eb001e0d941b083590242047c1f6852d07a60114073808502b101164d7892713e601141c6815b0129003e02d802306ca0d841f6800f0add05060388a4c81d7008c07540f985de09d202dc02300b603ae0c3816280b7008c1b083590242047c075809700b503b61f680e881d7008c1b2836107da159206bc487133625a40a088e080b70eac29e40238b4e0d84090811f0046003c1fd83f9068a0d1c29e805f04621412007c00f002a09d42b6813d058a035a011c41d08ee169c0b08361024200241b3811f00260514067843501d602641ff853d07f2018413a80e901f2016c047802301da043a075c361001e047c07880f301d6019c00c817f026a066c2a589bd13b20ad44e54145801e005407180d7028a025c2b1805f022105162d38121023e14f41fc8275058a14ec0008145131514ee090853b028a269c0a088ee828b0cdc2c485bd01ca1572011c11f024214f41fc858b028a121c4b489b9138a272c2a782230045107652785a702c20024009841d01c6156c1fd80e9011e15922adc0cf02c20d84004800f0026032404780990aca019c1fa813500be113a20ec16106ca048408f8549010e025c2ad83ff083a13e22c5c121023e26c44ca814111e50a260e9839107860a221ffc121023e0ffc1fe853d8a7a264a2bfc57f0bba11ac2f1457f88de11c430b455d824223c446b88bd07f2056c479454f8242047c27c840111c10fc62a785de85170c2414980be804f0c642ae402384aa009c1f88022836b0a2c0da4541800e001406b429b81520a6a286c3df01d110c616584308337066c2864507833a141a1d9c4650a8105be0e5816e803b074400e418d8872) (ReplayFast.packedGroup 6 0x33c40d804711250c4606580cd013e005c1c3430d842a0f84098818d037e063a182c0cf0ee102ce222846701660b6c39d81c703b613944fb82f90607011c17ec0cf11290be63da845b05f102ce059889e8337067c40d40b38336111405942f9819e205a059c46708aa076c3e784e7096e13944fb846708b60be43d183c101650be6067873485eb13940ed42f3834a144a14cc31306dd0a5640f819f0eed09de266877484531e440398712843b1fcc054888a83db108434340e1876227c2017c695005e1a8a030c54d00c20d5c02f402f805e058401786bf0ce2293c07082990d91038603f80e082e30f0c0b8839081c303840fb841b0fc600442a0808f0247296c04c40e1949e1b2432d814b078609a41c880e10512065c2b38123097605fc1f380c300e209da03fc397063e0444087807f00ee027402283e907f609d20bec48f072105c6179856681c305f4134402f8d461a54362821d0d7e00bc23a834506a20d1c030854d00be29141d18171073e0b14364841903b2284c1de8229129a27d4356829513c500be35f8163043a0d8c18e829f06821b2c31d86710d0e071c17a86b705be035406982c505ba0b0434e801704ea1ab4125827b0132291407081ed008a00bc4ee42f588b615e427581db033e1932178c661084219aa177c62b084218d2163c68908421ae215ec62b033e188a14ec19f0d0d0a6623186ca84bf04943224247879e0ddc228422393ba27a411188e6848b18b434680a90ced087634a84670d9508164dc891504ae27120f8c6f9014e1c8a0f4c0a3014a1fa2001c11b000620ca0dec11b0006045c38640038236000a029c06104ea0044087805301cd06e62108458815f052c0b281cb024a008426f84ce8007000c22e80230666026c0f882f706760fdc50b842f10b213bc17289ea81370ccc0c34051840a0af201ec0231089000e08d8002806f02bc24d4021834607a2001c307004600dc02882ef0822211c42a82d304fa0cf42998535043a1214001879707820b1c14e885b07be15241fb8071142606e412f40038822211c405830704fa0cf42998561004214c428c85e505b6021427681bd10b6042c41f82f9048a091c1de82a5087e02845098101053206ec206803d0846026c00141bd8ac20b6c276885b107e0a9414381bc85df014401b830700460cbc177827d05e20b4c19e853113ee0ecc13187b285e31efc13e832f060e0ccc1d983e10aea15dc2428265053a0cf43c784ed09fd0bbe411884304c6108428385730fbe120c03a84591075014642c805105a60cb401b8307022e1c5413e833d0a6227dc131870080a3008c08b8710806f008c0f882ef02c2202c3e282f110b60fdc509838100a6014429782750ece06dc01b83f909f10bc60b0879702960e441e181d30abe159c25f84bb02a21d9c03883a702220f7c03042ef804607c442282d308220ccc21781b705ca0aac2b9848305de0af41fd804085df27bc4ec82eb00ea05e2172c50310110b5616a846f0e8d0b5e3d684690f290b5638c84610e350b36199823708a611c445642bf84fa0b1a078c43909b100e622f84da803f00e400f4067800e019a049c0f1012507be23681ee81db0e8c07642438486288215cc0d90a4907c608b871683df0ef4263400383e207bc00142b7860e0c1434f42b582960172150c0a50fb50a761e083f28047008c06980d501d60e1c08582770089008e011811b023218ea13cc1c503b509a60e4826884ef00ac04c41f5864a09bc03f8110817702ec03f81f4817702ec045804480bb074407f816500b902ee05d810a80470ccc01184770d2a045c119871680471a5419981170e2e08cc06980d5030e03ac1c3810b01ce008c0bc81f903660e22045c08b022103b652280ec84cf00ac02242618d8a11ac364401f8696007c2284149805e052212ec001137e04fc4cf402986a600a203ec2c500bd004e009807d00dd090e121847108d211bc457424384861184232885284872154235885a846f21642328850846b0c2c182870e84171f6c37a80a50ced082618583070e5105e60be8179101107e63f08857081e20f20dec1bd0799022e17f806e80fb01f404541e98262063a086c491021a0112063c3b304fa07a2002c00d000a031a0f9c6bb05aa221a0f3c43d1129078e225840b02ed02561248409012905a625b81c3029605a4254408b8116004a0f0c47f0ae5018e1738a408007000c03141df8dde1c1c09886d883bb07e41c741d788c62272031c0630411000e031800282df158421b84c708820bd40b741b98486014c13b410d8496124a059c07307cd02c61e8805480cf03ac058406380c606e408c85e0802b0c8c00a844a80c7019c306859b0166018c0eb80cf021902f60758548816702cc30d806303ba02f41fb41dd8c020b4c12e410d821a1632059c61f00c6077405941d78c020b2c2fc40b38c02021c0ef82cb08c20cdc0f081d703c602cc05a81610b59075e23081d703c702d42f541d78166075c2da84ed0bed078605a85d683bf0b4c2c641dd819e079c2c6410d85aa17e2059c3c30219018e059859b0c3e06e4133860103ce07cc0678063055a15f2031c1f300c6033c2c1830908c20cbc21c81dd03c6077c0f0853f07860b1c2af856704f2080c11a858104c2082c03888bb116a08dc04c41f388c20cbc21c81f30072034c06a804501d6)))) (q (q (ReplayFast.packedGroup 6 0x1c943838269033e1b62087c05300f7033c03d40ab82061d0a03dc0cb019a01ea029c11b0d96046408d805500a6189405d80750cae1954041865080a7043c08e80750046046c05583df00a502ae011814b038a0a342b885730aea15e42b08483098213ac1c8815f03b61a0435080ab0d3d04760118119023618c41c8855f13ee0bbc138410f8296071408c811b010e03a41ef862b031a139415e81da80ab18f405d80750d5e1ae434482c700a9040e12783a480f7107c03d80e9033a0d5a060c0030ce102fe00186ca8163117406482cc8157062c0804083884201561318239020100ce0cf804680530a4c0f74013909600a400980830066022404686fd022a19ec02a819d019e0182019c02901061e040198013010e1ebc00487f503921fc437e82a70abe045433d814d0fed020e00488a50026020c046816d010600cc01480130156070c28981db09ce158404480b107520eec0ed84e5017e138c3b6888d061a204a05fc4e30f9502c6397832100a902ae0e180870e72045435e83391145020e014816280670024121802982c200a43c087af029600243bf80330fee1f74009816d0fae076c272805b8a1a0632014c84b0026058400480290e92066c3d281a50a261e7401fc321036a03a41fa81dd00b500a600481610f0a004c0d3802901561b0404381150e7900a60d3800902c21e1401f874b0ef210dc0b687570052144c02380ff0eda1dc40fa86da807f00240b0878500260fbc12681a5024a076c27284e709d212fc25b8561045e02fc3e7814b092e053c03883bb0a3e02c4141850b0402020c0a58125026203c40ae8147020600fa058c11d1119020e08e881280531d7c0b68129010609e2009c00902de004c06081a702de0024009810f00521fd43f587dd03920c4c0c8836e805305bc0b18013021e069c00480290902070c0ed84e501621f2443b880f061a21f2058c1c303b6139c2b084e5001205dc45488a10fa20c3440f40298026043c004847902d627540b5801301b2002401480b082ef0ef405f8889022a13b439c416f82c205bc004852302da05da0b7c161034e1e8c0b0800902f605b40b7417b801205840bd81a50396076c27385610362139410a81c1101e04c40dc41c1839600240bd81a503b6139c2b084e5042a0e4440f844d037305940c740ab801202ac45441b18fa20e443e4417b8f2204943c8817b106106a60ca88ec834f00240c3419b894e1e920bbc7770e921d7c134876a827f27344c6813f135103060bb80c0832b088c10f822511c506463fa83bd0fe105de3bb876b077a1dca087c10f02ee1d7a0bdc7c1109a052c144416f8fea1e043f582690fb905ae2a28012818314dc060410f835206ac3ee40c18eee1d7c3a8876b0392069c14c40b188fa090c0b5843313a502be02e8239055d007606c801c81431504060401d8886079a004c84b003a002416d810e803b02841938009011202c2004c84b0012045405740098f46212c35f80cf0012007445381c50192117440e8895088a011a0b4c065013d02be00e80870e75017619881b8803b212c02e80af003a036445383a1021e0f1c44580d9046610bc258889505d605ec16789c8815f017422e801d022a229c39d881d017601d444a82bb111501763d187f3109602bc0b68169016a00240c883c9036205bc099842f00ba12c426a896680bb072c3e988210e7e1de40a5816501fe0494459805c8323036400e416f83d613720b4c7f310961f3c057816903960364004814b0e7603fc40e88a702de08740b2843908ba00740e083270792089c0f1401d803a21e20b4c0af076a0364050c8790142212a057c84b02d21e8c057800881670fdc2128a38815f1fcc2a480970a5e021c01783f703660e84059840304660eec2178a17015e12c446f80e5139102ce2a48087005e01c41fb842508ba28e413780b3100a213c2838840816702cc3e74177834e1d420b4c10f0d7d04a63a881650ead04860e883ac815f1b0c3e98821015e1de2004c84b113e1e8c004812108aa045439f87090252119c0d082f480ab0154076c0e901da107a094c73f0de21c2423385548013004c35f83270492033c074830101960e8c0048128829b27dc2aa82f88243021c43c87a3049a004c0878495038a093400980d90742229c40e804704662252087c1150e75028600e8161002500763e787a3005e0074453814d103a1fcc22280a105660bf2050c073038e0c5407f8439096610bc44a8331008e11741e3888b050e1dd4098839b1342065426784b703fe09441f3405d83f6133c0c880cf096500763d181c3005e052c050831500e6229c21c8169003a139c13c845d087201cc07f814b103a059402e822b11160eec191844e8143229c0cd845d0386059c39d816d103a0cac08782f709960284205812102ed066e0e1816702da0c0c40e416f82ce05b440e827901e2139a090c14b0992131425d84e702a2048413c4169838e03fc25081690211053639d83e30fe502ce0a581c308ba09dc13c84e7096e13540a64091839206640b78090802721e442588a70166090c0178013114207243b9819b0671004e45380b3048600bc0b18013052a072418983bd03de0dbc2af89f705f2067c1318304852b1cf40e380ab819e0a5440f8047112d004e11684d7010a0bfc08580ab019a004a059c84b114e00bc059889e8673) (q (ReplayFast.packedGroup 6 0x1a82014c041017e070c01180030052014c19b833500aa13f40a780390d69014e020800300460244066819502f60cb402940298cd219ac337867305960cb40144005808204ec01182ad000a284a01bc00f003213b40b1400f80a200640078041000605740b08023016602e406380370d1e1ae435482f30c91031e34f86a50d160bcc32340378082000c09d80230a8200dc0668a390396052c1c883c30282042a05cc6690cc6190433981a5081e0dc2059c041027602ca007c051001e006201bc1770cbd003e020800302c204ec0078091018202e406681af064a008c1cd811100e2294c0bd803702e20f0c1fc83f5027e1912060c6a70d16040434040b9800602e433a400f835e008c199852f001e15241fb84251476285c04b817904820a8c4e340198082000c01180e30032066c06080c702dd03060b080510082000c0c8814d024a072c09d818b004606bc087867f00221504039808f01fa23fa00cc0190082000c01180c1031d0066020800303160584028816f0322052c0a681250512006408e414d8c460464322411d8c7a046434b4019864604ec0208023000600440bd85410716072c047810f0132046412f80188073008c27e81cf0006047416586ab007219a208ec0030d3e053435240cd819a1b32063c0030046063c196818b069e031c08e419b831e0ccc27f82cb023218ca0cac6b50d261b1c08088228173000c05c8666817f000c05f86628323194c08c8624831f1a3c08c863481830104001813b00460ccc060418b8c62046434540c188f606cc0bc80c1095d0476001811d0d3105ee32f865702ef194c080865082df189c08c8662819b19743448697038a020a05cc0230006198c339864f05e203341c840918046000c335868f0cae1ae405c868302960f0c048410f8c7e18d4087862c82db04c40944041808205ae188806501020262094c421025100a6189802882d30acc172416784c2287a0afc1c3082902e601180b8803b13cc00e415d856e00ba071c15d01c5000e06c800280f301e41c3415d81b206f20a7c45f05f5051e1648194826f08ec2238120816b1ca41c886e8808304dc40481370232010405a870a826f010406780b5026e051c08c8844828f051c3884137826e053c21c82630ae2057407f805102ca07340fd87c302961e520aec137008202d438b414f90b204de0a7842104c615cc268813700a1053e08c8041016a1d120a3c1190e6d04060e180828083019c02081010232051c0678836828f040408c8041107e03fc09d87db0f7a20040a3848c8203010439980cf0e5a1c3c09d86fb0dc6072c38280838332011a020c07b05b2010408c8083020210e402880cf105e1e3c3df82b51005040604180cf108d020e07f832d05960a1c42c843900a202a404187ff0f0e08ec24f84a30942080c28a853303fa0cf2046c1010e8901060288041019e1c4437287070332059413c84e5042a077c0c7404180a21d1402084b5012a01c404186e10dda1c043688125011901064fb8519051a10c41ef8040829b0b2c14541478f1a03c4400413b82ce0142094c1e104c50406210870a81d70dec1d7405580aa07ca071c30b060e18c2066ca0d04e1032623486ca818307b4365402988de09f401440bf8d16038c34c40b980061a8205bc07102e1014e23582be80a3014c3e1805100a61f82010c1bf0041014602980c110b2040c19980c9046e11ec067807b085e0b9406580cd00a202e44f68337012a27bc00b80f503060b44125826a80a30cbc1558573090601ec0678333065227bc17480ef01ea03cc0ce817f016e084428480bf00a208fa064c0cf085e0b9404a839b02c203ac19d80c9101103ae172842f065e0ccc155857309062114080883d017204ec10c847707ca27b419b89ee819314ac3b140bf908620bc05f878e8183014c06080c90d29038e32980bf0d25032600180870e2d02c605880030d290306029808b822e1a5202ac2d305961ac2029c05500a6046437f80678196033407580670116038a04ac099070e05a202ac053012a015205fc32f07c20f0414740958232014c043811b0c510156001867c80a7014c04a80c10206015204ac08700a6015608c86f280a7014c05f82cd00aa0b6c0648094823b000c08c863e819302fc02a82db06660cbc064811908f61d0421583c70766082439487310aee09f4132833d0596033c39b40c985b60ccc08c847b0c7610ac00140bf82c20152056c07b110102360e2849680ab01541f1808d015711a404a408d80aa0f8c046809582321d12046c3e30232140438580cf0e6e00cc36e405580aa117423482cd019202fa02ac055023202fc1da874480ab0ccc02a811908f60f1c04683b50176000c35b843d05d61a1c217842113dd023608d863a80ab015400180230cb61adc0e286870066193202ac327012a1262029c333030e014c08c805502061d14081832f02c202ac0e48741007201ec39440558232046c02980550d9a18fc18481c902c202ec03a80870d8e1aec35886a704fa0cb416582930549015608c811b00a60cbc02a81c902c20234011811d055a0214056842d0131047631c80390c610236046863a821f18ac0198622816f02dc188405382360464029846908de0b5408186cc80a7046402981030e8a014c08181190dd2046402980ab021e040c08c80cf023a1ca40be870a823b) (ReplayFast.packedGroup 6 0x10bc05c8049822a008a010c16b009a0934017816100120004010808500920262026c16b049a00bc019807902c202bc05081070a820b740264107836e01142178015020e0b8c09141078012065423c824313b10286276803300f205ac04b808102a601140508101055206dc0c040a1835e028406d40af82d609340178079015e021404b808102a6030c0228101035e036e217801502f2237c06d893c820306dc0bf40af849a039405740e7813209d41188a5a81cb05ac017803300f20114026836305be03740db8099009600a4016817f0415013603c816b02c20024000819508f2090c086804d013103760198079008a05ac0b082df076206dc04c804b005a05fc0bc8938815f05ac126802f006605842a0809914b6010c1188275073a00540db80b90702037405740b99386244c12b89b6815f026452d8043046209d41ce8015129623ec12b894480bf20b43ff8835015e20ba019c1410065016639587250e4602bc381403381ca025c03c816b02c2002400080330092065423c8243009a008612181950122064c08a81c90172030407e816f03b60f84272821500420632026c04d01fe02fc0808165016204c44858129020e05341338934809301e4116810b01ce013c02f4033801205ac0b0802f028e0624087816700b20d7c02483eb0276002409081c9026e00cc09540498012059c087802f012e012409b847906990166074802e80930924139811300b201220c9c101022a0332072c141013205ac0ca800902c2090c23e8089005e06dc4e580e511c105061a0831d068e058423a4135880a04d4110821311c904d6471821b13b503e6079834081c301440fc40cb86ae04f205ec087005d02460a0817b022a0482005c3ef001600240b5807b048611e40c283d901c1002e067807b02d6002c1f781b100ce0254013806101de03d41a2801b012202f4228835b148e122a05ec407041e04d407c401585ca00544234047905621bc23381b9017a1a7440681a110ce011c0dd8192817b20340da806d037220ac065800b017a014418e886f08ce1c8443381c7008e065c03d834102d6025401380ef003506e6067869d00da06d418e82071056045439041b580da0fbc23a807d012106ce1a3827f068106c6030834083530efc0e981a106dd060e233886e828b002c18f8145022101f603e834680370b4400d8182834f07441ca8150834b0eac515820c833707241b7401381fe118c07e40018002004a004c001001100be000802e833300041144185800206120cac001074106460008444831f000440b418b800219620c4c0010cd905ee000873c82ef000443c416f80021c220b4c001101d0596000880482bf0004410415d800221c20a7c00110e905360008840828f000434841418002213209fc001106104ee00086b2826f0004342412b80021b0a092c0010c6d048600086c0823b000435f411b80021e2208cc0010f35045e0008790821f0004325410180021d7a07fc0010e2503f6000873e81e3000439340e380021cba066c0010db50326000876a818f00043e440c180021bc205fc0010f8102e600087388167000444f40b18002213a056c00110f902ae231874480fb01f41a2409180c2024204dc2df1481024623a83448107000439d40518002024400188950002229c004818700a201ec43c405180020024452817d1039000e0488003113a1cdc3f780ff10321f3407884e702be075c233889b149e2262001c0910006293c02880830ffa1f5441388ad0136057c22e82b10a1e224409b888081371f5445684e7096e0484056408381fe293c04185390662040441187b706f215e4275837f0eb1020e19881c50f621fe43ec814b08ce0f841bc84e1008e15d40c4828080a307143a286ff0e1601443a04003812207140018027010603fc05587fd11621f544138891029606640b2823d013502ae0488083004e02ac058845d0ab201841a240b1816229041648101104a0a6c40a40b18202204441282c3102902ae21387fb0fb205f403d87ec810707143a286ff0e861c2c2318082812302440b587ac8137130c0ea4091812205ac3c14091812205ac3cf87ab08c6026a048c16b0f0602343d680910f3e026e080878a8123119c3d4408d8002293c004408b8352051c111822113c101b6000886880ab0154036846d08c622b2036c85108be216202ac8ab1162119c42b405380021e8a028c19908ce011a020c001097100f600087ce80730004445400f80022292002c84b000300040028041001e13944fb850d0519003e01e8119001e046c01c813b0c5218ac000815e808300040028039007a046c08c80870c7d00f602081170079010638b800f8002003a01ec00100821a5201cc0010081006e036801a8047023439b4003887210dc4584001800611a4000889d019e008a001c001007a033c4224001859a04ec00180ab000600040458716806f091401482a0802b05a442c400188ba026c01b8323052e0cec3f082d708ba1d8c092800102560e641a98355002900de03d803702d60b5a01bc0030e2e03fc41e828705660ca42a38235065a01cc42c84390fc208ec01b849f094a080c25d825303a20e4c3e14037815214a411d40298146029c387400381360ed400180670192026c03380b080330fec074400f810e0016028800f003200dc02080230006001405980290182))) (q (ReplayFast.packedGroup 6 0x5c1c18097001200541cd842f011a017c02c800b08020d1c1f28521006605fc02483dd01c2003402088f4800f0004003809901f2019417f806f013d00260018105002e002404b80930096001c2558050801300040098003020a005c04c8009004e0042004c003020a004c00b80990706002401a806d00ce0f94290821900a10026000808d000604142008345068e0c641f2852105da002402840078132001c216401d814a017413681088033052c03e40138002143c00c80688007000400b80030dd2011c00b800300721ea2001c0230002000c520831b009e000400e8003804600e40018741000228f41cb831f002e11d4212854907ee025c03b8145013a01141f4801e8007000402386dd0e2e000c22e808d002e010c01e8278800700041cb8717000200b41a38397002e004c01780f501de08640014013800200b41cb801701b2004c008402d805a0262021c19f0e1501060a18043133900ce4e188df008626ea016c001068e0d1418c8397011a008c04b81ad01e600bc52d804b005a040438b81b700561ca4010820507fa00cc49c402380d20004020850f00c6026c20081b7005610bc043802313a101060348001008e01a40008a4f002e0104173802f0dba1c5c0e281ab0e8602ac0ed803d89ce158401e404180d200fe0008037068d0086010804d00b500462a08011011d007e176801f05520164097815a806f0fec09e401d849203a401b80ed14820db41d181e4801f0b7c06f400b93be279c03888e880130e141ae80ea800b04540174001800a00240008017001e015c005813f022e0f0c1c88567017e12ec0a581510082040c00e400b8322005c007800b061e00240cd803f02ee0016002807b010e047408a808280730fbc034400b8072000403a800b02ee002400b800f00f2055c002819b007f0f0c029400b807e002c059407d814a069a004c009030d01e60c8800480070b8400140438436010a038c217008500a60148244802701f40094069802e058a006c75d0da602a43a64007800e0034034406d81160904021406780860bb4045404d84b2096a024c04300920d242a8402981b200a2019c04d084d00ae019802b053a1a52019c0330c99017e068813900b1016e010890d04aa243a02cc23f026a010a023c06700fd010e415806d008e21ac021885f06362904027c03f049201ec16082ec808701b4023886b149e21b43e38043009e1c8408a869d02d6025405b8798809f01b4023886b149e21b43e38043063e0d8c3cc817100e20442024c8c9128608844a4404380da010c52780488083066409f401d8876041405d8075009e00741758477008210bc0c389ee80af07240e9811680ab04c402e84d308ad00de18d8249060100a601b80290de9013605180a70e610126415886d08c621ba01ec0b50e85004e0008017019e004c0c48013000a02ec0264013800a02ec01e811502de004c066403d819e04dc01e810e80270024009817a807b001405d80cf033e002427d8091002604540c5802f0256052c074846307be076c0c684e48027067c00484fb01fa1ba4009814b04f209a4272805b01e1004e009817a8017005c00581170002003c01e804901fe021c05d813f029a05940be80b0809300f4005800f002e045c0e980bf054e157c058855502c900f600483ef0485002e007846d009200f402a8057054e04542af89f7001604ec22d812a8017003c02b83bf007a07242368055054e159c25d839300e206740054057802e014a02ac0830002003c043807500aa0c3c189815c80ab0004081804f001e0fbc00b846d007a01541df804903920a440d4855f031e27dc22d815e80ab072400486e90236040c043804f030a04640d08298809f02f4092404d822a0302024c04d001e012400080bb08da04540b781a9061e055c09980e2809b003c02483bf0002033c05d846d0392049418b819506dd012606780170316000400b80bb022a1ba2007c009001d010e0c1886a806702843b1402b8356068c4044021936a270412b8910802f00cc0b58021002e0134017802b008606ac0d187fe80871d6c0d08754805700cc010804306c6005c0b58541009a00bc0158153012e0e6c0248061068a05cc0db84f90eb613e408a86d480930584019802100860d8c00b816b0a820134017802b02aa054c04b839b05c6030c0db80550202036c042804901ae07a402b402b8132039c52d83df05c6016408a805e802f010c1b18021006601e40b582dd058a03540698045083e005c0db802f01ca026406e802b005a05fc08a81f0808700841cd803300f205ac0b08009000211e41218043058a03540698045002e049c0ac810101da03ec1e9802b01920dd429e404380120584121816b032a0084019804d00860322026c089083e03a404c804f04620d5a021c0ad018e053c0b68168804301340b5824d005e0e6c019807902c206dc01083630142015402180970102054c0aa8045085e045401189d900af06dc19f847500ae13e404284ad0d9e1b6436f85070da101262178048810b10bc05081b70186040415c8049809224f202bc173048e0692021c161004201540b5824d005e01340508363036e0e6c01980790132010c102808508ea0b741628045050a0374015802d0762056408084490572047c12e89cf00ae09ec0ba87f880ab117414f8054814306ac0d08758810b) (q (ReplayFast.packedGroup 3 0xc0828017006204b2004c00100d20234009800503ee005c1be802b036e025c0a48020800f0c543ca87c3107a01cc00c40058002001c20d8013000a0024173802f00561d8c404884510b21f0c02a883c801300fc0044005800e002400180010026001417380370ab1002600080070026000c00481b305ce0012004c039002621fc00080070836000c00b8793100e210c41d81d100e621fc18a81b310aa0b9c00e802e800f01a40098003020a005c0038011000604140098017000e0e0c04b800900020e6c013803500160d240ec80cb00c20d4c1f28521003601ac27c800d0091002e00980070002009c01a8003020a) (ReplayFast.packedGroup 2 0x4c0028001019e00ba000c003022a004c41980690002001406c802b036e07dc0468003020a005c004800d0016003c01083bb000d003e01d8180801b00a406281f9127500260348001000a036401581b703ee0234009801707ba0df4004800b004203dc012800e8017000400281b703ee)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14844 : (runProg 6 (evenMask 217) (s14844,get4 s14844 0) p14844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h52 h60 h72 h79 h80 h84 h88 h96 h103 h104 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u103 (R u79 (R u72 Z335 72) 79) 103)
  have u8 := (R u72 Z353 72)
  have u15 := (R u79 Z724 79)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R u79 (R (R Z772 u71 71) u77 77) 79) u80 80) u111 111)
  have u95 := (R (R (R u79 (R (R Z774 u71 71) u77 77) 79) u80 80) u111 111)
  have u94 := (R u95 (R u93 Z1484 93) 95)
  have u89 := (R u95 (R u93 Z1489 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u125 := (R u95 (R u93 Z1492 93) 95)
  have u31 := (R u95 Z1553 95)
  have u91 := (R u95 (R u93 (R u79 Z1591 79) 93) 95)
  have u87 := (R u95 (R u93 (R u79 Z1593 79) 93) 95)
  have u127 := (R u95 (R u93 (R u79 Z1595 79) 93) 95)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s14844 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5656 u91 91) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1762,(R u88 Z2884 88),(R (R Z4683 u60 60) u124 124)⟩,⟨⟨(R u72 Z285 72),(R (R (R Z5815 u60 60) u124 124) u127 127),(R u72 Z285 72),(R u72 Z285 72)⟩,(R (R Z2053 u8 8) u39 39),Z3326,(R Z4993 u91 91)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z6949,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3651,(R (R Z5127 u91 91) u96 96)⟩,⟨⟨(R (R Z1355 u89 89) u94 94),(R Z7543 u104 104),(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,(R u113 Z2555 113),Z4083,Z5438⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5701 u91 91) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1831,Z3018,(R Z4731 u127 127)⟩,⟨⟨Z459,Z5864,Z459,Z459⟩,Z2170,Z3452,Z5023⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7087 u71 71) u104 104),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 Z2360 109),Z3724,(R (R Z5154 u60 60) u124 124)⟩,⟨⟨Z1419,(R Z7610 u104 104),Z1419,Z1419⟩,(R u113 Z2614 113),(R (R Z4270 u84 84) u96 96),Z5499⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5738 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1870 u104 104),Z3180,(R (R Z4938 u84 84) u87 87)⟩,⟨⟨Z506,Z6754,Z506,Z506⟩,(R u75 Z2219 75),Z3540,Z5049⟩,⟨⟨Z992,(R Z7249 u104 104),Z992,Z992⟩,(R (R (R Z2483 u80 80) u104 104) u111 111),Z3821,(R (R Z5187 u60 60) u124 124)⟩,⟨⟨(R (R u29 Z1483 29) u31 31),(R Z7707 u104 104),(R (R u29 Z1483 29) u31 31),(R (R u29 Z1483 29) u31 31)⟩,Z2750,(R Z4422 u91 91),(R (R Z5537 u87 87) u96 96)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5769,(R Z167 u8 8),(R Z167 u8 8)⟩,Z1949,Z3267,(R (R Z4967 u87 87) u91 91)⟩,⟨⟨Z580,Z6838,Z580,Z580⟩,Z2275,Z3596,(R Z5090 u91 91)⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),Z7515,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,(R u113 Z2514 113),Z3874,(R (R Z5369 u84 84) u96 96)⟩,⟨⟨(R u49 (R u1 Z1678 1) 49),(R Z7748 u52 52),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2796,(R (R (R Z4543 u60 60) u96 96) u124 124),(R (R (R Z5605 u60 60) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z5660 u60 60) u91 91) u96 96) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1789,(R u113 Z2927 113),Z4696⟩,⟨⟨(R u72 Z289 72),Z5843,(R u72 Z289 72),(R u72 Z289 72)⟩,(R u109 Z2110 109),Z3339,(R Z5000 u91 91)⟩,⟨⟨Z696,(R Z6953 u52 52),Z696,Z696⟩,(R u45 Z2332 45),Z3677,(R Z5133 u91 91)⟩,⟨⟨Z1362,Z7549,Z1362,Z1362⟩,Z2575,Z4102,(R Z5449 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5712 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1846,(R Z3023 u60 60),Z4908⟩,⟨⟨Z478,(R Z5868 u127 127),Z478,Z478⟩,Z2178,Z3458,Z5036⟩,⟨⟨(R Z930 u84 84),Z7202,(R Z930 u84 84),(R Z930 u84 84)⟩,(R u109 Z2364 109),Z3733,(R (R Z5162 u60 60) u124 124)⟩,⟨⟨Z1427,(R Z7618 u52 52),Z1427,Z1427⟩,(R Z2675 u124 124),(R (R (R Z4303 u60 60) u84 84) u124 124),(R (R Z5503 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5743 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u109 (R u103 Z1899 103) 109),Z3195,(R Z4946 u84 84)⟩,⟨⟨Z511,(R Z6758 u52 52),Z511,Z511⟩,Z2242,Z3568,(R (R Z5054 u60 60) u124 124)⟩,⟨⟨(R (R Z1015 u24 24) u52 52),(R (R Z7266 u52 52) u104 104),(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,(R u49 Z2490 49),Z3826,(R Z5322 u84 84)⟩,⟨⟨(R u29 Z1504 29),Z7716,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2774,Z4451,(R Z5554 u87 87)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z5780 u60 60) u124 124),(R Z191 u84 84),(R Z191 u84 84)⟩,(R Z1972 u104 104),Z3274,(R Z4972 u87 87)⟩,⟨⟨Z585,(R Z6861 u104 104),Z585,Z585⟩,(R Z2289 u124 124),Z3617,(R (R Z5099 u60 60) u124 124)⟩,⟨⟨Z1309,Z7521,Z1309,Z1309⟩,(R u113 Z2521 113),Z3878,(R (R (R Z5379 u60 60) u84 84) u124 124)⟩,⟨⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7797 u52 52) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u103 Z2816 103),(R (R Z4579 u60 60) u124 124),Z5618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5677 u60 60) u91 91) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1818,(R Z2970 u60 60),Z4703⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),(R (R (R Z5851 u60 60) u124 124) u127 127),(R (R (R Z322 u8 8) u15 15) u39 39),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,Z2150,Z3359,(R Z5007 u96 96)⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u94 94),Z6987,(R (R (R Z721 u77 77) u80 80) u94 94),(R (R (R Z721 u77 77) u80 80) u94 94)⟩,(R u45 Z2336 45),Z3707,(R Z5142 u96 96)⟩,⟨⟨(R Z1382 u31 31),(R Z7555 u52 52),(R Z1382 u31 31),(R Z1382 u31 31)⟩,(R u49 Z2590 49),(R Z4146 u96 96),(R Z5459 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5720 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1853,(R (R Z3049 u91 91) u124 124),Z4912⟩,⟨⟨Z496,(R (R (R Z5872 u60 60) u124 124) u127 127),Z496,Z496⟩,Z2188,Z3512,(R Z5041 u127 127)⟩,⟨⟨Z941,Z7208,Z941,Z941⟩,(R u45 Z2394 45),Z3758,(R (R Z5175 u60 60) u124 124)⟩,⟨⟨(R (R (R (R Z1461 u84 84) u91 91) u96 96) u124 124),Z7629,(R (R (R (R Z1461 u84 84) u91 91) u96 96) u124 124),(R (R (R (R Z1461 u84 84) u91 91) u96 96) u124 124)⟩,(R (R Z2679 u84 84) u124 124),Z4350,(R (R (R Z5518 u60 60) u87 87) u124 124)⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1927,(R (R Z3209 u94 94) u125 125),(R Z4954 u91 91)⟩,⟨⟨(R u75 Z547 75),Z6805,(R u75 Z547 75),(R u75 Z547 75)⟩,Z2247,Z3575,(R (R Z5076 u84 84) u91 91)⟩,⟨⟨(R Z1119 u24 24),Z7491,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u49 Z2505 49),Z3848,(R Z5347 u84 84)⟩,⟨⟨(R u29 Z1508 29),(R Z7721 u52 52),(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2780,(R (R (R Z4502 u60 60) u91 91) u124 124),(R Z5579 u87 87)⟩⟩,⟨⟨⟨Z247,Z5797,Z247,Z247⟩,(R (R (R u103 (R Z2025 u71 71) 103) u104 104) u111 111),Z3284,(R (R (R Z4976 u60 60) u87 87) u124 124)⟩,⟨⟨(R u75 Z599 75),(R Z6873 u52 52),(R u75 Z599 75),(R u75 Z599 75)⟩,(R u45 Z2297 45),Z3633,(R Z5110 u87 87)⟩,⟨⟨Z1321,(R Z7525 u52 52),Z1321,Z1321⟩,(R u49 Z2530 49),Z3882,(R Z5403 u84 84)⟩,⟨⟨Z1730,(R Z7836 u52 52),Z1730,Z1730⟩,Z2843,(R (R Z4611 u60 60) u124 124),Z5643⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z5695 u60 60) u91 91) u124 124),Z35,Z35⟩,Z1823,(R Z2993 u124 124),(R (R Z4722 u60 60) u124 124)⟩,⟨⟨(R (R (R u72 (R Z401 u71 71) 72) u80 80) u104 104),(R (R Z5857 u60 60) u124 124),(R (R (R u72 (R Z401 u71 71) 72) u80 80) u104 104),(R (R (R u72 (R Z401 u71 71) 72) u80 80) u104 104)⟩,Z2158,Z3382,(R (R Z5011 u96 96) u127 127)⟩,⟨⟨(R u16 Z793 16),(R Z7082 u71 71),(R u16 Z793 16),(R u16 Z793 16)⟩,(R u109 Z2356 109),Z3716,(R Z5146 u96 96)⟩,⟨⟨Z1414,Z7583,Z1414,Z1414⟩,(R u113 Z2604 113),(R (R Z4178 u60 60) u124 124),(R (R Z5470 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5733 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1860,(R u45 (R u29 Z3121 29) 45),Z4917⟩,⟨⟨Z501,Z6565,Z501,Z501⟩,(R Z2211 u11 11),Z3530,Z5045⟩,⟨⟨(R (R (R Z983 u84 84) u87 87) u91 91),(R Z7242 u52 52),(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,(R u16 Z2454 16),Z3763,Z5183⟩,⟨⟨(R (R (R Z1465 u84 84) u96 96) u124 124),Z7696,(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,(R u113 Z2713 113),Z4362,(R (R Z5532 u87 87) u96 96)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R (R (R Z5751 u60 60) u96 96) u124 124) u127 127),(R Z163 u8 8),(R Z163 u8 8)⟩,Z1940,(R Z3235 u31 31),Z4961⟩,⟨⟨Z565,Z6832,Z565,Z565⟩,Z2260,Z3591,(R Z5082 u84 84)⟩,⟨⟨(R (R Z1146 u85 85) u94 94),Z7496,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,(R u113 Z2510 113),Z3861,(R (R (R (R Z5360 u60 60) u84 84) u91 91) u124 124)⟩,⟨⟨(R u16 Z1625 16),Z7732,(R u16 Z1625 16),(R u16 Z1625 16)⟩,Z2784,(R Z4534 u96 96),(R (R (R Z5595 u60 60) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u72 Z276 72),(R (R Z5808 u60 60) u124 124),(R u72 Z276 72),(R u72 Z276 72)⟩,Z2041,(R (R Z3314 u96 96) u127 127),Z4981⟩,⟨⟨Z606,Z6903,Z606,Z606⟩,(R u45 Z2306 45),Z3644,Z5118⟩,⟨⟨Z1333,(R Z7539 u104 104),Z1333,Z1333⟩,(R u113 Z2551 113),Z3886,(R (R Z5411 u84 84) u127 127)⟩,⟨Z1755,(R u88 Z2873 88),(R (R Z4663 u60 60) u124 124),(R (R Z5647 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5657 u91 91) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1763,Z2893,Z4687⟩,⟨⟨(R u72 Z286 72),(R (R Z5840 u60 60) u124 124),(R u72 Z286 72),(R u72 Z286 72)⟩,(R (R Z2054 u8 8) u39 39),Z3333,(R Z4996 u91 91)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z6950,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,Z2329,Z3658,(R Z5129 u91 91)⟩,⟨⟨(R (R Z1356 u89 89) u94 94),(R Z7544 u104 104),(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,(R u113 Z2556 113),Z4087,(R (R Z5440 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5702 u60 60) u91 91) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1833,Z3019,(R Z4905 u84 84)⟩,⟨⟨Z471,(R Z5865 u127 127),Z471,Z471⟩,Z2174,Z3454,(R (R Z5026 u60 60) u124 124)⟩,⟨⟨Z883,(R Z7088 u71 71),Z883,Z883⟩,(R u109 Z2361 109),Z3725,Z5158⟩,⟨⟨Z1421,(R Z7611 u104 104),Z1421,Z1421⟩,(R u113 Z2615 113),(R Z4290 u84 84),(R (R Z5500 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5739 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1871,Z3181,(R Z4939 u84 84)⟩,⟨⟨Z507,Z6755,Z507,Z507⟩,Z2223,Z3563,(R Z5050 u127 127)⟩,⟨⟨Z997,(R Z7251 u52 52),Z997,Z997⟩,(R (R Z2484 u80 80) u111 111),Z3823,(R (R Z5190 u60 60) u124 124)⟩,⟨⟨(R u29 Z1501 29),(R Z7710 u104 104),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2754,(R Z4426 u96 96),(R (R (R (R Z5539 u60 60) u87 87) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5771 u60 60) u124 124),(R u72 Z174 72),(R u72 Z174 72)⟩,Z1957,Z3268,(R (R Z4968 u87 87) u96 96)⟩,⟨⟨(R u16 Z582 16),(R Z6842 u52 52),(R u16 Z582 16),(R u16 Z582 16)⟩,Z2279,Z3613,Z5095⟩,⟨⟨(R (R u88 (R (R Z1249 u84 84) u87 87) 88) u96 96),(R Z7516 u52 52),(R (R u88 (R (R Z1249 u84 84) u87 87) 88) u96 96),(R (R u88 (R (R Z1249 u84 84) u87 87) 88) u96 96)⟩,(R u113 Z2515 113),Z3875,(R (R (R (R Z5370 u60 60) u84 84) u96 96) u124 124)⟩,⟨⟨(R u49 (R u1 Z1679 1) 49),Z7762,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2808 u39 39),(R Z4546 u96 96),(R Z5606 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5662 u91 91) u96 96) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u103 Z1796 103),Z2946,(R (R Z4698 u60 60) u124 124)⟩,⟨⟨Z290,(R (R Z5844 u60 60) u124 124),Z290,Z290⟩,(R u109 Z2115 109),Z3351,(R Z5003 u96 96)⟩,⟨⟨(R (R (R Z718 u77 77) u80 80) u94 94),Z6970,(R (R (R Z718 u77 77) u80 80) u94 94),(R (R (R Z718 u77 77) u80 80) u94 94)⟩,(R u45 Z2333 45),Z3689,(R (R (R Z5135 u60 60) u91 91) u124 124)⟩,⟨⟨Z1369,Z7551,Z1369,Z1369⟩,(R u49 Z2587 49),(R (R Z4110 u60 60) u124 124),(R (R (R Z5451 u60 60) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1847,(R Z3024 u60 60),(R Z4909 u91 91)⟩,⟨⟨Z486,(R (R Z5869 u60 60) u124 124),Z486,Z486⟩,Z2180,Z3501,Z5038⟩,⟨⟨(R Z931 u84 84),Z7205,(R Z931 u84 84),(R Z931 u84 84)⟩,(R u109 Z2365 109),Z3735,(R Z5164 u127 127)⟩,⟨⟨Z1430,(R Z7619 u52 52),Z1430,Z1430⟩,(R (R Z2676 u84 84) u124 124),Z4334,(R (R Z5506 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u109 (R u103 Z1912 103) 109),(R Z3205 u125 125),(R Z4947 u84 84)⟩,⟨⟨(R u79 (R u75 Z539 75) 79),(R Z6798 u104 104),(R u79 (R u75 Z539 75) 79),(R u79 (R u75 Z539 75) 79)⟩,Z2243,Z3570,(R (R (R Z5055 u60 60) u124 124) u127 127)⟩,⟨⟨(R u29 Z1044 29),(R Z7270 u104 104),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u49 Z2492 49),Z3827,(R (R Z5335 u84 84) u87 87)⟩,⟨⟨(R u29 Z1505 29),Z7717,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2775,(R (R Z4470 u91 91) u96 96),(R Z5567 u87 87)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5783 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1973 u104 104),Z3278,(R Z4973 u87 87)⟩,⟨⟨(R u75 Z593 75),(R Z6862 u104 104),(R u75 Z593 75),(R u75 Z593 75)⟩,(R Z2291 u124 124),Z3619,Z5100⟩,⟨⟨Z1310,Z7522,Z1310,Z1310⟩,Z2522,Z3879,(R Z5385 u84 84)⟩,⟨⟨(R u113 (R u65 Z1705 65) 113),(R Z7801 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u103 Z2819 103),Z4595,Z5620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5688 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1819,Z2978,(R (R Z4710 u60 60) u124 124)⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z5853,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,Z2151,Z3372,(R Z5008 u96 96)⟩,⟨⟨(R (R Z722 u77 77) u94 94),Z6990,(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,(R u45 Z2337 45),Z3708,(R Z5143 u96 96)⟩,⟨⟨(R (R Z1383 u11 11) u31 31),(R Z7556 u52 52),(R (R Z1383 u11 11) u31 31),(R (R Z1383 u11 11) u31 31)⟩,(R u49 Z2591 49),Z4151,(R Z5460 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1854,(R (R (R Z3050 u91 91) u124 124) u127 127),Z4914⟩,⟨⟨Z497,Z6359,Z497,Z497⟩,Z2189,Z3514,Z5042⟩,⟨⟨Z959,(R Z7209 u52 52),Z959,Z959⟩,Z2435,Z3759,(R Z5177 u127 127)⟩,⟨⟨(R (R (R Z1462 u91 91) u96 96) u124 124),(R Z7689 u104 104),(R (R (R Z1462 u91 91) u96 96) u124 124),(R (R (R Z1462 u91 91) u96 96) u124 124)⟩,(R (R Z2680 u84 84) u124 124),Z4354,(R (R (R Z5521 u87 87) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R Z5748 u96 96),(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1930,Z3216,(R Z4955 u96 96)⟩,⟨⟨(R u79 (R u75 Z551 75) 79),(R Z6812 u52 52),(R u79 (R u75 Z551 75) 79),(R u79 (R u75 Z551 75) 79)⟩,Z2249,Z3578,(R (R Z5077 u84 84) u96 96)⟩,⟨⟨(R u88 Z1133 88),(R Z7493 u104 104),(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u113 Z2506 113),Z3854,(R (R (R Z5349 u60 60) u84 84) u124 124)⟩,⟨⟨(R u29 Z1509 29),(R Z7722 u52 52),(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2781,(R (R (R Z4503 u60 60) u91 91) u124 124),(R (R Z5580 u87 87) u127 127)⟩⟩,⟨⟨⟨Z267,Z5800,Z267,Z267⟩,(R (R (R u103 (R Z2027 u71 71) 103) u104 104) u111 111),Z3304,(R Z4977 u87 87)⟩,⟨⟨(R u75 Z600 75),Z6880,(R u75 Z600 75),(R u75 Z600 75)⟩,(R u45 Z2299 45),Z3635,(R (R (R Z5112 u60 60) u87 87) u124 124)⟩,⟨⟨Z1323,(R Z7531 u104 104),Z1323,Z1323⟩,(R u49 Z2532 49),Z3883,(R Z5408 u84 84)⟩,⟨⟨Z1734,Z7845,Z1734,Z1734⟩,(R Z2864 u24 24),Z4614,(R (R Z5644 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5698 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1825,(R Z2995 u124 124),(R (R Z4723 u60 60) u124 124)⟩,⟨⟨(R Z429 u11 11),(R (R Z5860 u60 60) u124 124),(R Z429 u11 11),(R Z429 u11 11)⟩,Z2159,Z3385,Z5014⟩,⟨⟨(R u16 Z796 16),(R Z7084 u71 71),(R u16 Z796 16),(R u16 Z796 16)⟩,(R u109 Z2357 109),Z3718,(R (R Z5147 u96 96) u127 127)⟩,⟨⟨Z1415,Z7587,Z1415,Z1415⟩,(R u113 Z2605 113),(R (R Z4179 u60 60) u124 124),Z5476⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5734 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1864,Z3158,(R (R Z4918 u60 60) u124 124)⟩,⟨⟨Z502,Z6573,Z502,Z502⟩,(R Z2212 u11 11),Z3531,(R Z5046 u127 127)⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z7245,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,(R u16 Z2455 16),Z3767,(R (R Z5184 u60 60) u124 124)⟩,⟨⟨(R u29 Z1469 29),Z7703,(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2734,(R (R Z4378 u87 87) u96 96),(R (R Z5533 u87 87) u96 96)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5752 u96 96) u127 127),(R Z164 u8 8),(R Z164 u8 8)⟩,Z1943,(R Z3237 u31 31),(R (R Z4963 u60 60) u124 124)⟩,⟨⟨(R u16 Z576 16),(R Z6833 u52 52),(R u16 Z576 16),(R u16 Z576 16)⟩,(R Z2268 u60 60),Z3593,(R Z5083 u84 84)⟩,⟨⟨Z1167,Z7500,Z1167,Z1167⟩,(R u113 Z2511 113),Z3866,(R (R Z5364 u84 84) u96 96)⟩,⟨⟨(R (R Z1628 u24 24) u31 31),(R Z7735 u52 52),(R (R Z1628 u24 24) u31 31),(R (R Z1628 u24 24) u31 31)⟩,Z2785,(R Z4535 u96 96),(R Z5601 u96 96)⟩⟩,⟨⟨⟨(R u72 Z277 72),Z5809,(R u72 Z277 72),(R u72 Z277 72)⟩,Z2042,(R (R (R Z3315 u96 96) u124 124) u127 127),Z4986⟩,⟨⟨Z607,Z6915,Z607,Z607⟩,(R u45 Z2312 45),Z3645,Z5120⟩,⟨⟨Z1349,(R (R Z7540 u52 52) u104 104),Z1349,Z1349⟩,(R u113 Z2552 113),Z4050,(R Z5413 u84 84)⟩,⟨Z1759,(R u88 Z2875 88),Z4667,(R (R Z5650 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5658 u91 91) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1765,(R u49 Z2895 49),(R Z4691 u127 127)⟩,⟨⟨(R u72 Z287 72),Z5841,(R u72 Z287 72),(R u72 Z287 72)⟩,(R (R Z2055 u8 8) u39 39),Z3335,(R Z4997 u91 91)⟩,⟨⟨Z671,(R Z6951 u104 104),Z671,Z671⟩,(R u45 Z2330 45),Z3672,(R Z5131 u91 91)⟩,⟨⟨(R (R Z1358 u89 89) u94 94),(R Z7545 u104 104),(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,(R u113 Z2557 113),Z4095,Z5441⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5705 u60 60) u91 91) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1836,(R Z3020 u60 60),Z4906⟩,⟨⟨Z472,(R (R Z5866 u60 60) u124 124),Z472,Z472⟩,Z2176,Z3455,Z5027⟩,⟨⟨Z894,(R (R Z7089 u52 52) u71 71),Z894,Z894⟩,(R u109 Z2362 109),Z3726,Z5159⟩,⟨⟨Z1424,(R Z7612 u52 52),Z1424,Z1424⟩,(R u113 Z2616 113),(R Z4294 u84 84),Z5501⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u45 Z1879 45),Z3182,(R (R Z4941 u84 84) u96 96)⟩,⟨⟨Z508,(R Z6756 u104 104),Z508,Z508⟩,(R u75 Z2224 75),Z3564,(R (R Z5051 u60 60) u124 124)⟩,⟨⟨Z1003,Z7255,Z1003,Z1003⟩,(R (R (R Z2485 u80 80) u104 104) u111 111),Z3824,(R (R (R Z5191 u60 60) u124 124) u127 127)⟩,⟨⟨(R u29 Z1502 29),(R Z7711 u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2763,Z4446,(R (R (R Z5541 u87 87) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u72 Z178 72),Z5774,(R u72 Z178 72),(R u72 Z178 72)⟩,Z1969,Z3272,(R Z4969 u87 87)⟩,⟨⟨(R u16 Z583 16),(R Z6850 u52 52),(R u16 Z583 16),(R u16 Z583 16)⟩,Z2281,Z3614,Z5096⟩,⟨⟨(R u29 Z1255 29),Z7517,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2517 113),Z3876,(R (R Z5371 u84 84) u96 96)⟩,⟨⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7770 u52 52) u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2809,(R (R Z4549 u96 96) u127 127),Z5610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5669 u60 60) u91 91) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u103 Z1797 103),Z2952,(R (R Z4699 u60 60) u124 124)⟩,⟨⟨Z293,(R Z5846 u127 127),Z293,Z293⟩,Z2133,Z3352,(R Z5005 u96 96)⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z6982,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,(R u45 Z2334 45),Z3691,(R Z5139 u96 96)⟩,⟨⟨Z1375,(R Z7552 u52 52),Z1375,Z1375⟩,(R u49 Z2588 49),(R (R Z4111 u60 60) u124 124),(R Z5457 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5718 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1848,(R (R (R Z3047 u91 91) u124 124) u127 127),(R Z4910 u96 96)⟩,⟨⟨Z491,(R (R (R Z5870 u60 60) u124 124) u127 127),Z491,Z491⟩,Z2182,Z3505,(R (R Z5039 u60 60) u124 124)⟩,⟨⟨(R Z932 u84 84),Z7206,(R Z932 u84 84),(R Z932 u84 84)⟩,(R u45 Z2383 45),Z3737,Z5172⟩,⟨⟨(R Z1437 u60 60),(R Z7622 u52 52),(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R Z2677 u84 84),Z4343,(R (R (R Z5507 u60 60) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5745 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1924,(R (R Z3207 u94 94) u125 125),(R (R (R Z4949 u60 60) u84 84) u124 124)⟩,⟨⟨(R u79 (R u75 Z543 75) 79),(R Z6800 u52 52),(R u79 (R u75 Z543 75) 79),(R u79 (R u75 Z543 75) 79)⟩,Z2244,Z3572,(R Z5056 u127 127)⟩,⟨⟨(R Z1116 u24 24),Z7286,(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u49 Z2493 49),Z3829,(R (R Z5341 u84 84) u96 96)⟩,⟨⟨(R u29 Z1506 29),(R Z7718 u52 52),(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2777,(R Z4487 u91 91),(R (R (R Z5574 u60 60) u87 87) u124 124)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5786 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1974 u104 104),Z3279,(R Z4974 u87 87)⟩,⟨⟨(R u75 Z594 75),(R Z6863 u52 52),(R u75 Z594 75),(R u75 Z594 75)⟩,(R Z2292 u124 124),Z3620,(R (R Z5103 u87 87) u91 91)⟩,⟨⟨Z1315,(R Z7523 u104 104),Z1315,Z1315⟩,(R u49 Z2527 49),Z3880,(R Z5398 u84 84)⟩,⟨⟨Z1723,(R Z7817 u104 104),Z1723,Z1723⟩,(R (R Z2835 u87 87) u127 127),Z4599,(R (R Z5622 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5690 u60 60) u91 91) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1820,Z2989,(R (R Z4711 u60 60) u124 124)⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),(R (R Z5854 u60 60) u124 124),(R (R (R Z325 u8 8) u15 15) u39 39),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,Z2156,Z3375,(R (R (R Z5009 u60 60) u96 96) u124 124)⟩,⟨⟨(R u16 Z789 16),Z6991,(R u16 Z789 16),(R u16 Z789 16)⟩,(R u45 Z2338 45),Z3710,(R Z5144 u96 96)⟩,⟨⟨(R (R Z1385 u11 11) u31 31),Z7563,(R (R Z1385 u11 11) u31 31),(R (R Z1385 u11 11) u31 31)⟩,(R u113 Z2602 113),Z4167,(R (R (R Z5461 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5724 u96 96) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1858,(R (R Z3051 u91 91) u127 127),Z4915⟩,⟨⟨Z498,Z6533,Z498,Z498⟩,Z2197,Z3527,Z5043⟩,⟨⟨Z960,Z7226,Z960,Z960⟩,(R u16 Z2442 16),Z3761,Z5178⟩,⟨⟨(R (R (R Z1463 u84 84) u91 91) u124 124),Z7692,(R (R (R Z1463 u84 84) u91 91) u124 124),(R (R (R Z1463 u84 84) u91 91) u124 124)⟩,(R u49 Z2682 49),Z4355,(R (R Z5527 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5749 u96 96) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1936,(R Z3233 u31 31),Z4959⟩,⟨⟨(R u79 (R u75 Z556 75) 79),Z6813,(R u79 (R u75 Z556 75) 79),(R u79 (R u75 Z556 75) 79)⟩,Z2255,Z3586,(R Z5079 u84 84)⟩,⟨⟨(R u88 Z1137 88),Z7494,(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u113 Z2507 113),Z3856,(R (R Z5354 u84 84) u91 91)⟩,⟨⟨(R u29 Z1510 29),Z7726,(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2782,(R Z4507 u91 91),(R (R (R (R Z5585 u60 60) u87 87) u124 124) u127 127)⟩⟩,⟨⟨⟨(R Z269 u8 8),Z5802,(R Z269 u8 8),(R Z269 u8 8)⟩,(R (R (R u103 (R Z2028 u71 71) 103) u104 104) u111 111),(R (R (R Z3312 u96 96) u124 124) u127 127),(R (R Z4978 u87 87) u127 127)⟩,⟨⟨(R u75 Z601 75),Z6881,(R u75 Z601 75),(R u75 Z601 75)⟩,(R u45 Z2301 45),Z3639,(R Z5116 u96 96)⟩,⟨⟨Z1327,Z7532,Z1327,Z1327⟩,(R u113 Z2549 113),Z3884,(R (R (R Z5409 u60 60) u84 84) u124 124)⟩,⟨⟨Z1735,Z7847,Z1735,Z1735⟩,(R u88 Z2870 88),Z4655,Z5645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z5699 u60 60) u91 91) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1827,(R Z2996 u124 124),(R (R (R Z4726 u60 60) u124 124) u127 127)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R (R (R Z5861 u60 60) u124 124) u127 127),(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z2164,Z3403,(R (R Z5018 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7085 u71 71),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u109 Z2358 109),Z3719,Z5150⟩,⟨⟨Z1416,Z7603,Z1416,Z1416⟩,(R u113 Z2612 113),(R Z4262 u84 84),Z5489⟩⟩,⟨⟨⟨Z88,(R (R (R Z5735 u60 60) u96 96) u124 124),Z88,Z88⟩,(R Z1866 u104 104),Z3169,Z4919⟩,⟨⟨Z503,(R Z6747 u71 71),Z503,Z503⟩,(R Z2214 u11 11),Z3533,Z5047⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z7246,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,Z2456,Z3769,Z5185⟩,⟨⟨(R u29 Z1471 29),Z7704,(R u29 Z1471 29),(R u29 Z1471 29)⟩,Z2748,(R Z4402 u87 87),(R (R Z5535 u87 87) u96 96)⟩⟩,⟨⟨⟨Z165,Z5756,Z165,Z165⟩,Z1945,Z3264,Z4964⟩,⟨⟨(R u16 Z577 16),Z6834,(R u16 Z577 16),(R u16 Z577 16)⟩,Z2269,Z3594,(R (R (R Z5085 u60 60) u84 84) u124 124)⟩,⟨⟨(R (R Z1169 u24 24) u31 31),Z7513,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,(R u113 Z2512 113),Z3868,(R (R Z5366 u84 84) u96 96)⟩,⟨⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7742 u52 52) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2786,(R Z4538 u96 96),(R Z5603 u96 96)⟩⟩,⟨⟨⟨Z281,(R Z5810 u127 127),Z281,Z281⟩,Z2044,(R (R Z3316 u96 96) u124 124),(R (R Z4988 u60 60) u124 124)⟩,⟨⟨Z611,Z6946,Z611,Z611⟩,(R u109 Z2314 109),Z3647,Z5122⟩,⟨⟨Z1353,(R Z7541 u104 104),Z1353,Z1353⟩,(R u113 Z2553 113),Z4063,(R (R Z5417 u84 84) u127 127)⟩,⟨Z1760,(R u88 Z2879 88),(R Z4671 u127 127),(R (R (R Z5651 u60 60) u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5659 u91 91) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1788 u39 39),(R u113 Z2921 113),Z4694⟩,⟨⟨(R u72 Z288 72),(R Z5842 u127 127),(R u72 Z288 72),(R u72 Z288 72)⟩,(R u45 Z2084 45),Z3337,(R (R (R Z4999 u60 60) u91 91) u124 124)⟩,⟨⟨(R u16 Z682 16),Z6952,(R u16 Z682 16),(R u16 Z682 16)⟩,(R u45 Z2331 45),Z3675,(R Z5132 u91 91)⟩,⟨⟨(R Z1359 u94 94),(R Z7546 u52 52),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u113 Z2558 113),Z4099,(R (R Z5443 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z5706 u60 60) u91 91) u124 124) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1843 u52 52),(R Z3022 u60 60),(R Z4907 u87 87)⟩,⟨⟨Z475,(R (R (R Z5867 u60 60) u124 124) u127 127),Z475,Z475⟩,Z2177,Z3456,(R Z5028 u127 127)⟩,⟨⟨Z926,(R Z7166 u71 71),Z926,Z926⟩,(R u109 Z2363 109),Z3729,Z5160⟩,⟨⟨Z1425,Z7617,Z1425,Z1425⟩,(R u113 Z2617 113),(R (R (R Z4302 u60 60) u84 84) u124 124),(R Z5502 u127 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5742 u96 96) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u45 Z1880 45),Z3183,(R Z4943 u84 84)⟩,⟨⟨Z509,Z6757,Z509,Z509⟩,(R u75 Z2235 75),Z3566,(R Z5053 u127 127)⟩,⟨⟨(R Z1010 u24 24),(R Z7257 u104 104),(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R (R (R Z2486 u80 80) u104 104) u111 111),Z3825,(R Z5192 u127 127)⟩,⟨⟨(R u29 Z1503 29),(R Z7712 u52 52),(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2772,Z4450,(R (R (R Z5548 u60 60) u87 87) u124 124)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z5776 u60 60) u124 124),(R u72 Z185 72),(R u72 Z185 72)⟩,(R Z1971 u104 104),Z3273,(R Z4970 u87 87)⟩,⟨⟨(R u16 Z584 16),(R (R Z6857 u52 52) u104 104),(R u16 Z584 16),(R u16 Z584 16)⟩,Z2286,Z3615,Z5097⟩,⟨⟨Z1307,Z7520,Z1307,Z1307⟩,(R u113 Z2519 113),Z3877,(R (R (R Z5372 u84 84) u96 96) u127 127)⟩,⟨⟨(R u113 (R u65 Z1701 65) 113),(R Z7774 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2810 u39 39),(R (R Z4550 u96 96) u127 127),Z5612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5675 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1815,Z2965,Z4702⟩,⟨⟨Z298,(R (R Z5850 u60 60) u124 124),Z298,Z298⟩,Z2136,Z3357,(R Z5006 u96 96)⟩,⟨⟨(R (R (R Z720 u77 77) u80 80) u94 94),(R Z6984 u104 104),(R (R (R Z720 u77 77) u80 80) u94 94),(R (R (R Z720 u77 77) u80 80) u94 94)⟩,(R u45 Z2335 45),Z3696,(R Z5141 u96 96)⟩,⟨⟨(R (R Z1381 u11 11) u31 31),(R Z7553 u52 52),(R (R Z1381 u11 11) u31 31),(R (R Z1381 u11 11) u31 31)⟩,(R u49 Z2589 49),(R Z4126 u84 84),(R Z5458 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5719 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1852,(R (R (R Z3048 u91 91) u124 124) u127 127),Z4911⟩,⟨⟨Z492,(R Z5871 u127 127),Z492,Z492⟩,Z2186,Z3506,Z5040⟩,⟨⟨Z934,(R Z7207 u104 104),Z934,Z934⟩,(R u45 Z2385 45),Z3756,Z5173⟩,⟨⟨(R (R (R Z1460 u84 84) u91 91) u96 96),Z7626,(R (R (R Z1460 u84 84) u91 91) u96 96),(R (R (R Z1460 u84 84) u91 91) u96 96)⟩,(R (R Z2678 u84 84) u124 124),Z4346,(R Z5516 u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5746 u96 96) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1925,(R (R Z3208 u94 94) u125 125),(R Z4952 u87 87)⟩,⟨⟨(R u79 (R u75 Z545 75) 79),Z6801,(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,Z2246,Z3574,(R Z5075 u84 84)⟩,⟨⟨(R Z1117 u24 24),Z7490,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u49 Z2496 49),Z3830,(R Z5345 u84 84)⟩,⟨⟨(R u29 Z1507 29),(R Z7720 u52 52),(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2778,(R Z4495 u91 91),(R (R (R Z5578 u60 60) u87 87) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z244 u71 71) u77 77) u85 85),(R (R (R Z5787 u60 60) u124 124) u127 127),(R (R (R Z244 u71 71) u77 77) u85 85),(R (R (R Z244 u71 71) u77 77) u85 85)⟩,(R Z1976 u104 104),Z3280,(R Z4975 u87 87)⟩,⟨⟨(R u75 Z595 75),Z6868,(R u75 Z595 75),(R u75 Z595 75)⟩,(R Z2294 u124 124),Z3632,(R Z5109 u87 87)⟩,⟨⟨Z1316,Z7524,Z1316,Z1316⟩,(R u49 Z2528 49),Z3881,(R (R (R Z5400 u60 60) u84 84) u124 124)⟩,⟨⟨Z1729,Z7832,Z1729,Z1729⟩,Z2840,Z4606,(R (R Z5640 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5693 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1822,Z2991,Z4714⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z5855,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,Z2157,Z3380,(R Z5010 u96 96)⟩,⟨⟨(R u16 Z790 16),(R Z7039 u71 71),(R u16 Z790 16),(R u16 Z790 16)⟩,(R u45 Z2339 45),Z3715,(R (R (R Z5145 u60 60) u96 96) u124 124)⟩,⟨⟨Z1413,(R Z7582 u52 52),Z1413,Z1413⟩,(R u113 Z2603 113),Z4170,(R (R Z5463 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5732 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1859,(R u45 (R u29 Z3115 29) 45),Z4916⟩,⟨⟨Z499,Z6561,Z499,Z499⟩,Z2210,Z3528,(R (R Z5044 u60 60) u124 124)⟩,⟨⟨Z962,Z7241,Z962,Z962⟩,(R u16 Z2453 16),Z3762,(R (R Z5180 u60 60) u124 124)⟩,⟨⟨(R (R (R (R Z1464 u84 84) u91 91) u96 96) u124 124),Z7695,(R (R (R (R Z1464 u84 84) u91 91) u96 96) u124 124),(R (R (R (R Z1464 u84 84) u91 91) u96 96) u124 124)⟩,(R u113 Z2708 113),(R (R Z4359 u60 60) u124 124),(R (R (R (R Z5529 u60 60) u87 87) u91 91) u124 124)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5750 u60 60) u96 96) u124 124),Z141,Z141⟩,Z1937,(R Z3234 u31 31),Z4960⟩,⟨⟨(R (R u75 Z562 75) u91 91),Z6817,(R (R u75 Z562 75) u91 91),(R (R u75 Z562 75) u91 91)⟩,Z2257,Z3589,(R Z5081 u84 84)⟩,⟨⟨Z1140,(R Z7495 u52 52),Z1140,Z1140⟩,(R u113 Z2508 113),Z3857,(R (R Z5358 u84 84) u91 91)⟩,⟨⟨(R u16 Z1622 16),Z7731,(R u16 Z1622 16),(R u16 Z1622 16)⟩,Z2783,(R Z4527 u96 96),(R Z5593 u91 91)⟩⟩,⟨⟨⟨(R u72 Z275 72),Z5807,(R u72 Z275 72),(R u72 Z275 72)⟩,(R (R u103 (R Z2029 u71 71) 103) u111 111),(R (R (R Z3313 u96 96) u124 124) u127 127),(R Z4980 u96 96)⟩,⟨⟨Z605,(R Z6887 u71 71),Z605,Z605⟩,(R u45 Z2305 45),Z3642,Z5117⟩,⟨⟨Z1330,(R Z7533 u52 52),Z1330,Z1330⟩,(R u113 Z2550 113),Z3885,(R Z5410 u84 84)⟩,⟨Z1736,Z2871,Z4659,(R Z5646 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5700 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1829,(R Z2998 u124 124),(R (R (R Z4727 u60 60) u124 124) u127 127)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R (R Z5863 u60 60) u124 124),(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z2165,Z3451,Z5022⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7086 u71 71),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 Z2359 109),Z3722,Z5152⟩,⟨⟨Z1418,(R (R Z7606 u52 52) u104 104),Z1418,Z1418⟩,(R u113 Z2613 113),(R (R Z4266 u84 84) u91 91),(R (R Z5496 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5737 u96 96) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1867 u104 104),Z3179,(R Z4920 u127 127)⟩,⟨⟨Z504,Z6753,Z504,Z504⟩,(R Z2215 u11 11),Z3536,(R (R Z5048 u60 60) u124 124)⟩,⟨⟨Z991,Z7248,Z991,Z991⟩,Z2473,Z3773,(R Z5186 u127 127)⟩,⟨⟨(R u29 Z1477 29),(R (R Z7706 u52 52) u104 104),(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2749,(R (R (R Z4411 u60 60) u87 87) u124 124),(R (R Z5536 u87 87) u96 96)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z5758 u60 60) u124 124),(R Z166 u8 8),(R Z166 u8 8)⟩,Z1948,Z3266,(R Z4965 u127 127)⟩,⟨⟨(R u16 Z578 16),Z6837,(R u16 Z578 16),(R u16 Z578 16)⟩,Z2273,Z3595,(R (R Z5087 u84 84) u127 127)⟩,⟨⟨(R (R Z1170 u24 24) u31 31),(R Z7514 u104 104),(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,(R u113 Z2513 113),Z3873,(R (R Z5368 u84 84) u96 96)⟩,⟨⟨(R u49 (R u1 Z1675 1) 49),(R Z7746 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2787,(R (R (R Z4542 u60 60) u96 96) u124 124),(R Z5604 u96 96)⟩⟩,⟨⟨⟨(R u72 Z284 72),(R (R Z5811 u60 60) u124 124),(R u72 Z284 72),(R u72 Z284 72)⟩,(R (R Z2052 u8 8) u39 39),Z3325,(R (R Z4991 u91 91) u96 96)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6948,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u109 Z2315 109),Z3649,(R (R Z5124 u60 60) u124 124)⟩,⟨⟨(R (R Z1354 u89 89) u94 94),(R Z7542 u104 104),(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,(R u113 Z2554 113),(R Z4078 u96 96),(R Z5432 u96 96)⟩,⟨Z1761,(R u88 Z2881 88),(R (R Z4682 u60 60) u124 124),(R (R Z5654 u91 91) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14844 ok14844)
