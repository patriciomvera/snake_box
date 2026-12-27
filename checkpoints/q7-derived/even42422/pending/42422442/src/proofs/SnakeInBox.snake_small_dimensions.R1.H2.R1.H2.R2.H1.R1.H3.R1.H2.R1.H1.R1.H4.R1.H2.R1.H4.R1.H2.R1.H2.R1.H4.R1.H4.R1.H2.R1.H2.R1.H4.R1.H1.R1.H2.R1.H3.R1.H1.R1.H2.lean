import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s32662 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2072701) (lf 101166076067876) (lf 57349)) (node (lf 11068532865973856010252) (lf 94568939094044) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912455614661) (lf 139654889193596) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852564517) (lf 1130504671472320532) (lf 7852564517) (lf 7852564517))) (node (node (lf 13355901063) (lf 3473695) (lf 118761215164496) (lf 13355901063)) (node (lf 134702591025317) (lf 1135014320024813612) (lf 134702591025317) (lf 134702591025317)) (node (lf 16040648847) (lf 9371954882630858309662) (lf 16040648847) (lf 16040648847)) (node (lf 7449960491) (lf 1130533261996294212) (lf 7449960491) (lf 7449960491))) (node (node (lf 14161191059) (lf 3490125) (lf 14161191059) (lf 14161191059)) (node (lf 499739) (lf 1144031966183538774) (lf 499739) (lf 499739)) (node (lf 119311441748167) (lf 9371909854331165917228) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114718383) (lf 7305658325498614562824) (lf 17114718383) (lf 17114718383))) (node (node (lf 417827) (lf 3391869) (lf 417827) (lf 417827)) (node (lf 175926223028284) (lf 98967723868206) (lf 175926223028284) (lf 175926223028284)) (node (lf 16980386013) (lf 698134917183275016) (lf 16980386013) (lf 16980386013)) (node (lf 69826975260759) (lf 6125057700878335901710) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1597575) (lf 14093884496544902529086) (lf 130852890460196) (lf 1597575)) (node (lf 11142328850567594852390) (lf 138549404860444) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107668971721) (lf 1008900880973791260) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274567) (lf 1130537656955863062) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 3195179) (lf 11476770955) (lf 11476770955)) (node (lf 65424633258023) (lf 900819991971561526) (lf 65424633258023) (lf 65424633258023)) (node (lf 7584096337) (lf 900818886352863272) (lf 7584096337) (lf 7584096337)) (node (lf 62129722466349) (lf 16845946950) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47832447049751) (lf 3318163) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056371) (lf 12080021532) (lf 2056371) (lf 2056371)) (node (lf 66526963769431) (lf 9298167915131978907694) (lf 66526963769431) (lf 66526963769431)) (node (lf 16175177961) (lf 8560181037701221892104) (lf 16175177961) (lf 16175177961))) (node (node (lf 1026915284114751620) (lf 548892) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11953832472922519257092) (lf 131953475846196) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 17114587351) (lf 1130517864806744072) (lf 17114587351) (lf 17114587351)) (node (lf 135805995245751) (lf 91268994875406) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4630683653) (lf 3293443) (lf 130853024677926) (lf 4630683653)) (node (lf 12953444525) (lf 1080953531370700830) (lf 12953444525) (lf 12953444525)) (node (lf 1925323) (lf 1135017065582231580) (lf 1925323) (lf 1925323)) (node (lf 16577781927) (lf 936839992360697894) (lf 16577781927) (lf 16577781927))) (node (node (lf 112159649513604) (lf 3277113) (lf 112159649513604) (lf 112159649513604)) (node (lf 9076653869361651925158) (lf 918844288233209928) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761491) (lf 963882476215304232) (lf 1761491) (lf 1761491)) (node (lf 132507057627309) (lf 14496522328) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 253979) (lf 3228009) (lf 253979) (lf 253979)) (node (lf 12953559221) (lf 112160789856286) (lf 12953559221) (lf 12953559221)) (node (lf 1117015867454570696) (lf 8265006136212335362102) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 68727329415221) (lf 8707529812508821061644) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1035927981531652258) (lf 12885450816) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027736542807803314182) (lf 123158187999296) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1013431976714764496) (lf 882790748511567884) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 66528440295481) (lf 7231862348601457147924) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 2617319431) (lf 3408145) (lf 135252279214136) (lf 2617319431)) (node (lf 31339638579237) (lf 112163272884264) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306155323533) (lf 1134993975837786142) (lf 130306155323533) (lf 130306155323533)) (node (lf 108807751488355205487820840) (lf 1130531062167699512) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11745222791) (lf 3227973) (lf 11745222791) (lf 11745222791)) (node (lf 11511308769138242404404) (lf 1080976073842098252) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 16443285653) (lf 1144046255204073512) (lf 16443285653) (lf 16443285653)) (node (lf 69826438324271) (lf 16510050422) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10671546511) (lf 3408241) (lf 10671546511) (lf 10671546511)) (node (lf 8523341855) (lf 16107044904) (lf 8523341855) (lf 8523341855)) (node (lf 1826971) (lf 9150548940839411433544) (lf 1826971) (lf 1826971)) (node (lf 139104933028021) (lf 107761535320076) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1400875) (lf 16107044899) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 138552156323916) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892515) (lf 828747553117241358) (lf 1892515) (lf 1892515)) (node (lf 136905641107641) (lf 114359276273686) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 286727) (lf 14020088513050675216444) (lf 8781532974780047196196) (lf 286727)) (node (lf 12684992677) (lf 105564055535644) (lf 12684992677) (lf 12684992677)) (node (lf 119311039013063) (lf 98959536488476) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638241477) (lf 1130531059751780372) (lf 15638241477) (lf 15638241477))) (node (node (lf 4899020807) (lf 3195173) (lf 129756868477016) (lf 4899020807)) (node (lf 134702322458773) (lf 819750794189783086) (lf 134702322458773) (lf 134702322458773)) (node (lf 1071978771065159822) (lf 900814488306286632) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 15906726059) (lf 13154607172) (lf 15906726059) (lf 15906726059))) (node (node (lf 29139004465171) (lf 3408215) (lf 29139004465171) (lf 29139004465171)) (node (lf 94905178124558540946620442) (lf 1135039055815114819) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804250415255) (lf 9372080991117006307372) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129856946257) (lf 91268592222216) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1466531) (lf 3506557) (lf 1466531) (lf 1466531)) (node (lf 1581245) (lf 112161863598126) (lf 1581245) (lf 1581245)) (node (lf 1826911) (lf 1130484879457419272) (lf 1826911) (lf 1826911)) (node (lf 113038991888536552793096246) (lf 7674584203072756809742) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 1335443) (lf 140204310388927) (lf 7674674288259443916838) (lf 1335443)) (node (lf 11745452199) (lf 139646432993308) (lf 11745452199) (lf 11745452199)) (node (lf 8560262142083443769540) (lf 1144008871808172060) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927719) (lf 747687708499165220) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155085) (lf 3457325) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855654) (lf 1080963977066709046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101206729) (lf 963870381587218472) (lf 15101206729) (lf 15101206729)) (node (lf 110016824868412175078228012) (lf 1130533262801600592) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 118208171532435) (lf 3473761) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150015983770) (lf 13690830876) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 12691900407449987498056) (lf 9150404814656219037748) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1990771) (lf 8560226073697495678984) (lf 1990771) (lf 1990771))) (node (node (lf 30239724216359) (lf 13087522846) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758963909) (lf 105565330604086) (lf 13758963909) (lf 13758963909)) (node (lf 17114587295) (lf 1130533257969762312) (lf 17114587295) (lf 17114587295)) (node (lf 135805189939383) (lf 7674728318260832927758) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 7674728341350577111096) (lf 11074084997)) (node (lf 12886327468) (lf 1135014319085289502) (lf 12886327468) (lf 12886327468)) (node (lf 51132727140421) (lf 1117010363385823260) (lf 51132727140421) (lf 51132727140421)) (node (lf 66528037642343) (lf 1130531060959739942) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112161729912964) (lf 3473723) (lf 112161729912964) (lf 112161729912964)) (node (lf 9076653868811560468630) (lf 1080973869248479299) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134419) (lf 1135019264605519912) (lf 14430134419) (lf 14430134419)) (node (lf 139104127393965) (lf 1130537662458789992) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10478020865789331144716) (lf 3359083) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16980091061) (lf 136350046027806) (lf 16980091061) (lf 16980091061)) (node (lf 778315) (lf 9371846809433940754486) (lf 778315) (lf 778315)) (node (lf 13724936103172250681444) (lf 6789140486433576091660) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 31338833174565) (lf 13423370312) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503794375) (lf 139650862661696) (lf 15503794375) (lf 15503794375)) (node (lf 942187) (lf 1130517865075179532) (lf 942187) (lf 942187)) (node (lf 66528305946681) (lf 101165002326036) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 4764852231) (lf 3195157) (lf 8560226106682844512324) (lf 4764852231)) (node (lf 64324987412501) (lf 136350381572136) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707800064226900869260) (lf 7895990176750040891422) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835915977) (lf 1130538758749208632) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5435940877) (lf 3162439) (lf 5435940877) (lf 5435940877)) (node (lf 106115288719541) (lf 1135019269370642508) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098997070428668052) (lf 7379481350381815316524) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 13503584177088541540398) (lf 6051171642093026263048) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 8191210140077751713934) (lf 3178869) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 95669054717996) (lf 17114341567) (lf 17114341567)) (node (lf 2056395) (lf 9372026963314640552008) (lf 2056395) (lf 2056395)) (node (lf 16980549861) (lf 9076734909961325903884) (lf 16980549861) (lf 16980549861))) (node (node (lf 11745468587) (lf 16644333688) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852101) (lf 136353804124246) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990851) (lf 1044920335231418382) (lf 1990851) (lf 1990851)) (node (lf 1121531563521802424) (lf 7969741127546529169444) (lf 1121531563521802424) (lf 1121531563521802424))))) (node (node (node (node (lf 1106053) (lf 1139548161054703836) (lf 108862657576996) (lf 1106053)) (node (lf 15906218125) (lf 112161125400604) (lf 15906218125) (lf 15906218125)) (node (lf 119310502125705) (lf 123151745089564) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906676901) (lf 16845537300) (lf 15906676901) (lf 15906676901))) (node (node (lf 109960357789828) (lf 3326245) (lf 135255500439656) (lf 109960357789828)) (node (lf 9002839869819446395028) (lf 1008913530592428078) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750395977) (lf 810743593928343592) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727060930667) (lf 1130522267014070342) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1243022086335799300) (lf 3211609) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 1548443) (lf 1144050655733727352) (lf 1548443) (lf 1548443)) (node (lf 9076798002144061571270) (lf 7527136368864564609070) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1657386792662138960) (lf 8560117987306438590472) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 88255274378863047984037892) (lf 3408255) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 136351119769646) (lf 614467) (lf 614467)) (node (lf 8523604055) (lf 1130494775062216712) (lf 8523604055) (lf 8523604055)) (node (lf 140204444672231) (lf 6789149494732342476814) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 872488965) (lf 1148555359906676926) (lf 101166210285606) (lf 872488965)) (node (lf 11745419407) (lf 783715955963707422) (lf 11745419407) (lf 11745419407)) (node (lf 8560262142083443769480) (lf 1080959575597105180) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040927463) (lf 1130531060825522212) (lf 16040927463) (lf 16040927463))) (node (node (lf 5167489029) (lf 3506479) (lf 5167489029) (lf 5167489029)) (node (lf 101717107859607) (lf 900825489529700416) (lf 101717107859607) (lf 101717107859607)) (node (lf 132505178579145) (lf 1144014369366392872) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104127639757) (lf 13959913552) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118209782145159) (lf 3162467) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575901) (lf 16643981340) (lf 4362575901) (lf 4362575901)) (node (lf 16711885015) (lf 8265042163909842763828) (lf 16711885015) (lf 16711885015)) (node (lf 16443662547) (lf 129751499767816) (lf 16443662547) (lf 16443662547))) (node (node (lf 88859811084653856798556166) (lf 11677319203) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369609413) (lf 123157516910646) (lf 15369609413) (lf 15369609413)) (node (lf 1585320401457348688) (lf 10402988040) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9150697582724241866934) (lf 8560226076996030562318) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 108863999754296) (lf 13221601413)) (node (lf 16107700396) (lf 94568939094056) (lf 16107700396) (lf 16107700396)) (node (lf 59928551661581) (lf 1135043453861691420) (lf 59928551661581) (lf 59928551661581)) (node (lf 66527500738633) (lf 1130538757541249062) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2080497671) (lf 3408193) (lf 2080497671) (lf 2080497671)) (node (lf 66524279136309) (lf 1144024264971190307) (lf 66524279136309) (lf 66524279136309)) (node (lf 16443400389) (lf 1117010363385823272) (lf 16443400389) (lf 16443400389)) (node (lf 9298240007368015970476) (lf 1130534364192292972) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 85837127663780156267462668) (lf 3260781) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592303) (lf 11677319208) (lf 4362592303) (lf 4362592303)) (node (lf 1827037) (lf 9371954895824997842998) (lf 1827037) (lf 1827037)) (node (lf 13724936103172250566708) (lf 8560027917512914272268) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 57728185999399) (lf 13691805772) (lf 57728185999399) (lf 57728185999399)) (node (lf 8486466154191170060422) (lf 131954818023496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892581) (lf 1130531059214909452) (lf 1892581) (lf 1892581)) (node (lf 136905775554793) (lf 8560027923010472411158) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 9597689991) (lf 3391773) (lf 129755526299716) (lf 9597689991)) (node (lf 64324987297813) (lf 139651063988264) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027415751) (lf 8855337962174994251806) (lf 14027415751) (lf 14027415751)) (node (lf 9150666052579048063176) (lf 16845832248) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 149538950201356) (lf 3293511) (lf 149538950201356) (lf 149538950201356)) (node (lf 105565532897460) (lf 1008923975214694486) (lf 105565532897460) (lf 105565532897460)) (node (lf 65426915254343) (lf 8264961094718503436332) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175194343) (lf 82472499068936) (lf 16175194343) (lf 16175194343))) (node (node (lf 15033958558) (lf 3342709) (lf 15033958558) (lf 15033958558)) (node (lf 12819226783) (lf 109962706092076) (lf 12819226783) (lf 12819226783)) (node (lf 6510321741) (lf 9150548943038434689100) (lf 6510321741) (lf 6510321741)) (node (lf 9298276040563618513076) (lf 129751768203276) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15772016811) (lf 16912449603) (lf 15772016811) (lf 15772016811)) (node (lf 48933166948361) (lf 136354475212896) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315726437) (lf 1130534357884059662) (lf 7315726437) (lf 7315726437)) (node (lf 2056315) (lf 7231952429390097743908) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1597573) (lf 9335178535360133824700) (lf 8707908128071660404772) (lf 1597573)) (node (lf 25841409253391) (lf 123158389325852) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455598217) (lf 783720896249823260) (lf 114912455598217) (lf 114912455598217)) (node (lf 9003074085041038983332) (lf 1130517865746268182) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13422895236) (lf 3309863) (lf 135256305746036) (lf 13422895236)) (node (lf 31339772796967) (lf 963869287243235380) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510223437) (lf 1008901980485435432) (lf 6510223437) (lf 6510223437)) (node (lf 68727060930661) (lf 1130534361642156102) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1237015) (lf 3440987) (lf 1237015) (lf 1237015)) (node (lf 1564827) (lf 10603446300) (lf 1564827) (lf 1564827)) (node (lf 9076798002144061472918) (lf 9150548926545760272430) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507192074449) (lf 8560172030501967134728) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 125906229502117) (lf 1335363) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 109963242962996) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 1130511267736879112) (lf 1843423) (lf 1843423)) (node (lf 136905775440055) (lf 8560036925811680657422) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 1409392645) (lf 3195139) (lf 114360350015526) (lf 1409392645)) (node (lf 16040452239) (lf 900827138461597726) (lf 16040452239) (lf 16040452239)) (node (lf 12175328511995280900106) (lf 963870381587218460) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16577847527) (lf 828753601303609382) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217805837) (lf 3424567) (lf 42334217805837) (lf 42334217805837)) (node (lf 135801968418967) (lf 1080969474624847936) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728595) (lf 1080973869248479272) (lf 1728595) (lf 1728595)) (node (lf 132507057823949) (lf 1130534362850115672) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 963870385950048390) (lf 3309923) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107765) (lf 94568603549726) (lf 8389107765) (lf 8389107765)) (node (lf 15101272265) (lf 8855446060660679245876) (lf 15101272265) (lf 15101272265)) (node (lf 16309182643) (lf 6051171644292049518604) (lf 16309182643) (lf 16309182643))) (node (node (lf 127005875364007) (lf 12080144436) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 139650191573046) (lf 1630279) (lf 1630279)) (node (lf 15101321425) (lf 1130484879725854732) (lf 15101321425) (lf 15101321425)) (node (lf 66528440393833) (lf 118756785979406) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 7231862348606289805445) (lf 3293449) (lf 127555697705016) (lf 7231862348606289805445)) (node (lf 12148170899) (lf 105564055535656) (lf 12148170899) (lf 12148170899)) (node (lf 114912724082885) (lf 810734797835272222) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642281) (lf 1130512370469748792) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10671480971) (lf 3522881) (lf 10671480971) (lf 10671480971)) (node (lf 35737953542185) (lf 963882483530252364) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564237461) (lf 1135030259721961512) (lf 14564237461) (lf 14564237461)) (node (lf 62129856929839) (lf 1130538762373087342) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10551816850382935736334) (lf 3244399) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309023) (lf 13422362664) (lf 4228309023) (lf 4228309023)) (node (lf 1810587) (lf 9298167925027583557696) (lf 1810587) (lf 1810587)) (node (lf 139104664576181) (lf 91268860657676) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 57727112224777) (lf 14362894422) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 117661435084876) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 1130538755796418572) (lf 1876131) (lf 1876131)) (node (lf 136905775456441) (lf 91269531746326) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 10134610055) (lf 3522845) (lf 114362497499206) (lf 10134610055)) (node (lf 99517816152213) (lf 918828892922937388) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040845521) (lf 8855401012569777553438) (lf 16040845521) (lf 16040845521)) (node (lf 1117024664621465800) (lf 1130517868833275972) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 3422740499) (lf 3244363) (lf 3422740499) (lf 3422740499)) (node (lf 136352328261812) (lf 1117010366271782998) (lf 136352328261812) (lf 136352328261812)) (node (lf 65426780905495) (lf 8855337969871575646252) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114718443) (lf 7305649318299359805448) (lf 17114718443) (lf 17114718443))) (node (node (lf 1335331) (lf 3449251) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 131952938975276) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 9298276023513268551766) (lf 6241755165) (lf 6241755165)) (node (lf 66528440377399) (lf 6124994650483552600078) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 59926403915789) (lf 17047249022) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 138554572243056) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852630117) (lf 698140415546802196) (lf 7852630117) (lf 7852630117)) (node (lf 2072827) (lf 8707691955289546227748) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 155653) (lf 68727329366109) (lf 7969876235535350530084) (lf 155653)) (node (lf 11611234469) (lf 107213926793244) (lf 11611234469) (lf 11611234469)) (node (lf 119310502125765) (lf 86864103194652) (lf 119310502125765) (lf 119310502125765)) (node (lf 6778560549) (lf 1130512368053829652) (lf 6778560549) (lf 6778560549))) (node (node (lf 13356032135) (lf 3490079) (lf 127557308317776) (lf 13356032135)) (node (lf 134702591025301) (lf 1144008874291871788) (lf 134702591025301) (lf 134702591025301)) (node (lf 1071978771065159878) (lf 783720896249823272) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 109412288176133265261412394) (lf 1130534361507938372) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 12013723795) (lf 3539277) (lf 12013723795) (lf 12013723795)) (node (lf 1007677) (lf 1144037463741677664) (lf 1007677) (lf 1007677)) (node (lf 122610110881991) (lf 9298167914032467279916) (lf 122610110881991) (lf 122610110881991)) (node (lf 9372026984762366017710) (lf 7674593206973476683784) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1351843) (lf 3416479) (lf 1351843) (lf 1351843)) (node (lf 175926223028280) (lf 100067235512366) (lf 175926223028280) (lf 175926223028280)) (node (lf 1810637) (lf 1130480481410842632) (lf 1810637) (lf 1810637)) (node (lf 69826975260727) (lf 6789140487533087719438) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1204363) (lf 14093884496544902398014) (lf 134151425392676) (lf 1204363)) (node (lf 11142328842320922066958) (lf 138546787147804) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 119311039013001) (lf 1080958476085461020) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047274535) (lf 1107970730551590934) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 3244331) (lf 11476787339) (lf 11476787339)) (node (lf 65424633258007) (lf 918834390481076278) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027432137) (lf 1008905279020367912) (lf 14027432137) (lf 14027432137)) (node (lf 68726792233005) (lf 972891879123910736) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10256777044238822162438) (lf 3375457) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1400987) (lf 12214255644) (lf 1400987) (lf 1400987)) (node (lf 66526426882121) (lf 9371954891426951331886) (lf 66526426882121) (lf 66526426882121)) (node (lf 16175177937) (lf 9002902895471056437256) (lf 16175177937) (lf 16175177937))) (node (node (lf 1026919682161262724) (lf 1597468) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681079912863791333380) (lf 136351522422836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967038111) (lf 1130522262853320712) (lf 14967038111) (lf 14967038111)) (node (lf 140204310323415) (lf 7674674275065304383502) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 4630814725) (lf 3326211) (lf 134151559610406) (lf 4630814725)) (node (lf 16174669997) (lf 1080950779504255006) (lf 16174669997) (lf 16174669997)) (node (lf 1663115) (lf 963882476215304220) (lf 1663115) (lf 1663115)) (node (lf 15503777959) (lf 1130517866820010022) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828891447050372) (lf 3326265) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651925142) (lf 963880277192015907) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990867) (lf 1008918473160097832) (lf 1990867) (lf 1990867)) (node (lf 139104127590605) (lf 16846094424) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1302683) (lf 3260777) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 117658348077086) (lf 12953559213) (lf 12953559213)) (node (lf 778333) (lf 7896107283534492270646) (lf 778333) (lf 778333)) (node (lf 68727597867109) (lf 81373255860236) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1035923583015338118) (lf 13087801408) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 131954281152576) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 876645) (lf 1130511268005314572) (lf 876645) (lf 876645)) (node (lf 66528440164409) (lf 8560027921910960783380) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 4764803079) (lf 3457297) (lf 7674737355146901635140) (lf 4764803079)) (node (lf 31339638579221) (lf 117658683621416) (lf 31339638579221) (lf 31339638579221)) (node (lf 130305886822541) (lf 1144001175226744862) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807456308923179341512744) (lf 1130533261190987832) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11745353871) (lf 3260741) (lf 11745353871) (lf 11745353871)) (node (lf 11511308765289750364200) (lf 1117004868713644108) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1098999269854691524) (lf 1135043453861691432) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 69826438291503) (lf 16846340214) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12819095703) (lf 3457393) (lf 12819095703) (lf 12819095703)) (node (lf 12953575607) (lf 16643981352) (lf 12953575607) (lf 12953575607)) (node (lf 1728715) (lf 9371909869724328706120) (lf 1728715) (lf 1728715)) (node (lf 16712114405) (lf 108861046964236) (lf 16712114405) (lf 16712114405))) (node (node (lf 3154485291) (lf 16107462768) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745223) (lf 139651667968076) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990891) (lf 936833944174329870) (lf 1990891) (lf 1990891)) (node (lf 136904835801273) (lf 118757322850326) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 548871) (lf 14020088513050138345532) (lf 107763145932836) (lf 548871)) (node (lf 11611185293) (lf 107215269134364) (lf 11611185293) (lf 11611185293)) (node (lf 128107132035271) (lf 100059182333980) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241445) (lf 1130533258775068692) (lf 15638241445) (lf 15638241445))) (node (node (lf 4899282953) (lf 3227941) (lf 134154915053656) (lf 4899282953)) (node (lf 6936804533563976614036) (lf 864786796906020910) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1071978771065127054) (lf 963864884028997672) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16040943819) (lf 13154345028) (lf 16040943819) (lf 16040943819))) (node (node (lf 29139004465157) (lf 3424599) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564861) (lf 1135039060579942512) (lf 1564861) (lf 1564861)) (node (lf 118211661586583) (lf 7379517380278345973806) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129856913489) (lf 7231952413996934955016) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1351717) (lf 3539325) (lf 1351717) (lf 1351717)) (node (lf 1581241) (lf 117659421818926) (lf 1581241) (lf 1581241)) (node (lf 6510338135) (lf 1130485978969063432) (lf 6510338135) (lf 6510338135)) (node (lf 140204444672243) (lf 7969732108252646506510) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 1597587) (lf 1148555360443678942) (lf 8560118003799113007142) (lf 1597587)) (node (lf 11745452175) (lf 139651063988252) (lf 11745452175) (lf 11745452175)) (node (lf 7969930299079227113608) (lf 864786790262095900) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7986798663) (lf 828752501791981604) (lf 7986798663) (lf 7986798663))) (node (node (lf 1946263563) (lf 3359023) (lf 1946263563) (lf 1946263563)) (node (lf 93696104730989123407855638) (lf 1116992774085738550) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16174948553) (lf 1008906378532012072) (lf 16174948553) (lf 16174948553)) (node (lf 139104396091627) (lf 1130534362313244752) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 100615985488007) (lf 3490145) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548349) (lf 14362001436) (lf 1548349) (lf 1548349)) (node (lf 1549304248956297288) (lf 8265006135112823734324) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 7986913395) (lf 114358336749576) (lf 7986913395) (lf 7986913395))) (node (node (lf 56628540153895) (lf 1335336) (lf 56628540153895) (lf 56628540153895)) (node (lf 125907840344261) (lf 109963377180726) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843297) (lf 1130534357481406472) (lf 1843297) (lf 1843297)) (node (lf 9372063017957968363734) (lf 107761669537806) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 8560172056890246201400) (lf 13221568645)) (node (lf 16107552940) (lf 1144003926154002462) (lf 16107552940) (lf 16107552940)) (node (lf 59928820162629) (lf 1144031961552699420) (lf 59928820162629) (lf 59928820162629)) (node (lf 57731273269289) (lf 1130533259983028262) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1171471) (lf 3506491) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 1080973874818842696) (lf 1515577) (lf 1515577)) (node (lf 14564352197) (lf 1144026463994478632) (lf 14564352197) (lf 14564352197)) (node (lf 9298240007368016167116) (lf 1130538761970434152) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10478164980977407000588) (lf 3178861) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16980091053) (lf 138549069316126) (lf 16980091053) (lf 16980091053)) (node (lf 1007711) (lf 9150548930943806783542) (lf 1007711) (lf 1007711)) (node (lf 112434676557187077582389300) (lf 7231862344203410636812) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 22542605918217) (lf 13690830883) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023060679) (lf 112163608428616) (lf 127008023060679) (lf 127008023060679)) (node (lf 876611) (lf 972862741059141644) (lf 876611) (lf 876611)) (node (lf 66527500640313) (lf 6125057705276382412822) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 2617434119) (lf 3277077) (lf 114362363281476) (lf 2617434119)) (node (lf 31339638464533) (lf 138549404860456) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898132620) (lf 8264925058224903012382) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803301) (lf 12348489755) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5435940873) (lf 3211591) (lf 5435940873) (lf 5435940873)) (node (lf 136901614297269) (lf 1144026466477916236) (lf 136901614297269) (lf 136901614297269)) (node (lf 1098999269451923604) (lf 9297942734051098345516) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 140203907735787) (lf 6789041405042750504968) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 15101075615) (lf 3195253) (lf 15101075615) (lf 15101075615)) (node (lf 12819292335) (lf 98967589650476) (lf 12819292335) (lf 12819292335)) (node (lf 1663131) (lf 9298276015816687157320) (lf 1663131) (lf 1663131)) (node (lf 139104664461493) (lf 114358605185036) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11611234443) (lf 16643981379) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 138552827412566) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990819) (lf 1130531059349127182) (lf 1990819) (lf 1990819)) (node (lf 9187586568371679461560) (lf 8560036937906308562980) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 1138821) (lf 1139548161054703804) (lf 114360215797796) (lf 1138821)) (node (lf 130303739076749) (lf 112155286855708) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 131948911853596) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547845) (lf 738675561106538518) (lf 16443547845) (lf 16443547845))) (node (node (lf 109960357789828) (lf 3162407) (lf 134156257230956) (lf 109960357789828)) (node (lf 9002857884217955877012) (lf 1135002774548742190) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62127843418185) (lf 819750793317302312) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722712141) (lf 1044943975603830854) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 12147925139) (lf 3277145) (lf 12147925139) (lf 12147925139)) (node (lf 2056381) (lf 1144052854756982908) (lf 2056381) (lf 2056381)) (node (lf 8191327264458147414166) (lf 8855337970971087274030) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1657386792527921232) (lf 101164197019656) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 88255274414891845003001860) (lf 3473791) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 138550143057966) (lf 680003) (lf 680003)) (node (lf 6376054815) (lf 828747552714588168) (lf 6376054815) (lf 6376054815)) (node (lf 140204444672215) (lf 7231871352502177021966) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 1409359877) (lf 9408965512754617893054) (lf 107763280150566) (lf 1409359877)) (node (lf 16040452263) (lf 819744752982736926) (lf 16040452263) (lf 16040452263)) (node (lf 8560262142083443753096) (lf 963869282075574300) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577798375) (lf 1130537657895387172) (lf 16577798375) (lf 16577798375))) (node (node (lf 3020136461) (lf 3391797) (lf 3020136461) (lf 3020136461)) (node (lf 135802102669479) (lf 918839888039215168) (lf 135802102669479) (lf 135802102669479)) (node (lf 132506252353741) (lf 918844280247222312) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127639725) (lf 16846028880) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 819742003734659206) (lf 3195235) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8389140541) (lf 16912449564) (lf 8389140541) (lf 8389140541)) (node (lf 123709622509769) (lf 9150485879449511854132) (lf 123709622509769) (lf 123709622509769)) (node (lf 16443662515) (lf 130851011411976) (lf 16443662515) (lf 16443662515))) (node (node (lf 88859811120682653817520134) (lf 11678277678) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758931077) (lf 131953610063926) (lf 13758931077) (lf 13758931077)) (node (lf 1585320401457315920) (lf 16845438984) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9372063017957162926262) (lf 8781587005880947834894) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 11074183301) (lf 3178761) (lf 8560226100085774745656) (lf 11074183301)) (node (lf 1466419) (lf 95668450738216) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947140) (lf 1144052852273938460) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66527500738601) (lf 11141341222) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3154370575) (lf 3440961) (lf 3154370575) (lf 3154370575)) (node (lf 35737953558569) (lf 1144024264971190339) (lf 35737953558569) (lf 35737953558569)) (node (lf 16443482329) (lf 1144031961552699432) (lf 16443482329) (lf 16443482329)) (node (lf 9298226494919463764140) (lf 1130537662727225452) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1302559) (lf 3309933) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 12080021544) (lf 4362592287) (lf 4362592287)) (node (lf 1810643) (lf 9298239977124063477814) (lf 1810643) (lf 1810643)) (node (lf 139104933028083) (lf 8781388846397831544844) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 57727112241161) (lf 14362001443) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 136352864600136) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 1130533258238197772) (lf 1925349) (lf 1925349)) (node (lf 136905775554777) (lf 8707601875600417259542) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 10134560903) (lf 3440925) (lf 130855037943876) (lf 10134560903)) (node (lf 93091568025198314593337380) (lf 783720904101576748) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14966988999) (lf 9150485867354883948574) (lf 14966988999) (lf 14966988999)) (node (lf 1117024664621465828) (lf 891820488761327684) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 149538950201352) (lf 3342663) (lf 149538950201352) (lf 149538950201352)) (node (lf 1116998273120780468) (lf 1008923977362178134) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 48934106488855) (lf 9297978762848117375020) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114734831) (lf 6125057697579801018376) (lf 17114734831) (lf 17114734831))) (node (node (lf 15033958558) (lf 3228023) (lf 15033958558) (lf 15033958558)) (node (lf 17114325167) (lf 112161729380396) (lf 17114325167) (lf 17114325167)) (node (lf 8389402717) (lf 9150666036628746534988) (lf 8389402717) (lf 8389402717)) (node (lf 2023543) (lf 130851279847436) (lf 2023543) (lf 2023543))) (node (node (lf 8633859947400709554314) (lf 16913031292) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 138553498501216) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852597349) (lf 1130537656418992142) (lf 7852597349) (lf 7852597349)) (node (lf 1024123) (lf 7305739405685070168100) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1138823) (lf 2089087) (lf 9076843009546522525732) (lf 1138823)) (node (lf 61026049810471) (lf 131952334995484) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668906181) (lf 810742494416699420) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892455) (lf 1130522263792844822) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 3326247) (lf 1006739467) (lf 1006739467)) (node (lf 31339772698647) (lf 1116991674574110772) (lf 31339772698647) (lf 31339772698647)) (node (lf 7583965261) (lf 1116988373152940072) (lf 7583965261) (lf 7583965261)) (node (lf 62129722662989) (lf 1130537660177088582) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 30238650327059) (lf 3473755) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056383) (lf 327708) (lf 2056383) (lf 2056383)) (node (lf 9076798001593970114710) (lf 9298122879135705120814) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16175194345) (lf 9002893888271801679880) (lf 16175194345) (lf 16175194345))) (node (node (lf 125906229436549) (lf 112161125400643) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728707) (lf 112162266251316) (lf 1728707) (lf 1728707)) (node (lf 17114603743) (lf 891797947497889800) (lf 17114603743) (lf 17114603743)) (node (lf 136905775308983) (lf 8781397854696597929998) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 118758396592166) (lf 2483134469)) (node (lf 96218744414351) (lf 918823944785068062) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679563) (lf 1008906378532012060) (lf 1679563) (lf 1679563)) (node (lf 16040911047) (lf 1130504672680280102) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835723) (lf 3473719) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015642742935) (lf 1116998271643877440) (lf 105015642742935) (lf 105015642742935)) (node (lf 7718232147) (lf 1117002666804314152) (lf 7718232147) (lf 7718232147)) (node (lf 132507057823917) (lf 1130537661385048152) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 963870386419851398) (lf 3342691) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094009373) (lf 95668115193886) (lf 4094009373) (lf 4094009373)) (node (lf 16711950553) (lf 9298167918430513791028) (lf 16711950553) (lf 16711950553)) (node (lf 9224480056519836713138) (lf 6789041407241773760524) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 127005338427527) (lf 12215148598) (lf 127005338427527) (lf 127005338427527)) (node (lf 56630687883271) (lf 109964048269376) (lf 56630687883271) (lf 56630687883271)) (node (lf 15101305049) (lf 1130494775330652172) (lf 15101305049) (lf 15101305049)) (node (lf 66528440393817) (lf 127552879132686) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 1105927) (lf 3326217) (lf 129754720993336) (lf 1105927)) (node (lf 16308936883) (lf 109962102112296) (lf 16308936883) (lf 16308936883)) (node (lf 121510062301381) (lf 900806791724859422) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129453998121) (lf 1130517868027969592) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11745222795) (lf 3547567) (lf 11745222795) (lf 11745222795)) (node (lf 66524816023605) (lf 1008918477656555596) (lf 66524816023605) (lf 66524816023605)) (node (lf 16443449493) (lf 1144037459110920232) (lf 16443449493) (lf 16443449493)) (node (lf 69826572574823) (lf 16846274670) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10551960965571011592206) (lf 3285391) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341879) (lf 13690830888) (lf 8523341879) (lf 8523341879)) (node (lf 1827027) (lf 8855355999663247949896) (lf 1827027) (lf 1827027)) (node (lf 16443662517) (lf 7674674273965792755724) (lf 16443662517) (lf 16443662517))) (node (node (lf 57728185999369) (lf 15033720928) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 123158993305676) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 10403020812) (lf 1925351) (lf 1925351)) (node (lf 136905775325369) (lf 101165136543766) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 118760544075846) (lf 11208351879)) (node (lf 103916265447573) (lf 918841537910636588) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040730767) (lf 9298122870339612098590) (lf 16040730767) (lf 16040730767)) (node (lf 1117024664621449416) (lf 1130522266879852612) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 5570224147) (lf 3293515) (lf 5570224147) (lf 5570224147)) (node (lf 516157) (lf 1135024764781297750) (lf 516157) (lf 516157)) (node (lf 103367511432038939215151174) (lf 9371846803936382615596) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16040943791) (lf 90169080578056) (lf 16040943791) (lf 16040943791))) (node (node (lf 303139) (lf 3187075) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 136350985551916) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389369885) (lf 9150666047623862812768) (lf 8389369885) (lf 8389369885)) (node (lf 69827109511255) (lf 6789077437138304417806) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 11068316684945203691532) (lf 89620801110044) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57730333745161) (lf 139654083887216) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693637) (lf 1130493676355878932) (lf 7315693637) (lf 7315693637)) (node (lf 2089211) (lf 8781478931584518651940) (lf 2089211) (lf 2089211)))))) (node (node (node (node (node (lf 286725) (lf 68727329366077) (lf 8560172045895129923620) (lf 286725)) (node (lf 11611234445) (lf 95668450738204) (lf 11611234445) (lf 11611234445)) (node (lf 128106595147973) (lf 963857187447488540) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 1130517865612050452) (lf 15906709733) (lf 15906709733))) (node (node (lf 1122313) (lf 3522847) (lf 134154378182736) (lf 1122313)) (node (lf 103915996881045) (lf 1144008871808360492) (lf 103915996881045) (lf 103915996881045)) (node (lf 999913480043151502) (lf 810742494416699432) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16040960235) (lf 1130537660042870852) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 3162451) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516139) (lf 1117024657037197347) (lf 516139) (lf 516139)) (node (lf 135804250415303) (lf 9298239971626505338924) (lf 135804250415303) (lf 135804250415303)) (node (lf 1974385) (lf 8560036922513145774088) (lf 1974385) (lf 1974385))) (node (node (lf 1368227) (lf 3441021) (lf 1368227) (lf 1368227)) (node (lf 175926223011896) (lf 105564793733166) (lf 175926223011896) (lf 175926223011896)) (node (lf 2072797) (lf 698136016694919176) (lf 2072797) (lf 2072797)) (node (lf 65428660084791) (lf 7231862345302922264590) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 1335435) (lf 14093884496544365527102) (lf 135250937036836) (lf 1335435)) (node (lf 11142328850567594852366) (lf 138551552344092) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107132035209) (lf 1116987273641295900) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986864231) (lf 10403102742) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624270987) (lf 3375405) (lf 13624270987) (lf 13624270987)) (node (lf 65424633159703) (lf 963870386754863158) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101206733) (lf 1135006070465789992) (lf 15101206733) (lf 15101206733)) (node (lf 110016824881924623630630988) (lf 1130522267685158992) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10256777044239291965446) (lf 3408225) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2056363) (lf 12885426204) (lf 2056363) (lf 2056363)) (node (lf 66526963769417) (lf 7379517383576880857140) (lf 66526963769417) (lf 66526963769417)) (node (lf 16175145169) (lf 108860778528776) (lf 16175145169) (lf 16175145169))) (node (node (lf 8412526040113556504708) (lf 10940039198) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940559313576148996) (lf 138550545711156) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2089183) (lf 1044920334828765192) (lf 2089183) (lf 2089183)) (node (lf 140204310323383) (lf 8560117990604973473806) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 135251071254566) (lf 9463472261)) (node (lf 16174817455) (lf 1134996726899245086) (lf 16174817455) (lf 16174817455)) (node (lf 1679437) (lf 1135019264605519900) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 1130522264866586662) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112161729912970) (lf 3359035) (lf 112161729912970) (lf 112161729912970)) (node (lf 9076626847213796245654) (lf 963880282359513160) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728659) (lf 1080976068271767592) (lf 1728659) (lf 1728659)) (node (lf 139104127590573) (lf 1130533264412213352) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1269907) (lf 3309929) (lf 1269907) (lf 1269907)) (node (lf 16980123837) (lf 123155906297886) (lf 16980123837) (lf 16980123837)) (node (lf 761939) (lf 8855337975369133785142) (lf 761939) (lf 761939)) (node (lf 68727597867061) (lf 6051207673089068548108) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1035927981061849222) (lf 13423108168) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027736550504384708614) (lf 136352327729216) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 942181) (lf 1130512367516958732) (lf 942181) (lf 942181)) (node (lf 66528306077785) (lf 90169885884436) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1543626759) (lf 3490065) (lf 8560181070686570725444) (lf 1543626759)) (node (lf 29140480991253) (lf 117660831105064) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854109071898132676) (lf 7379472335485979164702) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 108807751456828358694338600) (lf 1130534360702631992) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 783713206178758790) (lf 3293509) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11511308769138242404392) (lf 1117004870861127756) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 990910679371776148) (lf 1144050653250650152) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 110621361578709332567834670) (lf 6789032397843495747592) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14966579351) (lf 3482023) (lf 14966579351) (lf 14966579351)) (node (lf 12953575599) (lf 16912449576) (lf 12953575599) (lf 12953575599)) (node (lf 2056403) (lf 9150666034429723279432) (lf 2056403) (lf 2056403)) (node (lf 136905641205941) (lf 7969930265536739541004) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7181033515) (lf 16107044931) (lf 7181033515) (lf 7181033515)) (node (lf 48933166964745) (lf 123159664394326) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925315) (lf 1130517865209397262) (lf 1925315) (lf 1925315)) (node (lf 1121531563521933528) (lf 6789149506826970382372) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 155659) (lf 114852565098911132447113276) (lf 8560181053094384680996) (lf 155659)) (node (lf 15906218149) (lf 109955995164700) (lf 15906218149) (lf 15906218149)) (node (lf 114912455614601) (lf 109955994943516) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443613413) (lf 1130537656821645332) (lf 16443613413) (lf 16443613413))) (node (node (lf 9740205152082650513412) (lf 3260709) (lf 130857453863016) (lf 9740205152082650513412)) (node (lf 9002857885867424759972) (lf 918829992434565166) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1071978770662473870) (lf 1008900880973791272) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9224444023324234301610) (lf 16845930564) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1243022086335799314) (lf 3490135) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 1548467) (lf 1144046255204073539) (lf 1548467) (lf 1548467)) (node (lf 135804116164759) (lf 7896026214343152943150) (lf 135804116164759) (lf 135804116164759)) (node (lf 62129722695761) (lf 7305739390291907379208) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 29140078370853) (lf 3359103) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 123156980039726) (lf 565315) (lf 565315)) (node (lf 8523620447) (lf 738675560167014408) (lf 8523620447) (lf 8523620447)) (node (lf 136905775538391) (lf 8560027918612425900046) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 7158066364012550996100) (lf 1148555360443678910) (lf 8707691956389057855526) (lf 7158066364012550996100)) (node (lf 16040452267) (lf 89620801191966) (lf 16040452267) (lf 16040452267)) (node (lf 8560226109437932765320) (lf 918829986595848220) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986798631) (lf 1130504672546062372) (lf 7986798631) (lf 7986798631))) (node (node (lf 5167489035) (lf 3408175) (lf 5167489035) (lf 5167489035)) (node (lf 93696104730988573316399126) (lf 1135007172595253302) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16175079633) (lf 1080963973643681832) (lf 16175079633) (lf 16175079633)) (node (lf 132507057873101) (lf 1130537660848177232) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118208171532423) (lf 3514795) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575925) (lf 15033171996) (lf 4362575925) (lf 4362575925)) (node (lf 15101272279) (lf 7527172400960118521908) (lf 15101272279) (lf 15101272279)) (node (lf 7852679251) (lf 118756383326216) (lf 7852679251) (lf 7852679251))) (node (node (lf 30239724199943) (lf 548904) (lf 30239724199943) (lf 30239724199943)) (node (lf 112713432342661) (lf 112162400469046) (lf 112713432342661) (lf 112713432342661)) (node (lf 12986944728738600517712) (lf 1130537656016338952) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372063017957968363702) (lf 108861181181966) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 107764488110136) (lf 10000375941)) (node (lf 131954281660588) (lf 1144001175226966046) (lf 131954281660588) (lf 131954281660588)) (node (lf 44535388872717) (lf 1135030259721961500) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642341) (lf 1130534359494672422) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2080497675) (lf 3350935) (lf 2080497675) (lf 2080497675)) (node (lf 35737953558581) (lf 1135017065582231619) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443449555) (lf 1008923970718318632) (lf 16443449555) (lf 16443449555)) (node (lf 9298240007368016167084) (lf 15570526312) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10478164998020038606868) (lf 3195245) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564735) (lf 139648580960286) (lf 1564735) (lf 1564735)) (node (lf 778267) (lf 8855446061760190873654) (lf 778267) (lf 778267)) (node (lf 13724936103172250681396) (lf 7305649320498383061004) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 57727112241189) (lf 13691543628) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503909063) (lf 117661166649416) (lf 15503909063) (lf 15503909063)) (node (lf 942147) (lf 1130522263121756172) (lf 942147) (lf 942147)) (node (lf 13872496543863466164280) (lf 7231862349700968775702) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 4764917767) (lf 3277079) (lf 118760409858116) (lf 4764917767)) (node (lf 64325255864357) (lf 139648916504616) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854107422429315212) (lf 7379508364282998194206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136904835899593) (lf 12349300792) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5435924489) (lf 3227975) (lf 5435924489) (lf 5435924489)) (node (lf 136902151184567) (lf 1144026463994478659) (lf 136902151184567) (lf 136902151184567)) (node (lf 1098999269854576788) (lf 8264952087519248678956) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16175194347) (lf 8559928836122088685576) (lf 16175194347) (lf 16175194347))) (node (node (lf 1573022) (lf 3228021) (lf 1573022) (lf 1573022)) (node (lf 12819292319) (lf 100067101294636) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956932425629850) (lf 9372062992111659581512) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980549813) (lf 118756651761676) (lf 16980549813) (lf 16980549813))) (node (node (lf 15772000427) (lf 16644595832) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 139652339056726) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 1130533258372415502) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1121531562716496056) (lf 8707610890496253411364) (lf 1121531562716496056) (lf 1121531562716496056))))) (node (node (node (node (lf 1204357) (lf 1139548161054572732) (lf 8560262117887677497380) (lf 1204357)) (node (lf 8707709974640019669132) (lf 112163272884252) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311039013061) (lf 136347495235612) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443547813) (lf 1130494776001740822) (lf 16443547813) (lf 16443547813))) (node (node (lf 109960357789828) (lf 3211559) (lf 135255768875116) (lf 109960357789828)) (node (lf 9002857885867424645268) (lf 1144009973803499566) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5436448841) (lf 900815587817930792) (lf 5436448841) (lf 5436448841)) (node (lf 68726792478797) (lf 1130531063107223622) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12147925125) (lf 3359067) (lf 12147925125) (lf 12147925125)) (node (lf 1564851) (lf 1144052852273938499) (lf 1564851) (lf 1564851)) (node (lf 9076798002144061571222) (lf 8855355985369596788782) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507192107241) (lf 7305793433487435923464) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88255274414894044026257412) (lf 3506559) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 139649654702126) (lf 1614019) (lf 1614019)) (node (lf 8523603999) (lf 1130504670667014152) (lf 8523603999) (lf 8523603999)) (node (lf 140204444672183) (lf 7674593210272011567118) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 2483101701) (lf 3162371) (lf 108862791794726) (lf 2483101701)) (node (lf 12819226767) (lf 864780749256523806) (lf 12819226767) (lf 12819226767)) (node (lf 1663051) (lf 1008905279020367900) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 11007123492) (lf 15638257863) (lf 15638257863))) (node (node (lf 5167620109) (lf 3424565) (lf 5167620109) (lf 5167620109)) (node (lf 135802102669463) (lf 918841539252813888) (lf 135802102669463) (lf 135802102669463)) (node (lf 132506252353737) (lf 963880277192015912) (lf 132506252353737) (lf 132506252353737)) (node (lf 130307900154029) (lf 1130531064315183192) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 963857191810515078) (lf 3228003) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094074925) (lf 17046683676) (lf 4094074925) (lf 4094074925)) (node (lf 136904298930391) (lf 9298059832039456702516) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577880275) (lf 134149546344456) (lf 16577880275) (lf 16577880275))) (node (node (lf 88859811120685952352403462) (lf 11677491246) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15369543813) (lf 136351656640566) (lf 15369543813) (lf 15369543813)) (node (lf 1585320401323098192) (lf 698136016963354636) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9372058511608756486326) (lf 9076734911060837531662) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13221666949) (lf 3211529) (lf 114361557975096) (lf 13221666949)) (node (lf 3691421747) (lf 107214061027368) (lf 3691421747) (lf 3691421747)) (node (lf 100344237589254090412032012) (lf 774706000279437342) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 57731139051561) (lf 16845684774) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 9961448981879698046982) (lf 3473729) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 66524816023607) (lf 1144024269602144328) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832836757) (lf 1080987063388209192) (lf 14832836757) (lf 14832836757)) (node (lf 9298240007367613317292) (lf 15838961772) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 34636696838159) (lf 3162479) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523358271) (lf 12214255656) (lf 8523358271) (lf 8523358271)) (node (lf 1810635) (lf 8855337980866691924032) (lf 1810635) (lf 1810635)) (node (lf 16712114419) (lf 90169349013516) (lf 16712114419) (lf 16712114419))) (node (node (lf 31338833158153) (lf 14362632278) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453701) (lf 138551887888456) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990885) (lf 1071941932861472780) (lf 1990885) (lf 1990885)) (node (lf 136905775554745) (lf 90170020102166) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 11208302727) (lf 3473693) (lf 134153572876356) (lf 11208302727)) (node (lf 93091568025198314593337364) (lf 819749701120606252) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040730823) (lf 9371846796239801221150) (lf 16040730823) (lf 16040730823)) (node (lf 1080992019110461640) (lf 1130512371275055172) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 149538950184968) (lf 3457353) (lf 149538950184968) (lf 149538950184968)) (node (lf 136351858475188) (lf 1080981571400237142) (lf 136351858475188) (lf 136351858475188)) (node (lf 65426915254295) (lf 8265006130714777223212) (lf 65426915254295) (lf 65426915254295)) (node (lf 140203907735727) (lf 6789140484234552836104) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 15033958558) (lf 3252619) (lf 15033958558) (lf 15033958558)) (node (lf 17114325151) (lf 117659287601196) (lf 17114325151) (lf 17114325151)) (node (lf 6510321693) (lf 9371954913417183887446) (lf 6510321693) (lf 6510321693)) (node (lf 69827109511283) (lf 7674512145478718750734) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1417261) (lf 17046986878) (lf 1417261) (lf 1417261)) (node (lf 57730333810761) (lf 139653010145376) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047258181) (lf 10403037198) (lf 7047258181) (lf 7047258181)) (node (lf 1040507) (lf 7969822192339821985828) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1204359) (lf 69826975227999) (lf 127554355527716) (lf 1204359)) (node (lf 61026049777679) (lf 131948912074780) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502109321) (lf 819749693805658140) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449944167) (lf 1130531059885998102) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885804043) (lf 3457321) (lf 2885804043) (lf 2885804043)) (node (lf 65424767508519) (lf 1144013272338382900) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510223433) (lf 1135002771930857512) (lf 6510223433) (lf 6510223433)) (node (lf 68727060930637) (lf 1130538759688732742) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 47830836371475) (lf 3490139) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466539) (lf 11543085084) (lf 1466539) (lf 1466539)) (node (lf 1777753) (lf 9371909855430677545006) (lf 1777753) (lf 1777753)) (node (lf 16175194321) (lf 107761266884616) (lf 16175194321) (lf 16175194321))) (node (node (lf 810742502000967812) (lf 131954482479139) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613893) (lf 117659824472116) (lf 1613893) (lf 1613893)) (node (lf 15101321375) (lf 1130512367248523272) (lf 15101321375) (lf 15101321375)) (node (lf 140204310421719) (lf 9002758783581515202574) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 4630618117) (lf 3227907) (lf 127554489745446) (lf 4630618117)) (node (lf 131403384938639) (lf 918841536971112478) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772262603) (lf 1135007169977434140) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 1130511269750145062) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835717) (lf 3178809) (lf 112711552835717) (lf 112711552835717)) (node (lf 135801968320663) (lf 1135012670153392192) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839151123) (lf 1135017065582231592) (lf 5839151123) (lf 5839151123)) (node (lf 139104396091597) (lf 1130538760896692312) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7896026205551422750854) (lf 3178857) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107757) (lf 105563719991326) (lf 8389107757) (lf 8389107757)) (node (lf 16711885001) (lf 9371954894725486215220) (lf 16711885001) (lf 16711885001)) (node (lf 2007157) (lf 6051198665889813790732) (lf 2007157) (lf 2007157))) (node (node (lf 127005875298439) (lf 12214362166) (lf 127005875298439) (lf 127005875298439)) (node (lf 12027736550504451858498) (lf 112163071557696) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15101305041) (lf 828747552983023628) (lf 15101305041) (lf 15101305041)) (node (lf 66528440393785) (lf 130851414065166) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1006706695) (lf 3162383) (lf 130854232637496) (lf 1006706695)) (node (lf 8929043885775664726162) (lf 109964249595944) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306155323589) (lf 1008893184392364062) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500509225) (lf 1130522266074546232) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 96217938911367) (lf 3178821) (lf 96217938911367) (lf 96217938911367)) (node (lf 66524279119913) (lf 1080976071694614604) (lf 66524279119913) (lf 66524279119913)) (node (lf 16443482309) (lf 1117024657037197352) (lf 16443482309) (lf 16443482309)) (node (lf 62129856897071) (lf 1130538762775740532) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10551960982613777399830) (lf 3342703) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228243487) (lf 14362001448) (lf 4228243487) (lf 4228243487)) (node (lf 1827019) (lf 9371864833728054919240) (lf 1827019) (lf 1827019)) (node (lf 139104933028069) (lf 8707691942095406694412) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10920724715757726105608) (lf 15033172035) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 48933703852103) (lf 131955086458956) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990887) (lf 16845471756) (lf 1990887) (lf 1990887)) (node (lf 136905641238745) (lf 107762206408726) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 13355835527) (lf 3408159) (lf 129755660517446) (lf 13355835527)) (node (lf 134702859493557) (lf 963864889196724268) (lf 134702859493557) (lf 134702859493557)) (node (lf 13624729743) (lf 9371909846634584522782) (lf 13624729743) (lf 13624729743)) (node (lf 7449976939) (lf 1044942876092203076) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 3391821) (lf 10134659219) (lf 10134659219)) (node (lf 499763) (lf 1135024762163740739) (lf 499763) (lf 499763)) (node (lf 103367511432038939215151126) (lf 7896125292435443646508) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114718439) (lf 6789149491433807593480) (lf 17114718439) (lf 17114718439))) (node (node (lf 319523) (lf 3219847) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 138550008840236) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843421) (lf 9298276037806919712880) (lf 1843421) (lf 1843421)) (node (lf 69827109511223) (lf 7674521152677973508110) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 11068532857727317475340) (lf 107212987154460) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 99135754527527676485877828) (lf 138555109113976) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693605) (lf 747682760227078164) (lf 7315693605) (lf 7315693605)) (node (lf 2056435) (lf 9002839860469435924516) (lf 2056435) (lf 2056435)))))) (node (node (node (node (node (lf 155655) (lf 14020088513050675347548) (lf 8707745998485074772004) (lf 155655)) (node (lf 15906218155) (lf 107214061027356) (lf 15906218155) (lf 15906218155)) (node (lf 110514274869385) (lf 95660598951964) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443580645) (lf 1130522263658627092) (lf 16443580645) (lf 16443580645))) (node (node (lf 2751537159) (lf 3178789) (lf 135253889826896) (lf 2751537159)) (node (lf 134702859460773) (lf 819750800632234030) (lf 134702859460773) (lf 134702859460773)) (node (lf 1071971074081079438) (lf 819749693805658152) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 15906726091) (lf 1130538759554515012) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 3359063) (lf 1220629) (lf 1220629)) (node (lf 417835) (lf 1117024662070427760) (lf 417835) (lf 417835)) (node (lf 119311441649815) (lf 9298276000423524368428) (lf 119311441649815) (lf 119311441649815)) (node (lf 62129856946281) (lf 9002758780282980319240) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1400995) (lf 3473789) (lf 1400995) (lf 1400995)) (node (lf 1581247) (lf 109962840309806) (lf 1581247) (lf 1581247)) (node (lf 16980353229) (lf 1130481580922486792) (lf 16980353229) (lf 16980353229)) (node (lf 69826975031351) (lf 7305649321597894688782) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1597579) (lf 115457101795695841518534718) (lf 7231952430489609371686) (lf 1597579)) (node (lf 11142328850567594819598) (lf 139648916504604) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128107668906121) (lf 1135001672419213340) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927751) (lf 16845553686) (lf 7449927751) (lf 7449927751))) (node (node (lf 7453250302387237781643) (lf 3391789) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93694038668630720082395158) (lf 1008906383028650038) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16174948557) (lf 900819985864507432) (lf 16174948557) (lf 16174948557)) (node (lf 110016382146554406048989228) (lf 1130531063778312272) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 100615985488019) (lf 3440993) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056347) (lf 13422362652) (lf 2056347) (lf 2056347)) (node (lf 1549304248486510664) (lf 8264961099116549947444) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 1085498367919587536) (lf 7969930263337716285448) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1368103) (lf 10603749406) (lf 1368103) (lf 1368103)) (node (lf 11953940561512599404548) (lf 139650057355316) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1826975) (lf 1130531058946473992) (lf 1826975) (lf 1826975)) (node (lf 140204310192311) (lf 101164599672846) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 7305793459875714990136) (lf 10000343173)) (node (lf 16174817453) (lf 1134993975838007326) (lf 16174817453) (lf 16174817453)) (node (lf 44535388921925) (lf 1144026463994478620) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908841) (lf 1044926383417786406) (lf 1908841) (lf 1908841))) (node (node (lf 918828891447050372) (lf 3391803) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651826838) (lf 963880277192015939) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16309215443) (lf 1117004865827602472) (lf 16309215443) (lf 16309215443)) (node (lf 130307497500845) (lf 1130534363923857512) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1269899) (lf 3342697) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 131951999451166) (lf 12685058221) (lf 12685058221)) (node (lf 1007709) (lf 9298059833138968330294) (lf 1007709) (lf 1007709)) (node (lf 68727329300533) (lf 6125057699778824273932) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 8486322024707295297670) (lf 13422362691) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430052551) (lf 138551351017536) (lf 14430052551) (lf 14430052551)) (node (lf 942183) (lf 936833944040112140) (lf 942183) (lf 942183)) (node (lf 66528306077753) (lf 91269397528596) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2617368583) (lf 3522833) (lf 108864805060676) (lf 2617368583)) (node (lf 64324987412517) (lf 131952334995496) (lf 64324987412517) (lf 64324987412517)) (node (lf 8117504253868195217548) (lf 6715398556030482104350) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789404873) (lf 1130537659237564472) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1006739465) (lf 3342661) (lf 1006739465) (lf 1006739465)) (node (lf 11511308769138242388008) (lf 1135019264605519939) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1098999269854691476) (lf 1144052852273938472) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 13503521126143666995246) (lf 5534662808028219293704) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12819095695) (lf 3506545) (lf 12819095695) (lf 12819095695)) (node (lf 12953575583) (lf 17046683688) (lf 12953575583) (lf 12953575583)) (node (lf 1728667) (lf 9298239987019668127816) (lf 1728667) (lf 1728667)) (node (lf 16712114357) (lf 8707800028486463782924) (lf 16712114357) (lf 16712114357))) (node (node (lf 90068884478223274941366282) (lf 16107724912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259986953) (lf 131955757547606) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925283) (lf 1130522263255973902) (lf 1925283) (lf 1925283)) (node (lf 1121531563521933496) (lf 7305658340891777351716) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104664527037) (lf 8707755005684329529380) (lf 77978150488493595035746308)) (node (lf 12684992653) (lf 109964249595932) (lf 12684992653) (lf 12684992653)) (node (lf 128107668906183) (lf 117653515862044) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906676933) (lf 1130538756333289492) (lf 15906676933) (lf 15906676933))) (node (node (lf 9195012228) (lf 3309861) (lf 134155988795496) (lf 9195012228)) (node (lf 9002857885867424759956) (lf 918841538044854318) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1712209) (lf 1080958476085461032) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 1130517868967493702) (lf 1941613) (lf 1941613))) (node (node (lf 1243022085866012676) (lf 3178841) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1548459) (lf 1144046259834699888) (lf 1548459) (lf 1548459)) (node (lf 135804116066455) (lf 8264961095818015064110) (lf 135804116066455) (lf 135804116066455)) (node (lf 1657386792662171728) (lf 7674674271766769500168) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 29139809902597) (lf 3383707) (lf 29139809902597) (lf 29139809902597)) (node (lf 581699) (lf 131953073193006) (lf 581699) (lf 581699)) (node (lf 6510338079) (lf 747682759421771784) (lf 6510338079) (lf 6510338079)) (node (lf 136905775538359) (lf 90169483231246) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 1089541) (lf 1148555360443547838) (lf 9002839861568947552294) (lf 1089541)) (node (lf 12819226791) (lf 774708756708950046) (lf 12819226791) (lf 12819226791)) (node (lf 8560262138234951729288) (lf 963865983540641820) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 6912794663) (lf 1044925283906158628) (lf 6912794663) (lf 6912794663))) (node (node (lf 1946263557) (lf 3457327) (lf 1946263557) (lf 1946263557)) (node (lf 105015777091751) (lf 1144014371850010678) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556937) (lf 1116992771199516712) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057873069) (lf 1130538760359821392) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 118209782210711) (lf 3539297) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575917) (lf 16107044892) (lf 4362575917) (lf 4362575917)) (node (lf 14564384969) (lf 7896107282434980642868) (lf 14564384969) (lf 14564384969)) (node (lf 16577896691) (lf 127552476479496) (lf 16577896691) (lf 16577896691))) (node (node (lf 56628540203047) (lf 11544059948) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490495621) (lf 117659958689846) (lf 13490495621) (lf 13490495621)) (node (lf 1585320401457348696) (lf 1130538755527983112) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9372063017957968232630) (lf 7969930266636251168782) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 7674737348549831868472) (lf 11074117765)) (node (lf 16107700398) (lf 1144021518340046878) (lf 16107700398) (lf 16107700398)) (node (lf 59928820162573) (lf 1144046255204073500) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129454227529) (lf 1130537658029604902) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3154239499) (lf 3375425) (lf 3154239499) (lf 3154239499)) (node (lf 31339772813353) (lf 1135017070347386952) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564352149) (lf 1080981565829988392) (lf 14564352149) (lf 14564352149)) (node (lf 8855504637150434525356) (lf 16846225512) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10478164998020038606860) (lf 3244397) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592311) (lf 11543085096) (lf 4362592311) (lf 4362592311)) (node (lf 104576584825608356753915930) (lf 9298167919530025418806) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13724918087124272316468) (lf 7969732107153134878732) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 31338833174537) (lf 13690830915) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430036103) (lf 123158724870216) (lf 14430036103) (lf 14430036103)) (node (lf 106994141370981130044981282) (lf 1044920335097200652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 13872496543862660726840) (lf 7305649325995941199894) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 4765048839) (lf 3375389) (lf 127556503011396) (lf 4765048839)) (node (lf 64325255864341) (lf 139646432993320) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898083468) (lf 8264961087021922041886) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905372803273) (lf 12349038648) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 149534520999944) (lf 3260743) (lf 149534520999944) (lf 149534520999944)) (node (lf 136902151184565) (lf 1144026468625399884) (lf 136902151184565) (lf 136902151184565)) (node (lf 1761367) (lf 9297969755648862617644) (lf 1761367) (lf 1761367)) (node (lf 140203907735783) (lf 78074452492296) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1835166) (lf 3277173) (lf 1835166) (lf 1835166)) (node (lf 17114325175) (lf 105564659515436) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 9372081006510169096264) (lf 1810525) (lf 1810525)) (node (lf 16443547829) (lf 127552744914956) (lf 16443547829) (lf 16443547829))) (node (node (lf 11745452171) (lf 16912769148) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745221) (lf 131956428636256) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876069) (lf 1071941932995690510) (lf 1876069) (lf 1876069)) (node (lf 1121530463204868280) (lf 91270471270436) (lf 1121530463204868280) (lf 1121530463204868280))))) (node (node (node (node (lf 1335429) (lf 1139548160517701820) (lf 118758262374436) (lf 1335429)) (node (lf 1433647) (lf 117653515821084) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 139646432772124) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 1130504671606538262) (lf 15369543845) (lf 15369543845))) (node (node (lf 13422895238) (lf 3260711) (lf 135255903092846) (lf 13422895238)) (node (lf 1499191) (lf 900818892459933748) (lf 1499191) (lf 1499191)) (node (lf 62128917192781) (lf 963865983540641832) (lf 62128917192781) (lf 62128917192781)) (node (lf 68726792478765) (lf 1130533262130511942) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 98966046916740) (lf 3391835) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564843) (lf 1144052856904466556) (lf 1564843) (lf 1564843)) (node (lf 9076770979996205891734) (lf 8265105211006091182126) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16175194349) (lf 7674728314962298044424) (lf 16175194349) (lf 16175194349))) (node (node (lf 99517413499013) (lf 3539327) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 105565196386356) (lf 1630403) (lf 1630403)) (node (lf 15101321431) (lf 882790748243132424) (lf 15101321431) (lf 15101321431)) (node (lf 136905775440087) (lf 7969741115451901263886) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 8560226090190170095654) (lf 4630585349)) (node (lf 16040583343) (lf 900806791725080606) (lf 16040583343) (lf 16040583343)) (node (lf 7181279307) (lf 1080962874132037660) (lf 7181279307) (lf 7181279307)) (node (lf 15638257831) (lf 16845668388) (lf 15638257831) (lf 15638257831))) (node (node (lf 5167751181) (lf 3359031) (lf 5167751181) (lf 5167751181)) (node (lf 100617327796375) (lf 963875884313002048) (lf 100617327796375) (lf 100617327796375)) (node (lf 1080987069898653896) (lf 1008916274136809512) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 139104396091621) (lf 1130533263338471512) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 963870386419851410) (lf 3260771) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094074909) (lf 10603528222) (lf 4094074909) (lf 4094074909)) (node (lf 136903762043081) (lf 9371846808334429126708) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577880243) (lf 5534662810227242549260) (lf 16577880243) (lf 16577880243))) (node (node (lf 100617059360903) (lf 12080930868) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 138550679928886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101321433) (lf 1130481581190922252) (lf 15101321433) (lf 15101321433)) (node (lf 2039929) (lf 114358739402766) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221798021) (lf 3260681) (lf 118759604551736) (lf 13221798021)) (node (lf 12282405043) (lf 100066497314856) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114947084) (lf 783713199668396062) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642313) (lf 1130511270958104632) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 96217938911371) (lf 3506497) (lf 96217938911371) (lf 96217938911371)) (node (lf 66524279136297) (lf 963882481382768716) (lf 66524279136297) (lf 66524279136297)) (node (lf 16443449541) (lf 1117015860944044072) (lf 16443449541) (lf 16443449541)) (node (lf 1957999) (lf 16846258284) (lf 1957999) (lf 1957999))) (node (node (lf 52228882882575) (lf 3211631) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228309039) (lf 12885426216) (lf 4228309039) (lf 4228309039)) (node (lf 2056413) (lf 9298059838636526469184) (lf 2056413) (lf 2056413)) (node (lf 16980549875) (lf 6789149493632830849036) (lf 16980549875) (lf 16980549875))) (node (node (lf 57728185999397) (lf 14362001475) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166964805) (lf 139651399532616) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876163) (lf 1130537656284774412) (lf 1876163) (lf 1876163)) (node (lf 136905775456473) (lf 7674593214670058078230) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 13355786375) (lf 3490077) (lf 8560226107782356140102) (lf 13355786375)) (node (lf 101716973740181) (lf 864785697394393132) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027382927) (lf 8265105202209998159902) (lf 14027382927) (lf 14027382927)) (node (lf 1117020816129425608) (lf 936856485035114564) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1543675923) (lf 3162443) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 1117010363385823267) (lf 136352328261814) (lf 136352328261814)) (node (lf 65426781003799) (lf 7527172396562072010796) (lf 65426781003799) (lf 65426781003799)) (node (lf 16175194287) (lf 7231862342004387381256) (lf 16175194287) (lf 16175194287))) (node (node (lf 1835200) (lf 3424633) (lf 1835200) (lf 1835200)) (node (lf 9371810785588483047582) (lf 123156845821996) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8389369933) (lf 9298239994716249522262) (lf 8389369933) (lf 8389369933)) (node (lf 66528440377431) (lf 6051207674188580175886) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 59926403964965) (lf 17046683715) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933703852041) (lf 136355548954736) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047258149) (lf 16845488142) (lf 7047258149) (lf 7047258149)) (node (lf 1007723) (lf 8560118002699601379364) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1335431) (lf 14093884496544902529118) (lf 129753378816036) (lf 1335431)) (node (lf 11142112669538808283150) (lf 131954482479132) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595131529) (lf 963864884028997660) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986815079) (lf 1130533258909286422) (lf 7986815079) (lf 7986815079))) (node (node (lf 9597722763) (lf 3162411) (lf 9597722763) (lf 9597722763)) (node (lf 65424767508503) (lf 864791194952532022) (lf 65424767508503) (lf 65424767508503)) (node (lf 7583965257) (lf 1144009971319816232) (lf 7583965257) (lf 7583965257)) (node (lf 68727060930605) (lf 13288824902) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 47830836371463) (lf 3539291) (lf 47830836371463) (lf 47830836371463)) (node (lf 1466523) (lf 11677319196) (lf 1466523) (lf 1466523)) (node (lf 53332287348809) (lf 8855446057362144362542) (lf 53332287348809) (lf 53332287348809)) (node (lf 132507057856721) (lf 7674737322161552801800) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1026919682631049378) (lf 1335324) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11953940561512800755778) (lf 123157382692916) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1827031) (lf 936833943771676680) (lf 1827031) (lf 1827031)) (node (lf 140204310421687) (lf 9076545759876487626766) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 2483200005) (lf 3260675) (lf 129753513033766) (lf 2483200005)) (node (lf 8781505959233624260750) (lf 963857187447791646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980235) (lf 1080973869248479260) (lf 13758980235) (lf 13758980235)) (node (lf 16577781959) (lf 1130512369261789222) (lf 16577781959) (lf 16577781959))) (node (node (lf 94567463469188) (lf 3211577) (lf 94567463469188) (lf 94567463469188)) (node (lf 7010591510958326464662) (lf 1144019869408149568) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12470512451469747699730) (lf 1144024264971190312) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104396091565) (lf 14496784472) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 237595) (lf 3211625) (lf 237595) (lf 237595)) (node (lf 8389107741) (lf 109961766567966) (lf 8389107741) (lf 8389107741)) (node (lf 136904298930377) (lf 9150666023434607001652) (lf 136904298930377) (lf 136904298930377)) (node (lf 68727597867123) (lf 7674512144379207122956) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 819750800901554310) (lf 12886237248) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027664485213765386246) (lf 117660629778496) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15101272273) (lf 1130504670935449612) (lf 15101272273) (lf 15101272273)) (node (lf 66528440295513) (lf 6789140490831622602772) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1543577607) (lf 3375377) (lf 134152767569976) (lf 1543577607)) (node (lf 1482805) (lf 112155286634531) (lf 1482805) (lf 1482805)) (node (lf 114912724033677) (lf 1116979577059868702) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807751488355205487820872) (lf 1044936279022436408) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 10671480967) (lf 3195205) (lf 10671480967) (lf 10671480967)) (node (lf 66524816023593) (lf 1080976068271767619) (lf 66524816023593) (lf 66524816023593)) (node (lf 16443482261) (lf 1135039055815114792) (lf 16443482261) (lf 16443482261)) (node (lf 69826572574767) (lf 16846323828) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10551960982613777399822) (lf 3375473) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341871) (lf 15033172008) (lf 8523341871) (lf 8523341871)) (node (lf 2056415) (lf 8855401035659521736776) (lf 2056415) (lf 2056415)) (node (lf 16980582645) (lf 101164465455116) (lf 16980582645) (lf 16980582645))) (node (node (lf 10920940896786378424328) (lf 15033983072) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729796874311) (lf 136353133035596) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892547) (lf 1130494775464869902) (lf 1892547) (lf 1892547)) (node (lf 136905641238713) (lf 108861718052886) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 11208417415) (lf 3440927) (lf 134153707094086) (lf 11208417415)) (node (lf 101716973625493) (lf 1135001675037114412) (lf 101716973625493) (lf 101716973625493)) (node (lf 14966907023) (lf 8855446048566051340318) (lf 14966907023) (lf 14966907023)) (node (lf 7315742763) (lf 1130531062973005892) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013707411) (lf 3457357) (lf 12013707411) (lf 12013707411)) (node (lf 499755) (lf 1144031961552699459) (lf 499755) (lf 499755)) (node (lf 103367511432038389123694614) (lf 9150548925446248644652) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16040911023) (lf 7231871349203642138632) (lf 16040911023) (lf 16040911023))) (node (node (lf 352291) (lf 3375485) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 139649520484396) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305037) (lf 2056219) (lf 15101305037) (lf 15101305037)) (node (lf 66528440148023) (lf 82472901722126) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 11068532865973856059404) (lf 10939072540) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 99135754527527676485861384) (lf 139654620758136) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852564549) (lf 1130494775867523092) (lf 7852564549) (lf 7852564549)) (node (lf 2056427) (lf 9076626836764408348708) (lf 2056427) (lf 2056427)))))))
set_option maxRecDepth 524288 in
private def p32662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17b28a5d0bf12794526474897b10a5451e1fc83df1b393836733826b1c1942d63f990b4a28b1c040728484a28717b43fe87350ad945063188672a27f05ec87b819493030d441be48479302211c4bbc9250b5d2126424897687470e341d1513d910e44ee4bd88e8a26f15642b58466a2630a74653512982f60642893c0730121201e3f988068e631ff43985121871a17d41f583a2a23f081c19447318e6215b2884c26b0bee00fc0c950f18bea0fbc33250df85c622f6449897b11793f7e3b68814819316a41ba8830818b031400980c89f473e8c2d74fd78b060ea42334fb58ff616843d3882e9f670da43fd878b105d08a61a882289f631da43ab85ec903f1fd43bd881e9f5b0cf4351880a9f5316c47d1c3811f3f24ac49688d6902f1fec1b4859b105e18e41a28581102e1a147c94f9d8b363e627cdc5770d3a42d27ccc7fb06d220c27cbc587102d3e5622087ff0b4a1be441883170d193e4e3fc8815102e1cbc30685ec8133060c02486150502068a04bc0990022025a41dc073012d20e642a800f107620e27c8c5b1104a3e2685389229eff0dcc4194e418c1619d26f8c5f703210a1e0c282868f770e5c884428785620712043c08700be0a1c0318fde89bb0dbc4164287810e03b402f806100ba016c1438fd7223e0aee0c2864303850a1e043805f00c201741439126856f1a1410a42878c86061402d81c3010e017c02e8f7e847714141e8408989a213742b6408780c2018c0439035010e0224031805d1f5908260c286370385022602d81610112021c031823101ca051c89582bb056e37c475083288113028c11d80e4810f03b4043808900c2017402d82090f7639047ca8e431f120584143813b026a0dac1158103065237c61c4816c912344a45c347bb8412018402e805b08ee37c43db87bb11223e647c88f970b7e10242a04f918f6e1efc3e587c51f3e3e447ce863f0e5e0ad43d847bb8f6e141c2878f971f3e1efc3dd8f991f3a1c9420590de9be311dc02e820900c211d47cd805b226222447cc8087011237c430e808701120006005800122413e261e38b589eeb160c2354de58ece1faa448c397081618d41e8486984ae0b02104c05b030a190c10481c2850f058489d80e484530ccc1c0420990d20adc15d82bd056244dc07680870112017411882330452378c6f28fa31f6a3ecc1948b590c4a0a1c201840f1f523ec43e0889121e23e2405b8209169d0a1e076913700ba08c46f28869056e0aec6f1822906520e24044808716b208cc7d982bd1f6a0ac47d1818501523ebc3e18b63050e10140bb8b1b10f602d45ad428780ba3ebc7d180851f6210cc3f582871f123e4c2708f74850f184c02b8209050e069245fc889117d44ee0118134a27325ec49e51378c86016c1cb913107a2128c0438b5b016a2c6a89ac185038944ce07e8138a2630f1c043808916b120ce3fd88329183256c4605125898215b27c9c26b0012000430e87cb0bee44c26f8cf9308022d624aac5830ad921a602d9124800f001c000886888e725ec4aa447188e211cc285856c9bdf37c46f7856ca26319940c9912f911224fa896c61700ae0eda472c92111c944ae0b0813300460392894c6df17ad06fe0c281bea24f11dc7bc4869821e21a4293488992fa2222892c1852201448e39787b0a213141c20483d0912318742fa80090002442433280b7128e0644422c8451121029e0a380a6845f08bc1148328a24317d433290ed0749308e05a80b71845244e4ad8912a23f3df41188fd690f715fc21d84a508cd214643d8851124616c24afc95f0e253dfe1188f7ea23b1fec0e3863d0c8220ca88dc6410389446607e8132a22f178c3b851158b061392889c16b1631444687d85b0a21f1fec2d28701106144360c28643038d442e2bf84af08cd442630e90f090d7256c435494f92ea253a879c57f08cd21a68798868a20f0d24882c7f9102d440e4be88dea203190c0e250ff929e25d44704907931e241a87ec8711249229e4c188a6a1f742c4492490d925a243287cc849121543de4728921111d43d62c3846ca1e725f4488482d8ff620b2878c00b000217d41d190ef8cca43b646f897d127d43ae3a283391011263634286cc8cf7263438746798cf2174433d50e9a13a2622873c6390f5926364c6898f12bd439608a83b309d9258e387884b9096258a866c33b2199438e853897ea1b30cdc86c50e1830e062419450df8c0e19ea86ec89312f6237286dc7f906961b2440c50c18fe6430286cc7f30af61d1440450d79096218c078489f91a221c64c1887090cb430c1be484d909a219241bc837113e079a86ac8d11167260c45950d387320e6c2b650b3a1661c4a868c1070e7a139a867c69f03fd43362bd869f1015432e12b90c6a1930ccc1988c40a18f07a41a38328a18b04fc2bd814ca18742c44684d0b86a20d3c68550c18af6202285fc97b112542f64cb88d986fa213e42788d8926320dc49885ce915f259445750bb844a257c455c98f115542e607e802ca16f130427350b58e1e202c859c9612163260c4c050af82820d4c1c0815f215b233c855c98f10f542a64ca8883925a220a853c98f131942961c090a3931a263c46750a186a2427e198813f070202cc46b814f213b213443b509b827e02cc0a785b581e20e16438898310c10e0e1c282fb070516ce2da85430b65) (ReplayFast.packedGroup 6 0x79a41fc8a103cd003e41f800e907b20f40074835906a003a420c841001d210e421800e8bc7178c36651ef80d247ba8f5c0732415474603791d0858f0e5c16345fd87ca47aa0d2c183034906462fe8190a30f1fec8c3515580de45527cbc7f91f2d44260eb9108850f01fc14347bb81021eea720c6371c8104160a281048e771ff439d41f3830e07ca415c7fb105520be3fd882e90631fec41841c3830a070a0e0c1850381068e0c181a2833f060c0cf41a183060682346c7ff0d1920563fc881490271fe440948118ff220421e8c39707a109760c4825c833b060c0ce4169828605a240cc7f91031430619f90c0876f0e541db511b80fe446a7bfc5a51efd48be31f922ea39f01fc8e740a3830e028a8fbc07b23ed3ed61b78fb481931fec064510d81064432896c3952259436e2c390daa4d701a40378f80a4d3117c1db43bd8c420e3c8d883bca49f1304288522187de493a8a5c073244106ce311817d229606ca933c075030a08c40e152658aaa1222931c077011d49868fe8518a4b31c1c32f495b8a9e0c2492c891c912f01ac0be8123112e256a1d2c0410749497e01180bea4bb054c0ba513980ea023a449c621112644e48bd525b849e431c12850cb86d6432a43bc8770612496649688caa4af01d40e2489b919a226a903c1d1240d477e02388e980e6023a449c17d071e224c47481b323be0f0a92ac43b08d549460399250a4a7012c20e9126a4a304e400a808ea49f010487890ed0749493603a8094a49707443e0862d2297452c332511b830a0af488d5249a352198a891c7d32245491e2b1851aa48b169c921c43b090507160c281c4874b0e342fa83a4a483227c1bd5231871e48c291fd1b50f5548f68e484f1121f243c47451d3871a17d48e9523b82fa06ca903c17d0c46481a051c6890145472e0be91ef043a472a0e3c07f030a0af40e352398c420f0291bc5f30f8a45ea880c185220148d6019808ca467036c016523189e60f0a48cc4fb1217153c4858979123144061589100a35718848d541c58c8207127bfc7011efd46460409190899f133c2b6447f88fe15b2917c3970102143c1e8522d8b06139a7c8c58d1f2148ae38d8674a4530de40b6494d92fa2532245c43b0ad9121e243855d0915489e2ff874ea1bf073c14e90df0c5921764bd885c92b325d44ac52258dce226c466895ca447058409a522180960242462c98f118a0c2290fc38b04a148762ed8672a4370d1c14952198b32170290bc72f0f554856120816ca38300cc8e0412581a60492909c29b23a14846023809089db061488044e989d2154c276520f8c6619ca906c5630aba14428f1c047011d237e46f897d00de478a905c045011d48260228090a3bb107c8ee490f92f6243c2935207853606ca902c5630a2108ae1158328a407085c3734277871602840b682f905ee0db413d82770651480621d8488a3ff13cc293462d82fa18b28fec8df12fa244429551fb8cfa1a9a8fcc6090ce5048e07b8122a32318d41cb840f232147de1188208a37346e447851f580c602328f9c59f0ad947068e0915484770e5c319840f047547c631386e6a3df189c1e040a38456081c05181f2a3db1e2c2f651eb80c647228f4c7330651479e2028674a23f0e2c127493392fa24cc2e7480f8d961b3c407911ea3cb18d420291dca3c723ac8aa40a1809a028410280bea3c30e341d2515982fa0184316c62d22b1071615981c4a3bf13bc14b8138a3bb182433b51db90e221f28ecc1f10651475e01b8518a3ab0e348e9c037074947460be862f0365473e31b8286a39b18dc89a51cb91e246e40d851c9871e18ac27883c2a38f08cc10451c587a6025a8e1c4c10a354706474897b10a602328dfc20f040a0ca28dec2b505ed46ee3d787b10c723e728dcc921113146be47891af0cbd459e8b388dca36f197c10b8705049d46d62f18702a367084423180c2a36346a433251af924225128d6c66523570f048d4d13b127914661c685ff07490efe1c783be8a2f145c2ad8518a34f130428a51a58e5e184c2f651a3806e02328d0c2a5232d467e31584f9078546768bd8063128a023442cc92110b10b1e31f807707a10b161628315058d466e30387dd0ced466630387df0ced44260bd9108a32f05f44ad51958092464e03b8094a323141c1e8518f802204d24adc62300d606ca44bc89710db256c436518d884e025a14ac7930f2a04da148c295061a0a428c5c1410fea16341b08823215205728c4c59f078e1442880c0832201461e2d286f31055443e1b9910e82770114047801b018504de09d801d026d13763ca84dca30b0b648c051838306013c0ce518197460b7c5cb46d588761212368c0fd022d174e36a85d30da145fe3f98577016e3eb435181ff22fb261c454c965115102962458483014a03928bdc6210cc945e60f18224834b185c0d25177813e02fa8bac72f0ee145ce3098770a2e30dac15f516f81fa04d28b6c5d122d7174c38151698c1e26328b3c97b11d20f020c8c17b007607e40c85165813e03923d9c09f01851ebe3d785dd0f65458e0c281c78c82071a45cc979117145863bf877b1771457e3d687ab057a144a8aec8eb12d725f44b5515b830e07ac0165159853a06ca8abc01f0bd9455631783c1871e0f028a9c38f00de0f0a8a8c88d12df256c4b7514f84ae0ca28a6c1850c7a)) (q (ReplayFast.packedGroup 6 0x118e2318843012e0f4c8098f4920223fbc8aa88eb01d2440c2e1900511db3d44022920b003623b480c8959842202fa476c44b0bf60e7a2e1cfef22aa44ec49e88f3113623b44ac928d253e3d2c8f58f4520020e2c2e185f50cbe1c141288211203d170e803821104a209243828717042e197c80485c323e13d2e7f79155227624f4475910301d24a347a585f50cbe126c1cf4fcd8b5605ba7a4c41d202d3d160338f45240e3f327a2c5f503a2199449f893d220648848e5807324163d52231c843012e0f4c28e84290096118c7c08f8d1f0e4a3493588e91eee13cc1e188f31136481c7c1838b1f0e13cc1e188ef12263d148094943a39213c48db4463812e210c28e842907a6404c4a18feb1fce01a431083c1227624f494f8fed01d23d1c10884630275250e04b88430a3a10a402583d320264a347a48943201a455447789130716023c0398fd109e63d1629485ab09323f4c0ba49438096025c047801b00e60f4c80980e924e63d148fe8f4d2366403c2f8870d0cbe4a6c4a14f459f9e3d148aa85f10e1a46ba939d01301d20e2c2d584a1093205d48089155227624f432f85f11e8a13cc7e9d27317b13d167a291b31fa53fe630786ca9e93019c421928d012e1474214804b07a63d247fb900d22aa23bc479886d1136023c0398fd109e6049614d812503693d2604b88430a3a10a4025808f00e6006c94683d320264a5c7f99155227624f40748f4923663fe494fc5f10e1a197a94bd28d07a607447ea829b253d488603390bf2276481c8aa8fcea3fb455427991b791de43be489852890873fbc4218f8e9f8301ac9034843812e01dc208901310863f0490580e91e9d3f0604b807707a6404c87791b723c601dc905806702fa47f47e88fc31f823d428fec6230bea47f4881893f0cbe03a425089ad1e7947f61d292a6a36f01dc8f180772416019c95786230bea03a40478f3d071600541d2813911ba440c14b90bf127e46dc0da50ef812e101c03b92972025210e4218077202643bc90592aea1df07448004fc18082026c2268fc0a00708447fc48f991f221ba4d6d1fd0749210e04b840700ee10441e990132416210c80a90031e9e188c877484380ee482c033817d2552210c4d68fd11ea2026c01e844d1f82478c7e14fc1871a03dc41a92ac935b01dc31190f1244224fc88191cb23c63cf2421d20b00ce3d2c04d91e3200a188c7e6817d1f824a8c07b8039135a210a954c0772416019c95492ab255f03a47a852ad91ba0e82955c6230bea43c491081b3127e0a5c8819133254d4aa603b9297a4164a5a953d1cb1e794a9608e8834a4930f043859248a54719942fa900aa54344ec8aa529f80ce48ec44c88f122aa404294ec57f08c94a6e489852aa53317d43e581b2a52f03a47a551679fee3d248b38ff0820b044c08252958be61f1c33251cb807a472a949c5a706da05a2948c04b0c120eda947c6f7090d4a36311862f20194a2e12b828ca51318cc3ec8676a50f012c8c9528580821462941c6330fa2485a940c4e50ac6119a93fc43b08cd459e01e91cb0c42459a4a3c07522fd210e4218946a4fb24f432f501b8c1e49527ffd01b1ffe1efc7fb527b80ee43aa93cc5a902d149de21f80a6a4eb181438a8674a4e7169c36a52718fba13aa937c497197149b6876923ea4d348fc2fa8041127e440c8f0524b8a422f3291fc5f50cc548de31d83d0a45745548dcd1b923a1484e3028670a397113489051a58fde1cbc3f65185a30a455280dc7c30f96406a8cfc55b0ac612128ced0b1123543be226803d0bea43bc890518591e6226c0d8517f8466457e31e81c2a1cb1544872512b8b321b52007c86b001d44764ac86e6a227190c1e850eb8c6a0f42872c5550909203e306880ea1bf19048af50cf87ce46727cdc7f31f35426e19d909aa19b188c9254fdf8c7248fa7d6c627239537c603090de931f0cf48bf498380f244aa4bec185223925ee19e90ce92f30e54934497580e2023a4b2c3e3246d2526318922a92770e548d24939871e467a49bc06f242524d61bc9184925b05ec6f8492b8fe63eb2490c7f91fbd205e40b8f9c903f164440f491fa2262c9248ec58321c9053609f814c82b305040ac415f8282057a406c7f3101906560bd8194832705ec0c9414f827e053a0a8c13f02a1052609f8148829704fc0a5439f871a0e7a1d0c38d07410e9e1c683a682bb05040ae415b8282056a0dac17d03690f0e1c783c2836305f40d848218fea2082413c7f5104d208e3fa882292371fcc86648db8fe643aa404c7f310110f161c783c490171fcc40548258fea20921d2c3ef0749221646d888490f3236c43c486791b6219a47bc92d11ed2406496892a919b24b44804843919a210a461c8cd1185216e466885a918f2484463484192422102478c92111e123fe4b288fe91eb259447a489d92ca2272431c96510c522d64bc88b49197260c46548a19306228247ec98311f91a0e4c7868291f3263c47c48b7931e22da21cc9750871079e4ba81e6907f25f441f44bf92f612fa464c97b119120d64bd88348d07252434145cf9276173a48bc9390b9d245649b85ce920b24d42e7454f923e153a47dc91b0a9d23e648a854e91ef24742a748cb922e153a25fc905097d10e647c8438919323dc21c48c791f610e2184c8cb0611228e46483089143231c18441e79146) (ReplayFast.packedGroup 6 0x1ec0df532383c61a8405c81fea64348bc88982c0a63f1b7c98ec3610b2a209298dc8b504e54c6622180a6a62f18440d052dd820e4b728dac5dd23694c562bb880aa62716947cc53118c22067a987c795105d4c363fa87f31add4c2e44188b0a6130c1c13953078dbe2082982c8ab04494ae62c692b8a607078c0ff492b8aee24aa980c6f509b94bfe3b08814a5fb06dc8b846bb9082245a357c6bb0d5e17b2972c59125c94bee1aa8822a59f19ec3878549259e2582974c5810696166c1b79105105e20c435992e8a5ab0d2c96a52f985b20df297bc6df10494bd612b828ea5e7157423552f18b2a4aea977d0c310154bb6273856308d523362c088149173233422947cf8cb21f3a43fc8b910fd4b562c092d4a5d718f40e052e98c723e4a973d0a710494b963bd8822a5c7196438952e18982144a96fc3cd0bd94b7639e828ea5b706a415452d9820e0a4296bc6df0cf54b5635f9104a5a7262448085aca5a31df4155467b8cf62092967c8fd08ad228e12a81a9114622bc11052cd8a4216ca965c36110464b26854815ea58f1a3c22b52c5a14e208a961c4c109c54b062a48456a1c7438c40452bf899a15b295ec78710454aee1ad92b98efa208a95bc25511894ad622a88ff10e924364868994919b23344c452b38c2a067a4c3c98711fe115a0cec05303394ac6305819ea29301841f2862f011a45241e152af8a56244c02088e323c14ab630592ab8092068293dc41324f522fe8d7826d117d4aa602191af21ee146285cc07921714a9e31781b081ff03fc12e413d82c204f211ec07b04794a8e38c8674a543013c0d051e78c12479a94dc38b0b7e05d28f5c05323d54a5e3018f508e670ca4399825ca51b014c30a8289034549ce0f98328a4db0dbc417526b8462092a281c2810345140628185010ad9492602686d104be21148f05231871605da7a6c21d1e9948862008978a40f187492451ff8c12105c4bcc05112f147f622b91f391fe23ea8f8c609201911fe23e847ea3d7182c8e3c27f034546be13691aea36f132c2b651b38c060e8a8d7c60103250f061ed83c0a35b1c9420b8674a2cf10f434651238c6a19d280cc257058522fe45f82e2a02b4a84429500f8fc6108433c500d880a0eda804c29b16a9401627785bf0a81400e1d190ed0cc53ffe035829b24753ff61ec806d1ea53fee30a81a29fef182c0d04ff3898247ca7f8c58324a92116473884503253fb602488e885cf22fc1734feb8c0644a487b91e09fd3185c0d14fe78846025a7e9c4251fa31c9433a4fcb8c2e06827e2c20b03413f0e7a484f3121d3efe024819c9f1710449084f8780e23d3a7c2c07101213e060fa82509ea3010c8f04f4f8092023a7a6c62303a606c2237c06103a648d2234c4690aaa11ba11ec23d22bd3d2e93691ca89ab0db416144cf89aa133a092c1251f1d3d260369230855f19041574f3d8ea617b2157c2bd2245049609282af012e104c03a91c7090d3ce645488a29c6316bc4658924855f0abc1dc812500ea45fc24349ad84ae0a2a476c64103850abe04b82af08220494809807524163d32231c55b0ac61222157c12500ea025c231838b011e012c214910109da0abc7a3816c88c7049403a901311da03a479e812500ea478c8bf809720263ce420386430386085c4d687cb0f8a3fec7f88fbf1c6218743858463074923b60928075202603a44768f3da4163d3a476c12500ea45fc243901301d2049403a88ed135b482c7a848ed824a404c07480971e9217d403a91e307a6404c9058f4b1e7a187438589ad11da197a7bbc5610ad612127a9c6210bea46b27a5c07522fe482c7a94f49812e101c8054f478b4e05a2718c7b71ffe485c7fe48ed893217d4421c843127d194e5fb852117cd0efe31886050e2a19ca092cf8f024a0efc04b841f0826109c3db848721ca467c38d914104ef181c2714125877e3d2c7f79013012e0f4c8aa88eb2206049413b9015083a401407488ec84ef0f4c809915511e6226c31780690f6e09dc1c582f7052e48ac0da8653042e09247a48f470422402c718844b203d38c64758843a2060e7a13bc3d304ee4554479889b11d6440c0348fd5240e3fd420e91671fe217d41cf84450896400c09d4277a3d63d1a092c09707a6404c8aa88f3113623bc436862f00d20ee43db851d0852012c47488431c6238bc7e884f3024a3fdc1c582f7052e03a40918f5104ee3f0a421c0690f6e1f14421838b05ee0be414b8fd509e6048c7e2828320453d360748f4c9e97404c808807724163d1e0748f549e7340343e58ff290871f2c80046e988964482231c81b11ba11cc37443bf812e0f4c8098463084e104c20f83bf1f023e2c7c38f8524d618bc4218f7709e60f0c477891307a614a45f484a10cde2f9a421d1eb11d23ce4017844d11be0e821dfc09708c6104c21383d32026210c7f38fe900d23d1c7e584f3077e23bc4898fec9e8f47ac0748f469087025c231841f084e404c4218fd301d23d3c022920b0036404c0748f4b1e9d3f4e809809707a6455447789131fd63f4c7f650078e3645027f6c09707a63fb27e9d1eb11d2011c0748fd31e793fb68ff8fd49fd7025c20f900a9fa723bc48988eb22060104295849907413f3e30386330fa219ca7a5c0bf018208442c18f4588761192421c09708c6104c808446388c63e3a2e1c36f0651))) (q (q (ReplayFast.packedGroup 6 0x4a442c184c1091540363048405201a020c875938b8b0610ec7f953738c661f5c33b529983a24a62935c0732265487630f87b90cc9481e1388192a30b01bc903515789461b5289bc29b036544463af88149c5f180c71748458c06010c4224fad80e212126f7c06f1bdd38be0218e2e9d2701bc7d648458a3209c44224e5f8086180c8944a55828a051c5298a550059391e01091569c5f0e8c87b91289bdf18bc8c24dd58bea0e8a6e7c4012715364e200894892b34444405494988ba44b2109c04f0425118676a8d931c5e11849dd84610e4218140ab820d00a6067c4a48dcf12b219cc177825092b31c8430283110ab2176c40a86cc92931814106819f02ae378402787211292176c36686cf0ec244dc251867892931814106819f02ae37840278721272e19cc3b085d3094644da230c56b0ac24eac9c88e471c7225647238949081e4e44230856b275615642b085671bde37547174e478c6e45fc119802100fe4e4c0e04dd581ce37524acc5610dae4e449d5856b12b238e6205848892b34eac2b585610dae1232230c21112b203140288461085538be4a48db09bd3014c0ab4de180ae055a6e7c94906220c7c6c6828f041a4ac26c9cd931da936f602984e89b4b25bc3a74d93a75a25246de8d931c5e397a6c9cd93273e36926dec9491b1e055c106804f1bd21c8c9358db11bc236f40738dce9b7b076c0738dbc9bd3363c008917f1d25103e4a4856b0622156418f9373275a103c3088157041a014c0278057033e119c1478e391b1e4e846f44e398e424e6c3ee921c9b1f391c6d28d8f03a2364a6f4c56b26e6103c0ab80110ac24ed26f0cde903b63782207d3ad26e625242b585611b1a4e8471c8d93273e103c6d24e39a6e625249d68d8d274215ac2b08e39081e397a71cd37312924eb46c693a10ad61584717840fa722103c2424d8d9c7236346c781c91b2525660a38958a77738d40e58e529d2715842b593a10911391e7238e929c7338e40ea81cf1c5138e671c81cb1c55397e72f81d91c5538be0ed8e2e9d27397c0e98e389cfb3a4c1ed8e7c9c8f076c0e78e46a73f075c0ed8d8c9c5f36940ea8e2ea7231c8431b93968427184410981a092934eb44a48047277a15842ac8143012e05bc21284270b8125269cf918d1291477631991dc92934eec9c886050ad61584049807100ee252424653bb8ab2159c20f84e4a72315642b3804b09ca0114390804b0ad615649b9842708ce4e429cfd3ad277e01249cf93bb1cbe38bc0e48e46a7774eec0eb81d11c514eee71581cd1c714e7e025894727764dcc9cf53bfa75a4ef69df8e5f277a38bc0e491391c8d4efe9d693bd277e075c0e691391c714efe71581d1227238a2907c7d9241d4ef60248156a7371c8430286cea2471c84302912292b701c49cd4157841a4c5a0aac15502ae256a9ddc5670ab2139291ec7c32479140e30a850294e728140598a72a01f1c9480753b98c6a4dde3049376a76f05140a38185010600b29dad17f09114ece2b58561028e050c072823909054ec62b58559028e031405f805108c94ebe0658484a75b0e2c9ce53ab828e050c03d823101c94e86118807b22fe4e829d4c04709c94e9e28181a304fe139a9d2c59502bd4e8e2f881d30cc54e862b585610576120a9cfc56b0ac2025c711c4110905378e2bd833f101536d609087871c45367e856837e9b0b1f842a042bb81060aea6c0cd851b02039c0748d9e9b0336040758dc69b0b36146da80ed1bc54e760a1816ca73701dc242400f801e043a6cbcd971b494e660a1816ea7271a1431e8319063e18149c983bf229a1e3c16153978c0a19d29c1c7930a21183e307804b08324e0a9cac39709054e4e0c29392a597165496553938c0a0c7c2b38685077e17b43ef87d90e754e4630283110ab219d433c85db0fba20543655117a22e1b329bdc14702860392739c3110ab24dea6cdc4751b2e0fcc1f38e729b2f366c1ec8d969cef4e441f983f91ced4e466cf83eb1b2d39ce23a8e728da30154368538f80c60f0a9c6c68522994e2e3079382a713187c3df8664a70f076c86753858c1e10549c1c45d076d4e06031937f83aa02329bec1cf01194dee9b78814a6f3176c369514989e245229bbc41b0fc619da9bad13f07454dce0a193718b7e05ba9b7c6070fba19c29b6c5050585489691281b0a6d70d4c1bf4dc1a6d6113c2258dc0a6d7371c2288e76924316141a48920a6d302e40a753678d5a1ae42f6536587360e5c28953638b461e6c0978514a51f12ac1e380e3251d1a2e3ff868b0ad94d8608a876709d14d7e094812d00594d762c687f5027e15d4465535b898214bc2725359872a0e6423247598eb21dac2f653578b1a4ae47c485aea6ab1af423653538aea4d1295cc35b25714d462ba934521fa16ba9a7c575268a43f42d8534d8b6603c4433c867125d4d2e04580f48403158c2ae851483fb080417f81fca693429c8558361263a057c36b80cb0919491e2cf924709194d1e2539200a68b0cec059814ea0d310ec2364f29a0d23ca41ed9076a6870f541f68f0ca6830fb41f58f2ea0df41ac78e83f920dd4cfe1979302a67b191c3f5533b8f26168441753398f26461a99bc07d07a14cd635e8464a6671bd41b9883086fb0df4998d0a310454cbe2c09104a65b19040e0532b8ae6236a994c1e3131d4c9e1a29104a64b) (ReplayFast.packedGroup 6 0xca27accfc716be276c4ef81a902860d1c7ac8e552962065c1018f4701b209641944f59835205847d08f092962039c1058f58a55f10d422b4fc796be2ec404b83d3035252cc3db945d008e01cc474825923c604e40cb804b0a6e3f1c7f790332076180c957545d835252cca2e90311fb23e8414f8071208a023c8f18197295952ce81882d717e1011e1a38073008e023aa58d0311e1207547f754afa13a4efaa56d0311fde0a440eb87d1207952ae1a39139008f065c02354a9837e4c9403f8f46a94f208c96e8990a94b095c3ca82c0a9471b5c41854a1a92e2f02a4fc07f22fd52762b08328a93701cc0388168a93301d489a524980864922854c6df267a42a498e549786f205daa4ac79527894fde9fb898aa927164497b50c786e2431aa48c79b025e0b0aa47c0711e8d52169759484a91b15dc227880aa4fb24c493e548b80fe491aa44c011037d521e996910d037e01fc28b5485a21a4c9424354839df6073479753e784ae507486587fd27cd520686290c12857041ca1552ed8b064bb2023c047051534866908d4ea8ff0ccc40454698dae51a2983c77d260d086e10d8820a7cf095c865836b0ffe4f9aa3ec6390f6951ee0738f12a8f34cfc19788a728c551de24a934aa8eb0f1c2155443a88647b2a2bd457193151ce8698f92838f0dd42d492eb038e502aa38c0b50b6951663799458a8df16949a3546d8d7a3e5aa35c33123d9348666c81a91a4151a60659346822332640698c5c821b0f1c24340038222000c0865467a1520572a30c5a70dee5182a32c5530ac611b2a31c8d1070151860719346a8bf154497954398e0250e2a2ec0cb1e8d516e3ff81ed065150761a381990eca0a3299ec59528390a8615082209a3f1dcc99e497d92fa347aa2cc5a51061435e86b8880a88f511c67840d981be0362a2bcc5d289e3332a2ac2531189086e183821b0551514e1ae815ea46703849195451828a096486340dd8af60cfca26814c81af037406b4fe1a0723f8414d9054a89f034c1ae93fea89b43a4860544ba67e51264548874a88f4fbc61d50ffa1fe1a9a982c1e3260a4fbaa22c8ab10dd510e44f8380a81b160ca0650ada15a0e02a20c98f17b531fe856815e92fb034c63f40d981b200b20e3c1c712fa01ec184543f81524efaa1ec31d061e0a3206bc0d7005950ee146828f00a60682a1cc373281650de0f480e327a2446c11f4039a18600e2a1ac4410d1950ce3b287e6a8630d1c86390e104b617b2a17c58307524fc42715305a60a21ba9d5c33d0af64eac9f7542d90e24fbaa15c73d052550263d29408a853443c12454278ac6120a21fc43d087e07ca9d8c5590ad64ec42355425809e3fdaa11c07b2269508644f8382a83f096c194541d81a6057aa0dc32921c207b42f6539587324e52a0cd0d322b5505e047842ca82b24f489d91eea827008c09c54118e6a17b2a07c075037d50361d48464a81716a41ba8832a8131e7c2f654078986138a9dbc6a3276d501605b80f0a80707b48b35401894611a29f5c53d27d54ffe2c9815ea7fb21c48f653fb89463f5a9fcc4a324a9263e199892b131e262c18293f7909e0e029fac36d06513f160278fc4a7e704842c9815ca7e3158c23253158d3a4c529f7c57b26894fb61d58618a7d70ea427453e9923615ec8749344a7cf17b43c781b905811e3e3c787990bd94ede05b81fea7471bb437885ec89ab095c26a53818b3e122296bc35f25ad3e463fa8f90a30b0f7c8c2537d8c464e8a9aac06126f939de1f293809b37366c73b4f4b87d63d2a94cc3ef25313d4e1ec8f52a5ef0d7c97b501b8876406a92cc61d24b140369db900ca43b17cc90e52078c02481a1e0c0630781492e2c3935488df0fec23751ad8c1246b2911c07924453d360308f4c9fd7010c7f547f78a4a492a341c7f70d0512fe1c984be906f05fc41b41e782fe079a41fc17f107d10e61c88438918f0e4446348c9872223229f2c33b26d14f762ca93dca57b0d6c95e53d98b324f629e5c59927954f0e1a493c2a77f0cfc9df53bd8b4a4ef29ddc57f27754e4603b9390a367010c8d952a780de4a9a8f3c63523cd4f8e1f891d6855f1424157493980da24e29e8c5a727a14ede1cb93b69f97015c7e5532f868a4cba948c41f2521444e0419112834b015c0d253e186c242ac853859527ba05743b981190a294c2698481faa6d315e49b453df8af20dfc44f9368a7bb0d8441152dd867e15ec43890b1029a4b7486052bd8b224af29edc78f0f324d9a936c59b24d94f6621d84a509114f5e2bf84b30b814f56197837aa7a7165485590a702ba0a7c41151ed8af247b29e8c37101c605a29e7c58d0b5d406e80d84669b9b162c2ba85ae8deb1bd40644dcb9b9a372c2b653cd825e4a4a9e5c57f094a1702150d0a7104a20842a682a1118900e61698382801f026c01c800ea79316bc9e3cf8910454f162d48375105d4f0e3b08812a7831bcc06453bf8af6053a9dec6fd0f2220aa9ddc43b094a11aa9dac49b01e14eb60a793ab90f2262c40553a1895a170247dc8fb09114e7e3648f96a7371be42f6539790a2057a93cc4a724a947b605a814e91f7459403e84828dcb1e448f6430986ea49e214cc34f03c60dec1848299043d0c0e33e86e486030c0c18088faa72700d42fb90cea72310349045297a2064a5a92cc5f124b1104e93d859f0826)) (q (ReplayFast.packedGroup 6 0x50c99281bf00fe05a400e855f0e65546e0d4951b173d54763b185ecaa370b3c818551986ce05ba406c57b067e20349df4ffb809e3feaa8bc025002e03023a8c39b072a138a3a6c04f009a0a2a2e2c7510b8a1d32a8ac5f703253ebe24683c7096d3d9619781fe9e4f3ebc7b280e71e4d544e14780530519011e4908046aa23009c00c80beaa1f16541b0815ca7a70d849e9550d808a49329d2c3612749542e2c1846d0ac613aaa84d4f300920a2aa83c89f27a953a6065948fa91e08faa57c6f7268d51060e88f08808f011c5f947018b52038c9e8843b0e023dfc0d7c4891902128c9174047a9d205d40238251035e5184a57944117814b6639e92d8a9d32fcc0d7824529d154165f78b7727d22cb2a81c60b0c0e0a42a80c65b093e1c4aa7fc52f098253f61d49114a5fb04ac97e54fb8c1a1b320cdc19b052153e60f79318a9ef11047f954f58b4220ca964d31d06c2165496454f38516534c0d054f18c221b32a77c787104d47663ff91d8a9db1bec37f85eca9d353a4a5754eb86424e2aa74cb2d27d22fbaa73c4c10a5e160c1d484e2a9cb176c36654e38256049c01642a386b616549ee82a302b9507e3fe941ea9b73234a6d8cd8a9c30d2497f51258b064492a6fd20b008a006c05f54dd90e24d120d7d231035d536ea268c10a9b3428ca6bc32f070153562519112a5bf1224243844125bd52461b69490a543534c950828aa61f0dbc98754d38516185414754d18b4a1bcc21d84a711f5533e1b682c0a957020409c46ed8876129c24486ed295553363479278a7eb095c9fa54c5851a1844a1d443f887e0ca2a5ac77d01a64b2a967c579016a4b3a0d7c921035d5156a2481fe834f069c16042a186be22ac15041af835e2cb27f8c68f1aa3129c7f846bb86aa0e020d7c17717e62e346a88341296a52bc05981e328aa095ca6241ad835e06b435d54cb80f204ca6a8cd5117e5531619d828d051e062c08394c49aa32e341a094b5067e52bc05981e327de21d445481fb03160a3418a82571aa1086e1ab90a7116e086c46254c983c607eaa2ac1e301660cec09f87f327de21bc43a88a903f625ec0c58d4d051a0d5ca2a54c78a6242daa62cf050291354609f87f3067e52bc05981e327de21bc43a88a903f6062c1468253118a51646a854c3a4aa1194028c05122ed530633787ee89bb1b5c26e5165a2ca00448bb54bfa1864302a5ac76d296952f61af86df044952ee2c18464a973195c38954b5a96a2cb2a5bc5a7268d52d6a57873d289a2fcaa59c63f0f5952be0238b769aa30d5c1af8d50a9470d7485588ab02be08942c494a2907320e4046544da89a4fba782d44903f5203643c880c870b02cc1c24efd86d25162626cd0301663132779cefd1de6075c78254ad827e21daa55c4a709121bc42f693670c261192a53c5650aae1392a52c875115207f2a50c8750166078c45481faa93b455482854978b52434a63bc63118ed4b3e24d835f0dbe4b3a3acc6f90eb1523e276848ca83305940958127283125064a7894083774c6437f802d037608faa39c7f9278a03242d4863928e54c1e1ab9306a90723a4a47808ea9030aac08c93d0808f2484023547b8c7a1c0aa33c5a5106220bc37c94088eb31bf43ac476b868e1dac3628812a8af02d40a54e399c721232a1ec33f23d94eb619f90c4a48f0f242434047808e5282846c6af286a17b2023c387008e52827ddc0e3047d258e3478962808f09040234f1f87b23c7a777c257057d3bb619f94809dd702a4a574ee9867e15ec9d6480d9316203266dc0d91e8d33362a885550919320621d848c98ef18cc4194c6b878e31762cf84829607520c7844047808e525c1c58bc092fb3ba477581d71dd91e9632c8f2f20b2075480e4047808e05ba104ce711d9e04460ed8db2808f011c4be87a5008e08240888b8c8413050c12b8347058619040e1807b02d2157c2d18329040650f439787670f5504463d28257008e52845f981112956091c095820922fe2c0c5fa86df17dd2c0e846905d03b63cca456c64100f6070a088c257034e091c1a38c9919aa22b40888c5d06ba276c66d87fb1f6a515c44088af044e087c36b81e1293a3e62456c24719aa069c1a38c11115a336c4bed3c50192446c11e8308915b095c1af86df25ba264445692f7044e164406593cd19991e9602382bb2942091c0e092eb265a503c0df93250c6e01fc7dd87a5105a25f49238c6a92fb3bbc581897d01a6320492386df18ee1e1c84b47a5905a1e927ddd4a9008d3bbe7778fbb03b63e9a023c04702dd5176a3d8f5ea73706a48184d2380e2348c0474fdf8ce64504319882c9eb318cc3d64d23802603921c2d3bf070a03ba68bc5a5277a4e6c4184c6b9a1e345c6918c6b18df164c1b092bd0242519a581cd4d18de35444edc35d21511e9664c8cd51956317466d83572151011ea50824717e6050c7ac825705820afc097804702c205944ed8b5f0f4a2c0c5c647a5868e095ca2d82c10ff61e943cf90e10652080c145828d28ba3f7c5f7545d8bda137c8694fdf8c0e2fc432c8fc7a0b22bce57994b096073f7c58190311f4e087482e4b03868e2a441948203051a52c49418af383a2073c7974a919b66073c72a4a1986be4b924edc25705821dcc1a3945b294a50744ed878f15222c0c5798a1906be1644a534f59971a3d645d84fa184f2) (q (ReplayFast.packedGroup 6 0xe0a9fbc33327ee51fa96dc35725b554ae5bd852116e954a62b1848c8fef1fdc5f4851f17a5549e48085b2aa4b127424c8bcaaa3b162c27d54138036504a10cc35d028208623aac7552a39124e24994b8aa4712242b684c329d954869f2889f29ad42f61aa90bd25c93e562c285a51f2a20448828fb106161bf44184d0f8b0a343aa52c0b90d4252949f24d0381721a8468154438286510c0b44d398ab234e4230516b8b0a3ec440a42a7a28218c48b54219a15622dc462815904320a9a13ac73d04e9547e054846caa0b0ccc857545d8c2a1dc266cc6dd19b217b2a21c2b9065150460738f6aa5670dd4a4a933b02713f7e1f3922a85730ae4a824fa5a8ba3e9a01cc60b1fbd008e0bb838b00710076011801d01c93e0e86994110ad900e601c816e99b3391c01380e492fb25f40ed8cd88f3f3e0c7d281d912f900e60bb803925661e7c2c29442aa37169423a8f988ebb1b143ae881285570d6416782550555541608193f98e6e0972651c359055509862c284e283f704fc13081fb02a100e65fa803902ed0efe2c193f880734acc01c8bef06865414120838b008e2d7c65183bf20b219645f843bf971a1b7c82e83bf2282181c409531b86b64c6a99ec35f267954161a190f4a9df168c8d354eb84d22282959c87329d609445bb8b5f008e063401c834525660e2c6519000a9d70944a6a8038a5674acc988881280732d7c1c58038a9b71e6c09a54d5868a43d2a61c59f27c152b609793d0a943084412654918f1a131c28851438c7e450aa39c1e3066a228213ac10704e93ebe2cf8faf270126364c686851fe1069e43e8881114222bc12981a7043d4e7e1a5939e8ea70d2c3a98814a18b0d2c1944c8d991a4312a23c6110d95476e8ed944e8dbb009400f80e48c931b743248710a56f0dd43fd814321c24adc8824f8d8f263e32a21c34306d21fec0a190e1264e4ade359947298430d5c95b4739867e3082264c739099209729f9c2cd187509ce12a8272a4cb1544932539ba22e20929b4c32d1e794c6e2c894eea6130cc4a214cf1a18a43040838cf0a22f0cfc88b524b92821a9a88bc991132e236639988d8a22311ec7a350f58b0a444286ac1430ff2169c2c3843b0ada434c86d86c9098a134487a80bd0176538c66d4ff18ba21c0a7f4c62324753e3629891a68437086c4bf4f3d86aa3ce616d837e9ab30a949ee4d4f8d7a20426a6c8cf214e4b9269ed0ab214e4e9498e80cb1a7935061ca83992a22492a640c43b04663204a6a84889a7b1b5c11f4d3b8d1e1cf440c4d398d1e4c9a695c5871f2e205435886c31e79349e31a85ec9a43161c35e843b2985343e3af881084c7032c9e641fb84d6098c79c81fa84c30cd41304d03a60651249b44cf584ca07ea678c73d298d1cce19f873299db02a47f8430784720932130c86f10ea2314454830704c207ea61ac60d222d1e7e5af803997e600e41229505048200e2113c60b034500e661a816f17e62cb401c804719da52549e28ca30f3e2e7c5f7822717e133b601c8b8d008e340c5cf8cf117de2fc43a2865920be33b482c4cf1867e15ec01c8b8d02862fbc67a943d218a4efc5ed80a917ea160c73885a7087633c42b68be529262644858880b1a1e1a3c265846c99eb00e45c68cf517dd340e0238ca31a0621ca678c14319e1089e3a2865920be52a482c4223844e0c141114d0f88760ce440588090d1e1cf413893f908da1fa43f790010c2e1e6433a4cf599ea2fd2681c33902862fd45f78cf5287a43145ed826f218225fc853949319e22f9267ac339028621bc43c90a71316524c98a8be517b633c6a75949099db181c33985dd0ee130d65f98247165a0cfc61a4cd983aa3e32655c8791316436261ac873186a2e34a508b7699472e7c16e8bf0807305dc1c48038993343148008c8d84e243023b1c7630fdd313638d80c898770d3c1bf4c35a7de2dda610d43d21d24c52608c35927e522d63a2944c80732d7c0bb8039008e090445a8d3b1a9e340c62682cf031a3d7c8c19000916b00e412082452a0921fe02b8fe880732fcc01c8bb08e6721c485890c504de430201cc0392a361ccc4398745171a06a4818932d038218dc3f38bf0855704842c982ab10fe0572439c047173d1cce01c951b20bd00e639e8d3d29b61ccc69e873d008e00e46938cf11a9e511c61d8339031a02cc43a8873101a22a445a869f261235341228d408073011c69e92b30e661cf464681731a8200e469d8d031ab209540c68335069e0dec86a82728073011c6a0873d1822308419c8255186a33d401c90c09823011c69586f51821323639e824518220b3c64c8c8d1a05326639e824518220ce41678255184230d45bb4c21984232360c69000986b063498d93ee9823011c69d8c351a7233b4059869f10191cce69e8c110e6605da608c0471946323464c8cd91956304412a81e3067a4fbc1ab87f329591cce69e83872a361cf4023816f2a3e1ccc6908339273633c46879447187652860c694a09a43340c6268d21031a3d5c8c18fe4a7374e6c5c64733838206fc39985db003607caa8fc0471a7630d4a268ceca6374c6c439551b808e2ec41678b9ea953181c3b84d3da95205da695cd3d1a560d546958c352a330ccca5fd4bf06f53506a8c8d2705b23502a8cc2cf05a634aaa54c2412a3205bc5af8047171a2ec4a54951a8e67) (ReplayFast.packedGroup 6 0x25c43eb87d90cda182482b904d06fa4d84780437d8cda19ac0a88d550fae18244b893610fa21f6430586050cda19ac68788c320ae41341998291020e3c0461f837d1876227c9d6437d86fa35143cd8d5e9e030f5c1f8905123263c4a1bec37d17f61e545d9437d8ee60d542c8837c92e319ac4b88ba09df321c49d649718cda19ac5e8866b02a225c45e14ef7a09a09b480549718fae1f443ec866d0c1225c416c905709d241341eb83f120a23c4c03b9210992f18243059017201640441f8927b1df525c63358b60918719ac5fc41518c0a19ac3e8957b192e05445fc42e18afa138a0a8c7d70fa219b43028151192e3be404582e1012e3cb2170c66d0fa21f64305860502a2325c04b8ef901163bec78987d70cda18cc3e887d90c1618143048151192e025c2ea8ef90116127c77b83790f6e0724170879b2962446ca11948709da558c119952885c3072404587b51e0e0a5c13685c512e2230c1704ef78f2a025c8878ef7265a3c8c8094eff83923c0a77bd51b221e3bdc9968eff03923c2c1eb8f0c9dff3c041eb8efe9df355ec5ea4ef79dee0f5c77c4c97992e0544304866b0c1619b43ec87d10fae3354ac7557faafe3c72ac7d58f05cd3c8e78181c91e1d3c6e78d8efb03923c4a78dd4b11e3a444c1eb8f249e0f3c6c78383d722263c8aac7c4e9020e1dccac78bd117ce147c011816b165e2d1c2bd833f029a21bc85590a718222ecc3ca93dd17f556460458bd0ab1f1304271857d0b06008c25b906917a256360458f2aab17158c2aa84e2ab13156c2e05069893a12646ad4cd58cda025a666cc2317b9325e3ec860b0c0a05446668cd51e6241a464b903eaafb010c87b9588999b1f5c3ec866b20d2191c3e885ef0cda182c302860902a255f46665589832a07241369042a06b404481a81c920a1561e1ad93c78b1a4f1aac1c58309c555f622280972afa560c34f808b1e3a3bec7898f352b0b010c136913eab071a7c5b8557d848255f49e58023170e10ecac1858308d9560e250857301522c9c19f814f10ea21c442589250e2216c436b86df0b123e645eb557fa01607548265069999a0544304860b0cda1f64834869d0d3e2dccabf957d848255f2abfc69d179555f604b808b1e3a3bec78983d703923c9415d8f08a587404c8359093008644fe89f83a6a127404c842826d20a941a60a886050c1619b43ec9068a07f416c80f81c9207d41a6ac18cd5a03e075482d4ccfa2261e6c2764ccd82a2182c33687d90fae025c173d05705ce405a64bc63300ea44d43cd927b0c12181433691f7128e5434666906885cf075479641518c121814335860b0fb21f443eb957f21264f2c32387d70fa21f64336860b0cd61814304957f212617bc667957d0f6e0de4173869f004633542b98241258602a42c184e909c6041c2ad8563098252ec2478c970a3e162c60685b1067e43f40a84c97981e325c19f815110ea212c38886d70dbe3e6466952c38b0641a266acc890a3e160c9618c8a999f1f5c3e887d90cda182c33586050c1255fc84985ef19723354667957da0da111480b908b20ae010c8d790f7a1ee0e9a667c51f2afa333a849cb6116b61a741bc87b705cf424c82d901f20e209b402182e7235d560e04b8f30ab0345442e2557f8fa21814abd8b64aafb160c9615011a0220f5c805557b868a204a85bc57d0a5a42daabcc57b0b5a43ec86052fb8b1a0ccc1aa85b11246249449790a72162213c97d880906fe1dcc39e82cb0fd555de199869f25de535a7cac43b0b52050c3fc8f9501924f1436186b10dfa3e0aabac34528d91da63618769103155ce1b092e49e730cb479c55598b1614842d7554f866e05324bed559090d22b6456954e8f3f25f43cf54f986be4f22a2bc57928ad50de1b89436a72707649c94e77806a39da3aec34b0eb9481e01f920681b7036ca7c48b1806a404a14cc8b10531224e037889282ab05040aa48a386ae228a9a4c595269125662b98958a6430204990524186624902aa9c58d2aa616baab8c5072ac155be19d814eaadb16342c78c62a48349040a7556b8abe1212ab4c4d7051d25de2c78976a1d343a4495516f80fe45baab3d113090d514e06994529a133424a1e8c28aacb157c2b48488aac7167c28955298ab654a2ab0c08107a1557e00d8011017d557632185ecaab72ffc2928bd6aab34e041e85557a2361442a0ad41524b118663b281990c3142362f681ed211955562b1855509cd4f1e9e385b0aaa74b9c49155518b1a4beaaa7d11b25264cb218ac31506160a32aa6d2eb03860db40958f46a40b4814246554b8b1a0d547d4554986aa3e42aa3c55f0ad2120a8bbc74d22ed551600a8259022653ca082c4c502094fd60a193f48bd30e6c2f485df0f5a1442aa1cce50a4a32faaa0c3330d75509ea13851aaa7f181c305828caa7b0d549fb53df86764f7a9e4c58d279154ee2c38464aa730cec19f8b7caa6f0edc00b85ec820b096408252ab8c224aaa9bcc5d126f154d61a98380988b15cc2ba85711889344668891ed18550a267e584e50512138a95fc01300220392269c4d3257d506e1a3941a9f8f21c49f24dc19b823b5263fc35318fd3bd60248f848b871fec12b85c29de72d545b182d516ad2bce7e38af31dea07340ec8ef29deb3bd40e98fe4aa672d642928b62aa630c741878292aa5f16ac0bb552da186))))) (q (q (q (ReplayFast.packedGroup 6 0x72c80091ad1f96415410580ed1ebd0406031923523a23f2414b911880071f6482687d720ae1f4482f81ab1e264f8c473885b006e04040aa905500063f6c02f808d01d603b47d38f5f23ee40c40e59001001b082ca1240038fb2055482a904d0fae415c3e8905f03563c4c9f188dd2276040404d86330ee61edc08c8151085619bc1dc8397223640c4001905d090203ac7d3400380c24154826905720be4f8c471896f122621ac46e90bf006e17fc7378e6d1cd61b5c31482672002060c113825f0e9e1724394872d0bda000c7e48de900a60a1413c943503420c5ca2d40038a4e000c087852b0aea00342c584991192242c27f42279b7a089a0a8d22f02a241420aac09b0c661c9433a87d9209a1f5c82b87d120be06ac78993e311c6244c08087b7081641442938f1327c6237489d815484cf072c7f581b103ea085c12541ab82021f443ec87d720ae413482f809b0c661edc0d5820f9fa641520d5c5ff041e13bc93d905109e63f6c88d903104ce06ac4754267a4f65272107c5270bfe24440d5d103073e1464225844d0086416c7af82132001063e317915282ab13cc7ed8151a236455481841018fb241343eb9057013618cc1e983e91fa2415207cd06b07ae41e204dccd5007718243eb809b20da1f5c04d8f2d0fae1f64336809d0136415c01d860b0fa200dc1ed87b7202e422c45f829712e1026e01d809d06fa1824302860b0cda17bc3ec87d10f6e026c07c81011e6a3bec789804304da56048d741018fa21f642f7866d0c1618241be809d0076181404d8f1d01f30f941f8900b20ea41343db803504da064c45f8887111a0a5c85f896f0e96171c833922f09da40cc7ff8fdc81ab45440c9409b81363cc41f8907081371edc04d83e507e241348339075201648bc01a8fdd117e0a5c14d84ed2065026e34f869d1df63c7472f804321ed00ee04e86090c1619b43ec86330fae026c01d957f05ce0fc41eb8f1b1df61e6c0e494b11e4a020c89a403b8fae1f443028609020200ec836809b06fa182c2f7901721164224021826d0d3a1a7c89f403b813604041be86090c1619b42f787d90fa218cc06a869f01f241d48058ef7039240cc8fb950d128e446ca4c8fab1ec241cc7ee879b00ca00ec93d819520ce221c279862722760f1207cc10106fa035434f869d01360274304860b0cda17bc3ec87d10c661f5c1f483d7258603e43cd9499206a55f47f7922f272211dc23a8f551f1e3f540359021007a0a6c10e8629074e43740da40f987ae17bc93d8c972b0a41fa06ac09d0c12181430587d90c6641c481f83d700ea44d483e879b24f5026e080809d0c121f643eb9057209a0fc4789809d0fae1f443ec860520ae182482683d707d20e343f9837d0c1619b42f7905520a2400482d905f08ee48bc93d939102f6010c34e86910d3e20144018fa71fb611d43cd8f5f074e019404d905d09da237441a903110ba232407d80f9043a035441b81548203063c0808151178d063e0c7809d0c12182c2f787d90fa21f5c3db8cd52afe0b9c1f88efb1e263cd402182d90b8a45440ca418f82a219ac7c041018c0a343a06bc18d294902760a886050cda027406b8d0f1aad035e04e86050cda035c6878cbc81af1f64336860b0c0a027406b82d920021edc3eb87d10fb217bc336860b0cd61814304837d013a035c08082d920ae063c30487d90fa21edc82f92612099040616c85ab20be413482d9001008606348f088e111c6253c4b787490b921aa42228497096e424a06bc0d71a1e34d206bd3c317a902761be81510c121814305866d0bde1f647808bbb013a035c6508d5505a6349206bc09d0fa21f64336860b0c0a18240a8837d17760ccc2f7877302020b6406b904d20be416c8008355071a1d0434e869102f64be48d988cf11ba429c49886db1041040665382cd209a416c800869d0d3e38ba06bc09d06fa18cc3e887d90cda182c302860902a22eec2f782d9209a417c82d9001071a1d0434e869102f646cc46e913b1262040481881ab01ae13bc6a24101a84613b49968fa720a208cc8f7905c81af072c3178f1324f6414204ec37d0fae1f443ec866d0c1619ac302860902a23c045dd85d90bae1dcc3cd8795013a0db41338ac3197e0b6482f905b1ce2400434e869f04e2357467d8fc92b16160c23684e3009a0814107824f0ab6040406b944295871dcc3e887d90bde19b430586050c120df40a88f0117761e6c3ca826706660d545688cb515862b1c16c92f9209a417c82d9001119e1d0434e8691214e46cc41088dd0db624c2568c66d02a22eec3b98c3e813b1e543cd837d0fb219b430586050c1205447808bbb0ee60274133cd37187e34ba04ec66d0f2a1e6c14b87d10fb2182c302860902a20df45dd83330fe61dcc7818cbf1a8a2b4c5688c7505b205041a985930706413482f905b2002233c468869d031e099c85591b3114205740af88dd013a047c9524f03987e2f32780cbbb04be17bc3b98d551ac62eac3cd879504ae2f345eb941d06aa16445b888230d3e2c9c4c890b11bc5358e1698b589aab413482d90010d3a1a7c02193749a8b35143cd87951ac535166a187931a9130fe1aa8591266255024b8d07b245e13b47f1829b2075230e03a921086fb1f443ec860b0cd605444b8837d17860c544618bb304ae0a34188831324b5230e1698b6086fb) (ReplayFast.packedGroup 6 0x36440be86290c7636ac2af83970aae1ffc2b48327228636bc30d887f04be0f4c02b8c931b4e34bc6d08d9312ba36a44a8894f0cfa2304482872b1b5a140c6ca87c103a20a741714d2f82fa18a430d887f04be0fd46d184d71b5a1ee4395874f12d224c433e8d279bc236a24aec6290c7636ac89684451f9607d46498da71b2636a442e91fa8f77060c3fe87ff072e349c2f6863b0c36157c2ab8569064e450c77887bb07d60fbc1f985f5071a0f4c8ca8da31b4236446d78dab08ee361c10e806702fa217441b8da90cfa1b9c4ab895d1266226c39581b11b5a07446a28d949a4f1eec1f583ef07e60f4c0da91951b4106d630a86110bea0e3418d832108ee349c02d8081010601dc6c58d911b4636a46d68d870c4611d46d5867d043a06d46d78e2f057e20820dac17d0e560a942e7889b0369349e30a839d0aae159469380951b651eee64987bb1b4e0f4c8ca4c938306182c64b47bb87e20fb41ce83d31d4e3ad464987bb1a5e38747178ecb09da39241528325063611d423b8ec7047e37ac10e8b829a5f38bc18d832105920aec9e8929a8f7738bc7658d451d921cac2ff838d073a02043dd8507220248dc30d84771c923b1c6f5817d00c208746978297036a2254499867d1d8a084c0738dd09a5f155c2b2913309d5324e04283d3064a0c6c1908e611e0e34bc04087bb0a0e3b2c91b8643264211dc7638e49047e37ac0e7829d043a324a783ce6106360c8470e8f071c920afc0e7900890431ff43fd863f10413c1e276936d22253c0e02f88349e0311dc6f94ef7806e1ba2778c7ff0ffa0e5caae4e6f8ae64bea72fc5091cbd001634a8005126539ae26c95689cbf1ff43fd8641057a1ed272dc7fd0ff619043d54e2f8ffa1fec3ed8d5c9bd31ff43fd94b29b7b0f649424d378ffa1fe469b4d5d8c7e14143d54d579d361ee474e4d558be217cc7698ead1b263a6a6a2c7fd0ff20a043f0945c9a6f0a04a2e413d9d2637ac03c80fd027934d603091c11c1134be1e9922f0b91349e02984ea9a4b1ff43fd87ab0f5a13bc14b8cce99f71dec7714cd58e963a82667d1b9031d325e3ff87fd072e349a63ac04f04161eca568c3e700c646aa41bc723106d2b0e1f991d292e31ffc2b483270abe155c7438e7512ab0e5c8a14031806200cc6dc491180f2224a487c7b90d52135c733490b87ce01848d548e38c4617cc4b291850cc6397472d8707270a398a464c451074522f623b8dec9163390c71e8e3f1b26392a41bc7ff0ff220da435c20b1ba521763ff87f90e0a1c1c6d48837841a53c241ac3f32345208628287b4900b17c4383866090073ad41f38da28e973a341ed8db28e5b1cb46d18e9107b639ea396c72d1b320f9473a472d87ae0fc46ce47299ce21f0477147198f7e1f2c73446db9cb201bc71d46a98f821efc72e46298ffe1ff40c183950c2e17b22e4ce951cfe0f6c6d345c78bea17cc7424093868a205203ac0750092024a2e2c90310f24f92295c4970d3a256213cc5f507b245ea07fc27901fd149e31186648a3309fc8c1421986a60cb412a837b0432233a112c38105fe089227fc6df1f21102e25080d30815104e19e869f12b1102e2c78573272d027633c809d0c6619d2202c3490b024bfa1f4c2d518750e9e1b4882e86fb10ec4aa42e7806e17ec8f042678c0644fa107c423241106ae1408ffa820304041078f2482ab0a5c8e8405587a6026c3e886330fae19d40aa80190022005c0d5805500960b9c66781c3226a099c3c7871f0e3207c4aaa868c85cf1f5c00181550356015402587d10fb2015c0088633044e46b414883d304ce0ee41e8879b16a62d54849897107ee3cd41368efa84cf099c173907b07c24202173c3e507ee41e2133cf2d1e560f747924227a962073c0e48efa83570f4c3eb8227012e06aa07cc0f920f2419c1f4907a844f026c31983d31fa1055604d863307a619d43eb91c502aa1c940d5420fa0ce0fc483d41ab83563c7479683e91e5506ae0d583f707e241aa0d5d06d07da42020aac7b70fae18cc3e8809b000647140aa83d30cea0edc2c181ab1e5a422c761907b201a48bc81d8fe3039e0a6c390820f091e49540879017006a22fa0d5c3d301361f5c31991c502aa06ac1fb820f81360edc2c186330cea000c3ec87d10f6e46b439090791d66421492a922f201a043c7f090391162404c0e788be8357026c1db85830c6619d400187d10f6e3cd46d98f25201a48bc7848ef100d60a6c8d691230e364954799810f0c523bec13681c905c622f491d415587a619d408083b702aa0f741f291ad1e55055679683e1094e4202080c1011e5a0f6c836410187ae0f9478e40f981f241b41ea908081f30ee41ee80f88007026c3ec86330fae415c7388e6d000604040aa8f13082641441ee820e82ab18cc1fb815482031f6400181011e26107c04b410180061f6431981011ebe03b40aad1ad20a904063ec800323fe41543eb905702023f6c0aa905109e61edc0758fa723ee40c4487818e82ab1f640018e6d1ce21f44319840502aa47c40d591ff20aa03ac7d3807d27160f420d5c0851ebe3e94076847720a9055682f805500ae0a447e4900104e22e62080c0030fb204048288405245d05463cd813282031f6488d903100061f643199015020223cc8aa410182023e9c8d680eb20a9043e1058fca820301e444d81610202)) (q (ReplayFast.packedGroup 6 0xbc4a88e149abb0b040e791309a5f01bc8664d278aae159404c84e2995b39243b9831b0642398416081cf053a32b266ac7ff0ff608cca3d402f8092108c8934009801200347678ec31db63a3410788371dae002c3ff87fb005e17443818217046639546f781d31fce36ca017c5f5001600bc7e28ddd08a2375446e9103227624fc49c917b1c4e3354693949f1ca9349e0e988e91b6533563ff87fd003201248a68b079b66257e0e98e54805f00bc01e81a10b8f082c6ee420f8ee60c0c6a28728801300c4004870712d9002600680090ba200c4761800b041e171c6a2895f1aca337421182088b8f18ac006800b0606171c6b28cdd0cbe108c49f8b070411083e00680090ba200c4315877300161edc10785c70fce197c49f8b07a20629bc582cedf1d1a36f47084a6f80a6471a107c7b70772003400485d100623b0c3b986d70c8a18ac00587ff0ff24a346a28e8d1c2217d4020865f127e24f4881913b074624e42228e270d9601fc76b84511bba083c10490cf1b6525ce3dc895d8f123aea4a8c04908464932018c00d1d9d002600687ff0ffa060c4ae80090bda391c00c81a112e63b3c6a2862b071e002c3fd895f006217c44a8495f8ee61ca2018cd45251a257c4ce883704163a0473180310bea4e1a4afc01912bd25ce0c187fd0ffe17b400689731d9d267641b8da892e71fec005838f0c56003418185c712da25463838951160e14dc565496d906e3b5a4afc42301290026006861100123b5c3838ece8013003430a83030c2217bc315800b00123b147408ed30cbe24fc49e9103227636f449c91ef1c16387c6f680fd00f2488c7a784ef271e36a2004c00d12ba1854181800b0012257c29b8bd092bf14bc6b243039d9e070e3dc8ede801318542f7895d001a002c767867d0c560e3c3fd865f127a44ec239893923de0024498872b1c4237cc03c895f0f0235a41818ce10846085c6d681c303a6393a4afcd5f271e108c6d640098c56197c49e913b001248e24aec62b0ee600341dc838f0016157c2b28eb51cf614442fa895d0c22185475b8ebb0e0e19f439587b90cbe24fc49e8933227605f458289391c8a1fac1438e1a92bb17d400587ff0ffa1fec0c185ed12a220dc75b49518e0e19f44ce8b0f15ea1dec3c0927c801b003421089438f12243e2b2855709c522460e791588f134a34a5345c988a2372a04ece8d23ae3b7a006c5c90c16191c1dc800b0ad2157c3fc87fb0f12027441b8725001a39042468891197e32f465c8cb30dbe1a746f78e4a91231fec44880e30ff60c6c448848f064a1fe4ac88b3f17ae2f545e58d3d0d3a257a448c8912b2122f665f8cb90dbe325204ec60b0f121724031800b0e4a003433c809d096e1edc76c85ab0b7e250c75c45c99b66182c1dc85690abe10943c48ef50919002e1e991c50b9244b43a5800b1d411e2631892a2801b1cb42b48557106e0034236472d8ad2155c233821308c917268e2800b19aa1cb42e491eb251a471400583d30c521364319878908be1c7c3f486788f131e246ce8e8f07ee3a42396c5c907a61cb433c800d0e3d1e263c48da107ba368a3c4c3e107ca3a9238fc5690aae1e247e584670e3e11b2396c5c9238a002c2ab8565100621fc938872c90070c4c2ab83210aca1d9c27387e3051d1e262b485570d821c9423545c98f1247140058313064217246d38e9510fe0f941f088031d4e135c26c828f116316fc9184789801647143c488b1117a36741f185bf1b4522f61f383fb0b7e3a42458c00b238a0c4c19088bd1b3a0f8c1ec8da31162366245ec00b06260c841f983e707f639d474888b190fe135c26c81770f770e2c1474789a28e36841f38e8e8a07192c896400b87a6140c8ca800a8c9715a42ab8de1021e11aa281c5030b97324c76745038f760f4c1fc83fb0b9621742e6865b0c96076c0e985031cf239ec72b8e3d106e38bc6a282bb09da444c7408e871d0a085c119829709de1cac74187890cfa44744b94503872e0ee43ff8569064e157c2ab818300ae3f2c30b887f0c5244b40fa8ef12286097c31d8445116238ec7288e4d0a0647ec72789510e56369242ec7b70caa21743e087b9121e34dc76f485d8abe0e5c0c185570ffe15a4193861722863b8a32ac7b70ffa1fec73d864f1aba3a1a327c7b70f821ee472b8d371d0917361dc81831d1a3f2c30b8629225a07d4778861b0c7611142e68edb0c52186c32788051bc23b5a327d12d088a3f2c0fa893f127a253485f8f4d0c9e194633e87070d4d193e3278de11d51193e6c988bc8b9b22c4726867d0e0e492c40245cb8f760e5c1dc87ff0ad20c9c2af8557030617bc32a85f10ca23bc48a188b11d1a0c6c190887f1aaa0a043b384d70582397475e82e3853a32ba005c7bb19260f4c6d38d991f9621fc896800b0caa17c42f9864f0ca236a46d686c10ece3372005c7bb1b3218a431d8dab0abe0e5c0c185570ffe15a41938617228636bc1e9912d088a21fc12f8fcb03ea324c6d382e30b9617340058da107ea1c2c6d184d71b5a1ee43a7896d129e1a9c693400b85c617343dd8d990c5218ec6d5855f072e060c2ab87ff0ad20c9c30b91431b5e3bc46c883d30c3621fc12f8c931b4e1fec4ae894b12a2253442e90bf12de24fc005865d03a21d3c6ca82811b59002e005923b0cc21df453742e383061eec6cc86171de2) (ReplayFast.packedGroup 6 0x1e143c3893119ce1a54665400d8c62551a000ce8d000a1cb41c7800b0ffe1ff43fc87fb03060004020800d0bf600bc305803d089632cc6648a6114be332c1d185ed11ba186c33486310c66199c6638cc50e121a4476c8775126100f6017860b001a17ec0008041020e001400594a723c22374473913b10b647d46d08049084e449c9b98e1912723aba017c001020e155c2b2802f0c2a13aa017c00d0bf6000402080050e5a0e3c00587ff0ffa1fe43fd8183007a00bc753844b1992298452f8ccb0746331434885ed11ba1c2430d90bf1d8e24c48a686391c923b2c3c191d0805f00f400680050e5a00bc225870d198900be310800d0bf6000402080050e5a0e3c00587ff0ffa1fe43fd81831f8a00bc6e4870708a2055c7558cc914c2297c66588dd22061a442f6893f126218e413c87751d5d00f60068001008200140058705007a3f14017403d8e0a00342fd80010082001439683b900161ff40c18ea7089632cc53083a3085a2384024894f034207d48fd93a31d8d00be2fd86210cc624fc88186e902ae3722006c0051d66000408394a70002041c002872d0772002c3ff85690ffa157c2ab8565030613ac30a800d00a600f40178cb30a7a331a017c55f0ad20ee4017848280eb01d465d853b196d01d629e853919ad00be0c1855f0ffa15a43ff800b07721854029803d1a8a121411e802f0a7a14ec03a402f86361fec190802f19a233943b98787058232ba03aca5d196e4e8c93740538a5e14b452e8cb3196e17b424b8cb90de2120a01ecd450c2a0ee43ff85690ffa157c18d87fb064200bc3b9803d14ca334c3be8ca905824534241403d8ee61ffc3fe831b0ff60c843bd877f14e232c4160914d2a8d00be30a87ff0ff200bc018c20d0da500be3fd8ec525064252006c7ff0ff2188493487050d963b5a000c0050e5a002c2ab87fb0aca00bc94684e30412000401e844d1966298466583a10a7a14bc29c88dd2206331c6608cc3217e24fc3bd800d00a600c431084a11e95014e3ff87fd0ff2060c30585ed0c66199c3659094801b002c00683c100631fec7658e5b0f5e05547244001841200bc94685650aae138c002872d0772002c02980750002112c659839f085a440c49f800d02763742006c6210e1a48fa000c00114de09fc308886b0339000694685ff00a6002c00682131b7e37443e38621000200c2006ce631d8a1f1c310800c8bff3b4c1098dd680eb17d42ff8ec880a7014c03a83c18c16002c3ff87fd0ff6060c2258cb314c2332c29e852f0bda331c660863319f508260028eb28277082c09d4157807a232203ac60b1f8a055c6e940319b7e375c6e887c71ea500be0028e0500ea1cb400585570aca13aca538615006200bc70440758896113470582131b7100c63ee87fb1966331c665852f19824a0c3bd8e0e805f1ffc3fc86211f8a36e47a587050e1a1b2c705400d80023d4a002c005001a14743c4400789e2001c91e400d800a147448740058016001403a802f0062003473d8e5d1d7a1f1c10481db03a2368c7228641106e251c9338eb71d7250546f342099cba1f1c75e85f30c424a5449f893d220642fc89d8dbd0782381c6d182091c8a446c7fe8e1a841301bc7e081b3031e386c14b84ef24d50036018802f00ea002c36d8423001a36cc7388621252a24f489d83c11d19003636d842300ea003410446db806201d40068e710db607444a882088db700c401780751ce21f1c74685bf0be6188439e800500161fe43fd83210cca32f465f8cb7127e24f42b994f92792440c89d8c9506b60d8458283c1194e316c0298db325fa02422e4c641039e3922017c031005e17d474643c18c420f02157c5690abe155c2b288370b9100be4ae807500163b7c94682af1d1a39c4708804123c2237447390bf10b61b6c6d9802f1c4e24dc4a8c9511ca91b6e0318834855f4a343108075000a002c4b58e691cae38043e9804123c2237489d86db055e396c70b84ef00da0f0a36dc6210772002c18d87fb06421b6c71d83c303a613bc6ca87af005e0afa4b5c1db03a225ac7f38d9092d7185400587ff0ffa060c4a88daf0fa6190472d85ed0a5e272203ac0051dc601d476147498ffa1fec32082b30f5901d66a285570aca01d4275420f91d6440c58240758fb6003400587fd0ff629bc13f819d0bde174430882f50f560acc2778fe700ea39fc6d38ec51c9200dc0c788eb2206082c1d184511ba101d66d98e5503a63492004cb070cc5001600683b900ea00140048d27085d00260048075000a083c13f819d0a7a091c17c420f80ea35142ab856509d5001603a80091d863a34018800d0e0a083c0178d450c560e3c2ab8565000a29bc27540058bea002c2e88611050e00146d68ed31c9e4754876937c800b17d439587b90cbe24fc881896b158647841cf8749000a36a2107cecf001618ac2fa820f0cbe24fc49e9103227624e456180971b15172675b8fc50b9101d600487050c5600341dc800b1d1a35a475a8e5d0d5217d4697865f1c8a24f489d89391c36364c6d281db00ea368a6d2ceb50d521dcc3f68cba9b273fb42174d6980623a340048d930bea1c14315800b1ce21f0469781db0cbe24f489d89391ad236ca6c9c7050c56002c91f893d227624e46c98e17005e0f046ca4d93801618ac382923f127a44ec49c85f51a5e35a41e08db29ad3))) (q (q (ReplayFast.packedGroup 6 0x1a4029895f1d9d01a63868ece80a733142278ddc809f00dc29c80011f96091c0bb40418e1a1c24763403d800200dc2018004806f123c018c503000100162479546800300f4247806900020aec0418040800301a46498ecf1d1a002c0008005007a1c3477b9103127e4df472a4005838600f40028e81089a374c000848f0e5a03ac63a8dec800b00f4247872d035601a4649803d091e1cb40ce8001006e02140348c93007a123c00284330e5a1fec2fa912111ba239c88190bf10b624fc0188ccb038617d401880690002002c0278e4b0c460184293923b052e1df44109094809f17d401880690002002c0c18ef10c2a3b4c90e90951cbe014a018c069000200f4247872d0016076c0e980311cc6392c0278e2f010645fc76990951da2187c3dc870b0cbd00160348c93000200f4247872d001615a465980311d8a074c72582bb0c86020c8bf823112f9000600280011926367495681f51cea182c01e848f0e5a002c3ff85690abe1fec0c180311f8a3a5c6e285fb0896055c470894f02761c1438483a11d3104ee3ff87fd23f63a64318871b15c217b2002c001000a3674024808f007a123c2b4855f1f59001601e848f0e5a001409d80311b5104ee09d8942838700f42478426835700c4740419d80623b12002c0050092498a020d17f04625592002c005072e00f400587ff0ffa060c6d38dab1b3217c431d844b0bda18546d68041033a210c94f419d9b4e188c6c8808322fd01063dc87c50f8e36bc6d18e2f1b29001601e800b0cfa1c240028da71b3217c430e844b0082360c7a591cb11ba2384881894f127e1a9494f80e91b0e06746c88231057506766cc838d02fa07444988d950e7e013c6d64041807a1b5c247872d18ea5592002d195000a1854208890e800b001402481a1041601240d081f50be200f4000800b030601044b88dc30c9e113c0aad25912821942020c049034207d42af83970306155c3ff8569064e450c30e85f100ee00f4005844b0ca2254c4a688e5127e472c374929f1bb201043df89731f1636e2002c049007a1c2433e800b1cfe17ec225815503423f140fa80051ba1055630a890f027710448ca403d807a01a204ece5906360c8431986371d3a357471f403d8b9600f4034c0011d4100f601e8eb308ea3b6a02ec7c50f96399a01eceb3013a06ac034861d12da1c1c2f8800b0ff206740e19103007a017428e84090276076c65e8155006e055c6ea86a30b8e32220aac85d0b9901764b685f10002002c0c1820903b6198c49e8945217e216402e8e850c2a3bc44b888911c7901762f8800b006e055c6ea805d1d761854157405d801600dc6ea844503b60e949aa883500ba05546eb8c751be505560c18615251a0552104ce571cba399c1d2928d1c0100f601e8eb312da06ac04e87070c3a01a40ce81c3220617c40058409041204ec0ed82e70b9904ee4b685f10016395c01b81571baa04ec6df42098f8e39c20e1c61d0e0e19f42f8800b127e255c331937d03b6083c71d419d92da17c40058d95033a24fc331865f0f8e1f043e58dad12d6368a0cecd9912da17c400585570aca440c0ab8d831f8a18540ce851d09c502760d580690c3a25b4383867d0be2002c0e1893f127a440c85f8473009e083c04e8d991b5a055c9428d8304123622107d20305750276027910312da17c4005809d1e9a38f47278157250a36ec6ff82098416146204ec04f00160274780404fa51a013a04ed1030e7a02720e1c96d0be2002c32f87b71a6e0e5c4b6800b0ffe15a4193855f0aae060c0da81c30f8a3b8c8a18e2f0e9239149be819d0ca9070e6d68edd26fa1d2472741b58f6e34dc0e141ab80d218744b687070be200040058e751b3a06d40d59103127e4df432f8e3f0f6e1d2469b8d568357002c0ab8dc5041606ac8c18e9b04fe4a1470141b5806e187438385f1001639640ed923f127e440c0ab8dd51b8a04ee222820b018901a64b685f10002002c2ab856500d239d40da84231d2204ec72c87cb24b224fc88181571b8a082c1449182836b012436b85690abe3e14246419d9b4610240da41559de237fa09dc5570aca02647f384e280d310348ca40539e06387a027cd45294d00f639e890e80131a544984005a1fe055a000c209000a0ee43ff85690abe1fec0ce80010c621c6c1cf4001833a3a34004844b089a0004002872d0772002c2b4855f006200f47628dd31c96082c7e28c7503a2460c30a8ded1cc609fc10780528013067474680050e5a002402783c11d8a17ec0058cd51c9201a463a86111ba1013e00480050e5a0ee4005804f1ab610b4024897502a9013e0ce800919aa001439683c100020ee42b4855f0e1a392c0e98da91f0e1212004c009033a0004002872d077215a42af803d009e17fc09d8c751b76074c7c38d828277377c6db81d30276361a2ffc3b90ad2157c9d7404f877215a42af8dd1009e082c3d9848480131c140ce8e8d000a0ee400585690abe17fc01e80091d8a39242fd861191be055a004c55f0ad20ee4002819d007a3a3407491cb220624fc74685f50c42002c6fb8f87001117fe00284278e5a00c21e0c7ff0ff2511a1d1c35f0ae64f221d0c631073f1c0c13cc239090906761dc80052a8d05560028069877215a4ab540318ffe1fe4308803080a701a491c403d847a1212017d13b217e0e3c0be91d1031e) (ReplayFast.packedGroup 6 0x42c49d690c1020e1cf427540d587320e549ac84670d1e02760548ee881330e547448e8d0b72434a03ac399072a0e6c2c184e32976119c39e868f0152203202ec397072a0fdc1f2906280af07249544053884a1c9433c404f8ba2176c36740418c02010c06a9226801b017c006402f8bee198a006c03526fd002e19e869f0ae6202a004c7c7117d001e3428ff10d9500162c0809280030034000887f0c2e00249468281000a001c005912d12f200c438f805280170004004887f050239c40008417000e00bc0024007800201742008057009e0104002800110fe002494686290016001a031c7970a21001e12f876716c6076c0e88d891b3a364400386411b5d017602b804f00820024000887f00161d9c0888cba809f0004027805c80c313cc713405d8082000443f80090502097c3148617072a002c3ff8569064e157c2ab818300ba01846498ef12286369c7248df11d9501866ce8e95082e027202ec041000a000443f8009251a18a412f800b0ece017420b8e091b4e001c76586411c92073c69a405d80820004314800b19763b3c31b8a9080af0004027c419012d0106004800110fe0a0473840319ce200be3e58ece800b0014761400980020014004861714de155c2b284e680130014000862910fe097c02b800b005e106420b8401001236547308e5d1cce39643e285f300c6010473486390c82399471d81d31216238a004c001005e100420b8419062621fc190828f02260014314861b0016002431c8641009e00c402e8dad1b4636746d58d910be63f0c0e88e931b1624446c340318f8e00c202ec1db0fde2d8a027c0010c52190431c831310fe0c8414780050c36002c7648eb51b4e3a547638e490f923f0c0e78b631c3a1e643cb813c8063017475d4009800200bc200841710fe00146f280090abe15942888ec91d6a3a5476587c909e22fa2004c005000221fc01784171bca0ea42008419013200240ed8b628013157c00285650a220004314861b10fe097c3fc899d1b5a36bc6d18d9d0be21cac1c784f10e9e35c457b8d79001225a2017c00110fe0014314800b012e00c40178e71012e002c6d981db16b100c60008949012e0014314861b0016324c31886330c6e00c46ca8e591cc639747328e691c760e3c33e85fd02fa23ac73385f90e5624ca018c321063618cc31b82c1009e00c45ac404f8abe15942888d911b5e36746d1829d09e2350a018c6370c6602740e780631c8a48f4728402f9d92398475a8da70f922f4c5ac85c91bc90016000887f06260c8473580051d66000401787ff072a1ff430b914d1db60004314802f0c823b8c005800110fe0a0402b9385082a44b422280311f9607d40da8edf1dae17cc0aa4031800218a40178637009d00be018800110fe0a0409d804f005e105401b800110fe0a04018813b009e00bc20a851d000a18a41ce80610c8a0ee442e8d5512be1732030c0011bc23b5c000887f050200c409d804f005e3954030813b009e17c436b8001082a147400587f90ff6074c65e8cbf181a3b8c2bd81b500ea06cc1ad9552805f00046f080050c52186c43f825f00161fe43fd8ead1c86140c3258ea91d5e17cc395841d08061ee46d08e8f03a61d3c01789688277000420d900f0a05013e00288b11d4d00c600086290c663b3c0008de10c5218e431f800d1caa3b6c0be8001082a44b443f82810c52186c7e581f5001600c4000841500161fe465e81d3006f025c6d94031888a3a8476f8ed7071e17cc33e865112962534498893f0e7e4962006ceb3000b000402b85690abe123c0188005083a256c04a4005800218a4002863f091e18e4aa34005809e00dc32380010c5221fc005855f0aca3794002800d0132334465d810f8796144204cc6a90e323af2006c0010062123c0068503080e551a034c33f10ca378a006c04f006e003400086290c7a378472581d11cc5001600680010c520264002863b1bc201a2002c005001a00046f08ed0813300040068de11d6d013e01880010c2e155c2b28099009d001600280310002101c8ca40058dae0012034ce9709e24252020c72b239245743a74037806200340008037083e0102029c8030cf101066f08ec480630034000810f1bc236a40768dd2801b123c00086290062324c00640318002123c281855f0aae00c401ec5390b8100c6000887f091e140c018815700a600f43b387ee807b0004247864b0062140c09d815700a600f43148069000a18e40208d7b033b12646b94157883a36ca09dc001091e140c7e58247027614e40bb413b800200f4247850300ae10c489c848f00021a3c314813b0c721c9a09dc001007a18a430b83950ffa060c9d1864480831ca4767403d8002123c325810f0a0600c443f8617072a1ffc2b483270abe155c0c18ef12286100c2038d911b46014c6c18da71b2a3794227871903a2331a018c48f000218a4042803d0062140c333813a806300f4042848f000221fc12f86290a06014c018870902ae10c431d804082af18c431986371db23ae47328e4d0f8637c2018c03d0002123c0298503006218a430b83950306055c64986310009055e04287ff0ad20c9c2af855708623bc48a18cad1d9500c601e8085091e00043148647006204ee1e4843080a7000430b80570aae15949d3404f94de139a01ec48f000218a401b841b007a18f4027810f0c96)) (q (ReplayFast.packedGroup 6 0xac20f807501f1107e08889df0b9600aa0dac111005606d44ef427984f2107c84887bd20b1107e3dc87c720c109e682f90990f82423a015c02b027a09e21cfc351070109e62f980c68223031c01585bf0b9a16ec23940c793ce177c2f28703018e0e5c1cc82790222177c2f28703018e1844015851d0dae277c1cf84a107320e5423385b31246429c98e85f50a310e7e1cc839508ce17d41fb439ba9aa05c213cc59904f10b869a0906e822317942ef81110b321c0c063861100561b5c4ef851d036a17ec2d941118bbe179438180c707320e5c13c40c7805616fc23c802b018e0b841e98111096e0e7c4ef848f0a3a0e5c1cc839b0b66248c1fb93490a32050c1be439f87a600ac2ef8397072a161c8698e731b3639f46cb42e1818e277c23c848f005614741cf84b705c216cc2c3892321a6050c281439f80561b5c251848f0a3a277c2d98923214e27e42c6882505f6274428e89df0b66249443891ed1345031e2ef85e50e0600ac36b817713be1fe428e839f05c2128c20f8241018d0e7e1cb8ea1072a0f4c1cf4503872e0e6456a93491471107e03a8503091e0fdc574858d1f2216c417d93fd124900ae01580190812107c49081168c370cec68146158cb23dba1fbc3f7162d17ee49190a70bf518461cb83990b4e038c24245ffa1ae057a2fdc9a9263a27e22fac6c92a75119e2f285d707320e54a88846708d2161c36645f393be3f342398585081117c619993148bd30ccc7d143d995e60f6452e45db891e17362d2839700420e6401391450905172e2508a1e8b8f128483443d9872e0e542e38f2907b217261f38f168b8f0e5c1ca9063012a41da2ded39f1a8111ce0a184728b730de4a97458986ea4cea28cc51913f903961cb80210732009c2d286f3091a4f0488780e48a3301d452445038aea15c450a44f3a156514a239c7fb292d0b9e2c382e688a3161435f932688670d54219441b8682106a219c32d1a9a3cf2213c25505a21dfc651441f872a0e6c2c284e4883b227c0a6441b84ae0ba414740c7942a28942f285d700320e5401380c70da6280c49586a3131241c47b88901089a16ca206c25705d2102e1b182be8813268c1e5c07513e50e7e010801901221d2a0d5c4990b61044e7c485ac8203040408981aa85cf0e641ca9334820306ac1e587252432040417341ab872e008400c8395035612a41cf43f780ea28aa0d5c1010bae0f2c2ef86710b324f2c1fb85bd03562b0456585e50bae0e641cd8acf0d961a7476a8ed70ad90fde0808acb27962b0424d85990bca175c00c80270b82160456786cb141e03041fb42678b021fe41cc839b04cd101e2cd85c087ef1a7405a8f6687970e5c1ca83cb095210a21e5c10113910b9e2c082e1959e01d45074267828616742b6410180320f4c010809102010986a93898883571d7c0d5420f8086099a080c397072a0402104c075142906ae1ca839b04c103e62508b0a81ab15fc9ac40998b324e5203ac07500ba02641cb83990736035409e85b70b760f5474f8ea10ad9035604c839701f2035475f83d71d3d03e604c83971d860f5c75040d5872e0e641ca839b01f216f42dc856c81330e5c1ca8099091e03e41ca85b70b763a3474490d2812b0fcc78f405d80ea0f4c0108019012a035403a805d1e560e5c0d583d51e4906ae1ca8f1c80bb035403a8397072a277c0d5892500ba16cc1f683e120cd01761f8805c83570e5443890b1041e0e540d5820920d5035606a89de851343a49f240d5891e035400c802701820b9c144848f00ea15ec1cb887110f224944c585b31bc614941eb82e108a23d8a173c48f00ea15ec17389250b6616c4292854905c20f06157943c85c316c42c482e115c904460108019012103562c180d50222147449285b2874b05fc0c088a087430d7420542e790e20a26a1e89d0838715ec45c8de2827b16fc2db85bb1d623acc8694113872e008400c8395096a0e7a03ac9c900ea14e408940d5872a0e6c88a813b051101d64ef80d5139204f44e881c30b6614742518074838704f44e889c9072a249443890b1277e378c054868f280104f60e1813d124a082643890b1277e11446f1413d81aa27242bd85b30b6214742c4858f0b161634173820907420e5c1cc84ab027908261048b0087431ce44f342e78b1a162c2c4839707360e8425582e70a221e4c39c8b0e87430e5c0108019072a0e7e047842a85cf1ce457a42e1872e0e6c2d985b10a3a162c2c68ad927062bba157c0b525690a262c18750838703541ca906b0512035404c89df139215ec9df887510e223fc49285b10a9211540e14289816a27240e1c4a313a102660e185bd0131070e1ca906a82af041c9d640d59392055c06a853913bd03560ab851d0af603540d589250385035606a848f072a21c4858820e838714bc0e140d5924a03540ab851d091e15ec1cb89d113be16bc2c7858d135227e492286f30942279a0e1c1c30b5d035624780d513a1055e089815684ff0d541bf415782ae277a06ac57f01a9083e9df8de301521a3c23489d084134d941cb85e9025e293a0e1c58d0b161624247839707322c0424186f309422bd20dac9d1092e279a0d5c33f10e242c4a4693be82af123c03a849913a1055624c8a3c827b1bcc2414113872a0e6c2be811309ca04ee39e810701b9044e1ca839b05c104461ca839b10e2) (q (ReplayFast.packedGroup 6 0x1ff418987f90ff60c8476780310f8e1ca47618edf0f5a17442e64009810204c47509113036e3b3c00480310e5214147614009812e36cc0db8ecf010206140988ea11de2000471b8e71006a075414b80091dbe184c74683f3222613bc321831b0ff21fec190823b1c4e0b0c00685050f36215c7618d6d1ad6230448982e505ce14a211dd22f2ae21fb45e941b7810206140988ea11de2190c02d8e71000238dc04b8db303aa00d418d83210c0e182476f8e8d235e223c47293e31d8608ecab882c28263006404081850ffe1ff40988ecf0c6e0f3c2f641318772020473880011c6e025c6d981d5006a1ff42af831b0ff60c842b283e70bee04c471382c3001a4e4c42a87b71112437c2e581928263000471b80971b66020415e87292725020614b8e71000238dc04b8db303aa00d418d87fb0642395416082bf245e3a848e888951132222442c91af1cee3b7c76185cb0a12064c94185f71d9d016e73880011c6e025c6d981d5006a0c6c3fd832100b60a5c19381b71caa0afc09880811d42474444a8899111221648d78e771dbe3b0c94185cb2a2a3b3a0dbc05b1ce2000471b80971b6607543ff87fd0abe0c6c03d808300fe06f40db8df702d23a8472383cf1d9e0f9c64a80d318b50f3e73880011c6e025c6d981d506260c8430386092a7e3b7c3a5826d19410c9e18d8321058201fc161405b9ce2000471b80971b6607542af856500b6020c03f8ea11c4e0c9c771851b053e13e4654432781063a846d980011c6e1ffc3fe87fb0c82391c3d6803b0f6e4e4c767405b8032016c00f8e710ffe15a4193855f0aae39541e78ee3090a3a8404088211bd2450c7138ec301361fbc309829b1d9e4a647464485879e3b8c72a8e71000238dc04b8db303aa1ffc2b4855f0ff60ee431785df11324a9c7ff82171c4e01e46fb821d1db618e4381871d0909177e72a862f079e3b8c73880011c6e025c6d981d5006a1ff43fd885911ca39dc76185df1dbe46bc44390bf254e3ffc71380790a1237dc3da821d0c723b6a2efc7d309ae175c7468ac31d9d0f3e72a805b1ce2000471b80971b66075401a829d0c5a225444c888911e246bc76f83cf01023a842f2922a879f39c40008e37012e36cc0ea80351caa016c3168895111246bc76f889911e2216414e8e27001a179475083cf0bbd17966d985fd0e96135c76145df9c4e395402d80011c6e00d40bd83250abe0c6c03e8df702d203ac75984751db608fc10e8a8918ce343408e80cd1081044600087fd06261fe419081108bb7000471b87fd0ff2097c1368edf0fba52a2088c1112951175e3fe87fb1eb1173608891748b97000471b826d04d63b7c26d8e108b7b00640c287ff0ffa0f8c1eb8ecf1d1a18dc30485ec8323000471b83dd07c60f5c7598ecf1d1a47fc3078ddd03223b5a28cc6390ffa1fec87387b509de0f0c1f180551d9d140e2e887aa88f30c6c1908773058244c2233c0011c6e11e473881d50392119a23cc019000238dc3ff87fd0aae159404b8db303b2072c7678e5523ee061431b8df70bda46643048473201e138a239c0eb1d65119e6d988c31ca9107e0008e37201e025c76781d91b651026260852d09c50fde2508fa887d30da4a7a43df8cf218cc01d867487b306340fe43cb96ae2d8c16d8b52873300548c7439785be0e0a1cac32d25f10d6e19883e885cf15cca9e427f86aa16342b985e884cf15d49e78f9f0411089625085b284130cc413f41b58b523e6200cc01902de050c2d384090ff2161486940e586c603920d5c2e910d106862c692f682ab128409ec35f09fd04062c681aa81f3044c95c40e585d2406206acb030396076481e40c7a9ba249204cc66f0fd900ae46d852125a5009e423880a80430f7c1fc8f14803300640138098803300ac00c802113be12cc38b80d480bb0e2c579401981ca03e400c820915d1009e2df8100803304f407280c70042277c080802b0bca175c00c8395004e16ec2db80c1048e1b4c6e090d3016a0e5402e8dd30896370a09ec0e5018e00844ef81010056006401380f90b7616dc0608247144a17942eb83950da6280c6e086a3016e374c86940c7818e270a072c02113be04042db85bb00561fe486983110e2e4412063c0c7027a03941fb413d8de600aa072c02113be099c0b640c7818e00844ef89a30662040436b89d1092a47b44e4886f0a6614fc85389d9103e27b2063c02113be04f4080405d820216fc0808dc71b9216ec2db90d280430174015824702aa03e401585d70042006438d81b5011e45fc1c581a107b101764e1815501ca017436b80c713a10556072858d01f2017401586d7072e0e6424c86f7151e0d7c4128993132a265c4578883109e4cf40aa85a7090a032c173822515690b9e36b80e50b1a126402e802b0dee2a3c1af8825132221c450a9353048e29ea0dac02b072e008400c83950e36505a088c4db0515039601580e513f103e638e802a818f15c4aa4407586b63e4202ec02b0b7a0f2c01580e507ee017436b8a250ae63e441aa835f14160914503405d87320e5424794bb091e00ac173868f0d82017401580e50dae28ac5128a030b1a15cc19e86f71016281c4bf835f25cd017601587150d82123c17385ab00ba00ac0728b17150216342478397072a127456784290a3a4d42015c0c7005606d403a858708e6176a03ac11113be) (ReplayFast.packedGroup 6 0x44ec28c403f806e002401f87db0e92395400680031d4218840008e370bee00d41f38d250ba218e476d91851d6600bc802938e805f000471b87ff0ff223ac4788889128a24b401781f50e0a1c1c3668ed6807f00340018ea10abe159477180971b660f9c01f8e270a3613e465a403f80063a8404b8db307ce000471b80351dc6003431085f70c8e0e3c0bd87f90ff600fc72a8ad122f600bc181805f0e0a0a5c02091d1199e3b5c44a889b0ef61ddc44485cf1ade1a5c496405f80063a841f380011c6e00d431085f70ff6017c035877f00ce4e3c89e912880d7333c3bd8d4880cf07d432383030f6e0f9c0008e37006a18842fb838f02f61fe43bf8779271e23ac4788889126625140c98697005e097c76b87051869017e3fc87fb1ade1df46a34041800238dc3ff87f929f607d426b8feb1d1900fe0008e370bee000c75080090ff60ac41f38621197e329c3c3877d23624e3a006c0011c6e076401b40038012000471b85690abe1594001800d007e3b3c0e681d91caa36cc4a391132202190c9338515083e4e0201fc00d08ce00242ab85650c6a466427585570aca4ddc273400d801200347618041007e4ee47674043854a26ea01fc041008600fc75983f9250e36ca01fc009001a3b0c02080011c6e17dc02f8e11007e222449f888b129e000c77184751db601ac22f80671bb901ae30f80011c6e17dc32387ff0ff2135c1818661100a1c147fc8ed680cf000471b85f7088a117476b81f90ca1017e020800d09b23b0a01fc0011c6e00fc3fe87f90326481c12f8edf0fc245ca021c00d1d8601040018ee3000238dc26b84d91dbe384490e912f240d01060068ec30012000471b85570aca3a343018041012e36cc021900f1d9e017c713850708ee37dc0738ddd0b7e49246c284ea80bf3c0c0008e370c06215402dd1031ea1010e75980971b660104746800d1d86000c7718d7f0ffe1fc43fc87fb00b6377465e8cbf008632cc224844b088e3b5c10893790da6174c8918c892ae2183438b8ecf1256389c76f8edb13121cac90e881d11ee24f407d84f7097d010e02080971b66016c6ee80011c6e3a34301804300063b8c3ff85690aae1fe422284652366084489191031d9e24fc30f9003243a1c14a7d8ede80b703b475940419d1a010476783f3006d0106746800d1d8600240208db307da01568078eb2808318d40068ec30aae159403b9211233613aa006c0411d1a00341f88036801b00640018ee30082015476786350ffe1ff4006851d0aae159413b4055800238dc746861f0f7e0fbc8789297127d010600180410c8618d4767805500b60fec02f405b80060104321863500aa395402d805fa29636ca02acee31d9e1efc72a851d0abe0c6c19085651c4e145416484f5054a352c44b81110fc9010628e80031dc6000471b855f0aca010476785f700aa4e2449e90bf00be389c28a91a12226395202fc00300820154004914b1b66016c1438e5480b7000471b8ee31d9e17dc9c4893f111200d40c9825f128a216423786d11c2101560018ee300823b3c3df861f0a3a00242af856507f60fd46d98eb300ee11d4307847707a23b6c76b8df70a2a2014880893d1caa42fc10e80670361010600c87ff0ffa18244d585ec801b27142f6400380120b2c0068ecf000638bc31f85570aca47948cc84e2801b48bc71380091c5e3b0c0008e37001a36cc92b8e55039a188c035804107ea0fbc7598e8d08ea183c23b8edb1dae37dc33e8707043a4892020d22f1c4e00240068db324ae395403580011c6e073403b85f70082149c0d9893f052e22246f487d51dbe481c8f18e108083000471b8009001a36cc92b8e55039a0b1c27785f7245e389c7178ec30f6e1f146f48edf052e465c44b88951c22440c2708f511d1900369178e27001238bc76180011c6e00d40ec805f07f6023442990bf001a1edc3a48de91caa0a5c7f4400d801238bc761922f1c4e000471b803507f6076402f808d10b225142fb85271caa020c0e24009800238dc73880971b66075402d80090062010476785f700aa02047508821245e3b0c71383fb00be003489b88591caa25148b186650c3a08cc76d408180024e4c71b4055800238dc0208ecf001200c404b8db300aa02049c98ea080ab010477180550fce3b3c73880011c6e025c6d981d51caa224423c889507e622247469109022313847084081801213b202ac0411d9e002401880971b66000471b93931d4213b40188e71000238dc6d981d505c63952020c009006239c40008e37012e36cc0ea83130642020476180551dc6044476f828d0fd209b43958d33153637c402083e51caa3a3475086091de1044600c80551dc6025c6d98e7101023b0c0008e3703aa00d43ff87fd0c0e04442f68c970c6e3a848a48e548223015477180971b6639c40408ec3001200c40008e37030a395414e8df1154209ac1f88e1109c23a3202ac019001239c40008e370ffe1ff418983210c66175c04d87d100aa17b476f828d04da2a5a040c00901023b8c3eb85d68103002402d8e71000238dc04b8db303aa00d404087dd1dbe46bc44390bf1122473472a4081803239c42ed80090062025c00087ff0ffa0c4c1908111051a34cc6948a9b053a0a7c72a8e270c6e55c42f68ea10c121d2a018ce710f6e00c42eb8ee30f7a1f0c76f81111d8500c63db8e710002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x173e63f83828b9b1e9c7bf45cb857e536c16045bd86d608fa2b2ca51016627fa2afc99f0abb02cc4d745518d56157c41885510aba4414187868c8abf0c2c18b91050aaa1a322abc0b7016a30a2294c0f310ce16c200dc01b00220302293c59f078e455a28ccd9f02b9141e2be83a9221614e42b184e489f315e405a924089ef0d4c856945289e30d4c19890a489a3147c24e85b2897f1a8c22f448590ce03ca23cc03f105d11d63d1879d007511ce97290a3041111be2c7945288cf02cca2a935288bf0ccc97783808897161c3b487f90286169c1be84c30876122436a844b05ca134440c444b8876122436a82e5297511261e39562835f10ec0d744478b360e9a20fc68f255d1076198841d04110fd643890b119e10fc60838ef887df139c36884e287cf12a490c43e590e242c49d690d110110f8e1a4881487bb166c2c0882f007e20c21ebc6fd0df200ea1e7c6330e6e00ea1e1c017003e023a1ded3b31eed08de2d28fb2813f08dc12783690e05020640a85510ab220bc8708080809b467c8c44019813e013400c43b99f964aac2344327a8424d1218dc34b0ea61d7488286b3007500fe31c91050d0a00fa181c79524d90b9e318927485cb1a1431d803a85c7057c007d3ad001e4efa159c59505650b1e437897f05874efc6f182bd81521a3c9dd42b386c242ac85393a5104a032c36b93d88563165c927429f8f62170c3d54019803242e2143c0191f2909de00c953684db0064a0d423b803242320fcc01922d5076600c9522838b00643aa41bb8032538a0dbc0191a5506ce00c94ec836300643ac419380321bb20c8c0190375063e00c92de82f700649d141318032345a091c01919b5044600c946681fb006491940d98032036207dc0192861023600c93e681070064a04408180321b9203cc01927b501be00c938c80db0064357406b80321e3a033c01926bd018600c936680bf0064974405b8032456a02ac0191f61010600c8816807f00647c9403b803217b2016c0190059009e2b9858d004d00de0b781610a3500be47682c3037d0036000800d1c5a38cc1378dfa801b383413682711c010026a3988d0800700bc00484670006529a004c02f001a3b3c00480011c6e025c6d981cb1caa47dc80784731bed000e017800d1d9e00240008e3700064ddc31b8e55039600da001c01900063a840068ecf005e002430492891dc618ac2338e11000238dc3ff87fd0abe1594761851109e200fc01d8ac511de17b443686371caa072c0378db30096449c71382a5024500fe761800d1d9e00bc23380031d4200242ab856507ca0f746d98eb309ce1f7c029402f801a3b3c0018ea10012157c2b2802f007e1f643f180410a223b0c03383e507ae36cc8a58e8c807f00bc0068ecf00063a84004855f0ff6159401f805b00aa3b0c1f283dd1b663acc94891dd0cf23394aa184b30a22148c6ba4055801a3b3c00480031d4200bc02d86090abe1fec2b292891dc60154713851b09f2334a02dce8d07aa0f5c759900f1d8500fe017800d1d9e000c75080090abe159401f86330bae016c15a806b0a2500fe017800d1d9e000c75080090abe159401f85110a36018402ad2531b660f8402a403f8012000c750800d1d9e00bc01f8ee300be019c761831b064233443be8ca9059218dc035d37700c1019e7138ee306360c842de8e5505920a94654405f807e00bc0068ecf00063a8400491cf1caa33443be91d1112a222402f8ec307ca06446d9405f805e003476780031d42017c030d18d0e95017e000805f1c6d00fe0068ecf09de016c01f8ee280bf135c26c8edf240e384202dc7fd0ff618cc3d5403f801a3b3c33c80031d4200bc277800909e23b0c2a084ad1d66551c1ea863126ee3a32017c00d1d9e000c75080090ff600bc2778041007e395472d8cbf19f632ea020c7d90fc63b8c2788ec2807f00640068ecf007e3b6c318802f09de000c75080011c6e1ffc3fe87fb14b632fc2f685ef0c123a3402d889523a20a5c3c387b51dc500fe0068ecf00063a8436b80411bdd00be0068ecf00063a840048cb5005e3b6c313803b11e6226c01f8e5500de06c4020c2170ad2157c3fd88bd0e4a120a01fc55f0aca473c28d85130fb61d2201dc18f0786395403691cf1c4d00be00c8cb5001a3b3c0018ea10012000471b87ff0ffa157c2b2863114b646642f68edf0bde182474688451c22016c475818f1caa473c461851b00761d22006c0031d42000471b85f7007e3b0c1f1802f1dc613c43df800d077900be00480011c6e00bc0e681d91caa495c6d9402f80823b6c0018ea1007e3b0c1f180090ff6017c3a48e551a4a174401787af052e0ad40308cce805f000c75080411db600fc76183e3000238dc310855f0aca13bc289818f107600bc01a8db280bf0f8c31080011c6e17dc3db87d50cca3b7c49f893d111244ec9038f4923de38447138df701fa0ad403c8893027239542779257271e36ca020c0031d4200fc76183e30c4200240008e370ffa157c3fd85650082395431e805f21be0acc92b87d50f6a36cc76f84ef03b24e3c8d4896480bf00643ff80031d4200fc76180411caa18f40c283e30c8e157c2b28ee30a2213c43df8d610eaa1f92020c3e3000238dc2fb81cd00de0104771938923524722020c06f000238dc0e683e30c4217dc31c8d250f6e149c0d9893d052e) (ReplayFast.packedGroup 6 0x4bc557427b85960cc41bf8277a97e234439e85da84db1cf4309415780d2267c0ab80c105d61e4c3ea89ef0b2e09b49eb827684db0b2c2bd89bb13ea0d3c136862e82af0a0c4f78069133e176400b80290bd60bcc16583310312060c13d87a704fa183c310837f297e234439e887102ae0a4a13ec2cb068e278c1f889ae84f70b2c4fa862f04f609f485b4283859601a42cb899f0bc217ac14187ad056a1024272827d09824b8432081871626082446793e1148a18b49fa44e585961024034899f216e041c13d864116260d54104841d119e150c962440980d2176400b80290bd60bce3b88117216d0a0e03483790f4e18ac179828304ef179c2f085d90bd615f420482770c3d0a0e2cb93d70bce17842ec85eb050615f4260861f09ca09de25a82768bb721c430e45198af60cc41c082c527ed0b8e05980b514f108768ed93ee823f0d1c09d4069843a267c4f7857b00d2047c30789e905c60b6c4db8347135e14642ebd3e913c5146631490a113650b8e4f7821d133e01a408f860f0af60b8c2eb8347064e26ba171d52d2181047e014801f026a0cc40bc899913aa26941a985930bb6192c9b5851904be233c468811d023e42ac43882e28bb727a416582d50bb626ea325c57b0662192c4c585d71011192e198884f26d62692136c34704d90fc6a96891a860f06240c1921a843b0de410e816c84db26bcabb89e2843b01a49e0806906ea17ac1bc80c10ff617642f08189028609b4064801f00524acc183830880d327bc4fa806901820874165899f030615eca9e9541058b1cf446883f1052104ee0c48183051a04ec145421d80d203044cf85e1030a17ac0c482c50ee61ed417585df06160d1c15f821d16262a0c2bd8326843b00a400f81350182177c1a3899f030611cc57d859114fe060c4cf80c108e60d542ef83470616061400b8187004a02cc05f8f5727aa05844678f3b214e209c36b821d047e2a4a239c355066215ec23942c580d203044cf82c5068e27bc060864193ea18be1aa862e858b01a406082c5133e275432089ef06aa0cc42bd837f119e429c95e909f14e919065898aaf15060d3ca8393ee8c5f0cc40c481830af652fca15841c88e752fc96c841c858b061417582c480d3267c03489e90bd617843d5818508e60b2c162c2c3058911ce4fa83550c5e11cc57d462f93ea0d541988189030615ec31794bf083a1cf43a2810715320a4c1a3832714f918be1aa847280d3267c1988189030601a45898aaf162219041a7835b297e234439e874510e22a749d6810705260d1c9f78a8280d30cc40c4818306aa192c10488cf11a2429c43890b10c5e4b9457d8069297e4eb49df90d90d1e1cf408380a915320a4c9dd834715ae02e453e464b93d20b545568aa50ef630fa320caaf05aa2c42317caf9257a2aaa316c3c7000518ae2cd93d68c53166c9994627a1f65562307c1430c1d188e15988ce8c430d4c1a78a328c3f165c29685c08c3b4eb4309c107216d1846001938a8c1f1fec1ba90e08bd317a44dd46038a720f9a2fac5e70bb2061c0c195170d960852161c185003e00a40c48135299e04e2138caad14ea263c551426f88e248120a8ca210d3e2802060c99f04de054406082cb0706234443890b1287a0b0c4e6426f84e227ba0a8c0c1071626fa060c0c1002e00a408b40c1818205ac00f80290712054409a82b102c626ea060c27113de26dc13885f5137e267c4f180c1139a09bc2fe89f484df0ce40c1830304de26ec46893f28bfb55042fdc8d10bef21c485882c284df42c443883390bed03062f385d9002e0094222869d016a03043658f5d1e8209bc40645f5937e267c4db81830bf627d42cd8303266617d41a78351150d17ee19c954111a221c485885f78e6632622fac3390b360c0c2fa887111a20dec16689ba8beb50f44e6840b8a764f5a200c15302d90ac60c281890815054629d857d0b2e13040a885c1080213920a8c5350b2e007c01492e102a20ac2200c5d9002e373c200922127760eda2f9c599274117961a983551495172e2be853b0b8109c629d80170052045c2c0875f09ce09c4ac4445d940202dc508427188ba09c22adc4af0b8109c62c085d9002e1d7c273827109d2156c1db84b50b811176687875f08ba13a21bbc017004a02fc9cf951684e3179c2ec90f51a1e0d2c367421b8b024f5c25986bd25e5058e2ef8163136d08660c2818315e627fa0b1c5e50052005c2ef81170b96060c4cf85f3137e0d3c0b190e10ff2380471689ef04e254620b1c5f3137e1794014801f02c627d41ba8373026626944d990f513de1fcc10d89d50242086210dc5a11f19058e2f989bf133e17940c2816313660dc44d285f50b2a0d3c19b91170a3235648184163903617cc10b837702c6267c2f28029002e177c08b821b0beb43d44f745f3933e179401480170bbe045c00f85f306ce0d941b48133136627d410d94d513dd086e3fa8337027e09540c281831f9240c48008fdb04e20a9410d90c08be7172c2f6ce7121c117a64db82cd137d17962f282cf135517962ef89b68b97005c01485df022e17944db8029003e050c2e581331cda06140c185e904d6384c14d8e288bd337f414d8df88bcb26ec2e5c3190286061400f80290312172a2efc18903061d9c14645db8bc206142f58189057e0b141b787aa8baf27a44db874513dd)) (q (ReplayFast.packedGroup 6 0x17840b9870304360a0c0ab818503120e2c1c3838905620b042fa816f02c205940d742c382e6093a10dc173223e086a15fc7fb06de438210dc157043605ac03489be8437061400f80290312086c1b782bf05821e9c09a421b8bce17840b987030bd6176466c828302ae01a410d838927b217d20bcc2d3137505ce1418247137e05e4141824702ae01a49e0817282f30a0c123815702f22afc54a8b13058608a4468887106ee267c36093bf015235420bcc28302f2177a330d0ab058d177e12389be82f3055c4f7815700d2550446890b110e2233c853833305060b0c3fa870503ea267c09f9309277e4eb48608de30152041c39e85f90d1e0c1c4db874104d2231433f86a7129635440bc8adb133655443308625126100f62be84b5007915962ef80c085070a0c1c483870716005c01285650d5e438405f8a731bb51abe0c28e5503f639c40e48a528acb15942f585d90bce178466c8283070e0e24357838b030a034c36885ed21c239540fd81c914591b465178017004a02fc4fd86bf8166376a357cdf51bee43822b2c143030a005c012828307160e1c1c485ed21c202fc72a81fb1bba07242b24283850626fa354c08f1b65157600b8025017e05dc1c3838921c215746ee46a58de651ba2f6c387071217b2209c4a10825170e1a385c28d2f438cab9427b830a28cc516827b14611a560478d8c89db15cc22f43b5898214b428a41f1848a07c429882f102e9018e26085310b3e0f3403142f18afa17ca0f8d3d1025204b494794ad01c60dc437b84c10a62167c276823f048a0c740c381ef03e200b4178922f0f1a1e5c246803b038a0ed4ac542f1898214c42cf8511079a071439d803b0cd60ed43f5936105e113b627695568d1b4bac996882a8cfb196c04583fe8ccf130c1be466581361d8a22dc59d02d911661db845b08b246da331c015002204e2330c3550b1a4e6a32fc143218d02561f580948c5b08f4316461f8afa187a301c57d0c050f3e0c483ce83570d8c0d546558b0e1da2328c6b52805193e0008e2c83f7000471b41ad867607ea0bec17d03590a6646b8298832317840c842a18fea0a82325c323283119061b690d48c7b0cdc646418f8b3e063a317c35128f118b631e954c847705ec11d46218462320230ec33d276d184e05b9476811b0bac04645db86964ada088c36f0221175e2d08475105d16f62d08589868a0da423c455f898214bc224447988f23e6228cc0cb0b3e52ba27fd2cd1f1255ca272c575163511ce48092cc88bb15cc5b2441d86d24cea204c18703121fec1b4832887ef1fe486243f1a46e1b5213dc6df0352410210dc27b04362a2a1bbcaeb2612289a171c58d25ad09ae19683f682af055c1358176858b0cdc8f6428386f20922026c3c70099086e1ae8a3482af055c162826b1576282410d8ab906ee17842ec867314b2094432c939f156602d47b7426b830e1fe41a28189070e0ca469c89aa84370ddc3fc8017030e007c0c4821b02d60d1499782450dba1c8c1c3808f1b020ca210dc2830616055c1bb821b15664b54162826b0b022aec2f085eb095a5164301861f157e1eac5588ab70ef612547b4428382ae28241bb821b15664b5453b93e510ea23fc2bc826b0b021fe488288150d1e4e742cc84ad0c06170455884d3092a4aba135c2e308b9086e2c086bd09660fc410d415782ae0ddc2c082830b7e09ac35e83f188d20d3626b881084d709ac1c188d110e22734a35899e85070de40b6859d02ae16049d0426b858a0a0c0ab92d5058a0de41bb87f9030e05b4135834927e90b0e1aa83511529059e069849b28e251aa0abc37902da0ddc2c087f90286167416182cb0706234443881570656059c4cf91ed1399059e9e5843b236e21ea0abc5e70bc2183c0c387f90286062419483710e06059c1bb8379058a160400b801f011e055c7b98fbd01ce3cca161c14306f20b142c087f90bce17840c381890586183c194837106da1c0c141815720b90b0e0a1837706f21fe42f085eb06960d241358f5f135e093405980b714224e2c38093d10f560b0a135c029002e045c0c1855f069a3d547a1826b15350d3616d89b6864f19c432b8f6e85e72a8c5758a3b18de2b5a162c40501810ad60c281870b79055e185834d06e20db4882824d02ae1b241988381119e2344853887128d62a3456e8ae315464c1c575427d894213fa13dca8b157228d48548abe84ef034c86b4157940a286c36f8a26827706141a183871caa394c870405d830a060c02e411f8312060c1a3828a80d301a42968069133e055c13b89ef023e09ec0c28189030609f4239813b056a0c2c16087a713e90ad60c18473056a29d4557828907e22a8c3158aa8856b0cc41a78c3b058a52fa13ec27d050727a416a89ba84fb06140c4818302760c2c77782c10f4e09f428c427b84ee102208fc27700d2176400b80290bd60bcc4f78157023e267a13bc0c102ae177c1a38069133e27bc4d78597051227349eb85d682af01a44cf81570ee609dc13d89ee84ef01a42ec8017005217ac179899f00d20b2c198828313de26941a9827726d50a0e4cf82cb13de15ec19389af068e18bc30789f484f7030417582cb018215ec2cb8331003e15f42608767298e0fd428a81072232234420e858918762aba0abc99f00d227bc13d834d02ae165c2608515105e09f61a783550bca) (ReplayFast.packedGroup 6 0x16649e880e327b2086437f95610a16000c2b644ed8a4627aa157c603138e268424a82ae88f3054c91441c3871a0e440e1447586320c440c9437386e6064a22dc35308bd112e86c82db2a5910262c085c087bb52847a243d788b617021e1c871287d0c6e18d89ce81bb1a3c393409d8752037439e942f2b161a3c04e8fd687131cf4405868f285d0c6e1c683910936070a172c13f05c90abe1c6839128d615e415743078752503402a86c3280e06da179d1f308a90b961c983910af202d48fe42e1a41a31aa0afc57f0ab503a60a083930722153c442887902be03a40a742c38af615dc50942bf8d3a378a0e1c69d038509ee13d890d2ae50ad62d192e085630d048a74105820a0442152d0591e5e073c81e42a3926a0f2a13bc0b504ee514a14ec227053743f4162428786ae06a410f41018aee0402141c3910726232a13fc4a5225509ee2a285430ef613ea138c33f12b103762c180dd2182041c4c48eeb250108ee358803a846b01f487542278ae2040200bc369068a161c00b421b8ae61fdc2d74219894a1b52012c69d004907ee2cc84a5248507e6250934e80a718cc7e9809b00a507de30686870075005e00b847883bb005c2c441d9802e16f20e2c0170bad006600b80188377005c22541b7802e0b920d9c01707ad06c600b8474807f005c01f4195802e0c6a0c9c01707b9063e00b82868313005c11d4187802e3e0a0c2c01703f1060e00b81d882f7005c0e24179802e25520b9c0170375058e00b864082af005c0db4151802e06ca09dc017036104ce00b81928263005c0c74123802e05ea08fc0170261044600b812281fb005c08840fb802e03f206cc01701b1023600b808c8107005c0414079802e01e2036c01700d901ae00b806a80cf005c0334061802e018202fc01700bd035600b893a80ab005c02a4041802e010201dc017007500b600b802c819b47a440a40c38b0e353a060c1e32979027e18c8561106101a605c944b27c9010e83782e121060fcc7954035844e40c480081cb1e2500c60e4903c8053416481881cd200100962bb845e803f03545818fef03a6407200bc185030e00c400f8245048600a401a86f7013e010c51a8a77157e005c21d84a7004a08d469e886f27de2822012c09f146a0ad49c08a9f18de2ada00bc031003e0914121804314ee00a40ab85e70bb2005c01286d301862acc35180b71ee1010e01a8031003e1bdc04f85e500520ccc121815707022344438806900862a0c9f78a2680d30ccc37b809f0bca0e0446890b1119e06140c38069019a34f41b580c104e10336541898f15d503060a090a721561bdc04f85e506661fcc3828217274a4f7498e92f10546033431288c50d021b9c4ab883f131e2b8c0f882f2813f06140c383711f7501a651d892b145d010e014954111a221c400f8031048651840218a2f27de267a021c01f094e10ec0149541119e429c855835500621bdc1218185030e165469e815d27ba0acc1b58235270201a4637804314f901a65538aa509ea09fa021d541119e429c9ee83550b2a42ac0ae93a50282235c48088d5113a0ccc3f993d318de0a8c1528af114c623142b985b109da07dc07581dc8053055c4f7401f808600a42d5817508120e2c0c28017003e060c4d5808f044d010e01480430b5600c40a18069157209042ae8a1a80d300c41b8814302ae00a42d585e70bb201a41c4824121c21b342ae81511dad01a6a97802880bb1a7c85a40438b7200a201ad10f006100a60ab802300ba00c409d8173023e00d402183710051010e0c18e350bce17842ec85eb01f601a40608771136e2af455d8745204500a60ab805d0062179c2f085d90306027c1b5823500522ae455e93d90d962acc34e901e805306140c18fef002e007c014808f026605e477d8fd52002074c17b901d0fb2010c812411f82ae01740b1403580460174018813b02e6061400b801f0312060c0fd80352062089c47491e322e2047c2f44035806207d401185e10bb2061400b801f0312060c04780d51e1219cc33a87df0fc6483c01a87b701820bac1e98307208640ec822825f0cbe446430081951fb2223427a90ee83f700c402e81fb06e205b20fdc1cb00ba00c409d8173002e007c04785e70bc217640c2818301aa36c433980fb018105ce0ab8185002e007c0fd8e5502c6072c354416380d2296209dc25100bb00c40ab85e10bb2005c00f838b0712090404785650ce6017410c8a6b14a24fa453340318bc2176400b801f02e60ac4161838b071200c4011816b011e1594339805d14a629b453389db145900c614182c307120e1c1c583790bce17840b982b10e06086c09d82bf0ae610240188a9514da06a45574031830a005c00f818307860a7414d918b04f6050c870808f02c600c41138a6884f709ec5204409871639b42f643c3950e0554554427d86be15cc13e43778a5a4f2a158c2b102ae01a41bb821b030a005c00f8183153e0e2c1c484090d2a295a1bbc1570506086c1588069137e007c014838b071205ac204813b026639b414d8e24857f086c1418157157a2a4c556813b035229aa158c17702e6055c0c2818307160e2420480230c1e0ac41e18d8c856329ac2fa8a52843705cc0ab8185002e007c0c1821b0bbe0e2c1c482b106ee008c474860f057e363452a8a6b0beb299c1d08a2c8bbf086c0bb43778bce))) (q (q (ReplayFast.packedGroup 6 0x2f3223cc3390a55114e29e809c8743248c49290a72162209440586d701b905060a0817487130e24404427b84ae4b720d3c2e904f505065f28141034e0a1e8878bec834f069c5f58b4317160e845f341a782823bf45f6414197ca05041438241034d0f762508be6834f069c2b983dd089f2e2c4ed8be687bb31a40aa8c78850f091c0a0cbe5028216345f58b7508262f9a0d3cc7b1a36276c6bb4141848a0e1c1c58beb16862dd45c58b5d067a4cf406981e3028222045d788af050d05061b081410fea4cf406981e325961dcc0d3420f85ae06a48158c770ce6181430386090c1640b481790271fca1a743a2820e835703948b781aa878312b403643938b4a0c6a1c8c75d06350e362c390db08761b242b6808928c90c6e417878b023d0bc61c5903085cb0d5485292f6858708d439342838cde43aa0c4d3bd032901b68c386f30f164ef403681890cd61c9a13dc34104ae4b740ecc87d13224f74a87877302320392049c53b05e1010e049804302ed05c60cc93ec81270b944fb8093134e0e3428e89a102e227c419f87f3058615d409f839307220c6c13d854f11ee0a0c1ee88791312249408393bf2182202c2d880a90e7a1a3c24792ed03b10e3616189a10aea0e4c1c8817113e21fcc09f8e3101260b941c68a4d0bb2050c18d8aed2716000c1d5c52f0737128c04e438d858626842ba8393072205c44f887f3027e38c413dc7fb04f50c6e4d082c30aea12641e0427b8586162c0b889f101260b944d083ab13ae269c0a1938b0635076616193c109422b7a0b8c2e513ee024c07485a9134d024e4d082c30aea024c0b8827b0fe627c20b8c1710fe60e320b8c9a1027e0e441c982c30aea163c47b898903b205c439e90c1071b024c4f841d98586163c049810707ba27c20b8c9a10126178428e84e9134204fc1c88393058615d42c788f71312024c0b8868f1bc6076457383a9245a2b34260851f15f907664d0813f07220e4c16185750b1e153c43c91ec82e3268416185750b1e0e441c9813f0a9e21e40a780a90a3a555414189250b62123c47b898901263dd40b88de323da2b9a0b8c9a1058615d42c78391072604fc2a78879029e0a0c49285b1089e273a049c171012616141c681d913810e3617289f682e3054c23c40938126054c4f580430735024e0a989a1058615d4021838d04f6024c0b8438d88a60b0a049c585071a024c74584d71d81080628e820085cb177c4d082e529aa16f42f0c33f13e116f64d082c30aea16f443c814f0152053408382e50bbe16341c9839126ba24942d8848f0fea04fc718851d11ee2624a6a89f12182202ca46873d0d1e4bb44e742e593420b0c2ba839307224d74492899113d6556495c89d7137a17841b0835f134e0b949e889b48bc32684161857507260e443fa813f0b1a38c44f58525138e4d74492955913ae16c4247851d13220b822efc9c1058626841c9839126ba234419886ba8bb30b0c2c5858d15fd071637c81c48baf0d140c245c58b0a015440845bd93420b0c2ba813f07260e443fa858d0a9d165e1b485a5046e047c332882e8b131e5c3c6803a8acb1304a6143dd934204fc1c9839107b9154621d93fa835f1bac2a8411187620ecc0d980d9022206bca05454586a24c22291c3c70876128c62e44fba14e0b82276c5a300ce05a222ac4a3281900662608527087653f400c8fd6840308049c042e1878e209441186d70ee60b82229c52113ad0eae4fb8efd13c90e3ea4884290756048a180c73d08350b9609789a68587010c4ee427b87260e440a0858f1c61089687c89270b6507762b9862711b5036606c837c8387240411240d9898a0362074c58503b9010e02189c1038627dc0b589a7008227c407489d70fe6050422387730b36180c1c9838f0722164c4e389a10af6153c14188851212304427d89bd261e13b20e1c9a1038609ec4f594d50a7605ac17293cb05850b962a2813f0fea0e4c1c882e50b22153c43c943d13e109ee0e184550c0605ac22989a7071e04fc13d830088ab03a44eb44538a46271a180c7f507260e3c1c885910ef62462172c7f501d2180c56382e5147d03a629680e885e71b049dd42e5892a16542bc82f281d303a40e1c043138103a62a2859701d2070c2b289a10af20f042bc816b071a0e4c1c880b508aa240c47f887923da0c041728a470b2a2c52172c16b00820b920e1c0e90a8a26840e18579071a0e4405a8455120621e416289f1124226e2074c48f0a8a165c301849b08a615e424a8ac91dfa17040b58581092a28dc5668ad3261a16541b0833f01d1114e24a8a0c85e70e341c98391027e02d417942e58b024cbc2e0868f08a61fd42c482e5095a28722c4c595095a290a229c38d072228a4586857925aa114c2e28a848acb180c2b284951dfa2b222b2c041088a0b0c77e8b09143a0f061c683910781156e1c582c087bb4eb42bd88f885870b0c511857915cd0abe63b867084db42c443893ad04da4302021c603138e11e4157855b0b7e16ec30181430a160f742ad82af028610ec2df85bb0b32180c1c6838f000615b433384cb10f63d1483386c100c2557c31a920900850f7621d859906f2180c001856d09960f7443d447988f2269a1dac59707690b1e15982c68abb1bcc35293bd266e07ea27ac4f527b90abe15789ce8ab70abc2a2d3cb139d142e21d857f0286) (ReplayFast.packedGroup 6 0x163c9cb4627894212645ee419d894206722edc23d0b93095c16444858d8e1ad401d4287850e00b215ac5310569076e0ed82a4843312142d9412d80023e82053cf29012a172483140678e06001c10c405b825a019c02d80a68b9f2ee41668ba68a2f1c8c25b43dd8b5612dc2e382f0877f19a4336803a860f0f343cb8516860316cc43380f485e33caca088fb685cb1a2c32842e1898205ec2c483b12b050a1e02d9276843307b410a419fa5d64cb41f4411b89560b82058c0b1048e017a058cfcd00be090405882bd0b0a176a075c58d17d902c659583dd0aea2fb45c5813d17cd021ea6a805f857a05dc2c0805f25aa021c35e881109664ec42cc9279026601460288f44810f05b40bb805f057a16642c084ad0b8202c496a8649018a2efc0498167010e2f640cf910506160c3c10c80e30dee03ac08d421997b2021c1808b7527be2caa0cfc2bd02ee017c96a80c5016212b42cc85810b822efc04981670d1e180c35b80870c9208649e880e30dee121c8899191033e0be404b8af31eb6125465a40eb81c61bdc243841105f23d6c79d80eb1dc90866362830116ea0dec9ef88d1185e229c99f416792420af208dd567047d02c602f80ada78205b202fcbe702da017c21d8177094a166415e85810236189c071850b01621bec056821882372efc15e817700be046c0b38bed06aa0a1c5ba94d7119e234485388ab10e20b9417893450a864bdc5c542f1887612942cc8c2f01824c1c0658c3904324f641b6863b02d21c0cab086b128190b966248cff1a320cc41729344850f10ec2cc85810ff2050c2528189a1b61b243694167857a05dc02f8581078a4e7c285824c823716040c740b187921bfc0fd40ad8a720c1a043cbe905b62e7202fcbbf00be0a1c1aa86a680bf2f9c5ec8bbf0236017c1aa80ac80bf2efc05882f12612312c5df82f109360af40bb85810d360934984834b00be285c6178c05220a30e4069868f010d046e15e8177177e126c2c084050d8a046c1aa824d26120e041a58c2f11aa441436f896282372efc08d8189189634740b38c7c83130af40bb85810312093208dcbed057a05dc2c085db049902c65df82bd02ee160412685db06024c2462540ada6122caa043c2d50b9e0e0c2a188cf11aa0efc8558863109602b405881590236021a36dc687091104ce21d873102651b4e0448f448da321c4a3546cb914e0cb41a881e319ea51ca362c331065a30ca310c621047d1aee32c92e31a761f32357c3550aea427a354c6c50d6600ea353cb2b26122f6234dcd191ae21514624464d8c9a1a6c38944f189e24f72352c5f909890406a1e90fd020118161aa9308810f03cc38992e3010e195c302431b866e053a0b8c5a5063620bc04d86c70eca05c22f1c5d50bc5014e3f487ef00a60f7a34ac68f28c9183e24d83be80db129c036430186aa0c02262c60f23f50aa60be82a882231fec2d4837d098a199c1ba81108d03246c8be897a8bdb231c2f6454faa1e4c74395862501a203dc2a785ec8cff15cc2d890fb125519ae24e934e83b7076ca20465f81a6114a324c649016e02d460f464999fa02cc621446f8b1e214423742bd857a2faa17fc85f10c2528c43882ff23d91576203855c8c83025c57942bd823e0af43248bed0c822cac2fe8bd88c93443c3208bd91716010c5954641931e2dd43208b8b16561ce41218be68c83151459545eb8bf21d3c4b785ea8c4f038c9ec42e58a860b9230ec6a70c1f253c2fa40438bf608a2007c043001d1816021883882fb010c0be4601808620f22fac043120917b602189168bd7010c48a454f80862102227c1eb02e50bc61a9835118d10af65df82bd048a0bc215ecbbf023e2e2c59582bd089e05ac5a180d31dfa2fb433093a4889f2e2c5958bd90bda50f443790ab1dfa4cf45f642bd823e2efc5c58b2b17ce17ac0b58b43089e2fb47ce86d7057a153c5e642bd81a60cfc2bd849f216a0af422945eb97162cac2bd8bd90d3a126c2f585ed82d62d0a2f5c0b5077d17a692f81348bcf132c1be45e5892a3cfa2f0c69d09363e6c38782ff05f642ea2dac1e30c39101e2bf84af0a7e101a2a7c4af0a720272229c5b5277d0ffe86b93a4855f181415743c58a7e0f9a1dfc0d301e2217c43090ab11fa4b04a29430186a2347208fc11f02ed086ea2890cb0271047e08f8be48283095496d411f82822fac08f821b16561bd45f393e928722dd210dc11f17d605045f6821b05e32f9c59593e904822dd210dcb2b0b1a086c2a78b9d053a51845ec411f97d60504180811f17163bf4595804317ce12845f489d30e722f6421d858305e216cc492892910e242c447a884b277e43046f1864901521d0c39f868f0d22245c1df846d11e22f341ce865707fe0ff404383c485e314741cd87f6853f507c14f411fa92a071c5c58baf023e2e745ae81a9059e0bc208fcb2b292a2ebc06485a91f660d9c1778efd17ce12849f48b7516ba06a481c811f22220664928803486032fac2298bed17d62cac10dc58d17d215cc18081010b5e16c410d8bd90bbf14742ecc48f01390c064918925214e21c485892bb275a236c8608baf020e0c045ce45bd813a1fda229c57317162fb4229815517cd114e595858d0a9e2e7414e8bd9094e16f424e8453179916f62c6934f048e2dd22a7c2ef048e2dd49a7944d26a2127439e851d2982)) (q (ReplayFast.packedGroup 6 0x15540188679078e121c21084170a223f3c2714031806254bc12380070b563ebc2aa8563012e0f1c24384190846558c8ef935a806316ac0b7952f048e001c2d58faf088615a42b585550b3e0d9c0b484ed006211c425b804b0a120ebc217404b86ce110c06a93130686191402585690ad615548828207019a1aa2025c38b008b01240484031aa5e0e2c12380070b563ebc221836701aa15549898015090e0f1c2e382f10416084402293270e11001e003952f047a091c23d80150dd600c480386790c12182c30383d30c4e015c80940318dd6001ca97823d048e120423d80cb0062021404b8071011e3d3c02584290a3a074c36e82188063001c240847b006214bc2184031800e11ec240952f047a00c412391b50dd600542e3805b052e3cac841903920f201247ef405b8902167c8738983238500c637580072a5e08f4123848108f63ed400d805b085a185c57986dd0061016e7da952f048e171c018c70d1e55006e1b481c4800f54bc1238015068601dc003820b0422006c905917f22da401c1c58af303820242003d52f070e54bc1238077236a00c41a185ab000e05bc000859f02864f340b4805b065204a40cb825c800f0054a97824700ee45b480391b500620d0c10a806f000e167c0448143279a05a41fb812912420972044d52f048e0e2c014808880ef167c018952f068616ac3fd83691f6a20bc0cf86f9036203fc0cc876b032a54bc00d920b048e0e2c03b41958df2167ca978369105e06c42d5834300621fec07f819926320854306952f0b560e2c0b78291022a13b207fd44302dd022636e8194808b16ac25b85c7008900c610181eb03da0c5c18e952f048e0d0c2d58089006205bc276838b022a0a2a044c6311f6a51ea018c20703da54bc1238015068600c48b691b50e06401c1e68639038203fc18b831d2a5e156c2cf82032a5e091c00a82f5249e074c36e808881ff080ca978247002a4f341c580fe8383161488240ff8ee203fc0e98279038103fe2cf85ab0a2203fc8cf40318b5600c40b740458cf201120e9c035231a00a2018d52f062e00542cf882f040608140f5824709da05a4284850f0a1a03a47da85ab0c4e00c407fc4b705ea03fc2128029039903fe17a8077806a0732018d0e51f6a0bd480980770061015e81c908520aa015c835403181fe3c9c018953283a31fe42c28ff2839b2c6c5ad8b610e722d920e0ccdd19c6305439c8cc683472ffc5c8813d17ed065627286fa80b73d1c09484ed0886016a0a5d1e31e9e0a42087c431085618248a040ff878e167c218947518ee47e2052cb6116a206845b3407b857608f403d80a481ab4f34a4484ec811355b422e80890b62249485880d5265632742378c6081ab32442378c5881232d945b38b1b02022d6a044cc9b08de317a039c4c100ee01cc048407780964ea2039c07300ee4b82033cb1f277e2e4a026c7a100750056a9782410a620052018c0311e1e072c814403183aa3bfa014c029006207440eb8fee80930a940ed8f1303a640c2022d013008a075c0e49036808b414c0e69028802b3f34a9782470686050c2d183670dd6005402283c72922012433481950d52154c40987d10bb901263ae87ed0fde1e6c3cb85890ec2516c26382b90891011600a810f2a5e0d9c1a186eb0b46050c123841d0b560f1ca48804d0c8e0efc3ff844128b6019c02284c10a6e0ad47f9938b26c61d9c12c8713091a439436b848f082e4d84274805b020e03fc05480350dda1c444b0896710e224040a586a70b61011622081ed290610940228049056e31aa033c62d23ee38e2026c015078e54bc375804d06ce520c02584290946123c04287ef0e7a043c123841d00ce032c0798861216214a42c6871c80cf54bc12386eb002a01341b383432906012402287ed0f2e10741e3804b0852128c033848f0fde22b42d19491091a07dc384903f0e32022401881d10e0e4102018c0312039022682e870720b101363f687970fde0f1c2d18143085e03543ff844101110056a97836706861bac12385ab012e00549cf84b70eba068c1ef8675009a058418341a38eba1fe42d181430fda1fbc8d2879b0f2e16243b086a903da516c2639443286a0ae42409562802b54bc04b86eb06ce050c123841d0686130403185dd26c607041ef86650fde16243b387ff0dce4e2c00a85c703462bcc384471d980243044038c470d3a313a38ccbdd17f62cbc38ac10117f11c4e0b0816e8e13311437686e58dca2d42376cc13198a33840808cde8c63443499292eb037e4cb4a454537878e14dc2cf84c125c2462415c86650e1117763f487ed0c0e1bb2026c7e90fda013430386750c621774098470f967604f45a3470da0aa52144c190391fc2073c5aa4709a8b6162237dcb5108de2cda376c59f0fda14448c483cd0ce91bae1c5952e899315a46358002898f131c264945b00751ba625084991a291b9e2c493f928b51b9609e8b668dbb128424c8cc48da7125c09e46c58aa64fc2353c58d182d0b8e25082e285cb31442928c4085c323441cf410f8ade168c0a18537188a1304a7382e505c2043c0bd469b8a6253bc170c5310f2e0b82345c3b3017a11a2336c43b094e120a1c7c537094e167c1e3866f071e148a143d0ab214e4e94a34931c81cf3cb40738f6c836710ec241901b036502ee14380bb005919460e78cce8c93) (q (ReplayFast.packedGroup 6 0x2fcc2f88bc084df095c0f5834704dd0ade09681ef005909ee175827a84030d9c100421b86921d849e182eb04ae5312035c34702860db4175825725ea544c146945b283a04b4035821a856b220c4ca931a85630d1c9fa42a7868607ac152c2e913590a8e1a181eb05d24a2a14cc2fb23d902061a387fb0ec24f0c3ae86b3010109be85888711dd907ae3fd834727ea07ac1b782570286516c0cc8197010605cca0585db061101d612b836d02860fdc0f5834728b601d20e8c37101c64f442d381d0844f0c74187828e8437113c26a41d183d208fca47807f0ad2086a03ac2eb0ec25074a89806b02e64062025c075221e012a03ac07517c6001c5b9811b177a0cbc1aa838111a221c49a98b28823701d4025811b221e2f8a08dc07504de2f742c6800716e6128408d40c7818e16ca0d1cb7302374d3c59440758932012c88781a3053202dc2b8807517f62cd4350934f02364f9203ac1a300963f34a568299016e038c2b885ab0b1a089c9a78925165e2c8c47e86a103a201d20d1c2991f9a012ca5680e3000e15c42d58b7916da2dfc03a858d044e1b5c4928faf11fa42c421a8555000e15c42d58177163a068c99380b5258d0a6602582978b5609140bb4025869e009208dc11b10e90a161979521060a065213cd2e3166d09765bc93e5165d068e12e81a284df09140254261893219fa12ec5710b6219fc4928fc71665096620e817484930dac8a74215a3c654220cad3e50172515204cc13f10ee4d12039c7730131012e0398b8900e6012c2ba8b288097001c039804b0b3e2dcc10a8bdd02aa2f8c59493e903290856039800700963bf45f1835f16e62ca42c6934526a24d3c437851d091e085211ec4a104c2002a0d8c38b1ebd06560748be080e71264039407798d631ca039c07300ee06c405b81951725074636b8457086a3eba0cac571032906c603b800716d101de039807703624ca45fc861b166506c60038b7d163a1ce45bc411b91fe4b0203bc077009606c403b800700e6163408d867f1725046e60c810119d501de0038073009601dc20e811b16fe07069948c00823701cc0038227124a21c40e0857102362c720e0d53923d9046e9a29329166501de003807300963bf411e81c100ee046caad84ab04b1046e2b8858d06be089c9e38923124a24a43b990a710e2218c08d81d100e24d1499482e480ef07040258efd00e601da0e0c00700e615c423781c1167108f60258efd00e614747e680778b66249443880070ae201dc68493452652314a03bc5b31252218c49288710ae253e43b981d100ee4d149948c3d26ae31420e8c12f279a0394065940503a2309c14e8cee83a342c4438943d184a4cac60d40778ae201dc0808cf326ae341a03bcc2500ee30720e0d329169506c677e8b9483371dbc08a819a83472c7415f8b7c827b1a743508b7c80e7012ca6a807282530e2c01a4073893206c409e81a3047a556c1af804b00e60d142c291050d56175c40a875708a224843fc85710b5604a49e341a3970e14945c8413d8932012c0d8823d068a16ac00380c50b0a441409e85570a2e3daa09ec5ab009601cc1a28585102a1d5c88286b70d5600ec490813d000e1fe42b894f902531dcc2cf83cd238605bc0a18367025204bc7f9825d088649ca09ec5b3124a23f402583450ae2001c12480c51bb616140e8841f220901ce02594d5036208f43fc8571027a14742c284c10382068c13c835f278e167c13787730a22050c003807308fe03141ee41a383462e1a137c26f04f32f5c0d1c525034509be28e858d0b62248c2b2870e827b04f40d885c70b5612dc003823d04b3155c0628f6a827b06c42e385ab096e001c09e80c518463daa09ec1b10b8e16cc4928871000e15c409e808e8363126412c84ab00963ac4137851d0b0a13042af80310362175a137c259095614bc8404259800e092a124c0b5016e306211ec04b0b4203a210ac4fb2a4900662978018840b127c33e4057a36a015a00dc01b262504b6142812c8223050c08842018b4a0e420fbc379054507b61b182b083b71ff433340b1800e02c20ebc59f04dd075619f83f483230cbc14c40fb81f606420e9c3250c95071619d8466831f16140c741c1892e12445e841b78b1e264443e892527ba4c74a8793a50b5e1dcc36b8119019608020d8d1890de21ea44c1810c833f15d42b88c2c832b19fc49586a30a92261a0a5c351166a2f8c9ef8b7e821f15d4198954a81ff2c7c07cc2891725035658f8b93057e2e3a048c35129ad023e5b493e5163d0226197898080ef163407c407196f64ae45b6406f931e300202dcbbd170a4ca45e34057a2da06da025c007049100e6a4d814a806f15c436940318ffe53da00ad26509d5001ea9782410062001c2918527078e128c2cf952f048e16ac00a8975017a0eb493f84690aa61ad4363801b0e0618e401b40158062001c2918527078e128c1e9952f048e0054277810f0a3a0e2c7e6823d01960d9c0b0804b09422d84024803500720a9a025d079043240e482a8fe10ca100c62d5816f02861844003c031000e025c038808f00964afa003cfcd2a5e00540038031048e19e4025c1610abd001e2d5816f00620584a97838b000e4c4c12385ab0096157c25b404b8b3e012c02488ad0576509a025c6dd16b62d842b886e4806354bc003859f048e00542d58faf0ac6) (ReplayFast.packedGroup 6 0x4a207ac0d7093619e404b87a51692165407a41b996324b3c59d40f5966209dc5c840d796a2276c59b40c186760652027c041009e2fec5bc8bdd068a160405b825d10de21d485588630b3205ac5a393a5019606e424784a901ea56445b0404fa9aa4cbc3478041009e035c5b98b8917c62f7c594835f0676030445280b32605035e0278041265e001430686cf0d0a1a3c06280d704222e5459a861b16fd084614a8f730dbe023c43a849b10963dac24984a9170d035e5bd82851721013e997804f000a183406280d716e62f7c59480b30ce618545ad40d7a65e013c002860d018a0a5406b8b7b09363dac254832716e1035e997816b0d1e0de406b891f16924f9424d8875109609e206bc581068a010414a859901ae2cd42bc93e50936426c43a80cb10c606e42548bd726962d9a06bd32f009e001430686cf0d0a1a1c3448295018a0844301867101ae3dbc11fc6590cae2d6206bcb3101ae2d8a108c599052a0014997860d0ff20844339823f1bb63dbc0f6865916a508fe3fc8ba316c634e40f642118b2a0d841b2849b29d217fa068c0d104a107a630f8bd8818322ac85381e30dbe0a84972931f01822eb45ec82631681075e2a28b1c83a30e5c5a741b9902a441430686cf0d0a1b6a068c24f004a03445e1834b06e62fec1aa82eb17b90346012834b06e616040dc8405220a03443478bbd17c62d6c5cd8355072a235442583c52a022f2a0dcc02506960dcc0688bbd17c62d6c5ef8355072e0b7c46790a7116e4b945ec81b908022d020dcc1e902860dc4a5693d107ee2eb408c825325a105665e29309166104c65e485451669040e5e2854516610346012834b21ea034207dc159170d0346127802502da050c1a58581220a081c40a860d0ff20dc406686a901a203ec26b83d681f705b41b88143040e16fc0a893d101c612a4a1b81d7047e06e41db40d1804a0d2c2c09105040e05b40a187f906e2033440a82110c1a03ec068824902a2038c09881d081f700941a58581220a081c0b681430ff20dc406686a9102a1acc40782110c1a16fc0a893d101c650dc08181d7047e03ec0dcc1b90cc50bfe5ff82df16cd0ae65c28b9105be2d42068c2f901a207d61e581f723020b745e241599776151459340d1a09a3d7c2269054804b008c01280d102b207d41878bdc83eb00940ac85d303ea034214ac0b7016a2c72142c61b166107d60fa8b7905122cba0fac69d018a3dc405b873916390566068815903ea083e0b58b4083eb2f740fa8be30482276c5c441f59652054c1a181f506d2166c223910f17122d6c1c5820f17be0c0c20e8295175a1a345ec81a902423f62107cb890af6083c7da8bd9289e21f443890b1275a430446d81070e7a4bd45cd420f97ba2d6c32c87b717122eb4346820e82b30a140688b2f287a21bc855815902d62d1a0acc15917f6090499e8b8e82b3166c8878b8f06ba034ca27815917ce0464296861f2a364b82142c0d1050a090415c80d0857f183c5ca42b985721ce44ed8b1e85731ce459a8b1f1f3a034c36b85e0850b0de439c891e81a32f840688b7d016e2fe409e85d3018a3dc2068c0d118022fe45f08241172603dc24d859504ee2cca068cbf917c22ccc1b4910f1726034407bc16b1695034606980b505fe4ed2012c0250ff603445f08bf9178e2fcc15c830317fa03dc5a582bf16fa04f41428b32857f0afc5c982e58a8a2cca15fc14321962ccc5d2946b05b6508207bcbe106a603da15ccbc7176e0d3c5f080f7a6122cca068c025057e03445ed82b91316213c114910f1719034615f80d10049003e07b800e84df0d4425f411d8e8a0b6ca8c40d185ca2f7418380d1171208a41a888cf11a242ac18b8b41061e0c0c5ef8b2904de047218bc0d3289e05645ec81190f4e0ed2068c2e5060e2f74187830317be1fec0688b410286432c594811d88962e6a068c9cb06660d4c1c088cf11a2234c855887110923dfc2e6877317b22d6c2c9865905be54140ae87cd01a204743a2800f16510c1e1728bdd049e0c1c187cb7327d22ca2183c30728722d02183c333175a0d3c1c088d1119e42ac60882f597b209b459442e58ff60b944c78b7905ea2ecc1818bf7061e2d1c183814321962cbc5d08cab28d50c3e1a982ea860f2e3c2a28b2e85eb0d3c175d309165d0b9619993151312262c84e884f04520bac17a82e528d62c7a17ac333262a262484e946b131e2c72172c30305ca07a419993151316213c4c4909d0ff651ac1c181f7068e4fd458c42eb86664c544c4909d0d3a15dc22f834f28d62c8a172c69d0aee116a15fcbbd057e2f0a0f3c1190ee60ed2012c02517c62cd45fd87391801009601282e503ce0bd45f041e783ce0afc5de41e78fea0d5419982eb17b6272c594813f0af64fa45b995412a7a117c46788d10e7a1a6434890a710e205340a7810701560c1c5a08143061e2e24a568bd90b224b9461f882517be1894395808d0bea2e6c0f394ea861f524c85b8bd8860f0ccc2bd954111a221c40a780ab015e053446790a721560d5422f86910d3254f42ca84f10a9e42ba172c2e517b90bc613d9462804b00945ed8be1177a2f8c5948bad2a82233c46890a7257a09b45ec402585e22f245dc8bfb004a3002178c2e505e20bd65e3860516650bc615f82eb8d3a15dc1aa845e85cb2f0c3028b2e857f1ce459242b997de))))) (q (q (q (ReplayFast.packedGroup 6 0x2f1a0ebcbc7048e2df206ec13d057a0374600833b094e15d42c181cb1b9a249443890b12ade202c05494cc8397147428f809d17ad03761af81430b4e04f415e858b094e048c9a3866d01be03740e5935103a314742de41cb8b4e050c2538123268e037c336813d057a162c19d857505061d9c0e5851d074237320e5c5a70286027448e81318006036206ec2bd01ba04c42908bfc8263162c9a840dd8506037409841c58b4e050c253938b024613220e0d0b1074a20242fc861c837314845c541afa57a2e0a091c6f10876076c0918061076252ea0cac5211655064e9f28b748303076c3d8408985960222035c76700d505fe2b9851d0a3e0e245934175813a2dc20acc1070152052e088950a82931dec9e4413d869251b2098c1e3038902061ba808082530554171856f0d1e441a086c5751665040e337853d0ece160c1d4940d0fca10a435686b902f103fe2c394e081df460c07740fb8876160c7ba916924fd03e61d88f44802b118c00a40f78d7a06bca3685c506161bbc41686330e4d03d619d932281df0694988846c81a321c4ab781490a8e1b2a066d30b22f1030621b86d90d26079434140b982fe060446240b78e8a0ce434b40ad963204845914093852a04f47b8408f8f0e2ed201ec339067e2c82012c3490325004e012803d048e004a03dcb230f0e2caa009c03d00f60094122809300262dcc5c481e316523bf45f1808f10fa0332047c33b016621c445393ef03fe2f84347932e802702b4009808f02d62ce2047c01306f202dc047932f0d1e0de40f180c1123d02de48f80f90676078c0ca86a301ed023e0b58b3a8027004c0478b6916f652d45b6408f8b2a034400983610b2a0a54997868f016e2e440478b1f170621bc43a85790efa42ac85388ff274a304441380cb0b3212b45c586d70912043421a8b87092a115a05bc3610b2a0a5405b40138b2a0d8c05c8b69163a514c43e8871287a47b4162945716fa0cac5b581070ff21604997825705d217cc3558b4f081e53cc194801303e502e61b085950172034607f945310fa21c445393e50b6a2cca05cc2950ff24cbc34780b7011e2c7c5a88875067634e4454819507b207840f68b80816f078c069945310fa220443888a710c622bc9f281fd01de087c0e58b1a815b02b477e8b7f03822e52056c041265e2dfc5ca8b350d1e04a2051cb310ef62caa037cbfd0ef62faa01ec025007a090c0374083856a3042037c07b004a00f404192d517c22e240ba8bbd06a208a446788d12156429c0378be325ca0bd2037c4ad2782187c0378b40810701ec012803d0106024c2008bc525aa2f1c59e93c117922e141af84ad123e50f443790a725ca187c02f4099867e0f92041c07b004a00f4049808306aa026415c84f9163d026608180990452233c853835525ca017c256861e81334b54172408381062e445a88397163e1b44468408388021514041409185a62ed2041cb19278204c2037d44f00bd01a6041926c807b01ec012803d012601a45ad8bbd16e62f7c16f839711a221c459480c501664fbc5f0892105f23d7a034c06916de01bc5e38289164901be2c0806916de2c949f2887510c62d5c3098bbb096a14e41eb4069812618a404880690c5201bc1aa9521131e2cca034c62900d202465bf835526122c72034c0910b0201a420083550ff202645a48b3116c6050c9ef81f705a60d245da91050492028c9e64099852a03141aa87f92a4205b46ed8b1b06e20b7c7af82f705f24f3412b834904550246314805f01222dfc5bd835525ca265c42781d08123017c034835502b2536497240698b0218a405b8b3527ca21d4454832f16ce0bfc9ef83051eca02e4347818d037100f603d8025007a2dcc5de8b89015a2f8c25681750122233c8538a1903d100f6056803d170a2da45ca83552a422c7a01ec0ad00d22dbc5e481e3007a2f1c19e86a3032a2c9201ecb6f095a166405b835f0fea078c2c085c1018a2c942bc833b032a02e404c868f220a20441a48b9704ca00f426d85e5177501a603480f503ad01a60eb82e50b0202b425685f3012616040f18295018a0d440a587f501f62cc403480d10d1e441c5d140fb81223dac4678495214e03ec50c853300bd052e59a8bff029601a416d868f0373441c5d3417581262f7a094c33b03c6065203dc07b004a091c012807b048a2ddc5ed8873171a0cd40f18b5f031a2cb405cc0b91e0a4f9203dc0250252090c03d8bb117822f6c5bb8873059a0d3c0ba407b825201ec5e08bdb004a090c5bb887316be4c045fa835505b205d69ef8b2c82532f6c5c68bc10a8a2cb2004c351059a0954004808881eb15dc13740d18af202e40d693de80f701ec5e08bf1004a011c5cf82db02ea1bd45fa835508664da45f288cf116e52b45d882550efa520203dcbdb008e2e7c5e0832d171a0d445f882db06f6234443882c5165900960128022809f095c1494025804a0344027824100f62f745978b8f00822fec0b58b47267a21f443882c501af24845d0407ba9aa01ea066d33d041d01ee0278241008201ec5c48be313b6083a03dc04f04824cbc347804100f61b5c0b580cd093606e41b085950cf501ee0278241265e1a3c020816b00f6033659a8b4d0af202d415f407b809e09040b58599265e0d142c087f9070e081c106838b01ae34e406686a901ea12a49238d2300f6) (ReplayFast.packedGroup 6 0x3d6067848f0b1613bcaac85af17fa074459840d582262ff2067c58b259a16c42b98bfc81831fec2d2848a801f003c0ae40b58262012a042c04b0b5602069cc813080d721c485893bf19da378a033c0610e4d01962538f4480730eb493f4035832a3122007c065001e0532017c0171f9900a6017840c802f00a45c08035007200a400b806700d62e3c5c494d517261ce458f406b802e0d0407f8b93172a2e3c2b9858d09422c7c9f485b116d2248c49280b1214e09ec0d74067805200e401a801700ce2e3c58f8b890e722e4c100824a80cf00a401c8035002e05241254017802e019c0258b8917162e545c885710932162c29085ad12462494853887125ca0a6458f4067802e0d040a18b95171e2e442c684a1163e15d49a785b116d2248c49280b1214e21c403992b905f62e0c0a6814f0b4e095c174810701524b744d68b9300020e3200bc5a9171e2e44250801700962e245c581b90ae2162c2d68925216203a406a4017971e2e4425085a9002e2e4c58f93e916d2001c05881b90b164b341389579124a1a3c39e887100ce05649d64039a78200a401a8b8100722e2424c8b1f172a16349a7824716d100e62d59575027a047c2c5806b172206e4123803880d704f4177806a80732c7c9a88b68806b00a42dc8b84806715d401c4029806a00cc2dc80290162162c2d48b97164215d477e8ba1094216c44928871216202045cd873901d22e92040d39f174a4eb49df8de32182041c054805b8d1e1cf40a54035806600a42d485b9172e2dac590935310ea3bf44548ba101ea2e6c00b805a805300cc2dc8029006a02c40408ba706be02140aa85751641021669f80b5186d02060588085010102d62ba8072806b00cc01a8ba70b1a2e845b581f9164100d601480330b7200d4042cb9717462e9c590957506be15d40258073173900d601a81430b560204098811e81032e8c5d38ba50a421dec1d14029806616e45cb802929aa2e9c5d0827d1749016e5d08b6b174a4fa459040298b7200cc5cb82470b7200cc5cb94d50b7200cc5cb838b006600d4024802916a501262d382bb0c5a19b201acb9b174a2e9c0808b20805300d47df80970cde00a201ac0352562012201cc4a1213500ce08d952f00b60dd40a180330b860a9c151811509be074c08240338162162c9e085a9038e00e404080850c4e04ec29080e916662fe45db8c4517c216c41ab877f016a248c4928929269a0c0445b8907018221c442580cb019e47b4a2b864d06120bf4019811909fa0ab425e84bb02f904ee003834106ea050c5fe81b50276204c9e286fd040e0a7a042c58b278216a41ba87fb0286005c0868bfd17f22edc29095590efe1284491890706fa044425c84fd02320c2408280cb017a065c08a8219010a0162040d3c1007202c42c588010ae6020431385b1124a24a44938871109621240ba943d17ba2f7c5d685210efe073416b87ce82eb20045988b2f16521a7497181cc82e315cc25082710b621a3c49283c328c902069e0800702e100e62d4837505de0e9c040814907261d9404d819900722bcc0e64171829216a40a180c9278a1bf40c041498b520dd411b83a702e21e441c9809707be1214088861882534efc6f180a90d29046e02d93c10495044e5fb8b7b27d22cc2081c25d17b903760628f6b0b62333414a892516522dcc8ce8be080f72cbc9a88b7880e714840a4405b80b616e459a8b2501ba1634081804b16522cac2b8849900e62cc450c8195022501ce0818b29093215c4025835f27861a3c17193c7165e01cc03d4103aaea04a459740dd964a037459a8b330206046c0038b1d02ea2cbc1c784a716362c9c04b849d2b1905d634f82e282072ccc177827d165e091c58e932900d62ca206ec143166a0374098811a81bb2cc459980a3032a0e8a052c569087d01d695e8ba880d7129c21d85a70286160c091876700d6491435c86ad0e4205e43f3406b894e10ec2d381430246040ca5b82c32489016e2dc806b01ba248402d4073848e086a02dc07500960af41af858d014a1474290851f02ea016c9a9934f10de12648538bdf1796208c177807282eb075c0808b73048e2ef2052c70506be16342ba955329f216bc9a886e10dc61e04492887102ea07942c685750b5e24944389351287a02920bacb7d287a2dca03ac35f0b1a012c2ba815517ba2f9c0ba8499269e4f1c5bc87870ef62ecc03a8bf682eb1c545ee40dd97c6012c5f6858b0aea12642d8892510e250f44908c00814b16342ba85af124a42c4aa987f5027e0cfc0138809074a1a92035c0dd027a01ac490813d02ea15d415e8dcd1246249449490a710e242c447a8bfb18020cfc9df93ad1012202c05481070e7a1a3c2a8950b17ae0e7410280a482eb248415e851f18022f5c25181ca80d705d4490835f0b1a1fd42ba813f057a0704aa994f90b5e1b8437186df0ef61e043c38925216201ac19f802710120e942f5406b9a0a35f40358d5283830af42ba851d0a3e05545fc839b17a105d6490858d26a20af428e851f0b1a15d40aa934f17f217645e8413d828604c69c580030033128c00c855e81bb04f42dc81c501ba04c45bf8247179104c61af87f50e0a11142ba813f057a075c19f81311b9a554ca7c8027124a1b843718781038104c6253851d0a3e05d436084a70b4e050c091809d0d1604c49a341e5848e)) (q (ReplayFast.packedGroup 6 0xd7c7e68017028600dc05a8131053a01ac15e957502c901ae2ba807317be55d407a806b17f904c65958b31035e01ccaba8092806f00f41af8fcd002e050c01b8575053a05545ee8bf7026201cc5f340379f9a00f40a1800b165e2cc401b81a1094204c44ca84731655052e19c835f1246249485390b1104a208c404880b0dc61b843c08747098903ae25386c10246028434594b701b3000c06c403d9f9a050c005814b029e002c01e814b166a162c0758b7f269e05449a840eb801603ac5e482470b16002c01e814b166a05c47e68017067215cc5fd84a112b216c43478925125221c485888f5277e4eb440480a9020e1cf49f5950b17ae0e7428f820516cd04ee2d3813a82e3002c7e680171002050c0cc814f82622fb2075c14b00163f3400b803d166a160c2b9835102ea05f45ff814f17da03ac6e685b102a3123c0e5414f9f9a005c19c825f001613040ea853111a24d8c2e7837e807b002c0a58c01166a15d401e8bc906a24e7c84f8b7e807b002c0a58c010ff22cd47e681432aea2fec01e8b7f001607e49c580ea807b052c0058c0129aa2ffc59a85751f9a005c0a180b12ab224942d3803c82973f3400b80e78296002c0258b3517c603ac073414b801615d42b88c468293002c0cc402f805e2e2414e8b1e8283002c5a64087810e194a096c00b1669046e0058b9480db01b4a14410b924a0ea409640e98e022e3a02ecbbd08f22f1a02dcc3128d6345201ec871063602a40a4403398560cdc688402b96de4d44592400baa5e443c0058fcd0b5203a2005c00b000e0af42c58fcd002e097c2d483431dfa0da43fd80ff006612840159495074e03243b986d7033600f41c985ef0b6211e44ac89250d1e1a44438805b163e065c0a7843b0762160ca8f405b84be00f42c585b11246249445b805b16360504591405ba16220243a0873d10e21cccaa7814f020e042c0848269015202ac0a8814b175900ae25080ff057a162c00b8193066e16c449288712162553c0a781070152017401582711012016c08d405d8942162c07f8193066e16c44928871029e02a4162892910962ff45f08583087604442a8846d17aa1a3ca5c40338016001c15e8fcd002e097c2d483431dfa0da43fd8bf90fe600f40ee8bf7292a0e9c06486d70339002e77e803300162e3c58f93e916d1002e7e68017006606cc2d481430ff6002c58e873916e60444098837d057a162c0b8400b9f9a005c01981b3008a00f43f980ff0d3e002c0f1897f27561284209805d0a9a162c36b8c2116560fa43d38b228367011401e8efd16f22cbc09f81e30fe63bf4a2693530e8a21bc5fb8c21292a2eca019cfcd002e3bf45fc8b7d17262ccc09f81e3066a00cc0fc93530196152c2c5886f06122fac610812f176d06be59981dd166103ae2c580ea835316ac099d46102dd0436086813280c7557c90440318286160c0188063098214c434d817b07dd066e3b9825f176e2e4c5b283570352050445d88af033608820cec77304be2e3c5b08b2f176606a40a0813f1176228c457819b83c2088c065944280cf129c0334141859e05020cccc0103ba2ffa0cbcb89171e11e45c9403796522c7c59a8037165d06565c58b9303ba2e420c9cb3300562cc20c0c521166105f619b892511b224ba0bacf3921864caa091c4a7024503662d380d882cf189c009416580962f62024d4610091056699c855c82a30d5c154414d8b4a06ca06cc14301b105263fc838c8277105422c4139891e16c4492812d90e242c409640db82e2036a096c1290131043e19a818d021d047e16e86ba8227147c49488f51246241ca8e8d1f07f9043e1678272821b129c69040e78932039a082d0ab214e13d4a874103844a13f2073c29b0b610376250810e80bb0cf402e40a58ad60292035c06b1249036e04c892480a7135c02940d580962f640c98b2a817f0e64a7940a188761152022c5ab02de097c0178045048254ba022c04504be0a5c01740618b06560cac5846509860182049c5750ae22ca2029cfcb09b20a42022c0d5012601140a1825f005e04c412885a70286076c21d93d101c61c043b3834105de551406d94ab01421b5405f848d0642014c0a8947d099e540ca1940a1a8760284082943281b70d041b8814304ae4bf420d828d2a260ada06ac0450b56033ea6a817681273114313804b057a162c2d8892510e2174c06281a30126040a05fc5a722ad0286a9f943a811f2db495e8b7e80eb01d45e4404584be00bc14b804480ff45840478bfe808b097c01780e301422484089825f005e0114067892510e231142d580bf02ee090406a40458142189c08984ef0b5615044908c450b16050c12f802f02ee0d04120838b018a0374aa284230842443c9e880db00fe095c0b98115135a0004117804480ff13bc09c807f008902fe0bb8241018a3db414a8b29268a2dca050c25f005e4f4405f82571242044c12f802f06e2050c2d5816502ee0d04120838b01aa039c95080a1025a07b414684db1d85039e0a1837104ae4764490810d02e604541d9819b135a1b34000946506f902fe08984ef24a2504c331892104be00bc2d58177048202fc06a80e70aa2150206ac52101a9039e0738fb882372ff45fb852b17bd044e089804b02cd044e09e8166821b07bc93b41058baa17443da40f581ea03fe2b9810c819f311406795590339) (q (ReplayFast.packedGroup 6 0x1ca025cb7d03f22fe2024c51d0a3e2f541d4804917f219bc258842901420f24356817b00c101262c6800703f203745be8241178d005e01b80350b1a00ac019802716660ce400b80b1057a01241c780030ae6163428e8b27093a16c403385830982249458c90b10286168c40491250e7a10f41f7869a80932c742098b2e802f0ce4003851f164e005c59784b102fe25fc08294611631005e2b9858d0826012458e8017164900de01a802b0066009c28e800700960af428f8037053a01340578b730d5e016a026c29d0b1a001c0b38bdd03460374120805c806f16345998b29164e098424c8479163a2cbc3378e6f048e2c9201ac02b0066009c00380e7025a01c401a80b1057a07c40058b7f27d22fea01ac5750a3a002c2c5851f03962f5c2c1848f09620ea42d880db17f500ae01980270a3a001c01b85750056163401a804d00d60af42c184c117fa0eac04c89250b62123c24e84a11aca10ec0db94610dee01da035c5750a3a13bc3fb8bfd0b06042c07a404d806e00ac01a858d0a42149405882bd009a0eac3a2944d16e1013600c8072806b012c01a82bc805700dc005955b0056039c15e83ab180100de598818100f60af42928080806b148414e8bde806754bca6a952f068a001c0138037048a00d42ba8033009a16340588085010d013600584ef0a4201fc3298bb50942561a019c0070016556c01580e7016200ca01ac181016201ec58e8335030200d40968b231662095495c82d10a4a26440358b26806f54bc00382452a5e0d143fc80270a3a00dc2c680750162023c0498587010e19540264087810e07e4a9540938096059c9a78b74811f01d4a9783450ff2009c28e858500f6195401a804d89823f340a1812f0b4615b48d3843d0f520132040c019164d01ee0258b2a80eb00dc2c6952f004e001c27785210ca62cc40fc824116f500dea978345004e001c005812d2ab6005c01580e7006700cc2c78b4d09460362019c019001634040fc80868057002c2908bfe804f00cc013807b0b1a00dc2ba85af124624948538871216200ac03a801711b6020415e80ab0b06075405a408180164d4c04740758b1a15d42d78923214e2edc9a892bd01622df2015c58d0aea16bc4928923214e002c040873304ce00ac03a80b081032f1c5db82cd04cd01ee019952f025a15d40388093002e035415e804b098214c42c18099124a16bc2c780310281009e01985ab2a5e00dc2ba833701020bb4063858d0b5e249443890b10636553c054810700f6005c01387330c7a430414a868f0c9e1cf49a88b732a164fac0d283b107662dc47fa849d202638ac09d816e80f71634003935100f5031e019952f006e02042ba8071002e035415e804b098214c42c19363013225dc0a040818aea001c04080930b1a16bc49290b111b6090405ad35116f5024e0a480b100162ffc45a8b7e810315d400380710b1a16bc4928871063602cc03dc24116f901c60058c00806f54bc01b812d002e163400385ab163a098411e8b2902662cba01bcb330067031c2c680332a5e535401b85750b5e248c8539351002e01c201bd4d50b0a005c1bc858d016a2c8c5988093257255d44ca81c300f500ce063858d2a5e00dc14e9351006655d41238b72806716349a894d5068a16ac00b807b16e61284019808116e900ce5bd858d0ef603ac0194037aa5e001c122803681d7050c3fc800727a2038c2d3811903760df424784b9020500dea9794d5018e16140038b31165e12842d98929124e212c4248037165652b47e6403789420d1401b8b1a81b3038c0dd40c7825a54bc00b85750016039c5bf9575018e12845fd40d58016162c9a88b7e816b16342d7892511662c8c5928b1d068a205458d873d021d02be1218006815702c406a406b916653fc13a94e680cf012c2b9800706c21464324405b848a2ef201ec241172d00de3bd811e80672ce427f8b7a805f2e9c1c1801f85b22d9a00bc241000f001c7e685a7003e050c00b803d00662c7c0178b93094e160c0919201006e091c34793ab16d100ce003801f2aea00ba00bc0071f9a169c00f8143007a016c075801f005d001e01e858d0fea3f342d3801f002e050c01980670162001c01789b1171e2c7c22284a1027e15d419b85b112462494853887121624af418d954f170602a405780ab0212058c2a88b93032a000c5c3827110120bb41be851f0d321a4439e8741097204a4718839d0bce10e42f6811307761802033cb69171e07e458f4033807a007c7e680170066016c9cf8b8f170a03fc024405b96d22c7c3578b848067007c0cf8032809316341aa826a8067163400f8fcd002e1ba42d8892510e200cc1aa826b00b500f600f811a806f3d1405083b301b1007e7e6952f007a163400b825f0286169c01b806b016a535407f8131053a052c21d81db0b06129c0919245268e01f4123828301de0124033872707921a3c03980972756007c5a7414b86be1fd41238b73018a078c05981ad036104c601b952f29aa3f340a180b500d6169c01e801704be2ccc0988b290876076c2c184a7024649149a3807d048e0a0c0778b1b0092019c00f83c9012d04c62c68261048e2c72039cb7d0cd62f52035c0372a5e00f42c68fcd002e050c05a94d501fe0af40aa89e1165e2fe414e8bdd00d62494a16814a80d713446e685b10bbe2f4201bd52f007a) (ReplayFast.packedGroup 6 0x2e64009803b00ee0ddc5e6407780763e743fd8c11289e2eac5c382e90c5208cc116867916b2025c050406d90de42ac01d816b167e004c9e58535018d010e43790ab008601b403b80b9018f00ec3db8b2700262f345ea8c1117560b1c04e40b9807602c60b58b3e80ef01b443790ab007605ac59f803b00822f5c9d280cb00760d14009815727b218ec13f406d8076010c5e9806d17aa01045eb886f214e05ac59f9573179901b643c898b21b22c9a021c03b006b14b403b4025807602e41a8802501fe004a012c0d1004a00d438283790499009605c80b1004a4f04058803b01d600960128b27002600ec0218d66804b2c9c058801300da2f4c01d8379273e035c02f80f506a203dc67c80c710fa2344a2793d518e20b6c1ba8025174103d60588013006a03d401d40d7802600ec058803501ae03d607a8d1281af01b45e980b11f6a2eac16a80351a162c9c198837b11a203dc063c013273e33e406380d681ef00ec058801301eb12cc07b406d81620de4009806d17a102e601a8b86812714d403b400f8702233c3f9813f017215ec22588d110e242ac007809281a34e7c0094035806a443c5eb40b197ae00d65938103006a0d5401d857b213e02c467482290a8a0342058c10d006a040c1aa857b213e319407a80b119f1043601a8b7100760d54a6b88cf0566004a01ac0350207040c5ea4035964e00d45d5810d1ac60822086c01311a217dc01d410b86b62344070c5f7002500d61aa803b06f200d45e98113072e2d6201ac10f01c20ccc0868355007600d4984838118da34b408c859d021504661aa803b06f2044e46788d1214e4b94136805e81c303d40898bd319720ccc08180f500760b7c1cb90bd01c22342089c10d01ea2e84087c34706660d54178410d821a0cb407a8bd1167e090c2ca84f7170d04360818bd50076167407a8355164e04745e880130217102c5e941038026040c01d810b17a6043c061d2d509661af49d880c30b021664086410f81ea00ec63882b3119e0e5c65c410b81ea03545e84103802600ec2c081430b3a1294081850b164e1fe407a938b020a1a3c35e8d1319f20426059862e820b1294028925500f64f62081c43b0ff2062207ac03b06f21c1400980f50a16093a07fcb2721920e0407f88d081eb2c9c009835500760cc41c080f5119d04069728bd281ff17dc5ea40f585662cfa077cb990e8a2f52075c01301cf18ac259857f0c52166c00186f329a249fc04f85e6813b027401d4035866200d498483810c4634b2070cd5f04da359a06ed32104fd036e2a9958881b355d40b640d59a1e1af400940d18bf633da014c25706c600a2057c73d020e02ba066c3410549031e09f832d0166034205fc5d50a0502de32c82dd0f99009e2bf843b004d02d6824904f07b63c3a058d4610025029e09e8012812b1b0c11d404f868e013a010c0b1014e025401040b1814e02c41f683d51e4102c678c83e120c902be3fd81eb2a620ac2055c58107c502866c781ec801f164c007409d97ae0c0c5e940998a7e12bc204409386a642b49ff408f86c60bb41a08257035602fc80c408780c209140114085a166378a02bc43b094a166413f805709110146252857f00a24eea040c53b0b2d01eeaaf923704fd01d62e894e4805b0d7406980cd289d00461208245243e0384118824100ea0d9411c807b00220514188831f028e050c01681352a2645c49cc872f23761f4c03bd3cb00250046042856b062215842ac831f10d220cc04084610d1e01dc00882151b1a3f2c236801280ef25d403b408182860514a658081010b0c4418f917681032d9c6ed80810166050c6018c0b1b6a303a040c14318aa321c6da8c8a80f701d41228241047208c42b581450622158418f8567028e050c0658365010221a441994cb0a36145403e8477005a31ac3a69513079a025c9b78d8f00f6323c35f8c12810308e404080850a0a08e42b5856102864dc424140858ac215642b3851308ee17049cc40818a1e15842b58483028605bc03fc4a5002501d69cc82391f3a0914118824100ea050c5b080cb0c0601ee5ac8b1b166e2d3c5b3849f01660ffa03ac56b0ac215640a18075012e05bc2548e2307cd01d690f807480ef36347fb8d8e80eb36349588d8e80e70c84000828a80e315ec05b406b81a60d749a2944522f1001e0038b4480cf001c5bb4061800e2e3202ec0071781016e0038b9e809b001c5f2404b800e2ec2024c00717e9011e0038bee808b001c596403d800e2fca01dc007179d00de0038b5e806b001c698403386c21654136899110fa4f740f3815c80631ff43ff803a8027001c009402b88fa1402011c0070045009e2cc856c802f001c023400b86a2367ca274007808a002c013800702021634015801716d62e6c33593ab17321a3c0504007804e002c2c6802b2a5e001c00b8ba516d655d49a78499173500aea978247000f009c005858d002e001c5d081f901ba00f45b54027802e2c82005c00b174e005e01b80170352001a00bc033004e00ac01a8037002e012402582bd0aea16342c183ab03aa24942d8848f093a128401881b718e1012e2c6851d000e147c02680af00962dc435782451775013628f858d0a3a01340258b7127d22f42026c51f0b1a1474003804b17a203741208bba8097160c2ba83a902720272024c58d009202c415e804b071e)))) (q (q (ReplayFast.packedGroup 6 0x1945fd803118020124009801f095e00cc5a6859d0afe0db40b4812b024e2cd49f48b7f017602f401c40318092004c00f803100662d342ce80191792026417f401f806200645e4808f003e2e9a047c033169a01242ce808f010a4f340b480310596004c12b80dc810b00645e480850061023e00c8bc9006200cc5a6836d010b2ee403cc2d316cd01960248033169a1674009840b00ca00c40248013059600cc5a6859d00322f245ff82d505b62ee45d3836d279a095c06e816880cb00c40248033169a167400c8bc900264f5c29f82fe80632cd40188bfb00b700645e4833100662d340248013018651846008b9506a20dec468887127de4efc5bf80a905e500c6009804900662d3401886030a1500c63828033169a01242ce8143002615fc02d85c124021b5402b8f4522da18ec01885e680b701fc024403382a605b400cc019048200641228bfb00f22dfa00cc019001a2fea00ccb95002610ec02484a5166a15fc0198b7f273e0194600805b169a034c00c80a927761a3c2fb8861011e034400180f3010a3fcc29680ab1d45023e29993ca80332cd4600801308a60064068403380922cd419d80b3011e3004997816b0d1e2d3498194490065023e0f1868080f3004c0248b3527d23004a6a932f000a1ac45ff8055094a1bfc0fd83c90c6a01a6068823f210501965f6805b169a164c59a8013273e09046008b4d0092004c5ca866128a5016e0b58048808b5354009939f01aa0942015c02b046900a68f382e71e89007684890870e16425a006c045005200340658013006e15fc12382450b3217cc8ab838b08220072022c065001a034c1228b508053019400680d3002655d41238245008a00a40778efd10de0a1c64f40458b3200da014c38b012e00340658013006e091c122801d896610ec0569201003a557c38d8078801b01140099575057a01940068037096605ac1238245011e0d8c075825706820ba40528029003a021c066828d09c243ca014c247048a00a4aaf8245005210340de80e505d20d041b180370026091c02d8257096615fc052846b04ae1ab435c8069242e50ea075cba517022c8410e8b6a815b12cc90087172775023e03280132aea0af42c98037096605ac2bf8247048a02b40ad887d071621c407680eb011e17ca076c137057a02b41c585931efa3dec07a80a901da3b9c1dc8125281e3de40e48b65169e0e1458d40f59e6e537caaf81bf01e902b609080ad176e2e0c10e8b6c81eb056c7738f7910fa0e2c4388f7b039e2d949df8b1a811f00340098037096605ac2bf9575048e091495f8051264a49fc39093170c06014c3208c09190a4fbc65240878732557c2f44079a2be2bca032c0650196004c01b84b302d6091c12285990876480413f838b003a1c5c38d82bb2776537c5798b3680cb00340098037096605ac2bf9575048e091477e85f308760e2c00e806501d6014493f87170e42180c02981fb18b20aec3204065896610ec00e85992402019438b871b18aa4eeca6f879e80cb12cc21d801d0b32480436b87170e364eeca6f879f18ae31846018c6306be4c1202dc341002600dc259816b0afe091c122836304ae023c052807908d500767e5929d042643ca006c38b04be004c01b84b302d615fc122805b01d64afc00e85990be64eec93f81170e2e07ec03e937b09ae00342f3405b808a004c01b84b30afe091c2cc85f3240209fc38b806508060412022c013006e12cc30f4037806e011402d8247031a019a022c0f500b6091c0228339010e019c05994c928924fba02dc01700b503d60099575007903be64e8c0727de320a075c247048a459206dc63b2ac1006e32d801a81af0fcc00d408b8116006a068c49f0035031e1f6801a81730fac00d40b787c2006a05ac3db003502c61ea801a81570fec00d40a187f2006a04ec65d003500a617480288077010401d4073862601ca04dc0ab002d02562028016812700c40c3405f80be010415e40918126029c12c40838b7600aa040c02b07a101de3218637004101b6036801a80e33bcc0388091178901c616f82d7175101b605a93431e160f84823404380960b3402d4021885a008400d403b831e05b2012c4cb0d89006e0128bbb007605ac00d4033867602cc9a293030a8613cc452401b80362cfc01d8b9900662f5c02084470ee6010c5e9809d083a2eac15e82ab16b1010e01d8b3f00362e64593803317ae01045ea8efd17a2111c3b980ef21b2261442480b716b100ce5938043002600ec0198bd12aea12cc5ea861f277e4fbc15e80a916e201c43608bd328be172a019c01300762c9c01982c717a900ce009803b0ff24cbc0028757012a276c5c38599279610ec37f84d300224f6200dc92117aa006c59f82e904ae0d040218b27275a041ca6981a701fa2f5a00dcb270086006c08393ad12422f5200dcb3f17560d6401d857d0682006c0198bd712420af4608808311061b5c4ca806d0ece0bbc29d87ef09ce13a43f4828f0522089c009809b01b60f3c4a4916680db04045eb403380362cfc01d8b27216e1db45ea803317ad006e01d807700da42dc3b7801a80ef0bbc040406d888e0d048dd875b04b61eea021c03b0162010c5cc803b00da1604020886f214e21c4a708bd317ae4f740ec877d175501b6036803b17aa05ac59f801300762c9c03b82c717ad01de43790ab0086) (ReplayFast.packedGroup 6 0xaa017c3110626001a016c1f5002d00ae7e58203056205b2014c1f505f20062013c07d0101001e0138006804b4f640034023a796001a00fc52d000d007629d8006803714e400340118b6e001a005c5bf000f002c00d80068017002c92e40098022002200dc177014e0012004c00920d5005e00b8f1320aa02dc050905123ca416200cc01b0032031c05c8f108037412478780d720a5006678580a12095005e789904d018e4152008c011016202dc78e40119e4a031c833400f817e4dca006c5830025002e006802280133cac05a9078800b00140118037000b004c2cc84a50b96004c2bf801b0c060414347800516622dec05980091dd22ff2004c0050026006c2bf8603020a4f2c3fc801100162e42002c013003615fc301810502d64f2c0078009000a036402084d7003e015a004c013003615fc30181050012003403a4009801a004c15e800f003615fc301810502d64f2c25280091f3a005c03d80fa8013178c004800300264f2c252857f0032263402b87ab0ef607ec00e8ee10055003e009801b0afe180c082816b2796443c1228019001208fc0018011057a003c2f180750f56484c848401186ca166421d80050d62134c02a832300221bfc310400b82d6004c00280d90016135c00fd16510f5006e0b5800d0035003e009806f01461dec1638b488017085c009804100ae4cba004c013008e002c2bf8599094a4f2c00487f91f2e3d1418885e680132cbc005800900264e7c5bc8047001e2f0c347801f005204245c7401f8d861ac421d85990afe09fc9ec8179062200fa005c00f00162fe40238013178617f459740098026011c9e584a50afe00241a68f448013004c3fc80472796002c2528599001e2f0c00f88cd01360c445d08009240207ec0418be7086601145fb4009803e2cbc09f809b1742011c466831106160c3400986b1273e2de40078bc300160d5440d87f50dae00940658029171e51ec0049179176622bc16088d5011100a6071816c804b004c36187f90016206c02384a5087616642bf818300ad007e00987f9008e003c9ce8027008e004c26693ca8017004c0238019001e00ec005400f808e004c9e580470b6e011c3018025008e007c0168047004a004c00d800f0afe2d1c08284a508762f9c3fc94d5000a0d143588bf709ae134c0c2876d10f60c7c18c8ba12abe021c0318427077a01dc5d9863f0591007e023816b008e2cbc00c804117f215ec00f402582d6011a00fc0471f3a1b5c5978b4700362de4035910f171d003e01a804680172fe45e1800b003e2d1a005cbf9165e2f0c1a9881b00162fdc19980472a6a2344007826d00bd007e40d800b17ee2cbc2258ba10666004c00f8bb3004a23441cf80e8804b15ec43890b127de4eb4a3f80af16f1007e40d800b17ee011c0858b2e802f004c2bf80170a72039c012801f0181009600980e7257e3e14252881b0016166c18c8475013e1204157801b22d2008200bc02f0026206c00b8050803f004c40d800b0052007c223816c803f159c252843b257e166c3fd85390bce00947c290f311f61204414801e8053166c3fd857f028610ec2b680c9278a120439a859b0afe129406f814d0a720dd49048111004a007e15780208037006c2cd80130052007a017c0130b3600a629c815e803f006c0b68f9d088e18e440d800b0b36004c2bf80170d1e1ad4363843b094a024c230801e8037485400c8013273e15fc2cc93cb094a14e4001802d006200bc06593d90daa015c0148f450a76179c00f801b1d9900c604b8b3701a2022c795402f80264b249d286df10fa2e4c2fb8b1e805b004c5a38bf9058e2cba00bc019002615fc00b807f01f203f200bc16d002e004c1c58247094a002c33c80190b361a3404b8013003e2bcc10593ba803f19e45b1806916c1005e88780188017006400f800b221e004c20383030afe005c9cf83c1279612940b683691f3a111c1c992eb012e0f7c3ed901b0152082c5798b6116ca2c6c5a88b3701a2197a00bc013002e0da47ce859b080e15fc0488393094a406c8b2955f07e1005e12681590025002e00f80190122001c026802f00ce443c03080cf007a0cf4018805d002e002c01684dd008500c677e8022805f006400f802f0486008a017c013273e00f4048804d000e0184017836906de01740258c112156233c114402fa8b2008a00fc0192782008c00985a9094a172a00cc031003201146004019966a006404288d0803300645e4802f00322f2402d8033169a2cd41988031012a30040a1801f16fe02341a38b9504f60b8200fc031012a30040198b4d166a15ec00f80191792428401c403197fe00645e48b6700922dfc0188c01072e234443893ef166901265ff80190062300402d8bc90092004c59a844b174e2d9c16f839711a2235443890b1113a4eb49df90c1020e02a439e804f0a0e062c045809d03bd00c600f8033169a00c401cc0e3172900c600c8bc900722cd4198801f01960e7c46a8863006203c201cc0390092004c06880c317f5016e00f8033169a038c5dc801f019600645e48b950072016c5fd80d1166a01945bf807911a2235443180f1010a00c4600408581c2012203cc0191792004c114939f1801019609f80b3213603c42a3884d0321016e59a8bb900322f2403c805a8073180c02440318092004c05480b327761b245bf401f810a)) (q (ReplayFast.packedGroup 3 0x25c00f800700da07d4038816d06da21a4626800e800f007400d80030022002c04b801f232208d431a919b0cee00b4305831502d205b2001c00b0002006c04b801d003e00840148003003201c4003836d02d9001e12b911326423bba001c01b0006006c005801d012e0004014802105ee05b41b6801f2226004400385c902c2036c1b6814304ae0094244844302e6045400a828100b246fc0624007803a0bdc1b681430022006c00691bd0c7e009c0b44001803e0014005801b003a000417c81f5012e005a000c01309b2132c26b801d00020bdc0298073068e0a3c18f80068003004c26c84cb09ae095c01782930002) (q (ReplayFast.packedGroup 1 0x7400382f70006007c00d8001232208d494940018036002c00080970011001e00580010036025c00f800722260022003c01d0036000c33c800b0002) (ReplayFast.packedGroup 0 0x980230002007c002400182da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32662 : (runProg 6 (evenMask 217) (s32662,get4 s32662 0) p32662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h64 h72 h76 h78 h80 h84 h88 h103 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32662 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3158,(R (R Z7521 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R Z1121 u24 24),(R Z4130 u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1845,(R (R Z5056 u12 12) u76 76),Z1845,Z1845⟩,⟨(R u49 Z2531 49),Z6192,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3464,(R (R Z7802 u64 64) u128 128),(R u65 Z129 65)⟩,⟨Z1348,Z4364,Z1348,Z1348⟩,⟨(R u103 Z2022 103),Z5306,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u49 Z2694 49),Z6552,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3677,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1471 29),Z4692,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2217,Z5498,Z2217,Z2217⟩,⟨(R u103 Z2833 103),Z6809,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3874,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z4966 u12 12) u76 76),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2358 109),Z5954,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3011,Z7082,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3233 u64 64),(R (R Z7563 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R Z1170 u24 24),(R Z4182 u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1861,(R Z5097 u78 78),Z1861,Z1861⟩,⟨(R u49 Z2578 49),Z6284,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3519,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1375,Z4474,Z1375,Z1375⟩,⟨(R u8 Z2050 8),(R Z5342 u84 84),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2750,(R (R Z6600 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨Z531,Z3756,Z531,Z531⟩,⟨(R u93 Z1495 93),(R (R (R Z4908 u12 12) u76 76) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2248,Z5579,Z2248,Z2248⟩,⟨(R u88 Z2879 88),Z6850,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z932 u84 84),(R (R (R Z4051 u12 12) u76 76) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1734 u42 42),(R (R Z4987 u12 12) u76 76),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u109 Z2420 109),Z6000,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3041,(R (R Z7106 u64 64) u128 128),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3325,(R (R Z7629 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u88 Z1229 88),Z4238,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5155 u78 78),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2616 113),Z6418,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3585,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1408,Z4556,Z1408,Z1408⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5384 u84 84),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2776,(R (R Z6651 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3795,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),(R (R Z4928 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2293 u76 76),Z5658,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2953,Z6912,Z2953,Z2953⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4079 u12 12) u76 76),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1788 u39 39),(R (R Z5007 u12 12) u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2482 u128 128),Z6062,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3061,Z7205,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3393,(R (R Z7732 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1309,(R Z4280 u84 84),Z1309,Z1309⟩,⟨Z1966,(R Z5206 u84 84),Z1966,Z1966⟩,⟨Z2650,Z6512,Z2650,Z2650⟩⟩,⟨⟨(R u103 Z345 103),Z3635,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1436 u12 12),Z4608,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u106 Z2182 106),(R Z5414 u84 84),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2802,(R (R Z6710 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R u80 Z755 80),Z3827,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1569 29),(R (R (R Z4948 u12 12) u76 76) u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2321 109),Z5776,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2985,(R (R Z7000 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z1042,(R (R Z4105 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1825,(R (R Z5027 u12 12) u76 76),Z1825,Z1825⟩,⟨(R u113 Z2514 113),Z6126,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3094,(R (R Z7376 u64 64) u128 128),Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3181 u64 64),Z7527,(R u1 Z10 1)⟩,⟨(R u88 Z1132 88),(R Z4146 u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1849,(R (R Z5075 u78 78) u84 84),Z1849,Z1849⟩,⟨(R u113 Z2551 113),Z6212,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z148 8),Z3489,(R (R Z7826 u64 64) u128 128),(R u8 Z148 8)⟩,⟨Z1353,Z4375,Z1353,Z1353⟩,⟨(R u103 Z2027 103),(R Z5317 u84 84),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2714 113),(R (R Z6566 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z465,Z3718,Z465,Z465⟩,⟨(R u29 Z1483 29),Z4715,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2225,Z5508,Z2225,Z2225⟩,⟨Z2843,(R (R Z6817 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3878,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z4970 u12 12) u76 76),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨Z2382,Z5964,Z2382,Z2382⟩,⟨Z3023,Z7087,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3255,Z7580,(R u65 Z31 65)⟩,⟨(R u88 Z1175 88),(R Z4187 u78 78),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1865,(R Z5101 u78 78),Z1865,Z1865⟩,⟨(R u49 Z2588 49),Z6350,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z247,Z3531,Z247,Z247⟩,⟨Z1382,Z4498,Z1382,Z1382⟩,⟨(R u103 Z2061 103),(R Z5357 u84 84),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2759,Z6612,Z2759,Z2759⟩⟩,⟨⟨Z551,Z3761,Z551,Z551⟩,⟨(R u93 Z1499 93),(R (R (R Z4912 u12 12) u76 76) u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2267 u12 12),Z5595,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2893,Z6857,Z2893,Z2893⟩⟩,⟨⟨Z941,(R (R Z4056 u12 12) u76 76),Z941,Z941⟩,⟨(R u106 Z1749 106),(R (R Z4991 u12 12) u76 76),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u109 Z2424 109),Z6012,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3045,Z7129,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3333,Z7689,(R u65 Z64 65)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z4248,(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1935,(R Z5180 u78 78),Z1935,Z1935⟩,⟨Z2633,Z6428,Z2633,Z2633⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3594,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1412,Z4575,Z1412,Z1412⟩,⟨(R u109 Z2122 109),(R Z5388 u84 84),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2780,Z6664,Z2780,Z2780⟩⟩,⟨⟨(R Z692 u16 16),Z3801,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1533 93),(R (R Z4934 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2303 45),Z5671,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2967 u42 42),Z6948,(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨Z991,(R (R Z4084 u12 12) u76 76),Z991,Z991⟩,⟨(R u103 Z1797 103),(R (R Z5011 u12 12) u76 76),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2499 49),Z6072,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3068,(R (R Z7247 u64 64) u128 128),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3413,Z7742,(R u1 Z101 1)⟩,⟨Z1317,(R Z4302 u84 84),Z1317,Z1317⟩,⟨Z1973,Z5229,Z1973,Z1973⟩,⟨Z2662,Z6528,Z2662,Z2662⟩⟩,⟨⟨(R u8 Z357 8),Z3642,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1440,Z4616,Z1440,Z1440⟩,⟨(R u106 Z2186 106),Z5421,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z2812 u39 39),Z6734,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z776,Z3842,Z776,Z776⟩,⟨(R u93 Z1583 93),(R (R Z4952 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2325 109),Z5785,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u106 Z2989 106),Z7014,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4110 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1829,(R (R Z5044 u12 12) u76 76),Z1829,Z1829⟩,⟨(R u113 Z2518 113),Z6146,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3101 u128 128),Z7494,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3205 u128 128),(R (R Z7538 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R u88 Z1137 88),(R Z4154 u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1853,(R (R Z5083 u78 78) u84 84),Z1853,Z1853⟩,⟨(R u113 Z2555 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3496,(R (R Z7842 u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨Z1357,Z4404,Z1357,Z1357⟩,⟨Z2041,(R Z5327 u84 84),Z2041,Z2041⟩,⟨Z2736,Z6576,Z2736,Z2736⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3726,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R u93 Z1487 93),Z4726,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2236,Z5533,Z2236,Z2236⟩,⟨(R (R Z2865 u24 24) u64 64),Z6833,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z906,Z3882,Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4976 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2394 45),Z5980,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3030,Z7096,Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3261 u128 128),(R (R Z7587 u64 64) u128 128),(R u1 Z36 1)⟩,⟨(R u88 Z1180 88),Z4198,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1869,(R Z5111 u78 78),Z1869,Z1869⟩,⟨(R u113 Z2602 113),Z6380,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3542,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1394,Z4514,Z1394,Z1394⟩,⟨Z2068,(R Z5362 u84 84),Z2068,Z2068⟩,⟨Z2768,(R (R Z6626 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨Z558,Z3765,Z558,Z558⟩,⟨(R u29 Z1503 29),(R (R (R Z4918 u12 12) u76 76) u78 78),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u106 Z2271 106),Z5612,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u113 Z2927 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z959,(R (R Z4065 u12 12) u76 76),Z959,Z959⟩,⟨(R u106 Z1755 106),(R (R Z4997 u12 12) u76 76),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6026 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3049,Z7146,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3341,(R (R Z7704 u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),(R Z4254 u84 84),(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z1943,(R Z5190 u78 78),Z1943,Z1943⟩,⟨Z2642,Z6444,Z2642,Z2642⟩⟩,⟨⟨(R u8 Z305 8),Z3615,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1417,Z4585,Z1417,Z1417⟩,⟨(R u106 Z2170 106),(R Z5405 u84 84),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2784,Z6676,Z2784,Z2784⟩⟩,⟨⟨Z696,Z3814,Z696,Z696⟩,⟨(R u29 Z1555 29),(R (R (R Z4938 u12 12) u76 76) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2313 109),Z5701,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2972 u42 42),Z6953,(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨Z998,(R (R Z4088 u12 12) u76 76),Z998,Z998⟩,⟨Z1815,(R (R Z5017 u12 12) u76 76),Z1815,Z1815⟩,⟨(R u113 Z2506 113),Z6080,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3080,Z7314,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3452,(R (R Z7762 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1327,(R Z4312 u84 84),Z1327,Z1327⟩,⟨(R u103 Z2004 103),Z5273,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2675,(R (R Z6532 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3649,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R (R Z1460 u76 76) u84 84),Z4674,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2197,Z5449,Z2197,Z2197⟩,⟨(R u103 Z2819 103),(R (R Z6778 u64 64) u128 128),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z3849,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1593 93),(R (R Z4956 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2331 45),Z5804,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2994,(R (R Z7030 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4115 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1833,(R (R Z5048 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u49 Z2523 49),Z6156,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3105,Z7512,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3209,Z7552,(R u65 Z23 65)⟩,⟨Z1160,(R Z4172 u78 78),Z1160,Z1160⟩,⟨Z1857,(R Z5088 u78 78),Z1857,Z1857⟩,⟨Z2574,Z6264,Z2574,Z2574⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3505,(R (R Z7852 u64 64) u128 128),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1362,Z4446,Z1362,Z1362⟩,⟨(R u8 Z2045 8),(R Z5335 u84 84),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2745,Z6588,Z2745,Z2745⟩⟩,⟨⟨Z512,Z3737,Z512,Z512⟩,⟨(R u93 Z1491 93),(R (R (R Z4904 u12 12) u76 76) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2240,Z5574,Z2240,Z2240⟩,⟨Z2872,Z6842,Z2872,Z2872⟩⟩,⟨⟨Z927,(R (R Z3899 u12 12) u76 76),Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4981 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5992,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3034,Z7101,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3319,(R (R Z7611 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R u88 Z1184 88),Z4216,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z1894 u39 39),(R Z5132 u78 78),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2612 113),Z6406,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z267,Z3575,Z267,Z267⟩,⟨Z1402,Z4538,Z1402,Z1402⟩,⟨Z2083,(R Z5378 u84 84),Z2083,Z2083⟩,⟨Z2772,Z6640,Z2772,Z2772⟩⟩,⟨⟨(R Z562 u76 76),Z3773,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1507 29),(R (R Z4922 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u106 Z2279 106),Z5643,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u113 Z2939 113),Z6887,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z980,(R (R Z4071 u12 12) u76 76),Z980,Z980⟩,⟨Z1765,(R (R Z5001 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u80 Z2470 80),Z6036,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3054,(R (R Z7157 u64 64) u128 128),Z3054,Z3054⟩⟩⟩,⟨⟨⟨Z87,Z3357,(R (R Z7722 u64 64) u128 128),Z87⟩,⟨(R u93 Z1286 93),(R Z4270 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1951,(R Z5195 u84 84),Z1951,Z1951⟩,⟨Z2646,Z6500,Z2646,Z2646⟩⟩,⟨⟨(R u103 Z341 103),Z3619,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1424,Z4600,Z1424,Z1424⟩,⟨(R u106 Z2177 106),(R Z5410 u84 84),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2791,Z6696,Z2791,Z2791⟩⟩,⟨⟨(R Z745 u16 16),Z3821,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1565 29),(R (R (R Z4942 u12 12) u76 76) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2317 109),Z5745,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2979,(R (R Z6970 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z1005,(R (R Z4100 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1821,(R (R Z5023 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u113 Z2510 113),Z6096,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3087,(R (R Z7331 u64 64) u128 128),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3458,(R (R Z7775 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1341,Z4334,Z1341,Z1341⟩,⟨(R u103 Z2011 103),Z5299,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2679 u84 84),Z6540,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u1 Z420 1),Z3665,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1465 u76 76) u84 84),Z4682,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2209,Z5469,Z2209,Z2209⟩,⟨(R u103 Z2827 103),Z6797,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z830,Z3861,Z830,Z830⟩,⟨Z1606,(R (R Z4962 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u45 Z2338 45),Z5860,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3003,Z7055,Z3003,Z3003⟩⟩,⟨⟨Z1114,(R (R Z4120 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1837,(R (R Z5052 u12 12) u76 76),Z1837,Z1837⟩,⟨(R u49 Z2527 49),Z6170,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7517,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3175,Z7524,(R u1 Z5 1)⟩,⟨(R u88 Z1122 88),(R Z4132 u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1846,(R (R Z5057 u78 78) u84 84),Z1846,Z1846⟩,⟨(R u49 Z2532 49),Z6200,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3465,(R (R Z7807 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1349,Z4366,Z1349,Z1349⟩,⟨(R u103 Z2024 103),(R Z5313 u84 84),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2705,Z6556,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z446 65),Z3679,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1472 29),Z4708,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2220,Z5501,Z2220,Z2220⟩,⟨Z2835,Z6810,Z2835,Z2835⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3875,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z4967 u12 12) u76 76),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5956,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3012,Z7084,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3234 u64 64),(R (R Z7565 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R Z1171 u24 24),(R Z4183 u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1862,(R Z5098 u78 78),Z1862,Z1862⟩,⟨(R u49 Z2579 49),Z6286,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3521,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1376,Z4478,Z1376,Z1376⟩,⟨(R u103 Z2057 103),(R Z5347 u84 84),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2754,Z6602,Z2754,Z2754⟩⟩,⟨⟨(R Z536 u12 12),Z3758,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1496 93),(R (R (R Z4909 u12 12) u76 76) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2250,Z5580,Z2250,Z2250⟩,⟨(R u88 Z2882 88),Z6853,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R Z933 u84 84),(R (R (R Z4052 u12 12) u76 76) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1735,(R (R Z4988 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u109 Z2421 109),Z6004,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3042,Z7120,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3327,(R (R Z7631 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R u88 Z1231 88),Z4239,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5159 u78 78),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2617 113),Z6420,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3587,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1409,Z4565,Z1409,Z1409⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5385 u84 84),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2777,(R (R Z6652 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3797,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),(R (R Z4931 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2297 45),Z5666,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2957,(R (R Z6916 u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4080 u12 12) u76 76),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1789,(R (R Z5008 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u49 Z2491 49),Z6064,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3062,Z7209,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3395,Z7733,(R u1 Z92 1)⟩,⟨Z1310,(R Z4290 u84 84),Z1310,Z1310⟩,⟨Z1969,(R Z5207 u84 84),Z1969,Z1969⟩,⟨Z2651,Z6516,Z2651,Z2651⟩⟩,⟨⟨(R u103 Z346 103),Z3637,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1437 u12 12),Z4610,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u106 Z2183 106),(R Z5415 u84 84),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2805,(R (R Z6712 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨(R u80 Z756 80),Z3829,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1580 93),(R (R (R Z4949 u12 12) u76 76) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2322 109),Z5778,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u106 Z2986 106),(R (R Z7008 u64 64) u128 128),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4106 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1826,(R (R Z5028 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u113 Z2515 113),Z6138,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3098,(R (R Z7382 u64 64) u128 128),Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3182 u64 64),(R (R Z7530 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u88 Z1133 88),(R Z4148 u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1850,(R (R Z5076 u78 78) u84 84),Z1850,Z1850⟩,⟨(R u113 Z2552 113),Z6216,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z160 8),Z3491,(R (R Z7831 u64 64) u128 128),(R u8 Z160 8)⟩,⟨Z1354,Z4378,Z1354,Z1354⟩,⟨(R u103 Z2028 103),(R Z5321 u84 84),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u113 Z2719 113),(R (R Z6567 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z476,Z3719,Z476,Z476⟩,⟨(R u93 Z1484 93),Z4716,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2230,Z5522,Z2230,Z2230⟩,⟨Z2846,Z6829,Z2846,Z2846⟩⟩,⟨⟨Z883,Z3879,Z883,Z883⟩,⟨(R u88 (R u80 Z1649 80) 88),(R (R Z4973 u12 12) u76 76),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u45 Z2383 45),Z5968,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3026,Z7088,Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3258 u128 128),Z7582,(R u65 Z32 65)⟩,⟨(R u88 Z1177 88),(R Z4188 u78 78),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1866,(R Z5104 u78 78),Z1866,Z1866⟩,⟨(R u49 Z2589 49),Z6358,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3536,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1383,Z4502,Z1383,Z1383⟩,⟨(R u103 Z2062 103),(R Z5358 u84 84),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2762,Z6616,Z2762,Z2762⟩⟩,⟨⟨Z555,Z3762,Z555,Z555⟩,⟨Z1500,(R (R (R Z4915 u12 12) u76 76) u78 78),Z1500,Z1500⟩,⟨(R (R Z2268 u12 12) u42 42),Z5603,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R u49 Z2895 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z945,(R (R (R Z4058 u12 12) u76 76) u84 84),Z945,Z945⟩,⟨Z1750,(R (R Z4992 u12 12) u76 76),Z1750,Z1750⟩,⟨Z2435,Z6016,Z2435,Z2435⟩,⟨Z3046,(R (R Z7136 u64 64) u128 128),Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3335,Z7691,(R u65 Z65 65)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),Z4250,(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z1936,(R Z5182 u78 78),Z1936,Z1936⟩,⟨Z2638,Z6432,Z2638,Z2638⟩⟩,⟨⟨Z300,Z3595,Z300,Z300⟩,⟨Z1413,Z4576,Z1413,Z1413⟩,⟨(R u106 Z2164 106),(R Z5389 u84 84),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2781,Z6668,Z2781,Z2781⟩⟩,⟨⟨(R Z693 u16 16),Z3810,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1535 93),(R (R Z4935 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2304 45),Z5695,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2968,Z6949,Z2968,Z2968⟩⟩,⟨⟨Z992,(R (R Z4085 u12 12) u76 76),Z992,Z992⟩,⟨Z1799,(R (R Z5012 u12 12) u76 76),Z1799,Z1799⟩,⟨(R u49 Z2500 49),Z6074,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3072,Z7307,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3417,(R (R Z7747 u64 64) u128 128),(R u1 Z102 1)⟩,⟨Z1321,(R Z4306 u84 84),Z1321,Z1321⟩,⟨Z1974,Z5230,Z1974,Z1974⟩,⟨Z2665,(R (R Z6529 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u8 Z360 8),Z3644,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1443,Z4618,Z1443,Z1443⟩,⟨(R u106 Z2187 106),Z5429,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2815,Z6737,Z2815,Z2815⟩⟩,⟨⟨(R u80 Z813 80),Z3843,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1590 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2326 109),Z5786,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2990,(R (R Z7015 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4111 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,(R (R Z5045 u12 12) u76 76),Z1830,Z1830⟩,⟨(R u113 Z2519 113),Z6148,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3102,Z7495,Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3206 u128 128),(R (R Z7545 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1140,(R Z4155 u78 78),Z1140,Z1140⟩,⟨Z1854,(R (R Z5084 u78 78) u84 84),Z1854,Z1854⟩,⟨(R u113 Z2556 113),Z6238,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3498,(R (R Z7847 u64 64) u128 128),(R (R Z190 u72 72) u84 84)⟩,⟨Z1358,Z4414,Z1358,Z1358⟩,⟨Z2042,(R Z5328 u84 84),Z2042,Z2042⟩,⟨Z2737,Z6578,Z2737,Z2737⟩⟩,⟨⟨(R u106 Z495 106),Z3729,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1488 93),Z4730,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2237,Z5547,Z2237,Z2237⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6838 u64 64) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z907,Z3884,Z907,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4977 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2395 45),Z5986,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3031,Z7097,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3263,(R (R Z7596 u64 64) u128 128),(R u1 Z37 1)⟩,⟨(R u88 Z1181 88),Z4206,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1870,(R Z5121 u78 78),Z1870,Z1870⟩,⟨(R u113 Z2603 113),Z6392,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3564,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1395,Z4518,Z1395,Z1395⟩,⟨Z2070,(R Z5373 u84 84),Z2070,Z2070⟩,⟨Z2769,(R (R Z6628 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R Z559 u76 76),Z3767,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1504 29),(R (R (R Z4919 u12 12) u76 76) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2273,Z5614,Z2273,Z2273⟩,⟨(R u113 Z2928 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z960,(R (R Z4066 u12 12) u76 76),Z960,Z960⟩,⟨(R u106 Z1756 106),(R (R Z4998 u12 12) u76 76),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6028 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3050,Z7148,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3351,Z7706,(R u65 Z69 65)⟩,⟨Z1254,(R Z4258 u84 84),Z1254,Z1254⟩,⟨Z1945,(R Z5192 u78 78),Z1945,Z1945⟩,⟨Z2643,(R (R Z6446 u64 64) u128 128),Z2643,Z2643⟩⟩,⟨⟨(R u8 Z308 8),Z3616,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1418,Z4587,Z1418,Z1418⟩,⟨(R u106 Z2174 106),(R Z5407 u84 84),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2785,Z6680,Z2785,Z2785⟩⟩,⟨⟨Z724,Z3816,Z724,Z724⟩,⟨(R u29 Z1556 29),(R (R (R Z4939 u12 12) u76 76) u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2314 109),Z5703,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2973,Z6955,Z2973,Z2973⟩⟩,⟨⟨Z999,(R (R Z4097 u12 12) u76 76),Z999,Z999⟩,⟨Z1818,(R (R Z5018 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u113 Z2507 113),Z6084,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3081,Z7315,Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3454,(R (R Z7765 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1329,Z4314,Z1329,Z1329⟩,⟨(R u103 Z2008 103),Z5274,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2676 u84 84),Z6534,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3651,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R Z1462 u76 76),Z4676,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2198,Z5452,Z2198,Z2198⟩,⟨(R u103 Z2821 103),Z6793,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z3853,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u93 Z1594 93),(R (R Z4957 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2332 45),Z5811,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2999,(R (R Z7033 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z1091,(R (R Z4116 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1834,(R (R Z5049 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u49 Z2524 49),Z6160,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7513,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3211,Z7555,(R u65 Z24 65)⟩,⟨Z1161,(R Z4174 u78 78),Z1161,Z1161⟩,⟨Z1858,(R Z5089 u78 78),Z1858,Z1858⟩,⟨Z2575,Z6268,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z195 1),Z3506,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1368,Z4458,Z1368,Z1368⟩,⟨(R u8 Z2046 8),(R Z5337 u84 84),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2746,Z6592,Z2746,Z2746⟩⟩,⟨⟨Z524,Z3738,Z524,Z524⟩,⟨(R u93 Z1492 93),(R (R (R (R Z4905 u12 12) u76 76) u78 78) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2241,Z5575,Z2241,Z2241⟩,⟨(R u88 Z2873 88),Z6845,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z929,Z3939,Z929,Z929⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4982 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2411 109),Z5994,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3035,Z7103,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3320,(R (R Z7617 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1186,Z4218,Z1186,Z1186⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5133 u78 78),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2613 113),Z6408,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z283,Z3577,Z283,Z283⟩,⟨Z1403,Z4542,Z1403,Z1403⟩,⟨(R u45 Z2095 45),(R Z5379 u84 84),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2773,Z6644,Z2773,Z2773⟩⟩,⟨⟨(R Z563 u76 76),Z3774,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1508 29),(R (R Z4923 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u106 Z2280 106),Z5645,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z2942,Z6890,Z2942,Z2942⟩⟩,⟨⟨Z981,(R (R Z4074 u12 12) u76 76),Z981,Z981⟩,⟨Z1785,(R (R Z5002 u12 12) u76 76),Z1785,Z1785⟩,⟨(R u80 Z2474 80),Z6052,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3055,(R (R Z7162 u64 64) u128 128),Z3055,Z3055⟩⟩⟩,⟨⟨⟨Z88,Z3359,(R (R Z7726 u64 64) u128 128),Z88⟩,⟨(R u93 Z1287 93),(R Z4274 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1961,(R Z5198 u84 84),Z1961,Z1961⟩,⟨Z2647,Z6504,Z2647,Z2647⟩⟩,⟨⟨(R u103 Z342 103),Z3620,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1426,Z4602,Z1426,Z1426⟩,⟨(R u106 Z2178 106),(R Z5411 u84 84),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2792,(R (R Z6700 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R Z746 u16 16),Z3823,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1566 29),(R (R (R Z4943 u12 12) u76 76) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2318 109),Z5757,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u106 Z2982 106),Z6984,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z1009,(R (R Z4102 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1822,(R (R Z5024 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u113 Z2511 113),(R (R Z6098 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3088,(R (R Z7352 u64 64) u128 128),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,(R (R Z7781 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1345,Z4336,Z1345,Z1345⟩,⟨(R u103 Z2013 103),Z5301,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2680 u84 84),Z6544,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u1 Z421 1),Z3668,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1468 29),Z4686,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2210,Z5472,Z2210,Z2210⟩,⟨(R u103 Z2829 103),(R (R Z6805 u64 64) u128 128),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3866,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z4963 u12 12) u76 76),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2339 45),Z5863,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3005,Z7057,Z3005,Z3005⟩⟩,⟨⟨(R Z1116 u24 24),(R Z4122 u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1838,(R (R Z5053 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u49 Z2528 49),Z6180,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7518,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3176,Z7525,(R u1 Z6 1)⟩,⟨(R u88 Z1124 88),(R Z4134 u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1847,(R Z5067 u78 78),Z1847,Z1847⟩,⟨(R u113 Z2549 113),Z6204,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z141,Z3467,(R (R Z7816 u64 64) u128 128),Z141⟩,⟨Z1350,Z4367,Z1350,Z1350⟩,⟨(R u103 Z2025 103),(R Z5314 u84 84),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u113 Z2708 113),Z6560,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z455,Z3697,Z455,Z455⟩,⟨(R u29 Z1474 29),Z4709,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2223,Z5504,Z2223,Z2223⟩,⟨Z2840,Z6812,Z2840,Z2840⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3876,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z4968 u12 12) u76 76),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5958,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3015,Z7085,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3235 u64 64),(R (R Z7566 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R Z1172 u24 24),(R Z4184 u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1863,(R Z5099 u78 78),Z1863,Z1863⟩,⟨(R u49 Z2586 49),(R (R Z6290 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3527,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1380,Z4490,Z1380,Z1380⟩,⟨(R u103 Z2058 103),(R Z5350 u84 84),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2755,Z6604,Z2755,Z2755⟩⟩,⟨⟨(R Z537 u12 12),Z3759,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1497 93),(R (R (R Z4910 u12 12) u76 76) u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2259,Z5588,Z2259,Z2259⟩,⟨(R u88 Z2885 88),(R (R Z6855 u64 64) u128 128),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z934,(R (R Z4054 u12 12) u76 76),Z934,Z934⟩,⟨(R Z1736 u42 42),(R (R Z4989 u12 12) u76 76),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6006,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3043,Z7122,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3328,(R (R Z7632 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R u88 Z1236 88),Z4246,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1924,(R Z5163 u78 78),Z1924,Z1924⟩,⟨Z2626,Z6424,Z2626,Z2626⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3589,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1410,Z4566,Z1410,Z1410⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5386 u84 84),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2778,Z6656,Z2778,Z2778⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3799,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1530 93),(R (R Z4932 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2298 45),Z5668,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2959,Z6918,Z2959,Z2959⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4082 u12 12) u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1791 u39 39),(R (R Z5009 u12 12) u76 76),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2492 49),Z6068,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3066,(R (R Z7214 u64 64) u128 128),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3397,Z7735,(R u1 Z99 1)⟩,⟨Z1315,(R Z4292 u84 84),Z1315,Z1315⟩,⟨Z1971,Z5212,Z1971,Z1971⟩,⟨Z2652,Z6520,Z2652,Z2652⟩⟩,⟨⟨(R Z347 u72 72),Z3639,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1438 u12 12),Z4612,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u106 Z2184 106),(R Z5416 u84 84),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2809,Z6720,Z2809,Z2809⟩⟩,⟨⟨(R u80 Z757 80),Z3830,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1581 93),(R (R (R Z4950 u12 12) u76 76) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2323 109),Z5783,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2987,Z7009,Z2987,Z2987⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z4107 u12 12) u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1827,(R (R Z5042 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u113 Z2516 113),Z6140,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3099 u128 128),Z7490,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3183,Z7533,(R u1 Z12 1)⟩,⟨(R u88 Z1134 88),(R Z4151 u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1851,(R (R Z5078 u78 78) u84 84),Z1851,Z1851⟩,⟨(R u113 Z2553 113),Z6224,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3493,(R (R Z7839 u64 64) u128 128),(R Z165 u12 12)⟩,⟨Z1355,Z4386,Z1355,Z1355⟩,⟨(R u103 Z2029 103),(R Z5322 u84 84),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2731,(R (R Z6568 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3722,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R u93 Z1485 93),Z4719,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2231,Z5526,Z2231,Z2231⟩,⟨Z2852,Z6830,Z2852,Z2852⟩⟩,⟨⟨Z894,Z3880,Z894,Z894⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4974 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2385 45),Z5974,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3028,Z7089,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3259 u128 128),Z7583,(R u65 Z34 65)⟩,⟨(R u88 Z1178 88),(R Z4190 u84 84),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1867,(R Z5106 u78 78),Z1867,Z1867⟩,⟨(R u49 Z2590 49),Z6360,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z251 8),Z3538,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1386,Z4506,Z1386,Z1386⟩,⟨(R u103 Z2064 103),(R Z5359 u84 84),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2763,Z6620,Z2763,Z2763⟩⟩,⟨⟨Z556,Z3763,Z556,Z556⟩,⟨(R u29 Z1501 29),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u106 Z2269 106),Z5608,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u49 Z2901 49),(R (R Z6868 u64 64) u128 128),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z953,(R (R (R Z4059 u12 12) u76 76) u84 84),Z953,Z953⟩,⟨Z1751,(R (R Z4993 u12 12) u76 76),Z1751,Z1751⟩,⟨(R Z2456 u64 64),Z6020,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3047,(R (R Z7144 u64 64) u128 128),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3337,(R (R Z7696 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z4251,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1937,(R Z5185 u78 78),Z1937,Z1937⟩,⟨Z2639,Z6436,Z2639,Z2639⟩⟩,⟨⟨(R u8 Z302 8),Z3613,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1414,Z4583,Z1414,Z1414⟩,⟨(R u106 Z2165 106),(R Z5403 u84 84),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2782,(R (R Z6670 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R Z694 u16 16),Z3811,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1553,(R (R Z4936 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u45 Z2305 45),Z5698,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z2969 u42 42),Z6950,(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨Z993,(R (R Z4086 u12 12) u76 76),Z993,Z993⟩,⟨(R u103 Z1808 103),(R (R Z5015 u12 12) u76 76),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2502 49),Z6076,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3074 u64 64),Z7310,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3427,(R (R Z7753 u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z1322,(R Z4310 u84 84),Z1322,Z1322⟩,⟨Z1975,Z5237,Z1975,Z1975⟩,⟨Z2668,(R (R Z6530 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u8 Z366 8),Z3645,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1446,Z4619,Z1446,Z1446⟩,⟨(R u106 Z2188 106),Z5438,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u103 Z2816 103),Z6742,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z3845,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1591 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2328 109),Z5787,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u106 Z2991 106),(R (R Z7021 u64 64) u128 128),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4112 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,(R (R Z5046 u12 12) u76 76),Z1831,Z1831⟩,⟨(R u113 Z2521 113),Z6152,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3103 u128 128),Z7496,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3207 u128 128),Z7546,(R u65 Z21 65)⟩,⟨Z1146,(R Z4156 u78 78),Z1146,Z1146⟩,⟨Z1855,(R (R Z5085 u78 78) u84 84),Z1855,Z1855⟩,⟨(R u113 Z2557 113),Z6244,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3500,(R (R Z7848 u64 64) u128 128),(R (R Z191 u76 76) u84 84)⟩,⟨Z1359,Z4418,Z1359,Z1359⟩,⟨(R u8 Z2043 8),(R Z5330 u84 84),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2742,Z6580,Z2742,Z2742⟩⟩,⟨⟨(R u106 Z505 106),Z3733,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1489 93),Z4731,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2238,Z5555,Z2238,Z2238⟩,⟨Z2867,Z6839,Z2867,Z2867⟩⟩,⟨⟨Z908,Z3885,Z908,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4978 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2398 45),Z5988,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3032,Z7099,Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3317,(R (R Z7604 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R u88 Z1182 88),Z4210,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1871,(R Z5122 u78 78),Z1871,Z1871⟩,⟨(R u113 Z2604 113),(R (R Z6398 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3566,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1396,Z4520,Z1396,Z1396⟩,⟨Z2073,(R Z5376 u84 84),Z2073,Z2073⟩,⟨Z2770,Z6632,Z2770,Z2770⟩⟩,⟨⟨(R Z560 u76 76),Z3769,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1505 29),(R (R (R Z4920 u12 12) u76 76) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2274,Z5615,Z2274,Z2274⟩,⟨(R u113 Z2933 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z962,(R (R Z4067 u12 12) u76 76),Z962,Z962⟩,⟨(R u106 Z1758 106),(R (R Z4999 u12 12) u76 76),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6030,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3051,Z7150,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3352,(R (R Z7711 u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R u29 Z1255 29),(R Z4260 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1946,(R Z5193 u84 84),Z1946,Z1946⟩,⟨Z2644,(R (R Z6448 u64 64) u128 128),Z2644,Z2644⟩⟩,⟨⟨(R Z326 u39 39),Z3617,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1420,Z4588,Z1420,Z1420⟩,⟨(R u106 Z2175 106),(R Z5408 u84 84),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2786,(R (R Z6686 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨Z741,Z3818,Z741,Z741⟩,⟨(R u29 Z1557 29),(R (R (R Z4940 u12 12) u76 76) u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2315 109),Z5713,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u106 Z2975 106),(R (R Z6958 u64 64) u128 128),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨Z1003,(R (R Z4098 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1819,(R (R Z5019 u12 12) u76 76),Z1819,Z1819⟩,⟨(R u113 Z2508 113),Z6086,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3082,(R (R Z7319 u64 64) u128 128),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3455,(R (R Z7767 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1330,Z4322,Z1330,Z1330⟩,⟨(R u103 Z2009 103),Z5276,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2677 u84 84),Z6536,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3656,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R (R Z1463 u76 76) u84 84),Z4680,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2199,Z5459,Z2199,Z2199⟩,⟨Z2822,Z6795,Z2822,Z2822⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z3854,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1595 93),(R (R Z4960 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2333 45),Z5856,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3000,Z7045,Z3000,Z3000⟩⟩,⟨⟨Z1095,(R (R Z4118 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1835,(R (R Z5050 u12 12) u76 76),Z1835,Z1835⟩,⟨(R u49 Z2525 49),(R (R Z6166 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7515,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3228,(R (R Z7556 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1167,(R Z4175 u78 78),Z1167,Z1167⟩,⟨Z1859,(R Z5090 u78 78),Z1859,Z1859⟩,⟨(R u49 Z2576 49),Z6272,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3512,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1369,Z4466,Z1369,Z1369⟩,⟨(R u8 Z2048 8),(R Z5338 u84 84),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2748,Z6596,Z2748,Z2748⟩⟩,⟨⟨Z525,Z3739,Z525,Z525⟩,⟨(R u93 Z1493 93),(R (R (R Z4906 u12 12) u76 76) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2242,Z5576,Z2242,Z2242⟩,⟨(R u88 Z2876 88),(R (R Z6847 u64 64) u128 128),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R Z930 u84 84),Z3958,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1712,(R (R Z4985 u12 12) u76 76),Z1712,Z1712⟩,⟨(R u109 Z2412 109),Z5996,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3037,Z7104,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3321,(R (R Z7622 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1193,Z4220,Z1193,Z1193⟩,⟨(R u109 Z1905 109),(R Z5136 u78 78),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2614 113),Z6412,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z292,Z3581,Z292,Z292⟩,⟨Z1406,Z4546,Z1406,Z1406⟩,⟨(R u45 Z2096 45),(R Z5380 u84 84),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2774,Z6648,Z2774,Z2774⟩⟩,⟨⟨Z564,Z3793,Z564,Z564⟩,⟨(R u29 Z1509 29),(R (R Z4926 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u106 Z2282 106),Z5646,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z2946,Z6903,Z2946,Z2946⟩⟩,⟨⟨Z982,(R (R Z4075 u12 12) u76 76),Z982,Z982⟩,⟨(R Z1786 u39 39),(R (R Z5003 u12 12) u76 76),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u80 Z2476 80),Z6058,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3056,(R (R Z7169 u64 64) u128 128),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3382,(R (R Z7729 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1304,(R Z4276 u84 84),Z1304,Z1304⟩,⟨Z1962,(R Z5203 u84 84),Z1962,Z1962⟩,⟨Z2648,Z6508,Z2648,Z2648⟩⟩,⟨⟨Z343,Z3632,Z343,Z343⟩,⟨Z1428,Z4606,Z1428,Z1428⟩,⟨(R u106 Z2179 106),(R Z5412 u84 84),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2794,Z6704,Z2794,Z2794⟩⟩,⟨⟨(R Z747 u16 16),Z3825,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1567 29),(R (R (R Z4946 u12 12) u76 76) u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2319 109),Z5760,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2983,Z6987,Z2983,Z2983⟩⟩,⟨⟨(R Z1010 u24 24),(R (R Z4103 u12 12) u76 76),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1823,(R (R Z5025 u12 12) u76 76),Z1823,Z1823⟩,⟨(R u113 Z2512 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3092,(R (R Z7361 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3462,(R (R Z7790 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1346,Z4346,Z1346,Z1346⟩,⟨(R u103 Z2016 103),Z5302,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u49 Z2682 49),Z6546,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3672,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1469 29),Z4687,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2212,Z5475,Z2212,Z2212⟩,⟨(R u103 Z2830 103),Z6807,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3868,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z4964 u12 12) u76 76),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5869,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3006,Z7060,Z3006,Z3006⟩⟩,⟨⟨(R Z1118 u24 24),(R Z4124 u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1839,(R (R Z5054 u12 12) u76 76),Z1839,Z1839⟩,⟨(R u49 Z2529 49),Z6182,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7519,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3179 u64 64),Z7526,(R u1 Z9 1)⟩,⟨(R u88 Z1125 88),(R Z4136 u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1848,(R (R Z5074 u78 78) u84 84),Z1848,Z1848⟩,⟨(R u113 Z2550 113),Z6208,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z147 8),Z3488,(R (R Z7817 u64 64) u128 128),(R u8 Z147 8)⟩,⟨Z1351,Z4374,Z1351,Z1351⟩,⟨(R u103 Z2026 103),(R Z5315 u84 84),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u113 Z2713 113),Z6564,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z459,Z3716,Z459,Z459⟩,⟨(R u29 Z1477 29),Z4712,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2224,Z5506,Z2224,Z2224⟩,⟨Z2841,Z6815,Z2841,Z2841⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3877,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z4969 u12 12) u76 76),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u109 Z2363 109),Z5960,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3018,Z7086,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3237,Z7578,(R u65 Z30 65)⟩,⟨(R Z1173 u24 24),(R Z4186 u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1864,(R Z5100 u78 78),Z1864,Z1864⟩,⟨(R u49 Z2587 49),(R (R Z6292 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z244,Z3528,Z244,Z244⟩,⟨Z1381,Z4494,Z1381,Z1381⟩,⟨(R u103 Z2059 103),(R Z5353 u84 84),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2757,Z6608,Z2757,Z2757⟩⟩,⟨⟨Z550,Z3760,Z550,Z550⟩,⟨(R u93 Z1498 93),(R (R (R Z4911 u12 12) u76 76) u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2266 u12 12) u42 42),Z5593,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R Z2887 u128 128),Z6856,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z936,(R (R Z4055 u12 12) u76 76),Z936,Z936⟩,⟨(R Z1737 u42 42),(R (R Z4990 u12 12) u76 76),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6008,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3044,(R (R Z7127 u64 64) u128 128),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3331,Z7688,(R u65 Z63 65)⟩,⟨(R u88 Z1242 88),Z4247,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1925,(R Z5164 u78 78),Z1925,Z1925⟩,⟨Z2628,Z6426,Z2628,Z2628⟩⟩,⟨⟨(R Z298 u78 78),Z3591,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1411,Z4567,Z1411,Z1411⟩,⟨(R u109 Z2121 109),(R Z5387 u84 84),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2779,Z6660,Z2779,Z2779⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3800,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),(R (R Z4933 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2300 45),Z5670,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2964,Z6946,Z2964,Z2964⟩⟩,⟨⟨Z988,(R (R Z4083 u12 12) u76 76),Z988,Z988⟩,⟨(R u103 Z1796 103),(R (R Z5010 u12 12) u76 76),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2496 49),Z6070,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3067,(R (R Z7226 u64 64) u128 128),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3399,(R (R Z7740 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1316,(R Z4298 u84 84),Z1316,Z1316⟩,⟨Z1972,Z5223,Z1972,Z1972⟩,⟨Z2660,Z6524,Z2660,Z2660⟩⟩,⟨⟨(R u8 Z354 8),Z3641,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1439 u12 12),Z4615,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u106 Z2185 106),(R Z5417 u84 84),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z2810 u39 39),Z6732,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u80 Z758 80),Z3831,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1582 93),(R (R (R Z4951 u12 12) u76 76) u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2324 109),Z5784,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u106 Z2988 106),Z7011,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z1065,(R (R Z4108 u12 12) u76 76),Z1065,Z1065⟩,⟨Z1828,(R (R Z5043 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u113 Z2517 113),Z6144,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3100 u128 128),Z7492,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3202,Z7534,(R u1 Z18 1)⟩,⟨(R u88 Z1135 88),(R Z4152 u78 78),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1852,(R (R Z5082 u78 78) u84 84),Z1852,Z1852⟩,⟨(R u113 Z2554 113),Z6228,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3495,(R (R Z7841 u64 64) u128 128),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1356,Z4388,Z1356,Z1356⟩,⟨Z2030,(R Z5323 u84 84),Z2030,Z2030⟩,⟨Z2734,Z6572,Z2734,Z2734⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3725,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u93 Z1486 93),Z4720,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2235,Z5527,Z2235,Z2235⟩,⟨(R (R Z2864 u24 24) u64 64),Z6831,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z897,Z3881,Z897,Z897⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4975 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2386 45),Z5978,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3029,(R (R Z7094 u64 64) u128 128),Z3029,Z3029⟩⟩⟩,⟨⟨⟨Z35,(R Z3260 u128 128),Z7585,Z35⟩,⟨(R u88 Z1179 88),Z4194,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1868,(R Z5109 u78 78),Z1868,Z1868⟩,⟨(R u49 Z2591 49),Z6378,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z258 8),Z3540,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1391,Z4510,Z1391,Z1391⟩,⟨Z2067,(R Z5360 u84 84),Z2067,Z2067⟩,⟨Z2764,Z6624,Z2764,Z2764⟩⟩,⟨⟨Z557,Z3764,Z557,Z557⟩,⟨(R u29 Z1502 29),(R (R (R Z4917 u12 12) u76 76) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u106 Z2270 106),Z5611,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u113 Z2921 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z954,(R (R Z4062 u12 12) u76 76),Z954,Z954⟩,⟨(R u106 Z1753 106),(R (R Z4996 u12 12) u76 76),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6024,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3048,Z7145,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3339,Z7697,(R u65 Z67 65)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),Z4252,(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z1940,(R Z5189 u78 78),Z1940,Z1940⟩,⟨Z2640,Z6440,Z2640,Z2640⟩⟩,⟨⟨(R u8 Z303 8),Z3614,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1415,Z4584,Z1415,Z1415⟩,⟨(R u106 Z2166 106),(R Z5404 u84 84),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2783,(R (R Z6672 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R Z695 u16 16),Z3813,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1554 29),(R (R (R Z4937 u12 12) u76 76) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2312 45),Z5700,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2970 u42 42),Z6952,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨Z997,(R (R Z4087 u12 12) u76 76),Z997,Z997⟩,⟨(R u103 Z1809 103),(R (R Z5016 u12 12) u76 76),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2505 49),Z6078,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3077 u64 64),Z7311,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3451,(R (R Z7758 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1323,(R Z4311 u84 84),Z1323,Z1323⟩,⟨Z1976,Z5253,Z1976,Z1976⟩,⟨Z2671,(R (R Z6531 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3647,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1452,Z4620,Z1452,Z1452⟩,⟨Z2189,Z5441,Z2189,Z2189⟩,⟨Z2818,(R (R Z6747 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z3847,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1592 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2329,Z5788,Z2329,Z2329⟩,⟨(R u106 Z2992 106),(R (R Z7026 u64 64) u128 128),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4114 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1832,(R (R Z5047 u12 12) u76 76),Z1832,Z1832⟩,⟨Z2522,Z6154,Z2522,Z2522⟩,⟨(R Z3104 u128 128),(R (R Z7500 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3208 u128 128),(R (R Z7551 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1148,(R Z4165 u78 78),Z1148,Z1148⟩,⟨Z1856,(R (R Z5087 u78 78) u84 84),Z1856,Z1856⟩,⟨(R u113 Z2558 113),Z6252,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3503,(R (R Z7851 u64 64) u128 128),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1360,Z4430,Z1360,Z1360⟩,⟨Z2044,(R Z5334 u84 84),Z2044,Z2044⟩,⟨Z2743,Z6584,Z2743,Z2743⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3735,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1490 93),Z4732,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2239,Z5572,Z2239,Z2239⟩,⟨(R u88 Z2870 88),Z6840,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z926,Z3886,Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4980 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2409 109),Z5990,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3033,Z7100,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3318,Z7606,(R u1 Z39 1)⟩,⟨(R u88 Z1183 88),Z4215,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u45 Z1879 45),(R Z5123 u78 78),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2605 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3572,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1400,Z4530,Z1400,Z1400⟩,⟨(R Z2082 u72 72),(R Z5377 u84 84),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2771,Z6636,Z2771,Z2771⟩⟩,⟨⟨(R Z561 u76 76),Z3771,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1506 29),(R (R (R Z4921 u12 12) u76 76) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2276,Z5616,Z2276,Z2276⟩,⟨(R u113 Z2934 113),Z6885,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z979,(R (R Z4070 u12 12) u76 76),Z979,Z979⟩,⟨Z1761,(R (R Z5000 u12 12) u76 76),Z1761,Z1761⟩,⟨(R u80 Z2468 80),Z6032,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3052,(R (R Z7151 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3355,(R (R Z7717 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R u93 Z1281 93),(R Z4266 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1948,(R Z5194 u84 84),Z1948,Z1948⟩,⟨Z2645,Z6496,Z2645,Z2645⟩⟩,⟨⟨Z340,Z3618,Z340,Z340⟩,⟨Z1422,Z4598,Z1422,Z1422⟩,⟨(R u106 Z2176 106),(R Z5409 u84 84),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2787,(R (R Z6688 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z742,Z3820,Z742,Z742⟩,⟨(R u29 Z1564 29),(R (R (R Z4941 u12 12) u76 76) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2316 109),Z5715,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u106 Z2978 106),Z6960,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z1004,(R (R Z4099 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1820,(R (R Z5020 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u113 Z2509 113),Z6092,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3086,Z7324,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3456,Z7770,(R u65 Z118 65)⟩,⟨Z1336,Z4326,Z1336,Z1336⟩,⟨(R u103 Z2010 103),Z5298,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2678 u84 84),Z6538,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u1 Z408 1),Z3661,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1464 u76 76) u84 84),Z4681,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2205,Z5464,Z2205,Z2205⟩,⟨(R u103 Z2823 103),Z6796,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z3860,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨Z1604,(R (R Z4961 u12 12) u76 76),Z1604,Z1604⟩,⟨(R u45 Z2337 45),Z5858,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3002,Z7054,Z3002,Z3002⟩⟩,⟨⟨Z1102,(R (R Z4119 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1836,(R (R Z5051 u12 12) u76 76),Z1836,Z1836⟩,⟨(R u49 Z2526 49),(R (R Z6168 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7516,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3232 u64 64),(R (R Z7560 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R Z1169 u24 24),(R Z4176 u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1860,(R Z5096 u78 78),Z1860,Z1860⟩,⟨(R u49 Z2577 49),Z6276,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3517,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1370,Z4470,Z1370,Z1370⟩,⟨(R u8 Z2049 8),(R Z5339 u84 84),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2749,(R (R Z6598 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨Z530,Z3741,Z530,Z530⟩,⟨(R u93 Z1494 93),(R (R (R Z4907 u12 12) u76 76) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2247,Z5577,Z2247,Z2247⟩,⟨Z2878,Z6848,Z2878,Z2878⟩⟩,⟨⟨(R Z931 u84 84),(R (R (R Z4050 u12 12) u76 76) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1733 u42 42),(R (R Z4986 u12 12) u76 76),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5998,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3038,Z7105,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3323,(R (R Z7626 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1200,Z4231,Z1200,Z1200⟩,⟨(R u109 Z1906 109),(R Z5153 u78 78),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2615 113),Z6416,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3582,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1407,Z4550,Z1407,Z1407⟩,⟨(R Z2107 u42 42),(R Z5381 u84 84),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2775,(R (R Z6650 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3794,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1510 29),(R (R Z4927 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2285,Z5647,Z2285,Z2285⟩,⟨Z2947,Z6909,Z2947,Z2947⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4078 u12 12) u76 76),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1787 u39 39),(R (R Z5006 u12 12) u76 76),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u80 Z2479 80),Z6060,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3060,Z7204,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3392,(R (R Z7731 u64 64) u128 128),(R u1 Z90 1)⟩,⟨Z1307,(R Z4277 u84 84),Z1307,Z1307⟩,⟨Z1963,(R Z5205 u84 84),Z1963,Z1963⟩,⟨Z2649,Z6510,Z2649,Z2649⟩⟩,⟨⟨(R u103 Z344 103),Z3633,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1431,Z4607,Z1431,Z1431⟩,⟨(R u106 Z2181 106),(R Z5413 u84 84),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2796,(R (R Z6708 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R Z748 u16 16),Z3826,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1568 29),(R (R (R Z4947 u12 12) u76 76) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2320 109),Z5775,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u106 Z2984 106),(R (R Z6991 u64 64) u128 128),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R Z1015 u24 24),(R (R Z4104 u12 12) u76 76),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1824,(R (R Z5026 u12 12) u76 76),Z1824,Z1824⟩,⟨(R u113 Z2513 113),Z6120,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3093,(R (R Z7369 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3463,(R (R Z7795 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1347,Z4362,Z1347,Z1347⟩,⟨(R u103 Z2021 103),Z5303,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u49 Z2688 49),Z6548,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3675,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1470 29),Z4691,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2215,Z5496,Z2215,Z2215⟩,⟨(R u103 Z2832 103),Z6808,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3873,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4965 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2357 109),(R (R Z5950 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3009,(R (R Z7067 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨(R Z1119 u24 24),(R (R Z4126 u78 78) u84 84),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1844,(R (R Z5055 u12 12) u76 76),Z1844,Z1844⟩,⟨(R u49 Z2530 49),Z6184,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7520,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32662 ok32662)
