import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s26560 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 86871887822876) (lf 1400875) (lf 1400875)) (node (lf 126458200121478) (lf 882796796832153638) (lf 126458200121478) (lf 126458200121478)) (node (lf 1621357445551800392) (lf 9076843009546522525732) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 11476787339) (lf 3211625) (lf 11476787339) (lf 11476787339)) (node (lf 11879702701) (lf 100067235512366) (lf 11879702701) (lf 11879702701)) (node (lf 132506252353737) (lf 1130531063778312272) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084202601) (lf 9076861034940148318264) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 117110136348821) (lf 138548935098396) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953542169) (lf 7822338331533634011208) (lf 35737953542169) (lf 35737953542169)) (node (lf 1549291054011318296) (lf 6051207674188580175886) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 17114783927)) (node (node (lf 6241361941) (lf 123158187999296) (lf 6241361941) (lf 6241361941)) (node (lf 4362592311) (lf 738675560972320788) (lf 4362592311) (lf 4362592311)) (node (lf 140752589668572) (lf 9445561710542689075222) (lf 140752589668572) (lf 140752589668572)) (lf 17249067261))) (node (node (node (lf 2483134469) (lf 3424567) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416805) (lf 9298077833243826683932) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638012103) (lf 1130511270421233712) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930605) (lf 8707908129171172032550) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918820095354028164) (lf 3277175) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16308953267) (lf 7527136372163099492404) (lf 16308953267) (lf 16308953267)) (node (lf 7852433429) (lf 1108015258960576620) (lf 7852433429) (lf 7852433429)) (node (lf 132507192107217) (lf 9076861041537218084932) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 84023517438318590189256710) (lf 95669054717996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416622745) (lf 9372081028500401651824) (lf 12416622745) (lf 12416622745)) (node (lf 1728667) (lf 8707908115977032499214) (lf 1728667) (lf 1728667)) (lf 140753999134904)) (node (node (lf 2080612377) (lf 1753174) (lf 2080612377) (lf 2080612377)) (node (lf 17114325175) (lf 1130534358286712852) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 7231871364596804927524) (lf 1876069) (lf 1876069)) (lf 17248952545))) (node (node (node (lf 1543626759) (lf 3178821) (lf 1543626759) (lf 1543626759)) (node (lf 8707655931444491223180) (lf 9371765731446508404766) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 891813891691561016) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 8781541988576371720240) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 783713206178758790) (lf 3441023) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702859460757) (lf 7822320307239519846454) (lf 134702859460757) (lf 134702859460757)) (node (lf 6376054807) (lf 6789140486433576091660) (lf 6376054807) (lf 6376054807)) (node (lf 16443662547) (lf 9445831958406169002064) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171532423) (lf 112161863598126) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564827) (lf 936833944040112140) (lf 1564827) (lf 1564827)) (node (lf 16980386013) (lf 8707655917696434176020) (lf 16980386013) (lf 16980386013)) (lf 114852565098911132447113276)) (node (node (lf 1315106070263537668) (lf 85772107743256) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 9445602264933595545776) (lf 1130533258909286422) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676901) (lf 9076590807967389319204) (lf 15906676901) (lf 15906676901)) (lf 3547567))) (node (node (node (lf 1253511) (lf 3293521) (lf 1253511) (lf 1253511)) (node (lf 131403519221903) (lf 9297969755648862617644) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132676) (lf 1130531062973005892) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203907735787) (lf 7674728341350577111096) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 83418980840614172431630340) (lf 123155503644696) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633159703) (lf 131954281152576) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108003719927611542) (lf 9445525676248111906828) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16443547861)) (node (node (lf 3825410069) (lf 139650057355316) (lf 3825410069) (lf 3825410069)) (node (lf 8389107765) (lf 1130494775464869902) (lf 8389107765) (lf 8389107765)) (node (lf 17114603743) (lf 6789140491931134230550) (lf 17114603743) (lf 17114603743)) (lf 9445881521099734106334)) (node (node (lf 15503581351) (lf 7379562404179991855128) (lf 15503581351) (lf 15503581351)) (node (lf 954875284611965060) (lf 936838887815544859) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16577798375) (lf 7674737337554715590692) (lf 16577798375) (lf 16577798375)) (lf 3490077)))) (node (node (node (node (lf 155655) (lf 3457325) (lf 155655) (lf 155655)) (node (lf 15772000427) (lf 9371657643955939688476) (lf 15772000427) (lf 15772000427)) (node (lf 57729259987013) (lf 1130517866820010022) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145189) (lf 9445795905419894161444) (lf 16175145189) (lf 16175145189))) (node (node (lf 42334217805837) (lf 3342697) (lf 42334217805837) (lf 42334217805837)) (node (lf 132504104607919) (lf 8855256906177794457646) (lf 132504104607919) (lf 132504104607919)) (node (lf 131956429430984) (lf 1130538760359821392) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129722695761) (lf 7674737355146901635140) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7822230218758660702340) (lf 98966650126366) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416639157) (lf 9298113886230101524552) (lf 12416639157) (lf 12416639157)) (node (lf 104576584825608356753915930) (lf 7231862345302922264590) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9372058511608756486326)) (node (node (lf 990895282651873428) (lf 112163608428616) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228309039) (lf 1130500273425743892) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 8707754997987748134934) (lf 843877) (lf 843877)) (lf 17249067249))) (node (node (node (lf 4630814725) (lf 3227961) (lf 4630814725) (lf 4630814725)) (node (lf 90671650296583557193433100) (lf 139648446742556) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638077641) (lf 1130517867491098672) (lf 15638077641) (lf 15638077641)) (node (lf 110016382146554406048989228) (lf 7305739412282139934768) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 64325255864371) (lf 9298023803242437673012) (lf 64325255864371) (lf 64325255864371)) (node (lf 117112149942421) (lf 1130538762373087342) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507191877809) (lf 9076734941847163109446) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 87421443301523) (lf 109962706092076) (lf 87421443301523) (lf 87421443301523)) (node (lf 1515673) (lf 1130484879725854732) (lf 1515673) (lf 1515673)) (node (lf 6510321749) (lf 6125057704176870785044) (lf 6510321749) (lf 6510321749)) (lf 2056315)) (node (node (lf 6509813785) (lf 2080894) (lf 6509813785) (lf 6509813785)) (node (lf 9371810785588483047582) (lf 1130493676490096662) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047258149) (lf 8707610890496253411364) (lf 7047258149) (lf 7047258149)) (lf 9482770506746634698944))) (node (node (node (lf 4764917767) (lf 3293509) (lf 4764917767) (lf 4764917767)) (node (lf 1433647) (lf 109961766567966) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 1130531062167699512) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127393965) (lf 8781587024572645507120) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013707411) (lf 85772107743256) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 116560447045686) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 8560027917512914272268) (lf 65426780905495) (lf 65426780905495)) (node (lf 16309182643) (lf 9076897092324469669996) (lf 16309182643) (lf 16309182643))) (node (node (lf 7896026205551489900690) (lf 123156980039726) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2056371) (lf 1130533258238197772) (lf 2056371) (lf 2056371)) (node (lf 14832803997) (lf 7305793440084505690132) (lf 14832803997) (lf 14832803997)) (lf 9445872513900345000124)) (node (node (lf 12148056197) (lf 7527046284777389129752) (lf 12148056197) (lf 12148056197)) (node (lf 1153027620096901296) (lf 1107970730551590934) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 9003074085041038983332) (lf 7674674287159932289060) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162383))) (node (node (node (lf 13490135173) (lf 3211609) (lf 13490135173) (lf 13490135173)) (node (lf 8781505959783715651750) (lf 7822284272944942678060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854107422429315212) (lf 1130537660042870852) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735727) (lf 9445615772429915291704) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117108257235091) (lf 86871887822876) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968418967) (lf 8265096213702441074752) (lf 135801968418967) (lf 135801968418967)) (node (lf 5839167561) (lf 8781532961585907662860) (lf 5839167561) (lf 5839167561)) (lf 9298262528114529304756)) (node (node (lf 12416393367) (lf 1490998) (lf 12416393367) (lf 12416393367)) (node (lf 12953559221) (lf 1130511268139532302) (lf 12953559221) (lf 12953559221)) (node (lf 17114587295) (lf 8560027923010472411158) (lf 17114587295) (lf 17114587295)) (lf 9408965512754617893054)) (node (node (lf 1035927981531652230) (lf 8265006119719660945432) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1630279) (lf 1044925283906158628) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 9002902910864219226148) (lf 16040911047) (lf 16040911047)) (lf 3244321)))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 1138821) (lf 1138821)) (node (lf 1053937981860438154) (lf 8264916049926136627228) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5436416069) (lf 1071947981182058534) (lf 5436416069) (lf 5436416069)) (node (lf 7449976939) (lf 9445561719338782097446) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000834017453136196747268) (lf 3285391) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16174817457) (lf 9371810776238875213870) (lf 16174817457) (lf 16174817457)) (node (lf 16309199059) (lf 1130534363923857512) (lf 16309199059) (lf 16309199059)) (node (lf 70926084153425) (lf 9076689904751377694788) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 17044108140563) (lf 112160789856286) (lf 17044108140563) (lf 17044108140563)) (node (lf 12416639129) (lf 138552693194836) (lf 12416639129) (lf 12416639129)) (node (lf 2056413) (lf 9002749776382260445198) (lf 2056413) (lf 2056413)) (lf 17249001705)) (node (node (lf 2080563215) (lf 138551887888456) (lf 2080563215) (lf 2080563215)) (node (lf 8523341871) (lf 891797948303196180) (lf 8523341871) (lf 8523341871)) (node (lf 1594336947366314084) (lf 9445669796933746163734) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 141304358904001))) (node (node (node (lf 1613957) (lf 3391803) (lf 1613957) (lf 1613957)) (node (lf 97318390292621) (lf 6715398556030482104350) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772262603) (lf 1130533260654116912) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 9445561724836340236336) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1215997190170861574) (lf 3416479) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 64325255864341) (lf 9298059832039456702516) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364932) (lf 6051171644292049518604) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419117745) (lf 9445777909713082318918) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 100615985504407) (lf 123156845821996) (lf 100615985504407) (lf 100615985504407)) (node (lf 94905178124558540946620442) (lf 1130494775330652172) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241820749) (lf 7305649324896429572116) (lf 6241820749) (lf 6241820749)) (lf 2089211)) (node (node (lf 6510092317) (lf 139652204838996) (lf 6510092317) (lf 6510092317)) (node (lf 35738222010417) (lf 1130500273559961622) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852564549) (lf 6789194542823244169252) (lf 7852564549) (lf 7852564549)) (lf 3219847))) (node (node (node (lf 1368199) (lf 3227975) (lf 1368199) (lf 1368199)) (node (lf 25841409253391) (lf 131951999451166) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871693) (lf 1130537659237564472) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368015970476) (lf 8707908134668730171440) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7748434236364146507923) (lf 98966247473176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 109964048269376) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 9076536751577721241612) (lf 135804116164759) (lf 135804116164759)) (lf 13724936101522781798484)) (node (node (lf 1253401) (lf 100067638165556) (lf 1253401) (lf 1253401)) (node (lf 9224227824150015983770) (lf 1130538755796418572) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826911) (lf 8707800032884510294036) (lf 1826911) (lf 1826911)) (lf 70927023792239)) (node (node (lf 1368103) (lf 8855220865286147522584) (lf 1368103) (lf 1368103)) (node (lf 11953940561512800755716) (lf 1130494776941264932) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7047274567) (lf 9076626836764408348708) (lf 7047274567) (lf 7047274567)) (lf 3162391))) (node (node (node (lf 1138699) (lf 3359067) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 7822338316140471222316) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192781) (lf 1044943975603830854) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372026984762366017710) (lf 8781541992974418231352) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 86321931657349) (lf 100066027552796) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925142) (lf 8265105220901695832128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839069209) (lf 9002947933666353479692) (lf 5839069209) (lf 5839069209)) (lf 13798732086116386258998)) (node (node (lf 253979) (lf 131953610063926) (lf 253979) (lf 253979)) (node (lf 12685058221) (lf 1044920335231418382) (lf 12685058221) (lf 12685058221)) (node (lf 6510321745) (lf 9445480645749396258838) (lf 6510321745) (lf 6510321745)) (lf 70927023841345)) (node (node (lf 1908903) (lf 112160387203096) (lf 1908903) (lf 1908903)) (node (lf 1468229559387742214) (lf 1071946881670430756) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 15503777959) (lf 8707800041680603316260) (lf 15503777959) (lf 15503777959)) (lf 3227941)))) (node (node (node (node (lf 1204363) (lf 3424565) (lf 1204363) (lf 1204363)) (node (lf 59926672416811) (lf 7379562406379015110684) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455614661) (lf 1153059504457252902) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943787) (lf 8707755006783841157158) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049477) (lf 3195253) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282405043) (lf 8855392014166615818286) (lf 12282405043) (lf 12282405043)) (node (lf 1089988771796639890) (lf 1130534364192292972) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 111225898279995991998988336) (lf 9002947964452679057476) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 47832446984211) (lf 123155906297886) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288703129) (lf 139654889193596) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056415) (lf 8707655914397899292686) (lf 2056415) (lf 2056415)) (lf 17248985273)) (node (node (lf 999886538786652302) (lf 131955086458956) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575583) (lf 1130531059751780372) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 9445804904922567524374) (lf 1925351) (lf 1925351)) (lf 17249050817))) (node (node (node (lf 11074183301) (lf 3350935) (lf 11074183301) (lf 11074183301)) (node (lf 103915460010125) (lf 9297942726354516951070) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 1107982275759226928) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 9445615768031868780592) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 86871016292486) (lf 3539325) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702322573461) (lf 105565330604086) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 8707529812508821061644) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445818463007429755056) (lf 9445804931310846591046) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 118209782161559) (lf 98967723868206) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548443) (lf 882790748511567884) (lf 1548443) (lf 1548443)) (node (lf 6241755165) (lf 9445471637450629873684) (lf 6241755165) (lf 6241755165)) (lf 114852675792889672658419804)) (node (node (lf 1351717) (lf 138554572243056) (lf 1351717) (lf 1351717)) (node (lf 8657575985) (lf 1130512368188047382) (lf 8657575985) (lf 8657575985)) (node (lf 16443580645) (lf 8560081973902582349860) (lf 16443580645) (lf 16443580645)) (lf 3326211))) (node (node (node (lf 13355835527) (lf 3293515) (lf 13355835527) (lf 13355835527)) (node (lf 131403519221931) (lf 7527055302971760164908) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306155323533) (lf 1130512371275055172) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574767) (lf 9445795912016963928112) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801155093) (lf 112160387203096) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424767508503) (lf 9298077853035035983936) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 9445480640251838119948) (lf 135804116066455) (lf 135804116066455)) (lf 16443662517)) (node (node (lf 204823) (lf 1474612) (lf 204823) (lf 204823)) (node (lf 4362575901) (lf 1130485979371716622) (lf 4362575901) (lf 4362575901)) (node (lf 8523604055) (lf 9076861015148939018260) (lf 8523604055) (lf 8523604055)) (lf 115457101795695841518534718)) (node (node (lf 1324114368627269638) (lf 7822230218754297856024) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 125908377215173) (lf 882795697320525860) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986798663) (lf 8560172045895129923620) (lf 7986798663) (lf 7986798663)) (lf 3375389))) (node (node (node (lf 5033287691) (lf 3195235) (lf 5033287691) (lf 5033287691)) (node (lf 62126769446959) (lf 138550008840236) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271053890756684) (lf 1130537660177088582) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 1144045712696983726) (lf 8707800052675719594040) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108257235077) (lf 1277980) (lf 117108257235077) (lf 117108257235077)) (node (lf 1515577) (lf 9298239982621621616704) (lf 1515577) (lf 1515577)) (node (lf 1549291054145634376) (lf 9076861010750892507148) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 16577880279)) (node (node (lf 1269899) (lf 112163071557696) (lf 1269899) (lf 1269899)) (node (lf 16980091053) (lf 1130534357884059662) (lf 16980091053) (lf 16980091053)) (node (lf 141302345490641) (lf 9076590800270807924758) (lf 141302345490641) (lf 141302345490641)) (lf 70926889525345)) (node (node (lf 1515697) (lf 9371909843336049639448) (lf 1515697) (lf 1515697)) (node (lf 126458200129735) (lf 1153059504323035172) (lf 126458200129735) (lf 126458200129735)) (node (lf 13282160193960349040712) (lf 9445669804630327558180) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3162407))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 90117) (lf 90117)) (node (lf 3154485291) (lf 7822131141761518780444) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 1130511269750145062) (lf 1646665) (lf 1646665)) (node (lf 1621357445551784008) (lf 9445777891021384646692) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 13624270987) (lf 3228009) (lf 13624270987) (lf 13624270987)) (node (lf 132503030849709) (lf 7822239238048180518958) (lf 132503030849709) (lf 132503030849709)) (node (lf 123159329734856) (lf 1130533262801600592) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129856913489) (lf 9445795916415010439224) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6641530511650192507012) (lf 139648446742556) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1405154423445291032) (lf 117661166649416) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 761939) (lf 6125057700878335901710) (lf 761939) (lf 761939)) (lf 16577781975)) (node (node (lf 85837127663780156267462668) (lf 131954281152576) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592303) (lf 1130493676355878932) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942032) (lf 9445615753738217619478) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304359002353))) (node (node (node (lf 4630618117) (lf 3473719) (lf 4630618117) (lf 4630618117)) (node (lf 33538393350157) (lf 116558702215196) (lf 33538393350157) (lf 33538393350157)) (node (lf 128107132035269) (lf 891809493645049904) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129722466349) (lf 9076861025044543668262) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828891447050372) (lf 3309943) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1089971177462849682) (lf 105565196386356) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 64327135043605) (lf 1130538762238869612) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 9445831951809099235396) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84023517546408279848181778) (lf 98967589650476) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 12953526425) (lf 138004279394331) (lf 12953526425) (lf 12953526425)) (node (lf 2056395) (lf 8781713106670514438158) (lf 2056395) (lf 2056395)) (lf 135256306679992)) (node (node (lf 4362330141) (lf 1835104) (lf 4362330141) (lf 4362330141)) (node (lf 12819226783) (lf 1130537656821645332) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 7305658340891777351716) (lf 7315726437) (lf 7315726437)) (lf 17248952513))) (node (node (node (lf 2617368583) (lf 3195205) (lf 2617368583) (lf 2617368583)) (node (lf 8707709976289488486540) (lf 7527136360068471586846) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827885064449117683724) (lf 1130512370469748792) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127590605) (lf 9076689893756261417008) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1204243) (lf 3473791) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 7896107283534492270646) (lf 134702322458773) (lf 134702322458773)) (node (lf 7986667591) (lf 7231862344203410636812) (lf 7986667591) (lf 7986667591)) (node (lf 16443662515) (lf 8781713156148537688168) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782210711) (lf 1425454) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056383) (lf 1044920335097200652) (lf 2056383) (lf 2056383)) (node (lf 15101304989) (lf 7305739396888977145876) (lf 15101304989) (lf 15101304989)) (lf 141304224719085)) (node (node (lf 12148121765) (lf 6346391613663047041048) (lf 12148121765) (lf 12148121765)) (node (lf 1153027620231151800) (lf 1071941933532561430) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 9445525689442251440164) (lf 16443547845) (lf 16443547845)) (lf 3195149))) (node (node (node (lf 13490135175) (lf 3424597) (lf 13490135175) (lf 13490135175)) (node (lf 131403384971407) (lf 7084369473998944649260) (lf 131403384971407) (lf 131403384971407)) (node (lf 8117504253868195217548) (lf 1130533261996294212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192090799) (lf 8560172056890246201400) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 83418980840616371656237060) (lf 131951596797976) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93696104730989123407855638) (lf 138551351017536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553853078) (lf 9445561705045130936332) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16443547829)) (node (node (lf 466969) (lf 105565330604086) (lf 466969) (lf 466969)) (node (lf 4094009373) (lf 792718756098211854) (lf 4094009373) (lf 4094009373)) (node (lf 15101321375) (lf 7231862349700968775702) (lf 15101321375) (lf 15101321375)) (lf 9445881521099734106302)) (node (node (lf 15503646887) (lf 105563317338136) (lf 15503646887) (lf 15503646887)) (node (lf 1026932878649892996) (lf 936838892849070116) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638257863) (lf 8560181053094384680996) (lf 15638257863) (lf 15638257863)) (lf 3522845)))) (node (node (node (node (lf 155659) (lf 3457327) (lf 155659) (lf 155659)) (node (lf 11745452171) (lf 6641602571436743295004) (lf 11745452171) (lf 11745452171)) (node (lf 5436416071) (lf 1044926383417786406) (lf 5436416071) (lf 5436416071)) (node (lf 1908965) (lf 9445831934216913190948) (lf 1908965) (lf 1908965))) (node (node (lf 9887652997285959254020) (lf 3195245) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12953460909) (lf 9371765740242601426990) (lf 12953460909) (lf 12953460909)) (node (lf 1728595) (lf 1153035864219058256) (lf 1728595) (lf 1728595)) (node (lf 62129722695729) (lf 8560181070686570725444) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7822230220957683957892) (lf 100066161770526) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526455) (lf 9371900862525073948744) (lf 12953526455) (lf 12953526455)) (node (lf 1827037) (lf 7305649321597894688782) (lf 1827037) (lf 1827037)) (lf 17249001717)) (node (node (lf 990895282651873420) (lf 1638472) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309023) (lf 1130504671472320532) (lf 4228309023) (lf 4228309023)) (node (lf 942181) (lf 8781541974282720559126) (lf 942181) (lf 942181)) (lf 17249067233))) (node (node (node (lf 1155205) (lf 3277113) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307651620) (lf 6420241643651337650206) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044949476249747652) (lf 1044931880975925296) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104396091627) (lf 7674674293757002055728) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9961448981879698046982) (lf 3219847) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 64324987412517) (lf 7822320306140008218676) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206597) (lf 1153059509289091182) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419347153) (lf 9445669823322025230406) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 100615582834835) (lf 112161729380396) (lf 100615582834835) (lf 100615582834835)) (node (lf 499763) (lf 738675560435449868) (lf 499763) (lf 499763)) (node (lf 6510321741) (lf 6493992585651732906004) (lf 6510321741) (lf 6510321741)) (lf 1024123)) (node (node (lf 6510092319) (lf 123159530176596) (lf 6510092319) (lf 6510092319)) (node (lf 1581121) (lf 747682760361295894) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 9002758795676143108132) (lf 7852630117) (lf 7852630117)) (lf 3162371))) (node (node (node (lf 4765048839) (lf 3342661) (lf 4765048839) (lf 4765048839)) (node (lf 26941189316623) (lf 112160789856286) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 1062950677531951160) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298240007368016167116) (lf 9002947953457562779696) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161191059) (lf 86871619387416) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 131953610063926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038389123694614) (lf 8707601870102859120652) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9224480056519836713138) (lf 9445831973799331790956) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7896026202252887867526) (lf 131953073193006) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1400987) (lf 1071941932861472780) (lf 1400987) (lf 1400987)) (node (lf 16980353229) (lf 9445615752638705991700) (lf 16980353229) (lf 16980353229)) (lf 9445872513899808129212)) (node (node (lf 15369412773) (lf 8264916047727113371672) (lf 15369412773) (lf 15369412773)) (node (lf 1613893) (lf 1130538756467507222) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 8560118002699601379364) (lf 1892455) (lf 1892455)) (lf 3244303))) (node (node (node (lf 1646725) (lf 3277145) (lf 1646725) (lf 1646725)) (node (lf 8781442908838841073806) (lf 9298023798844391161900) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898083468) (lf 1130538759554515012) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773485231) (lf 7674737348549831868472) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516339626131) (lf 94568469331996) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968320663) (lf 8855392024062220468288) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839167513) (lf 9445624755439914237964) (lf 5839167513) (lf 5839167513)) (lf 2023543)) (node (node (lf 12416393365) (lf 116560447045686) (lf 12416393365) (lf 12416393365)) (node (lf 12953559213) (lf 1130512367651176462) (lf 12953559213) (lf 12953559213)) (node (lf 1144037465621446814) (lf 9002749780780306956310) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 2105473)) (node (node (lf 1368229) (lf 8855301930079440338968) (lf 1368229) (lf 1368229)) (node (lf 1468229559387750471) (lf 1130531060825522212) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 16040911015) (lf 9076689887159191650340) (lf 16040911015) (lf 16040911015)) (lf 3277089)))) (node (node (node (node (lf 1204357) (lf 3260721) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 9297933718055750565916) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 1130534359494672422) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 7305793449980110340134) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293049483) (lf 3375473) (lf 95118293049483) (lf 95118293049483)) (node (lf 1080969475564880044) (lf 7822320302841473335342) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14295916691) (lf 1130537662458789992) (lf 14295916691) (lf 14295916691)) (node (lf 70926084153393) (lf 9445624786226239815748) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 30238650343447) (lf 1294366) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515703) (lf 139652204838996) (lf 1515703) (lf 1515703)) (node (lf 1810587) (lf 9076536752677232869390) (lf 1810587) (lf 1810587)) (lf 17249001657)) (node (node (lf 86441664369572064459407374) (lf 1671244) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341855) (lf 1130512368053829652) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 8707908120375079010326) (lf 1892581) (lf 1892581)) (lf 141304358772929))) (node (node (node (lf 10000375941) (lf 3473723) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 7527055295275178770462) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980235) (lf 1071953478740197424) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 7305793455477668479024) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96217938911371) (lf 3441021) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987297813) (lf 9371846808334429126708) (lf 64324987297813) (lf 64324987297813)) (node (lf 990909030104334484) (lf 7231763265011608305676) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445818464107210014896) (lf 8781713137456840015942) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 118208171548823) (lf 131952938975276) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564861) (lf 792718755963994124) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 7674584206371291693076) (lf 8389369941) (lf 8389369941)) (lf 2056435)) (node (node (lf 6510092313) (lf 131956428636256) (lf 6510092313) (lf 6510092313)) (node (lf 4362543153) (lf 1130504671606538262) (lf 4362543153) (lf 4362543153)) (node (lf 7852564517) (lf 7231916400593078714404) (lf 7852564517) (lf 7852564517)) (lf 3227907))) (node (node (node (lf 1630343) (lf 3260743) (lf 1630343) (lf 1630343)) (node (lf 61026049777679) (lf 138549069316126) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510062301381) (lf 1130538758749208632) (lf 121510062301381) (lf 121510062301381)) (node (lf 9298226494919463764140) (lf 8781713125362212110384) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1220629) (lf 100065759117336) (lf 1220629) (lf 1220629)) (node (lf 31339772796951) (lf 9298059838636526469184) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804653068487) (lf 9445471633052583362572) (lf 135804653068487) (lf 135804653068487)) (lf 13724904574675183108148)) (node (node (lf 31337759301653) (lf 105565196386356) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548349) (lf 1153006726154289164) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 9002947938064399990804) (lf 6510338135) (lf 6510338135)) (lf 115457138711704186634747966)) (node (node (lf 30239724199943) (lf 6715425574329711493144) (lf 30239724199943) (lf 30239724199943)) (node (lf 11953940565910847266820) (lf 792723704772952100) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7047274535) (lf 9445561718239270469668) (lf 7047274535) (lf 7047274535)) (lf 3277079))) (node (node (node (lf 1006739467) (lf 3490139) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 8855355984270085161004) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 1130531063107223622) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080995317913796782) (lf 9002902921859335503928) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516339658901) (lf 105563585773596) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076626847213796245654) (lf 8855446067257749012544) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510256201) (lf 8707908114877520871436) (lf 6510256201) (lf 6510256201)) (lf 13798700558169410289718)) (node (node (lf 1286299) (lf 138550679928886) (lf 1286299) (lf 1286299)) (node (lf 12685058205) (lf 1130531059349127182) (lf 12685058205) (lf 12685058205)) (node (lf 8657838161) (lf 7305703369191469744150) (lf 8657838161) (lf 8657838161)) (lf 70927023743073)) (node (node (lf 1450149) (lf 131951596797976) (lf 1450149) (lf 1450149)) (node (lf 127008023060679) (lf 1130534359360454692) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266164902) (lf 8781587017975575740452) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260709)))) (node (node (node (node (lf 80273610948740) (lf 3473717) (lf 80273610948740) (lf 80273610948740)) (node (lf 24741897609229) (lf 105563585773596) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490512069) (lf 828759098861748272) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023324234301610) (lf 8781541983078813581350) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112710479093893) (lf 3277173) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170899) (lf 9371900848231422787630) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 1130537662727225452) (lf 1744981) (lf 1744981)) (node (lf 111225898279995991730552880) (lf 9445669822222513602628) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 47832447049751) (lf 131951999451166) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526453) (lf 9298240000213807661152) (lf 12953526453) (lf 12953526453)) (node (lf 1826971) (lf 9445561706144642564110) (lf 1826971) (lf 1826971)) (lf 16443580601)) (node (node (lf 999903581552459926) (lf 138552156323916) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114341567) (lf 1062934734143586324) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 9445831926520331796502) (lf 1990887) (lf 1990887)) (lf 141304224686305))) (node (node (node (lf 13221666949) (lf 3408193) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 9371729702649489375262) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 1130538758212337712) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823917) (lf 7674737344151785357360) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95667109314694) (lf 3359103) (lf 95667109314694) (lf 95667109314694)) (node (lf 103916265447573) (lf 7822284278442500816950) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269653250196) (lf 6051207673089068548108) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1990771) (lf 9445831952908610863174) (lf 1990771) (lf 1990771))) (node (node (lf 100615985488019) (lf 100067235512366) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056381) (lf 1130511268005314572) (lf 2056381) (lf 2056381)) (node (lf 8389369885) (lf 7305703368091958116372) (lf 8389369885) (lf 8389369885)) (lf 114852675792889672658419772)) (node (node (lf 1315079681447600132) (lf 139654083887216) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 96718788228421268288241712) (lf 1130517865746268182) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15638241477) (lf 8707655926492527198244) (lf 15638241477) (lf 15638241477)) (lf 3350935))) (node (node (node (lf 11208417415) (lf 3391821) (lf 11208417415) (lf 11208417415)) (node (lf 97318524477583) (lf 7084360466799689891884) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629957) (lf 936856485035114564) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438324271) (lf 9445804919216218685488) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46732801187861) (lf 1245208) (lf 46732801187861) (lf 46732801187861)) (node (lf 30239992635415) (lf 116561118134336) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951430) (lf 7305703363693911605260) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980549861)) (node (node (lf 3825410071) (lf 116560312827956) (lf 3825410071) (lf 3825410071)) (node (lf 8389140541) (lf 738675560569667598) (lf 8389140541) (lf 8389140541)) (node (lf 6376054815) (lf 9445795896623801139220) (lf 6376054815) (lf 6376054815)) (lf 141304358953199)) (node (node (lf 1324114369164140550) (lf 8855247886883911794712) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 117111478853765) (lf 1130511269615927332) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986798631) (lf 9002893903664964468772) (lf 7986798631) (lf 7986798631)) (lf 3391773))) (node (node (node (lf 9597722763) (lf 3309923) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446957) (lf 8855392013067104190508) (lf 62126769446957) (lf 62126769446957)) (node (lf 1513271053890756680) (lf 1130538759688732742) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1974385) (lf 9076734934150581715000) (lf 1974385) (lf 1974385))) (node (node (lf 117110136316053) (lf 116558702215196) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953558581) (lf 9372026958916594040896) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549291054145634328) (lf 9445795892225754628108) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 16577880247)) (node (node (lf 1286173) (lf 1572928) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 1130538755930636302) (lf 16980091037) (lf 16980091037)) (node (lf 141302345474257) (lf 9445525681745670045718) (lf 141302345474257) (lf 141302345474257)) (lf 70926889525313)) (node (node (lf 1908913) (lf 9372026936926361485336) (lf 1908913) (lf 1908913)) (node (lf 117661167575174) (lf 792724804284579878) (lf 117661167575174) (lf 117661167575174)) (node (lf 1621357445551800420) (lf 8707908128071660404772) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3211559))))) (node (node (node (node (node (lf 155653) (lf 3375405) (lf 155653) (lf 155653)) (node (lf 11745468587) (lf 8855148809891132719132) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453701) (lf 1130512369261789222) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175145191) (lf 9003074047650059616292) (lf 16175145191) (lf 16175145191))) (node (node (lf 7453250302387237781643) (lf 3260777) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953460911) (lf 7896026214343152943150) (lf 12953460911) (lf 12953460911)) (node (lf 131955422757064) (lf 1130534362313244752) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856913457) (lf 9445804923614265196600) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7822122132367603810436) (lf 94568603549726) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1405158271937331224) (lf 123158724870216) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 761931) (lf 6493992582353198022670) (lf 761931) (lf 761931)) (lf 16577781943)) (node (node (lf 846763051944411276) (lf 138551351017536) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592287) (lf 1130494775867523092) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668560) (lf 7674737329858134196246) (lf 140752589668560) (lf 140752589668560)) (lf 141304359002337))) (node (node (node (lf 2483200005) (lf 3178809) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416781) (lf 131951865233436) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027399365) (lf 1130512369932877872) (lf 14027399365) (lf 14027399365)) (node (lf 68726792429613) (lf 9445795906519405789222) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 918828892453707914) (lf 3342711) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1482805) (lf 7822284277342989189172) (lf 1482805) (lf 1482805)) (node (lf 102762974726246480931749908) (lf 1153059509154873452) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419363537) (lf 8560226107782356140102) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 84023517546404981246148614) (lf 100067101294636) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1581241) (lf 698136016963354636) (lf 1581241) (lf 1581241)) (node (lf 1663131) (lf 9076861011850404134926) (lf 1663131) (lf 1663131)) (lf 140753999036600)) (node (node (lf 6509813789) (lf 1966192) (lf 6509813789) (lf 6509813789)) (node (lf 17114325167) (lf 1130538756333289492) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 7674593222366639472676) (lf 7852597349) (lf 7852597349)) (lf 17248821441))) (node (node (node (lf 4764852231) (lf 3227973) (lf 4764852231) (lf 4764852231)) (node (lf 8707709974640019669132) (lf 105563719991326) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114897932) (lf 936849887965347896) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590573) (lf 9445624775231123537968) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1543675923) (lf 3506559) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 8855337975369133785142) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839052823) (lf 7305649320498383061004) (lf 5839052823) (lf 5839052823)) (node (lf 16577880275) (lf 9076861061328427384936) (lf 16577880275) (lf 16577880275))) (node (node (lf 6715326495144419672198) (lf 116559910174766) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466539) (lf 1130531059214909452) (lf 1466539) (lf 1466539)) (node (lf 14832804045) (lf 7674674278363839266836) (lf 14832804045) (lf 14832804045)) (lf 9445872513900345131228)) (node (node (lf 11611185285) (lf 86871619387416) (lf 11611185285) (lf 11611185285)) (node (lf 1153027620231151792) (lf 1130534358420930582) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443547813) (lf 7231952429390097743908) (lf 16443547813) (lf 16443547813)) (lf 3244301))) (node (node (node (lf 1646727) (lf 3424599) (lf 1646727) (lf 1646727)) (node (lf 131403384938639) (lf 8855256905078282829868) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707800064226900869260) (lf 1071964473856475204) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203907735783) (lf 9002893914660080746552) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 86321931657363) (lf 138548666662936) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730988573316399126) (lf 139650862661696) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798001593970114710) (lf 7305793435686459179020) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16443416757)) (node (node (lf 10268893333) (lf 109963377180726) (lf 10268893333) (lf 10268893333)) (node (lf 8389107757) (lf 1130504671069667342) (lf 8389107757) (lf 8389107757)) (node (lf 17114587351) (lf 7305649325995941199894) (lf 17114587351) (lf 17114587351)) (lf 9445881521099733975230)) (node (node (lf 100617059360903) (lf 7822284261949826400280) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026937276696404100) (lf 936838890701586468) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15638257831) (lf 8707755005684329529380) (lf 15638257831) (lf 15638257831)) (lf 3359007)))) (node (node (node (node (lf 1161938600137375748) (lf 3178801) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15772016811) (lf 7527046286976412385308) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874311) (lf 1130531060959739942) (lf 57729796874311) (lf 57729796874311)) (node (lf 1974505) (lf 9445525690541763067942) (lf 1974505) (lf 1974505))) (node (node (lf 9887797112474035109892) (lf 3244397) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16174686381) (lf 7379562416274619760686) (lf 16174686381) (lf 16174686381)) (node (lf 5839167571) (lf 1153059507275825232) (lf 5839167571) (lf 5839167571)) (node (lf 70926084186161) (lf 8707755023276515573828) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7822230220957885309060) (lf 105563719991326) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288719513) (lf 8855392030659290234956) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810643) (lf 7674584203072756809742) (lf 1810643) (lf 1810643)) (lf 16577896681)) (node (node (lf 8117414155484147122316) (lf 117661166649416) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341879) (lf 882790749048438804) (lf 8523341879) (lf 8523341879)) (node (lf 876647) (lf 9445624760937472376854) (lf 876647) (lf 876647)) (lf 17249067201))) (node (node (node (lf 1220741) (lf 3309881) (lf 1220741) (lf 1220741)) (node (lf 90673421238059478307651596) (lf 8264916051025648255006) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663051) (lf 1130531061630828592) (lf 1663051) (lf 1663051)) (node (lf 132507057873101) (lf 8560118009296671146032) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1215988393071165446) (lf 3375485) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 31339638464533) (lf 8265042163909842763828) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330671253) (lf 1153059509691744372) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419347121) (lf 8707908146763358076998) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 118207768879251) (lf 1409068) (lf 118207768879251) (lf 118207768879251)) (node (lf 516139) (lf 1130493675819008012) (lf 516139) (lf 516139)) (node (lf 8389402717) (lf 6789140490831622602772) (lf 8389402717) (lf 8389402717)) (lf 1040507)) (node (node (lf 4362313753) (lf 131955623329876) (lf 4362313753) (lf 4362313753)) (node (lf 35738356228145) (lf 1130494776001740822) (lf 35738356228145) (lf 35738356228145)) (node (lf 7315693637) (lf 9076545771971115532324) (lf 7315693637) (lf 7315693637)) (lf 3187075))) (node (node (node (lf 1171591) (lf 3162439) (lf 1171591) (lf 1171591)) (node (lf 61026184060967) (lf 116558836432926) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871749) (lf 1130533261190987832) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167084) (lf 9076734929752535203888) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013723795) (lf 94568200896536) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 138550679928886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164807) (lf 8781388846397831544844) (lf 135804116164807) (lf 135804116164807)) (node (lf 2007157) (lf 9445840980998586548332) (lf 2007157) (lf 2007157))) (node (node (lf 7896026205551489900678) (lf 138550143057966) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056363) (lf 1130534357749841932) (lf 2056363) (lf 2056363)) (node (lf 14832738461) (lf 9002902902068126203924) (lf 14832738461) (lf 14832738461)) (lf 9335178535360133824700)) (node (node (lf 99517413499013) (lf 6715398552731947221016) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 1153059503383511062) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 8707691955289546227748) (lf 7449944167) (lf 7449944167)) (lf 3195157))) (node (node (node (lf 1646745) (lf 3293529) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715651726) (lf 7527172396562072010796) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 1153059506470518852) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 8560181064089500958776) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525670547) (lf 95667980976156) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 9298113881832055013440) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510272585) (lf 8560226075896518934540) (lf 6510272585) (lf 6510272585)) (lf 69826975260759)) (node (node (lf 101165338640532) (lf 117659958689846) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953559197) (lf 936833944174329870) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 9076536757075279380502) (lf 1843297) (lf 1843297)) (lf 70927023841393)) (node (node (lf 1450151) (lf 9371810764144247308312) (lf 1450151) (lf 1450151)) (node (lf 1468229558448218118) (lf 1062939682415673380) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16577781959) (lf 9445624768634053771300) (lf 16577781959) (lf 16577781959)) (lf 3178789)))) (node (node (node (node (lf 1138823) (lf 3375413) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 95667980976156) (lf 26941055131685) (lf 26941055131685)) (node (lf 7047028805) (lf 1130537658029604902) (lf 7047028805) (lf 7047028805)) (node (lf 15906726091) (lf 9445615762534310641702) (lf 15906726091) (lf 15906726091))) (node (node (lf 112710479093899) (lf 3408241) (lf 112710479093899) (lf 112710479093899)) (node (lf 1466419) (lf 117659421818926) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 1130538761970434152) (lf 16309215443) (lf 16309215443)) (node (lf 62129454063665) (lf 8560226106682844512324) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47830836387863) (lf 116558836432926) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639129) (lf 138553498501216) (lf 12416639129) (lf 12416639129)) (node (lf 1827027) (lf 9445471634152094990350) (lf 1827027) (lf 1827027)) (lf 16577798329)) (node (node (lf 122606218043535) (lf 116561923440716) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575607) (lf 936833944576983060) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 8781713111068560949270) (lf 1925349) (lf 1925349)) (lf 17249050865))) (node (node (node (lf 11074117765) (lf 3506491) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511117) (lf 95668115193886) (lf 103915728511117) (lf 103915728511117)) (node (lf 15772246155) (lf 1130534360165761072) (lf 15772246155) (lf 15772246155)) (node (lf 130307900154029) (lf 7674728336952530599984) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96217938911367) (lf 3473789) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593337364) (lf 116560312827956) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364884) (lf 8559928838321111941132) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8892402629997261095088) (lf 9076861042636729712710) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 100615582834823) (lf 138550008840236) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548467) (lf 1130500272888872972) (lf 1548467) (lf 1548467)) (node (lf 6241820701) (lf 8560027921910960783380) (lf 6241820701) (lf 6241820701)) (lf 2056427)) (node (node (lf 1297089473536049176) (lf 138553498501216) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 70922862534705) (lf 1130511268676403222) (lf 70922862534705) (lf 70922862534705)) (node (lf 6778560549) (lf 7305703376888051138596) (lf 6778560549) (lf 6778560549)) (lf 3285391))) (node (node (node (lf 10134610055) (lf 3293511) (lf 10134610055) (lf 10134610055)) (node (lf 91277957943850287122169894) (lf 139648580960286) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323589) (lf 1153059505665212472) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007367613317292) (lf 9003074054247129382960) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 29139004497941) (lf 105563317338136) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772698647) (lf 112163071557696) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976533143) (lf 8560036924712169029644) (lf 122609976533143) (lf 122609976533143)) (lf 16980549875)) (node (node (lf 1677910037) (lf 109963242962996) (lf 1677910037) (lf 1677910037)) (node (lf 4362575925) (lf 1153059502712422412) (lf 4362575925) (lf 4362575925)) (node (lf 8523620447) (lf 9445669795834234535956) (lf 8523620447) (lf 8523620447)) (lf 115457138711704186634616894)) (node (node (lf 1324087980348203014) (lf 7379508360984463310872) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 11953940565911115702276) (lf 1130500274499485732) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7449927751) (lf 7305793448880598712356) (lf 7449927751) (lf 7449927751)) (lf 3293463))) (node (node (node (lf 5033271307) (lf 3318163) (lf 5033271307) (lf 5033271307)) (node (lf 35737416622125) (lf 116559775957036) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396716473473078755400) (lf 1130533262130511942) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1144046262788374702) (lf 9445624779629170049080) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 117108525703317) (lf 109961632350236) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651826838) (lf 9298167925027583557696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510256153) (lf 8781695091172493295628) (lf 6510256153) (lf 6510256153)) (lf 13798732086115580952630)) (node (node (lf 1302683) (lf 139650191573046) (lf 1302683) (lf 1302683)) (node (lf 16980091061) (lf 1062934733740933134) (lf 16980091061) (lf 16980091061)) (node (lf 794705) (lf 7674638250666331865110) (lf 794705) (lf 794705)) (lf 70927023743041)) (node (node (lf 1515685) (lf 138548666662936) (lf 1515685) (lf 1515685)) (node (lf 118210990497927) (lf 1130537657895387172) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908841) (lf 9002947946860493013028) (lf 1908841) (lf 1908841)) (lf 3309861)))) (node (node (node (node (lf 1089541) (lf 3506485) (lf 1089541) (lf 1089541)) (node (lf 33538393350181) (lf 9298023790048298139676) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035271) (lf 1130504673351368752) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 9445624769733565399078) (lf 1941613) (lf 1941613))) (node (node (lf 112711552966797) (lf 3162487) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308936883) (lf 7896026217641687826484) (lf 16308936883) (lf 16308936883)) (node (lf 7852433477) (lf 1108015258624950299) (lf 7852433477) (lf 7852433477)) (node (lf 132507192107241) (lf 8707908145663846449220) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47832446984199) (lf 138549069316126) (lf 47832446984199) (lf 47832446984199)) (node (lf 12416622745) (lf 9372026976508780085344) (lf 12416622745) (lf 12416622745)) (node (lf 1728715) (lf 9445615749340171108366) (lf 1728715) (lf 1728715)) (lf 17248886969)) (node (node (lf 999903581552459918) (lf 139651667968076) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292335) (lf 1130533258775068692) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 6494001601647080685604) (lf 1990891) (lf 1990891)) (lf 141304224686273))) (node (node (node (lf 13221798021) (lf 3522881) (lf 13221798021) (lf 13221798021)) (node (lf 6936768500368374268044) (lf 8855256897381701435422) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 1153059505128341552) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091597) (lf 8560181059691454447664) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 95668115988618) (lf 3383707) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702591025301) (lf 9371810780636921724982) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 6125057699778824273932) (lf 1761367) (lf 1761367)) (node (lf 7986913395) (lf 9076861048134287851600) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532435) (lf 105564793733166) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564851) (lf 891797947766325260) (lf 1564851) (lf 1564851)) (node (lf 15101305045) (lf 7674638249566820237332) (lf 15101305045) (lf 15101305045)) (lf 114852675792889672658288700)) (node (node (lf 1315106070263595045) (lf 139654889193596) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 141300197728433) (lf 1130531059885998102) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443613413) (lf 8781442902787499622436) (lf 16443613413) (lf 16443613413)) (lf 3449251))) (node (node (node (lf 13355901063) (lf 3178833) (lf 13355901063) (lf 13355901063)) (node (lf 131403519221927) (lf 7822230229749414133804) (lf 131403519221927) (lf 131403519221927)) (node (lf 121509793800333) (lf 1130517868833275972) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438291503) (lf 9445831940813982957616) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83418980732527781374738436) (lf 116558433779736) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 65424633258023) (lf 117660629778496) (lf 65424633258023) (lf 65424633258023)) (node (lf 999917328870719638) (lf 7674638245168773726220) (lf 999917328870719638) (lf 999917328870719638)) (lf 16980549845)) (node (node (lf 3825410069) (lf 123157382692916) (lf 3825410069) (lf 3825410069)) (node (lf 4094074925) (lf 1130493675953225742) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 6125057705276382412822) (lf 8523603999) (lf 8523603999)) (lf 140204310388959)) (node (node (lf 10847144912193109417990) (lf 7896026202248525037592) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125908377247941) (lf 891802896575283236) (lf 125908377247941) (lf 125908377247941)) (node (lf 6912794663) (lf 9076680879959936892964) (lf 6912794663) (lf 6912794663)) (lf 3440925))) (node (node (node (lf 11476770955) (lf 3342691) (lf 11476770955) (lf 11476770955)) (node (lf 1369155862660497452) (lf 7084369475098456277038) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 123709085556937) (lf 1153030366660919366) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946281) (lf 9445669815625443835960) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516339626117) (lf 123155772080156) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772813337) (lf 9372081002112122585152) (lf 31339772813337) (lf 31339772813337)) (node (lf 1549285556453179416) (lf 9445831921022773657612) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 17114783975)) (node (node (lf 1946329101) (lf 116561118134336) (lf 1946329101) (lf 1946329101)) (node (lf 9298023808193998979228) (lf 1153059502846640142) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1153045214564942032) (lf 7231952421693516349462) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70926889394241)) (node (node (lf 1908921) (lf 6346391615862070296604) (lf 1908921) (lf 1908921)) (node (lf 126457260597382) (lf 1130500274633703462) (lf 126457260597382) (lf 126457260597382)) (node (lf 13282160193960349040712) (lf 8781695104366632828964) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3227943))))) (node (node (node (node (node (lf 90119) (lf 3391789) (lf 90119) (lf 90119)) (node (lf 11611234443) (lf 9297870667660967264284) (lf 11611234443) (lf 11611234443)) (node (lf 4899528773) (lf 936839992360697894) (lf 4899528773) (lf 4899528773)) (node (lf 1908967) (lf 9076861023945032040484) (lf 1908967) (lf 1908967))) (node (node (lf 1155085) (lf 3309929) (lf 1155085) (lf 1155085)) (node (lf 16174686383) (lf 8264961095818015064110) (lf 16174686383) (lf 16174686383)) (node (lf 131956429430988) (lf 1130537660848177232) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856716849) (lf 9445831945212029468728) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7822230220957885309074) (lf 95668115193886) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1405158271937314840) (lf 8855392028460266979400) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 778267) (lf 6789140487533087719438) (lf 778267) (lf 778267)) (lf 16577650871)) (node (node (lf 990878240020267148) (lf 139650862661696) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523358271) (lf 792718756500865044) (lf 8523358271) (lf 8523358271)) (node (lf 140752589652176) (lf 8560181045397803286550) (lf 140752589652176) (lf 140752589652176)) (lf 141304359002305))) (node (node (node (lf 4630683653) (lf 3211577) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 138548935098396) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012101) (lf 936845489918836784) (lf 15638012101) (lf 15638012101)) (node (lf 68726792233005) (lf 9445831935316424818726) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828892453707908) (lf 3449251) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 31339638579237) (lf 8265006135112823734324) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470319301) (lf 1130537662861443182) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419363505) (lf 9002947965552190685254) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 84023517546408279848181766) (lf 105564659515436) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953526425) (lf 698139315498287116) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956932425629850) (lf 9445804900524521013262) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 140753864818872)) (node (node (lf 4362330137) (lf 2064508) (lf 4362330137) (lf 4362330137)) (node (lf 17114325151) (lf 1153059503249293332) (lf 17114325151) (lf 17114325151)) (node (lf 7047258181) (lf 8560036937906308562980) (lf 7047258181) (lf 7047258181)) (lf 141303419248833))) (node (node (node (lf 2617434119) (lf 3260741) (lf 2617434119) (lf 2617434119)) (node (lf 8707709976289488437388) (lf 8855301933377975222302) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 1130517868027969592) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307497500845) (lf 8707800048277673082928) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 9298059833138968330294) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7986667543) (lf 7674584201973245181964) (lf 7986667543) (lf 7986667543)) (node (lf 16577880243) (lf 9076870070726705397868) (lf 16577880243) (lf 16577880243))) (node (node (lf 7895918115861830975622) (lf 117659421818926) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466523) (lf 1062934733606715404) (lf 1466523) (lf 1466523)) (node (lf 16980353237) (lf 9445561709443177447444) (lf 16980353237) (lf 16980353237)) (lf 9445872513900345131196)) (node (node (lf 15369347237) (lf 7084324427007554584600) (lf 15369347237) (lf 15369347237)) (node (lf 1153027620231119024) (lf 1130537656955863062) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369543845) (lf 7305739405685070168100) (lf 15369543845) (lf 15369543845)) (lf 3260685))) (node (node (node (lf 1253509) (lf 3178841) (lf 1253509) (lf 1253509)) (node (lf 7010555477762724118670) (lf 105564659515436) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132620) (lf 1130534361507938372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192058031) (lf 9076680890955053170744) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516071190675) (lf 139648178307096) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669463) (lf 7896161332227578953792) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510272597) (lf 7674728317161321299980) (lf 6510272597) (lf 6510272597)) (lf 139104664330421)) (node (node (lf 101715094462613) (lf 112162400469046) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389107741) (lf 882790748645785614) (lf 8389107741) (lf 8389107741)) (node (lf 14967038111) (lf 7674584207470803320854) (lf 14967038111) (lf 14967038111)) (lf 9445881521099197104318)) (node (node (lf 127005875364007) (lf 7896071238244798824472) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276964839556) (lf 1130517866685792292) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16577847527) (lf 8781541981979301953572) (lf 16577847527) (lf 16577847527)) (lf 3490079)))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 1106053) (lf 1106053)) (node (lf 15771984011) (lf 94568469331996) (lf 15771984011) (lf 15771984011)) (node (lf 7047028807) (lf 1130533259983028262) (lf 7047028807) (lf 7047028807)) (node (lf 1908937) (lf 7231952430489609371686) (lf 1908937) (lf 1908937))) (node (node (lf 9887797121270128132100) (lf 3244399) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 132504104607917) (lf 7822284274044454305838) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430150867) (lf 1130533264412213352) (lf 14430150867) (lf 14430150867)) (node (lf 62129722499121) (lf 9002902928456405270596) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1237015) (lf 109961766567966) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 9298113888429124780108) (lf 12953526455) (lf 12953526455)) (node (lf 1810635) (lf 8560027918612425900046) (lf 1810635) (lf 1810635)) (lf 16577896633)) (node (node (lf 1302559) (lf 123158724870216) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 1130511268542185492) (lf 4228243487) (lf 4228243487)) (node (lf 942183) (lf 9076734915458884042774) (lf 942183) (lf 942183)) (lf 141304358904033))) (node (node (node (lf 1351813) (lf 3359035) (lf 1351813) (lf 1351813)) (node (lf 90673421238057828838834188) (lf 9297933719155262193694) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1486246156249423882) (lf 1062946279485440048) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 132507057873069) (lf 8707691961886615994416) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1215997189164187654) (lf 3391869) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 64325255864357) (lf 8855337974269622157364) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 1153059509825962102) (lf 134704470204565) (lf 134704470204565)) (node (lf 132506789224625) (lf 8781695123058330501190) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 87421443301511) (lf 116559775957036) (lf 87421443301511) (lf 87421443301511)) (node (lf 417835) (lf 747682759690207244) (lf 417835) (lf 417835)) (node (lf 6510321693) (lf 7231862348601457147924) (lf 6510321693) (lf 6510321693)) (lf 2072827)) (node (node (lf 6509797401) (lf 138552693194836) (lf 6509797401) (lf 6509797401)) (node (lf 8657575999) (lf 792718756635082774) (lf 8657575999) (lf 8657575999)) (node (lf 7315693605) (lf 9445480653445977653284) (lf 7315693605) (lf 7315693605)) (lf 3195139))) (node (node (node (lf 1237127) (lf 3211591) (lf 1237127) (lf 1237127)) (node (lf 61026184060943) (lf 117658348077086) (lf 61026184060943) (lf 61026184060943)) (node (lf 112713566560397) (lf 1130534360702631992) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855504637150434525356) (lf 9445669811227397324848) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161207443) (lf 95667712540696) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 139650191573046) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 9002749775282748817420) (lf 118211661586583) (lf 118211661586583)) (lf 68727329169461)) (node (node (lf 7896026205551422750854) (lf 139649654702126) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056347) (lf 1098963530625744908) (lf 2056347) (lf 2056347)) (node (lf 16980353181) (lf 9445624759837960749076) (lf 16980353181) (lf 16980353181)) (lf 2089087)) (node (node (lf 1026919682631049348) (lf 95667712540696) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11953940565911115726917) (lf 747687708499165220) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 7986815079) (lf 9002839860469435924516) (lf 7986815079) (lf 7986815079)) (lf 3277077))) (node (node (node (lf 109961364422788) (lf 3342681) (lf 109961364422788) (lf 109961364422788)) (node (lf 8781505959783715618958) (lf 8855337969871575646252) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843418185) (lf 1130517868967493702) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144046262788374758) (lf 8707755016679445807160) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 117110136283283) (lf 98966515908636) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925158) (lf 9371900858127027437632) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510272537) (lf 8707800028486463782924) (lf 6510272537) (lf 6510272537)) (lf 69826975031351)) (node (node (lf 237595) (lf 123157516910646) (lf 237595) (lf 237595)) (node (lf 16980123837) (lf 1130517865209397262) (lf 16980123837) (lf 16980123837)) (node (lf 6510338129) (lf 9445471638550141501462) (lf 6510338129) (lf 6510338129)) (lf 70927023841377)) (node (node (lf 1515687) (lf 7896107267041817853976) (lf 1515687) (lf 1515687)) (node (lf 12027736550504451858438) (lf 1130533259848810532) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16577781927) (lf 8560226089090658467876) (lf 16577781927) (lf 16577781927)) (lf 3195173)))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 98966515908636) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047094345) (lf 1130538757541249062) (lf 7047094345) (lf 7047094345)) (node (lf 15906726059) (lf 8560181054193896308774) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835723) (lf 3482023) (lf 112711552835723) (lf 112711552835723)) (node (lf 3691421747) (lf 138550143057966) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1153059508886437992) (lf 14430134419) (lf 14430134419)) (node (lf 70926083956785) (lf 8707800059272789360708) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 47832447000599) (lf 117658348077086) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526453) (lf 138554572243056) (lf 12953526453) (lf 12953526453)) (node (lf 1827019) (lf 9445480641351349747726) (lf 1827019) (lf 1827019)) (lf 17248985321)) (node (node (lf 855771350710796430) (lf 123158993305676) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575599) (lf 1130517865612050452) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 9076861016248450646038) (lf 1990885) (lf 1990885)) (lf 17249050849))) (node (node (node (lf 13221601413) (lf 3522875) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 8855220868584682405918) (lf 130304007577741) (lf 130304007577741)) (node (lf 128656552321162) (lf 1130537658700693552) (lf 128656552321162) (lf 128656552321162)) (node (lf 139104396091621) (lf 8560172052492199690288) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 783713206178758790) (lf 3506557) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973740181) (lf 7379562420672666271798) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098995421161226388) (lf 6051198665889813790732) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445818464106941382832) (lf 9445795924111591833670) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 118207768879239) (lf 139649520484396) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548459) (lf 1130504670935449612) (lf 1548459) (lf 1548459)) (node (lf 8389369933) (lf 8707601874500905631764) (lf 8389369933) (lf 8389369933)) (lf 2072701)) (node (node (lf 1297089473536032792) (lf 139653010145376) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 8657575993) (lf 891797948437413910) (lf 8657575993) (lf 8657575993)) (node (lf 15906709733) (lf 7674638258362913259556) (lf 15906709733) (lf 15906709733)) (lf 3293443))) (node (node (node (lf 11208351879) (lf 3342663) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122169870) (lf 9372026940224896368670) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724033677) (lf 891820488761327684) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 9076861030542101807152) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 109961363914776) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508519) (lf 7822338327135587500096) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804653068439) (lf 8707610877302113878028) (lf 135804653068439) (lf 135804653068439)) (lf 16443662549)) (node (node (lf 3825410071) (lf 112162266251316) (lf 3825410071) (lf 3825410071)) (node (lf 4362575917) (lf 698140415144149006) (lf 4362575917) (lf 4362575917)) (node (lf 6510338079) (lf 9076843000750429503508) (lf 6510338079) (lf 6510338079)) (lf 115457138711704186097745982)) (node (node (lf 1324114369164197927) (lf 98966247473176) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 117111747322053) (lf 1130504672546062372) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 7674728330355460833316) (lf 7449927719) (lf 7449927719)) (lf 3326231))) (node (node (node (lf 2885804043) (lf 3514795) (lf 2885804043) (lf 2885804043)) (node (lf 62125695688749) (lf 131952938975276) (lf 62125695688749) (lf 62125695688749)) (node (lf 1513271052884082760) (lf 1130534361642156102) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1144046262788341934) (lf 8560226100085774745656) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 99516071190661) (lf 112160655638556) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653868811560468630) (lf 9371954901322555981888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510157849) (lf 8781713105571002810380) (lf 6510157849) (lf 6510157849)) (lf 17114783987)) (node (node (lf 1269907) (lf 109964048269376) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 1071941932995690510) (lf 12684992669) (lf 12684992669)) (node (lf 1056865) (lf 8707655918795945803798) (lf 1056865) (lf 1056865)) (lf 70927023611969)) (node (node (lf 1908901) (lf 139648178307096) (lf 1908901) (lf 1908901)) (node (lf 127008023044231) (lf 1130538757407031332) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129454243913) (lf 9076734923155465437220) (lf 62129454243913) (lf 62129454243913)) (lf 3326245)))) (node (node (node (node (lf 1409392645) (lf 3408183) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 8265042150715703230492) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399367) (lf 882802294390292528) (lf 14027399367) (lf 14027399367)) (node (lf 68727060930637) (lf 9445669805729839185958) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 774704907278172292) (lf 3252619) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282388627) (lf 8264961099116549947444) (lf 12282388627) (lf 12282388627)) (node (lf 5704818709) (lf 1108015261108060268) (lf 5704818709) (lf 5704818709)) (node (lf 141303419363565) (lf 9445777908613570691140) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 84022336846697872777953286) (lf 139648580960286) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1515701) (lf 9372081019704308629600) (lf 1515701) (lf 1515701)) (node (lf 2056403) (lf 9445624756539425865742) (lf 2056403) (lf 2056403)) (lf 140753999134952)) (node (node (lf 8191210140077751713934) (lf 1736788) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 1071941933398343700) (lf 12819292319) (lf 12819292319)) (node (lf 133056612319460) (lf 6789149506826970382372) (lf 133056612319460) (lf 133056612319460)) (lf 141304224555201))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486564) (lf 9297978755151535980574) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162573) (lf 1130511270958104632) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091565) (lf 8707755012281399296048) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95668115988614) (lf 3408255) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702859460773) (lf 109963377180726) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839151127) (lf 6493992581253686394892) (lf 5839151127) (lf 5839151127)) (node (lf 16577896691) (lf 9445795929609149972560) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985488007) (lf 109962840309806) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564843) (lf 1130512367516958732) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 8560081965106489327636) (lf 15101305037) (lf 15101305037)) (lf 114852675792889672121417788)) (node (node (lf 1315106069726666756) (lf 6346382606463792283672) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 869299194305118384) (lf 1062934734277804054) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906676933) (lf 9002803831672416895012) (lf 15906676933) (lf 15906676933)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 3244369) (lf 13356032135) (lf 13356032135)) (node (lf 105015240155279) (lf 8855247897879028072492) (lf 105015240155279) (lf 105015240155279)) (node (lf 130305886822541) (lf 1044942876092203076) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503521126143666995246) (lf 7305793459875714990136) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 83418980840616371656237074) (lf 117657945423896) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 34638307581975) (lf 123158187999296) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568553951382) (lf 8560081960708442816524) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980549813)) (node (node (lf 204821) (lf 138550545711156) (lf 204821) (lf 204821)) (node (lf 4094074909) (lf 747682759824424974) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 6493992586751244533782) (lf 15101321431) (lf 15101321431)) (lf 140204310388927)) (node (node (lf 12282355879) (lf 8264961083723387158552) (lf 12282355879) (lf 12282355879)) (node (lf 117111747289221) (lf 1130512369127571492) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 9445615761434799013924) (lf 16040927463) (lf 16040927463)) (lf 3473693))) (node (node (node (lf 13624254603) (lf 3178857) (lf 13624254603) (lf 13624254603)) (node (lf 1369155863667154990) (lf 7379517380278345973806) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 132506252353741) (lf 1153059506604736582) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946225) (lf 8707908139066776682552) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108525670533) (lf 131951865233436) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558553) (lf 112163608428616) (lf 35737953558553) (lf 35737953558553)) (node (lf 1549291054145536024) (lf 6051198666989325418510) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 17114783959)) (node (node (lf 4093878293) (lf 117660629778496) (lf 4093878293) (lf 4093878293)) (node (lf 1564735) (lf 1130485979774369812) (lf 1564735) (lf 1564735)) (node (lf 123709958095056) (lf 8781478923887937257494) (lf 123709958095056) (lf 123709958095056)) (lf 70926084087873)) (node (node (lf 1044936280432230564) (lf 6641539521041959993372) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1035945575462789254) (lf 1130504672680280102) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1621353597059760200) (lf 9003056033251550101540) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3260711))))))
set_option maxRecDepth 524288 in
private def p26560 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19e2819c5ff20633e5443f502f85ce37da816c24d03b140ae2d8849d07a5138e20d8f9e89c3138428a84e2a053017c79d5027891e137a812c6bf0b86167a811c49f07a5406e80c901b024940861709010a03f20e444485faa03b0fbc090901ba01a214a80cc5d909920fba17ac5ed00a60ffa179c2f3067a0bd280bc02b1fb940560208191024102ae12581d90156404e3fe87cb913e1f2a808c5d3008e076a0a9c0c502a60b540ed8125201f1ffc806c8910fa50b3e02c83fc85970b3c19a82caa01714f47f4c55f0afd2aa6099856709bd298607a85490969296e5308aa906ca296a530c35b06aa0d5c530414d8a22142c1d087648293053400b814889571c042554103818e040a240c4811fd1402629e857e8cab006404a8ee68ca319542ca8650912f22d4404c8971011401e0c380c71dcd40162e885fea0071c2c6fa50018e1637e27ffc70b09693ff610182569ff7171c0e74ff985d60b9c0ff4ff7844e29727fac4a90a4d3fce03d809e9fe30ce4199856303393fbe03d80a30a7e3f1c7de4fed873e0e8c0f44feb873a0bb27f4c7a10b093f9e06381469fab16fc22f86549dbb095c3968edc900f3f544034fe58042089c0df4fe3818e04227f0c07b01753f7e03d80b69fbb01ec0514fdb818e01ec00d4fd986a21b1e36382a29faf14641a84fd5916222fa7e6c0ed1f993f4e2f781e89fa31e942c24587864a0f1a2c2c5870a161612463c8c7106f0cc441f88369f9f0b8c410c8c1114e20827e6c5491d9d3f2e25089d8831705cc0c54fc9864a0efa7e3c5630afd3f1603d80a09f8705e40b980a09f8312443654fbf915622627dec07b01711d6e3ad866e9f77081c00d4fb985ae076a7dbc2490ce53ed62ee83ec9f67012c1f7489b9122226a7d8c03b02093ebe2f5859e9f5b092c4a14fab83ea08f2408c89f10213ea62fe81d91f4f19d443f486190ea21827d2c8a910193e8e7ca885c9f43005c00c80b8974731441568ba290c722cc45388629f3f00c41f24f9d8b3e1ccc36285269f370e0c1dd4f9986b61cea7cbc52d0e713e56454884c8e771cac39d4f93809e01ba7c8c2670ce51ce639587389f1f237c469811b11953e3639583610e753e1e3998f869f17169c20983d09f131f143f84f878d82149a7c2c2ad0b5200940e04f838b4e10542ff4f81808e0b540ec8ee186061fe44548824963f031c0824b1d83360e9c1d180be814f15a41d38766814b029400880a696370e7c7704af787361cc437b878d0ec914161b286270e7d066e0ba819a888b158457b44438886141422248c58a6e187c4624af78e621e4c579c39b0ecd1d2e3a58af715e61db457a474b8e962c743b88b1a8e971dd43bd8b1e8793152c3a5410d8e5e1d243a586bf0b7a167a083c107002604321e3c3c906660f1a7bfc03b07c11ec62f683fc8f5f00343d887ae889701fc22580a29ef701747bd4f7d8e621bdc3b285150d953c6e0008f1a9ef713647984f79874a1da27bbc6850b9a18027bac5a9037d12ae1d08762894f129c25585268f6b173434086008f5b209441587ad0f6a22744428f738de6162c2ff4f4780023d1a7b8c6e50e453dbe2f183fe9edb00ec0844f6b8fde209a7b4c8a910fd3d9e3da886b09f91f3600480010f9a0c0a7b2c0c702951da639887689ec722147b0c89110553d7e01e801a9ebb123c29347cd81c21f344134f5b893613f27acc5bf08b60f9a7abcf530bfd1f3645587cc9eab133c2934b7796f22ddc2934f538fde22027a8c5c7007a0f8a7a7c87510911fbe45587ee9e9b15b427f4f4b883a1fde2f183fc8f771eec3fb4f49803602160bc80849e8f169c2ff8f1707a53c6e27e8f1b07a53d16448886a9e87020c05c4f418be209a20e2c1c500353cfe00c814e9e7b1cc40f485eb0bde1da279dc5f107f9051606381449e7311f42bf47e18a861f8279bc377031103fe07f80ed00353cd607480f9003506262a481889e6715142594f318bda1002797c5f108013c8e0b98f229e5b17c40f447c5913e1f12795c36f07893c860b98f209e5322443e7488d913e2232793c72f0e953c96455884290cb22c440347bd8f7a2192789c1731e253c8e2a68f2186da062a78fc84910ea1fd278ec4fd1e37210c4558868813b153404e47dd9032229c3ee4f138a9e3c4a3b1c7310ec53c6600085a707a217fc78bc8431156220278ac17502f202e2789c37b03153c46309864c9e1f0a147804f0d91761a62785c819114e22ca784c20504d13c1e2cd859d0cdd3c162c985950cdd22de3df88b6917722ec45e88929de30d8c7784f039daa22b2780c323077d3b4618c8ed09dff026c0c54efd840a090a77dc4330a4d3b8e3958ee29dcb0e0477247db91621f6a77cceeb07753bde0e1837104793bd605a819c902f22c440b4ef38c4208b2778c53b0c421cfa777c2991ddb08141b883509dd722bc41d4ee986e603cc7674ee78316061c1b981089dcb0a5c1714ee38a761cf2770c1750262066a76fc5c307c919de3f6867591521fe205fc6750b3219da05ec0bd002a02fa41ec8c707761f063e0883c9dbb1d5c461880b912e202a76dc0c700353b660ba819c9daf123c25a48c58d321cfc44a88af916222ba3f2c8bd0fc91f9e46288770fcd3b5645e88ba9da70c5c768c369077d02760b9809d0fc30ddc0c547bf8f7e1f820c4c17301ea0622767c1730311) (q (ReplayFast.packedGroup 6 0x5f43858df90b0a15dc50f48998976103c442889110d622623aecde10cc612ec2078d330ba21d746b384c507de2134454886709fa126c250849f1bea375c2e1803100da0f923aecde109761744699840f1b92438c6eb80310cc62f9c0f6806d1b6e0ecc843875d1bee17bc02d82eb217a21fc44288a91122213441583ef060e12f41588df50b86409487283e320c210c4106861a8ebb12ec20784c32092215442688751152221c4338f5b20dd198e6e48d33097617443318da50eba359c26281528ebb12ec2e88d33081e37243318da521c6375c83f8df70eba22a4433887f216637d4803849b113314042bb90008ebb013c25d85d10ff221340ed81d907de0b4412484bd0292052c00c875d017634323aec4bb0ba22f8c05490c51be61d7481a46bb8bce184c2cf4663897637242078d330ba2406c6fb85ef0cc6359c26283ef10aa21d444381ed217a36da331cd331b92406c6fb85ef0976103c2e8805b05d607b46db90e31bae42f4440887f115622a444c884d07de12f43ad906d0976372469990e51bea0b2c2d282b10942276c4ec86d30cc61aec2cf83d913a9439635f90250cd61c22871c0271f063c5c869501b8976103c261904910aa213443a88a9110e219c27e849f1bae438c6b380c52035438e24d9007806212ec2e88be320de40dc6638df102fa3d6480388c8a1c33ee486fcfa70bfd437600880baa1b7174416c84c90f5a0c1286ccfed032d435e3ad85fca1ab077c7f050879a662f8c663817d210d19562a68654a1a7169c81147b5897608dc22f8fd50c9e1d0c3098df90f6a37ca868c2e12185433e2d28df70e1e37d23e6cbe717c6126c3e682b1094e37d27fac0cf09313f5611b8fd484b7096c7f040cb8196149a256c4ad1fe9433625d85ff206e16946f88df5204a184c6f987b52001432e2628b02a183173c86050c98ba64202863c5d107d941be01b906ea18b41ac129904a80b7016c1758fd2a0df12ec2e89005206e16848378df0a187174c0ed88031072430644488a51ee542fe3ad8602a17b12ec3ad8600a177117c32550b9898a0fba85bc6930c0142d62e9904ca1671694802475b897619ec34586930d0a37c46fc8df30c261d6a858c68b0bf942be06281550249133626984cc90fb200c2c8883910f942b620183fca153017426c83fea0b3011c0a94def8a8a12d238dc5e3154d12ee38d8def0bc612ec2018aa780a60ff2416c87510591c6e6f78de1154e00fc02780511ace36942ee90591b921c5438d8df71bea131417090aca0b337bc82c90a8a15b1af437988a11122214c1f85059954e01446d2804f1ace41646f0488b9156222a553cdef03fa37846f781fb1b6e12ec2038dd71bde16ec201803107ca37240f88da5009617745538df709860b5c7dc88030ff220e445488a5104a1bcc35e8df50e2e12bc6fc8d33076a05841824aa79b9237bc25d84071bae16ec201803107c60f946db81f11b4a41646b385450e221c3455384a9080e375c0188165018e36dc6fc83b517ce2f8c85682d10296135c2938433003542b602590510ff222a441290ab82c60c12553cdb71b9237e41da8df51a6612d416582b10a2a15f41e38577154d42a60fd8db68f9322a43e4488f913e223a83dc2250b5a110483d50a78032030282cc04b05aa056c84d87f91152209482c5097876609fa417c8bd105e0cc225dd09700a612ea852c60b0b3d428e1cd87910789096612c8350a143045c1f7509f91221f4c0c88126a13b1674339501b89920b6480d509b85aa414284cc02d00dd41de83b811ea12f37bc25d90958bc610841fe50638de6418c40149e18e0e0bca25dcdef03fa183c4f044b7896e143425d49e19bc242540f88da51b92425c0fd907f1bee1c440b18db71b9237e41da83c713c141fe025907ea12f37240a881651a6607c46d290971bee1c443868df90b0a37d416585770562257284bc5dd0096130c16b904910aa213443a88a91146219c37990690d7a37d438b8df8a12b359c6f081f11b4a3724838c2d50bba0124262907107dd27566998dc91bea0b2c15889d4a1271c1c270509182be34ca817c4bd098640bc0a5508f8046031424f875f82fa03723aec75f0eba0672846d03b07dd422e2a481868b2b165433950898a3a145c26d508791ea25dc1b681849f4b076413f8fa50ff1421645487d0a1071624840c2d503b541be22f83e6a0c300dc83742bb8b161624264901905b2215483086f2856f0aec15b8350a0ff412481d8fb8a0ab0b5c16a90551bed41f6421849f115621a4280507b8c2218a283cc249031e3f7a83bc18f1f7941d612480baa0e70b8480c9071a0a240ee81d8854a0df117c1f1445d88ba113c29344cd899a149a836cdf320d717541f650698aee13fa833c6f70b3d419625e8400a0c720e44524879915621e42c8506190ea228a44ec8a91139417e00281249f73176c7dc505d8c2619ca7b2c1671ec9416e34e85df0ce541661d98304a0af1354293505589b2359a37ac20d06a11bc637a858f0de1414e2ed82e103b541462ee81daa09f031c699504d84960762825c85520760762824c5d909860fba823c3a70ad2066a822c7131bed407e80f8802a0873b848084231846a08c41a850419e4a213a81fc2bd021140f60ab82d5023e403c0ed503b90ea200281cc23708be028a81bc5a30bfd40d62f387090b3a) (ReplayFast.packedGroup 6 0x375c2d38403009e052c2ff8f47110a126c448810910560a9418483031b910b7e25d82db8b4e0672090c00b018e00b425d85a7024101de25d85d30836375c2018076833b174c86f81da823f12ec20d8dd70806002c0278be305a2047c6d285f11e5a01b40358f7b080237dc26a85cf21c634cc063814500363fb4059819c848f0ae41a8411f8806106c6eb84bb00163dec6fb811d05ae37242e982d10b4e013c1238d33005a031c7b284bd0bfe2214448886b09fa126c24e811e848f100c20d8dd70976174c871411d8976174c005816500ef438c699400b9ace01dc6e48157001601446b38247009237842f883fd097601dc6e4800b1ace091c0208d0d009237842f881ed1b6e002402884030836375c2d3811d076a37e420084bd1e36126c24f849d1a6637d4016806d0e1637dc2e787ad21820c0c41c82a50fae0424091801905b5047625d8d67048e01246f0841b1bae169c03b8dc90806002c16c811d1bee3c6c03681ed093a400c2bb424780ee002c02881050d2617c4856424183220ecc0938305105a1f52092c241066e091a06ec0d302d901de0f7800b9ace05646b38da5001601dc68684bb008e0414092841b1bae169c20185d301ba36dc12590df03b103760fc800a80ef12ec0238105024a106c6eb85a70806014c2e981f91b6e27546f980770bd210046fb84bd21a101de02381050976049420d8dd70b4e100c2e9805300ee037469981f91b6e17b43ad85fd110221fc45588a910861fe40ec8249030302ec0bfc02d0976169c00c807b198e008c090c3d32056126c08fd03f1be903760238105024a106c6eb84bb08063d644248875100240440238105024a106c6eb84bb08063d644248875110e169c2e982e11bee17b40fc90d71b6d01de25d8047020a049420d8dd70806014c2e98be517c205ac69980c5093e3d6401388491082211c43a88a9112220043d587d10f9e003484780dd00e2331c0c0817f00ee3434090811f05c23cc46fb411f808e077483c811e824312f409082db831e02e203cc053080101de0238191202a01e403b811f098212fc16d82df0a120cc441a88728f87011c857900f2021054e20a90d2824b011c0828053024a0b843d88df6824b011c082886d00a612ec2e981f9202236dc4018839111222941fe84bb0bda17a46fb8df30d0a1bcc2c585fa8017359c6d28047020a014c25d85d31b921a4c16a840320221fec40187f90ffe22ac41c88a911221f0c43788250fa6056c20a83050606375c152803110da054c09381251a66030c002800b0356068c27d849b07c2042c21c808d0036025466346939ace041425d8dc902b61a4c6d285d305aa4044401883910de22247c185ff1bae168420d84e3093613f4436c4bd098e0bd46fb469383da1a4c81481048d2701b443643b5876a1a4c1828f630c0521b625d8dc91ace056c7bc85cf098e0b643d690c1060620e415287d7215e049469980c3005a042424d84fd10d621b44488875110a228c7b94f79820a17c402983fd1bee12ec082841b1bae169c6e48db70be2359c0ad85770e1637d485f849d1ace056c0828053110a22444358f6da0ca13f22bbcdc91b6e37e41da8585078e15dc4f44f59804e434a773c0531be317a41fe484d8b9e437c81042bba0820fb2082c2bb212221346b384bb057605445f1802d018e3db42d085a50b46169c6fa8df11bae12bc08283e71eb2117c7734f6d909a359c063804f097637842078f79057605447b4c5d11eda3da4802484d897637842078f790576056c4269073219e3722777c5bf20c121362e8900510fe22a43fc884d2142076a43bc39d1ddd20d643b88349ef336940f782bb143f058c6e447b5854a0422331c83910050aee33184bb1bc2174420782bb02d605946e48d67098a0fbc42a887510021ed48648da48f6b198c15d8de102ca359c26284bb081e17441f7884d1152219c27f85771bf2215443a888702d637240f68db70976103c1d990b321b637d43858df685770aec25d8de1081e17443da8f791ace13141f7885510ea20044438a1f097642dc81090451bf13de63da84bb1bc2103c331802d0ba2013c063902f07de2134454886709fa126c18f810893b7143426d47b5857612ec6f0840f0ba237243da8d67098a423486447b59bc212ec20782bb0cc600b42e88be3009e031c4ed8db71eda22a443f8f83200a42cc81b86011bae16846fa8df10cf61ed42578f591dce2c7a7b6c7f9109a0bae17581da93b712ec15d81d10bea09cc0ff42eb87de0b4425e814a857736940f78de10cc637241758d6713b612ec2e8840f098a0fbc42a8875110e3ddc7c190051be6375c15d85eb219a37da175cde1018e0bac42a8875110e276c25d840f0ba23e0c80290b3206e3ddc6eb85a11bea37c46f984af0c263db436c8fae85d7014425d840f0ba20fbc82484bd1bee0bac0a549db83da36da4ecc17d0119198e6f086631a6627646fb87130e1e37e46fa84a113b6287e0fc8db693b712ec20785d1216e2214448886b0aee14024ecc4bb081e130c824884d1152219c27e84a11bea1c648348df893ab09343428fa89133052c00c80ba8ebb15947bc46639bc21d746d2866309763724207907f1bee34cc03688991bea0b2c1588954913312ec2e88d33081e438c6eb80310b860f9424d89d520c237c444c903693ab34cc5f18cc72116))) (q (q (ReplayFast.packedGroup 6 0x6726ebc4af1dbd34ce02983fa9123002c4488d331b6e37262058d0a9b6f014c7b74d3380c234ca6d2cded0ae6268a699c891006216ec1f2808d03fa34ca6b3c569033d34ce0058f6f198e05b40c880e91226065c0cc833f0a2e3d22686c40b1b8d331e2058d649123002c448805310e12f76219808491632f745ef852688f30b5416b8d6c811b262c02784791ede023401888750015227e3d5884088f3002c04680311316013c23c480d9e2e2f923dccfa717c911e61fd88b11bc6104c6ea445f808602b43e587fd03b61d9c2e98de2815f105c2088dd8811b013c005808d07f61ee40fd81f103fa36c46cf8d071b8e1774021824b03b221ec5f087fd080a1f2c3ea8dc5015e16ec03983e3198210e422f8dcd0d1e11e47d247b9913e262a23cc1ab08f106066ce8181143e20341688f64830306046828d9d197e1d6c50f8073003e215c16887b90186052a5f3c04321692186430888697cb169c2fe4be3882e343a5f0c0430496076480980b095e71a543438dfc943f1d6c4ead03b0ecd231621e8f8a8d7f1c9c35f8724917b058469848b1881a10146ec48ab808a21ea454d04b0eb522862d28602911716fc1f14873808a204e2e8869510e50236046898a901f1e8c1e3408d811a07c444f480d830234ac67f887b1a510236046898a8faf25dc0da898e811b2284005804f07f60232314c7a7078d16362b18ed8836b1e941e3408d85f207fc027806f02a2059443a85bb07c610e42058db51b46342c69883b30496010c2ba808d198a3bbc6f2868f04fe3e94407880d102616342c4888b0cea1f5c31481d5036e06d410982d102f6063c79f809e811b01cc0be801f011a06dc3eb87c6914322844c548a78f161612451c543030d22860fd889f809e22461fd887100152226057901303b121ee3ad85dd0496412a43ac41108163752439c3ed1f2a21fc3004871882e102c6f143ff8be20ffa1dac04b07690906020824090df012480e486d8ba640f2055c043015521ae39588c490d3174c4ea485f8b4642c242dc5d321c121660ba90d890ab1754862484986ca3bca421c40f216520fe33f907a9073011c8414835809641ca419c04b2135141639585049063153477f47418e561d020c1c16f030520b617d8ee4832705c40c9482b87463bd23a9c72d0ea51d6639687588eab1cb43aa48198e563bc239ec72b0e791cfe395873e8eaf1cb43ab4803882a3d623f1c83f0fc51ee641c87b8885f21d421747b790ea1eda3fcc87510a91fae45388188f6722c43d947e99162216a284c8bd0a111f8644888a08faf22443f547d5913e217a3e9c89f0fd11eae45487aa8b2321ec2c8450990e21422217c859085d0cc641983308f6720c4198400d8f6600323d5c7ab00191ede3db800c8f731ee400647d18b3a19323e7c17321151f36022906a8f5b150c7e34767809641423b2c7331f811d862d78fe48eb7012c7da43c98e5e0f223a8c73115e51d360b987e081a305dc06846cb8e661b2a3a4c7310ec11d1e39887648e8b1cc43b3418582e606120c3c173030d06360b9818c8c371cd430d46938e5e1d222c5c72f0e8d15de3978744833305d40cc419f82ea067a0cbc175032d1356397874c89830d9c77144bf8bda42a2053c731014d12ee02f8f2c876b103c828819d1006168441c83e510de126c2804181808a012c681410588ae0f8a03bc345067e0bba005c0771bc204140258da503de37240b1800b11b505fe2e8903307d5047624784da801701b400581691b92013c03b8de1020a0114686804b1b4a12ec0b28d330ba2103c8718dd7006207b46db83b3210e047403d81218252006a08ec00b02d237241d984bb00ee37842078165020a0114686804f1f7a421a03bc077023a07bc50f411d8976047420d8dd7080636942e9807702a2002c02790e31f0634cc440887f115622a442187f902fe3724090800103b209240fc8db704960604686417f82c601da08ecda500ee002c02783fb07fa133c26a85930bd237cc0b18dc90976174c03b81510016013c25f8d0d023a375c20a8f8321c6220469988ab005a031c421817f0035047603b800b009e2f8c5f3803107c6138c2a285270866057c827801a80ef01dc005804f1e7601dc005804f097636942e9811d1b9205a41da8dd7082a438c84c8d32876b002c0b48077009e0ed225fc00b02d212ec2e9804f0086094c0ec8803107222247c18dd7076b00c4037411d801601dc02784bb1b4a174c1da84bf1b4a01dc005804f07f6415425d811d001605946998077009e0fec09683fd0b26135401884e307c6006c21987cc897f369403b800b009e0fec82a84bb07fa17a46f98593097a3dec6fb85d31f72430c40187f9082a20e44548dd710de2224452882509c61bcc37883050936162c35e874f0ea20eac27d85fb1bea37e42b6867b023d0ed60378031005a375c69982df882a438a08ecdd7082a047208fc6dd0f5101de00580771b4a07bc6e482df02ca031c01685f1023e12ec20d8dd70b4e100c0278f7b080237dc25e85cf0bfe1eb4442830311220a944358f5b02110b7e03b8da50be212ec20d8dd70806002c0278d33093e3d6442188ab10d23db203bc4bb0ba6047c20d8dd70b4e100c005811d1ef637dc03b802d018e0b7c1da84bd1e36126c24e81091bea0a9415e8dc90f5a0c0a1dac00b018e00b408f84bb0836) (ReplayFast.packedGroup 6 0x174c02185a71f060b7c0ce887f05a219d45f38d5f1eca34aa03bc08d0806002c0fc80770576369c6e590711bc607e4032806d0806106c6ec865f0d4f172c200465f9b96056c6d382d51a1e01040ed87fb0ffa1ffc792888f1ec23d1418283b71c06234c0878dcb02b6218432f86a711c5197e6d38d0f1bfa094c32f86111bf61ab465889d090c30bcc3858dff0b6212741e784710a010aee03b81f9011a100c15d8d031a0e011c2e990c905aa20043fc819d0806169c684841b2172342a15dc077011a019400582bb10c2172c2e884011b4521860fc8d9f196e36842d384030bfe22147a28f61021e01b40ad8cc1143e36b465e88611b5d287e0ad82d9143d33066cf82d105e60c141db8daf197b15d4280849d0e1636aa65bc06d0836368c301c4c502b6237a15dc1f90576180c0fc8dc50b4e174c03284030bfe213443f8dd11f2a1d6c7988dc68c07174c020806d0806432416a867510fe043c0ad8f830c060bcc6ee8a1f898e2772301c5ff0c0216942d386911bb61c2c6ef42bb83f201b4201841b0576371c41a875b1ba23e5443f88431b9e1c2c30086911ba50aee020810f21920b5440086750ff221fc3ad8de102b618043488ded11a61c2c1794077811a002c03b8d011a06343c0fc8d070576342c201860310b721fc7ca875a8c0741fc689860110861a44688870b1a2911e633a86028577174c032806d00d6100c20d8d0905be3e0c67f8885018e3d840a582d105b63d1c24d8109054a058c181407783f2023400580771aba358415d84031aca1d6c7ca887f143e11e46b4884310c235ac3858d6e857707e4032840308363cc442d4077811a0aec03b842a917b0e9c444c5691db1117e2d385fe80ef0aec03b81f9011a0194036840308be378c6d38dcb143e0b440a580c71a6a21460b088da88bf07e4032806d00d6100c005845f1b8e367c2e8875b143e3e54168887f0296006481c87af1b99117e201800b08be368c02285d107da3e5443f88430c0240dc6d5867b0d2236a47ea87431b5d117e444845e8f5f168c34485fc88bf0194036806b0806002c22f82d10296006406387af207222f40b08d370eb640c481b445f808606740ed845f0b4a200433a87f910fe1d6c3008de90cf61a447ea87431bd91ebe036806b0806006481c845f05a20b5c0a4800b0f5e21fc2ff8601206e16943488e071c0a1c2c70447af8086002c33a8f9503b21d6c1298de51bce1a24471828d0d4e027c6f687ad0ae6238222fc043033a076c2d188011bca1fe43ad42bb83f20234032806d0806106c0a38d9f1b96371402185a70576031c0a582d103390aee6e585d31b49051e0b188da815b14fc230407783f20234032806d0806002c03b845f0f5e051c42880ad1b460aec6d04851998a32f4661875b0b4e1f2e7ca87b790fe4012056c073008622240568dd5004632da0a3c40300da117c032806b02c6051a3d7cdc71b3e02b4660445f9bc6369c0568cc8828f051c6628cbd008a41fc2e8875b10aa33447ca8ccd0bce21fc4219037199e332c3099024828f237c22f8043111202b40a380c702960b440ce81db0b4a1ffc6f48f61095e1ed4181445f9b46011426185d107da21846d68f951b5e21fc38588431b55051e0398043111202b4698801f028e0b4416b814b1bd6030c3db88870c0217fc34885a51bda1c2c6f44147803e2224021807303b61fec3d780c3028e063c22f40ad808601cc3ad8a1f10a20b443e58149031e02b203bc1f9011a0194036806b0016106c03b4d299e4a22047c14cb7918a210433a87ab03b6030c44fc2d102952186348857308f621843004077913e32dc06380771fcd32de0af81631a59227e44f814700ef052c00d839f1ef63b6403b85170109227e06180c7019e34bc7798d29196e34d402180730046227a779cd2f093e2374259853d0aea2382697ccc31a5e05f42ba88c911462382778c0ef01a13b962d285fe918b008c4624ee38d2a18026b1c5b107a50236046898a9a1b1a446e14cc7898e37025f1c98d022e2592524c0310b760f8a444c5d30bba378a438c8d3022a25b2057c24b111102360058be3011a002c6998a48811b002c04680af1a6634346638191198e055c43888cb03f6065c6b18399076623526fcc36d1d9d37de1cc819699630e7465840af815e262a6e4cd5d0086359443d8d5e9b4b371469682df1b95224614d80d0815f002c057800b11222f8e6e480531ede2f8a6b1c40b1b6932c6138834505d922464488eef0056002c6998cb11bae21c42dd83e507c61514005808d198e06444898197033237cc2b4833307321354438860d0f52102c6d24cbb853e0342658cd33011a002c524816c960b06c447c4a4983fa21c244fc89f11892246448808d001602bc5248cb11a1234046fb8d0b009213145828d0f001602bc6fc4b0580461744462904107dd2bfe2a284b30a3a118a524c00b112202bc0468aff0aea06445828df314912bfe0058cbb1ac615d421e8b0515fe14fc2318d6d8a2e15fa15dc5d1008a008c15d88c490eb0b544b2485b9ad235846b18d6d1aba169c021885a815f21d40298f6f015d37e60468d011b6e432c6854df79a02014c17a83ff1a26340c17084c715860c541794df587c60f842e184b48c0721fc300c6030b1218026f9c56303312246448898a9bc335946f18dc71b4637a402082d50b4a)) (q (ReplayFast.packedGroup 6 0x7b403688751c452f967978e228d03043c1f484c509c2268212fcf4b1d6908d60fd8ec519823a8420a8cc919823a840f98e0703f63b1411a8cf9004216a45f281f91d0207b43408cb104be00b475e867b1ab23e143fa8f4f07a2332e21c848499933304750840300d61a02660c1f31c0e07ec76285a917ca07e474081ed1c460134664840300da106c75a8cc10096067443f82d513a2365c00c8f68999300c40f98e0703f63b1411a8cf9004216a40fc8e8103da388c026806f199235646eb81651d92365c1578047038219dc8644cc983f23a040fd8ec5009a07b4711803100de05440f98e070b522f946518c9f055a3e143f987ef1ec222041818cc10bf60b5420b840f0cf6365c75e8eb5090a12241fd8453088e157c7aa46818d0232f60fd8ec497cb174c3afc1ed1c451a06340823519f2008c65e815101862f946ac8803093e211c794875e97cb32f40b58e8103da2f947114cbd809a01bc0fd81ed1d8a388c11a86810ba633e400c8cc1110221fc79289d1118a3ad420f8ebc8d0308d467c81ed1c46174c3408ebd118a3c944408cc08d0308d467c81ed03f207cc70380210b52388c740804d197a107c0368eb500961a0408c8f691b2d32f62d485d300de2f946ac8f571f092f960b28d97008e0b5416d425f804216a471185d31d0220345f28ebd110221fc79287ef07a20f4c7c281bf0382126c6ac8089054a00b412f8019021201b40b28d9710eb0bcc43a425f805a01344e88eb5083e01bc00d80e511e908d6015807b046a3af465e81ed03f207cc7118e070ba6097c75084130f6d097e20b85a90ba63a0402685fd110221fc44287ef13a23d847c28eb51ab2106c6eb806f1d9205440b282af06060b546cb425b81e60dcc2a68ece846b01ec0268cc31d8e1734015825b03e6097c7038cc91d42115c80b8fc507c2006c11a8fcc999310543dbc0290b5217f44408f250fde0f440df84390426405a12dc07b009a100c20f84251d6a3a8434089d104b6388a340c5a70f6d097e03d804d03da388c2e9825f080632dc2128eb51d42274443f845e84bf013403d8cc31d8e1a04766867b0056174c0378489090a02e405d857908ae097c750819b02ca331616f8d589987098405d4cc183e6381c2d485fe996f013420f8cb71d7932f60268cb78d2a395c3418ec704c23f82658c02f005a00ac7038d5919f22314406884b0d2a1eec72b8f8503f23a02184c06b1d7a3a8469283091cae010c2d385d303f23a0416d82df0bfe0b546ac88811b2e059479287ef018e07cc5f0ce070f6b00a41e981c109361ed2184c5d3061111ae40f82e288cb1194287846a913f19d44e887670032227a08cc5dd009619d47ca89d10ece0fbc03881190f5522a62ee804b049a22a24e8c5dd0096223e33a887ba0ea076242cc6410d6920d613285eb03d1203640688c48d23006c05b829f073e0bc213fc15b0609051e02490b8811b1b542cf4003801602340018147106a342c43d827f1a020124028840303e207bc0f68d0f1a0e34142e886950c0221fc4428f951ec240641f78d130bde21640ab83b31196046c182427f828e20d46858003011a100c00581f103de07b46878d071a0a1a541d98601110622144088f4504fe092402d86911a2521ee036808c90e70d44119c233109b185c42648618d2a1a0c6de420d841a167a42ec0d10035216e26386f2902722042fc42bb895e0f9a0a3c003011a0aec0f881ef00da051c6e546978b32192a348c1630aea130c27f42bb8016204c022808d080617441f68f9510fe000c0f6860110861a4434b82ba90ab1864426c07d0421204e0018813106a07c46f14813811a000c00588130d2a20d42ba81ef00da371c0b188e309022382409c813000520d600180511e5d204e02881ed1e5e36d23e4c39907891ee637284b08e8712c408446a7818a405234bc4c31341197e21d8f8a8ae713144d0450187420d4223dc8e11be6232a23cc0472191100683e8802830317a4200407785c2131c3e14003811a183c046800b00ee060400140b18a7a12ca001c4031a1e369c6dc88ab1bc6106c6ec824b008607fc03684791ad2000c2ed8e010e26380c34b857308f621743e48675016207540c782d102263e3a001c043209a2f8405787fb00063c948158dff0a021c3c700450185c20c4c438447980ca01b43538d0f1b4e36e40ff8be1031e0c4c0a4418180ee07fc046800b0302100c28084791a06341468580470ba61a54300887f1f2a42e223cc04108f236744098da288f311e46da88350eb61d0c7ca887f0e26343430045018806106c32f8d031a12011c2e985a71f0621340ce88851a263d1438787131a22345424e85008cbf197c02085d308f236cc2d38f83109a06744428dc11e8a1c3c6df849d0e26370c280c5730a02045c27c418180ee02340c0800a8e87010c6f5887b1b810c265f386950f710aee34a8dc11b7e1c2c6e1418183fe01940368403057606046818d051a161a5442d8600830337240c08d9d10e6368a0c0c0430ba611e46da875b10aa06047ca8dbd10fe18042ff90370cf61a442d085a50b4e36ec6e18dbf1b66184c3a190ba85770194036806b0806106c15d8d011a0634242e985a705be33fc0638f6505a20c240ce810909363d1a15dc2bb0cbf367434a860111061f542ba847a857711e415d8db288f32f9c34a84788577) (ReplayFast.packedGroup 6 0x2ae2018110811700340458d25009e011472b80ab1c46063c201841b0842107c7508ec51d7a169c2e986950bfa20344408cf91e4a01ec4018edb1ab1063e027818f046b1fdc762418f808a395c027806f02d23a041d981651ab202ac7118ca3193e17d42e981ff05be3a842e38f5107ca151408c8ebd088e34cc26790568233105c2ba87d68157013c2f883fd009e011472b84030836108420f8ea11d8a3af434a860111023c9440188c51ab23f6c67c408b801a011472b80a90116100c20d8421083e3a847628ebd0b4e046434a8e230c02220479287ef100635640b280c703d62f82045c04f008a395c037815102ca05a46ac8e8107660104762808b0156388c0f58e0702270ab47c280c39ed60c1a055c0430496174c7d2408b8d0a11ea020c04f0fed00360228e571b2e003467c802b0116349402080ab1d6a014c0618ec5084207c47b7806f1c4612f40a881fd04963a0416a81d5213e1ffa061c0ab1d6a014c06185cb07fa02ac75a80c30ba6388c2e681ef1d02365c0ad85f5008a395c20f8ebd0d2a01b447186b90e461e8c3d087950f121dac36688d511c2239447383ad076215bc2b887411e061d5a061c0ab1d6a014c04580c3097a2f9425e81191a65030e0558eb500a6365c0458d250082003467c802b008a395c0898e23049607643ff900d023201bc0a880c302a2011472b816b1d020b541204119880608d2089cd97022601b40f78e8102b6236a089c0ab20523ad2061c6a71ab102ae3408d968117003467c8d970116381c05584030186388c0f781f11d8a16a40898eb5009213142e887cb07dd044e201807b009a00ac20d8cb71d421edc2e68ec7106a099434840c38806022c70380c31d6a106c2108ea11d8a32dc2e987b68187011c03d804d098a17741f788570cc621ea055cd97001a33e40458e07009a00ac0228e5701863a040f781fd1c463b1402385a901563ad4270840f219502ae055886908f502ae05584171d423af40828593059d0316262840b07dd030e026802b00de365c0458e0700f6030c4128f610cea221408980c51d8a07c4711804720ea0752062c2f91c0e01340228e570bea16a40ff90d5106a03147634113809a011472b82d105aa388c0f888351d8a3b1c2d480c58d0a17342fd40c381860b4406282d51d8a07c471140c585f20544703804d0056011472b85f50b5207fc41a8ec70d0a17342fd88810fde3e146ac83b3060e0abc7648dd71d4202ac3db40c3808a038472b408b80f601340fa81eb03ee3a047118ec502b6011c2e990c905aa1ffc33a900d10fe3e0c7508f5f018641da006cd97008a395c0068d25011603140fa81eb03ee3a047118ec5008e432416a87ff1ec203861d9827e818b013404380451cae381c0928021043e24a40558ea1006201bc06283291d0103160a880311c0e011472b80c51bae3b241d982af060e3dac0dd40c585f2381c6ac80c5055a248c0dd82cb0fe6170c79483e509360382088c5b5037e3c7c1e940ab882210542038ebd04be3b12045c00d1a4a01b4201804d1b2e011472b808b1c4602ac74081f503fa381c7628021043e16a42e98f750fda1fbc08c88811d6a17f420f86951d7902ae17c815b05aa0bcc469408b810e01140888e56801b021c6cb80451cae01cc006808b031e01b40558e23022307bc0f58e811c0e04940ad821f119902ae0228e57015617742e98eb508423b12045c00d00da00340398d970082022c75a84e1098a056446f408b810e106c210841f1d423b1475e8465004610f4462891111b2210408887aa801b011472b80871b2e0034045811309c2014c037802f005a381c0928d59043e055446641139b2e088c08988df1f1e131475a805307fe0c4c179411382b613c474089170626044c4384223931a235c08a890e8117365c045822311ae056c5f183131d01088e6cb8d331d6a103c3018ec5042f07f4740408b9b2e13842b3805309be01bc2478031005a3a846ac849f02aa2372006c0451cae02a40438d97001a3564016816b1d020ecc0c885f9121e24341e3876b01160dac1df80dd867e090a045c0451cae365c0c883b3121a037470380a9193a32840458223042e0b4c7688ffb03ee3a8420a8ec485a70dfc1cb83950736241c485891f049e0b4c46387528bf3065c0cc8df30732159c4bb898109da25fa06ec0a9010e06e410f81250117249c6fb8904801b011472b80731b2e0104062801f01ba05f40fa8e07043e022c3e2800c808b01143af4309828e13147b38852846b106c20f8308808b07e47408235008a35640fd81f31d8a381c2e98f850b523d5a11ac403046a349402180451ab207ec762840f0ba63ad402981f903e63a047038f850fda19d40ec825308f737c47634045805a08d4692847b1b2e013c0b280c70bf23ad4022806f080607ec0f681f31d8a388c70385a91ed117e6027823500de100c20d8421083e07b476283091c4511ee65e886d1d6a131408784e108f63af411a8d250322056420785d1028e21bc42788530ff200147928f45110e2c0c2128ea10b4e0f4421c85f91e9a121a2fcc67b0bf121b623d8ebd046a34940c88041005a107c0fd81ed03f207cc7628e231d02381c86482d510da16a43fd8005033a1fbc20a81c11d420abc6eb8ec888f711ec65e487580a6425223dc4170aea08d4692819102b2043c23d816b1d02)))) (q (q (q (ReplayFast.packedGroup 6 0x24327a6c37b0d2536ae2a78daa9db7153c76d4f4981e60b2a787c35704ea3c3a79fc54f06f61e543494f3b8b7a1934798c59d0dd13cbe2a7837b0f2a3c9a796c5c5039d3bce2a78ef29e370e94137c6ff0aca1d1a135c26f067e09aa78bc0f50f9d379e1b98de69e1f080c1164f0d83be0bca77fc6691dfd3c2e07a84b29dff0e943a24ef58a863ba2779c0f31db5160e2a085610f0a160a76dc37b1d9d3b461bd8f1308b20f223c9c39b0f26380a6f0c5411bc118a614886289d9b1b3c15a4ec98646203a763c49701a1203e148880e9d8b0c9c3cc83c29d7b0e5c7874d258f260dbc2a08d250d253ad61b7879f10d13a861cb836d1d030c9c3d283c29b9b0c9c6e64e5786de3c9a711c285077d37161cb8dc48fcf15741c986ef0fcd381e2a18e058f2637aa701c36906320f0a700c2770406188c044822c9bff0e4c2ae87569bd715842c04de999be05f469f478787361e1c1e14de781e606126f2c61f1bc711c46644dad86c6263436787e3117236b26f0c79f1e4d377629b873e8d73080c35c4ddb8d8a1262684c2771a11208641087588fcf046c3ac87e70325376641788050455375e18d83c29ba31c043a348b79b5a22dc0c14dcf8a7a263a6e6c36d078537263ce8291078d371614283c49b6f080c13b822c9b5b189c29b87409b570dec7934da98ac21e2c2c045058a6e14126d2c37b0311368e38984e09b431b3c6984d9f8b8a1c8a31dc797193918be31d862f0b3d06d619381b49b2f0d84367873c9a270dac6898d069ad719644354d658f320f1a6b1c28f2145358632c87569abb16fc1f24d5987763bac39f4d3781f612d269ac5430e9a3b3c019809301ca006a698c361197a1cf2697c5c307c534b624980d09a4b0e6c2b083c30e1e1d1a689cf130a9e08dc79342c981e60b22688c48f09b9343e14787a31a0d3436193828b078d342e2a0898e9a131964664488f8b2e223a683c327078d34163d28d03890a1612411c80b1045340631f8f2699ff1e8c1e24cf9864a203a668c76b0b0d333e1cd878d0789333602e814499933c343ab4cc58ac62c6a660c89704550956405825497c71cb4377829717c520761ca830f07851efe1b086cf01b60ad440e87eb0f7e22cc0c18741010e18741214cbd9e160ad265bc33f047d32c6043818299431e946504ca382023b3a650c31b078d327e781873c993b1b7c3494be58dba1a4a5f1c8c70eb12f861cb826c9607150c6fc49d18dde1d5246fc7a511bd263e2af8580931b0d74298808912ff036c0c148df8a7a160246bc5ed154d223e2ce864a90f7077c13348718a863c82437c543031521b602e83fa90d30e5418683c2909f16d412f483582ca3f9a409c4211b6d0eb61d882af07591fde02a8eda8faf17740ec47cb81920a8a3dbc055214e053a198c38904ae202c19847b580b237c23d5c4a31ac51d7e2e985fe8d87174c7c146b9905e201411646a78b3642722b7c5c70add1a462da87b48d03159c76c46198d860a8a301c03707c117e62d4825e8b13171c01e83e68ae31864108456f807a0f92211c5bb0846041223dc03b1bad041601b810488cb175c81643b1855e0ec220ec5b507a10be62f182f8876316cc0e043ad9ed60c0a17cc41d059d0bae86e806e815f010c05742d3880a1d6a12fc021043e06fa120c027055a070211ac88f0fd9085e25e83f08377011c84040af80e602ba0c7c3b3060d046628584de815704b4068408b8fde204a022c5150afd00360228e5701163ad408c8e07001a0074018802d00563a846ac8cf9080e127c10f8110801b00340458eb50232063c7628e07009e011472b80ab0806102c203806f1d7a3a840b285bb07ca35640828cf9024a1f3c10f80c382fa23aa055c00d01163ad408c818f1d8a381c02780451cae02ac2c485a10b6a16cc7508ec9084e09046eb806f03e20f946ac81511c46126c012804b018606ec3f687f30cea3ca482680e31a4a05f44e8807b19f1030e109821f19f2041475e88ab0aea34947f7898e8157063c7628e0701560be411a8ea1018e00a46ac902310961eec0e082ad042d02ae0c78ec51c0e011472b82a5015605440b281691ab23a0401283b301860702055c04f008a395c03781f1084e388c750804b0bba22ac0148d25038202ac3f64235809e0b4c3fd884f05f23a84014825f10961eec0e0823503e2388c02585dd05d508d60b2816904690be6213824112a90b4e0278f250fde097c7508427048201bc0e08165004a356212fc02907a6126c24f8d5902ca0422120c04f084e01bc0fe8165046b3a041568d58831f381c2e8840f0b52063c11a8e810bfe220443f8f250fde3e547c28d5902ca031c3da8ea104820a941578109095e3b22120c1c100020fb20c7c0451cae0074018802d00563a846ac8cf9093e087c0c7423582d216a4027806f03de388c025840f0ba2013c11a8f691d42031c662411981163ad400681f71d8a04640fa8e80823304640f58e22823300bc207804f009604646ac8165018e01bc7b482350b4e3a8208cc02f0ba20be420780451cae034c16f8ea10b8e08d41f283b302323af40828cf90f9e05f447a42358096174402780451cae01b42128ebd0d2a22ac3008d2510fe02ae7ca889f097a0fba045c00d009e011472b808b003a00c4017802d00563a847038d5919f2127c10f80ab043e08d40c7c4150221) (ReplayFast.packedGroup 6 0x304205bc5b70c261a742ef859f0cde146c1a083470a4202da59cc08b02e605e4050809f0872084c11d8bd30b6a0f461e88f1f037d09062da82408d1b1a3446880d711dd1a3606d80d91191106620c868c965f175c23281d904a62d8a592c4551ea127be603824b16d927760ad84c513ba27bc16a840b180d2a5622c8fc29313146c1a5834104e2148426e8b5717562edc5e18bc90986094c54a49178342244a462c51b021e148427283410696099c5b18c2317f630cc61c825309922a5241fc5e70ce5018e031801a8117022c41f804d16e920fe045883f01160644030817502b2232a19cc6af0909022e19c8173068e23145a3808b1f8a00b401781f917362fb462582c502fa0ab447748c580563f12427c261017920fe0278bbe901b104c406453b8a760d9c39f45138a2625ea350c8f9125a02244c9452596be250a289c8fd0362068c48c41c58322241a035c4dd0322131448b401d907e0d2c19c81c502ee05e45a7801d02e601ac289821f1f8a00b40338b8102fa057c464451382ee05cc0bc8175120a23ac00d81a100ce2332060c0290b6a2e7c427406b93161494045806b01860d2c1a086a104da09a406085128d43022c03580c306960d0478a8df104ce144e0f885128a4b022c035801d06720d047f38b250a4a093c1258b4b165e1a840f783bf139114960bb817302f205d447689070342006c03388ce8a272ce45a1840916790b3628984150599144e62b840f18bd0b362038c70818716fc0188425059901ae462806b003a0d2c0bb833902f207bc0f5823d1682006c0058c4506720d1c0168b95058a0ab4491406b8a4a144c4628b9108c600741a58177067205cc1a3817916ee07c40f781eb047a006c016806b00ce0b144c480c308262d4c5c688eb119a03544914b9f9e3e0f425bbc8c517222ce40f88b4308263f14035898a81872fa40618c5e96832d0410f800a96a72d4c59c4b5b862a04e438382f0918b3c544624b2b88361ed2462c34b1f822cac00e808b0682099c5bb8b9f16be2f645ad8b710bf21fd47a78b91118a3f925b8cb710496302a5adcbcf04962d6a5ecc61320b52e7e1a0834b04ce250a5c8c17702f200c400d4b7786820d2c1338b7700392e1e3c0869296ef2cbc7d68b248187087c0614989931223d4044892896a7087c5ec4b4f805e006a599c40913152cae78a8c07168200741a5817706720d040bc826716da092c00d802f047a248400544778d0e11da593c6d50d25297636a86ca9243087c49049c993922966506892704ee260a506c27504f224ca4e4c921129609ec49e408f9f12023a351c0391ee5071611e817902ee0712060c34b068205e40ba80c104fb3d04167401d907e0074615808b1316105413e86a2907f05dc0bc806b00351a8e2018415082e307c613868d8b7e0b3225cc5cf0bfd0b3622a83e2803b05dc0bc801d003502de37b8fdb0d9500760188c1f003a022c2db834b067202dc34e8613005e00b411e8bd3170e193c2da849f08720f5442587bb03fa090460d40b78062307c2898521005a2e1c259849f03e230cc1a5834117f609a47f38b6304a62512045cfc5011602dc13ec031183d054e33e85fa816f022c5998c2f1f8a02dc113802f17a502de2898525079611a40458b33185e11047e283390696090c0b98a0d005a05f45c3408b9f8a0ce41a5824301162d1c0178b77016d030e21e892a816f00b40618b9a81173f1419c834b0486149428980b702a608940188469059a09f441f86a30852107c62f808b18ad09f6112827c859b144c018802d0a4a11a40a982250d1a110416684b91be22e42346c031044a20fc34686a398b624aa346cdf118ae022c62f86a30909022e2d7868b0ba2103c045407380e6023a25cc5250a260f2c203846914d9022e045876089473d4c3b040c382e6030a166c1731fdd054e00e85250a2600c4017802d08d22ce45bb8b2b164e054c5a182cd0946316c5938b390a261484259849f14e1128e5938b390a26148421486a31e962cf438b8b5309661a34203849f160d0b365938b2b16720ce428983470a422d3c16684b90945054e7ba87f51e9e054a446c4030c01128e25182b314b920fe018802f17b109f6220892a816f0d2c1a080b71e2a09b205bc3390696090c7e28fc113922ddc05b8b2b0b5e19fc00e81bf0fe220447f3827d164902de28985251f8a00c423483390696090c7e089c90cfe2ddc0bc817514b21d843f8888d102220fc13e80b716cd09f6127827c94b300c40bc817517b2110452c824f016e2d6a4e4cb7717e216bc5a587610fea3d3c0188b4b003a14940b9851308d231942208a0d07aa00b40338b9f01ae27227f7c17d14193f060178fc496ef2ddc7e08b4696ef087c1128bec96bf2d7c127824b18212d7e292851b0a2614845af824d16ed3f9e0bc817501813f96600824b16cd316e62d843f08762ce262dcb410882316a7edc7170e8d3f560458f749f9b3dd47e3c7ef110217ea7e2c17702f2006a7e0c221165518b631686390b3d3ed62df85bd09613e9e3ca837b0a9e3d3479386d51ed93e9678980331db53e3e0d881b311913e2e09e814100353de624784b29ee70b0c7964f6d8c6e18ac2cf4f6b873e159c0a1819a9ecf0e7c09881969ec7159c09981989ebf159c099819a9eb7025400d4f59813606327abc51d0a2e137a7aac8f3034a)) (q (ReplayFast.packedGroup 6 0x1b742bb4fe7864a1e641b78de099a30a446684fe58f1a1d1a7efc29119f13f6e3c48d349f9f0a7c597457189261244151426384c615c27e2c3890cb215645f14fc3805e3cb27e0c32f054e08a241bc38d0dde3f3c4e8473b906e22e439d4ecd81b63b327dbc6e10dae2eba7c8c6e10e4d3e3609482a29f13013405d4f7585720d427b9c6e10b3d32761ba8c9c928f0e5c1448946975f19ac5d74f5d86ae08b202bc26d04d2015c7de4f59802a003c0514f4d86ea1b9c2a384d49c470da41cb8e229e83082c04a8bdc88b311643284f3d891e3cce1eb8f329e5716f4326426b912e1cea0f0c1e104d51d6637787588deb1cd437a413f8b32193209dc13f0276006a5c3c3750dbe2e1a78fc5451eb93c561d38c1a9e1f003c05d4571810215c2762c54f1b563b1430980a6984f1b7c3c0875097d315341b98c269063125c293465596be0dcc0b9854d04b620c432a8be916ed37461d08dd09e170d9411688970e81213629b861f0e8107a60ff805103d108461088350839321341a840f781ee0722784c78d1c05095e1c8865904ad3bb61cc8ed89d8b231405385e7021937861cc83c28ce317ac3384ddd8a2e024c0424d978d9a0b1a14ec4950df21b6414e43718336015476c40fd86e203f404c818490c722b476a89d08e73218c39c4d67805601ba6b0c04f0295302e2b48c0a9a6f07fc0288fd29a6b1c044624d09893a39a2651c55916e122262b483a7111131c61ad873c98cb1b7c79f4c5f826605b262dc6e501f60b2a226c0a70cc211320e4c1c90595315e19f8244888718f41e443f58c1e1c9a071c13707ea138206fc3cd08850016071800501bd1ace30686b2989703ec14d8c32988b1cd41048350824304bc09041b983721b341654c398f1212aa619c1291a5930be2478a60985705dc14d8eec97f702d45fd41cd839a03dc1654c2781fa3d62611c1b905891f7e40487de983f3f7c0078fdc98373b6403d8bc8982315a458d4c0b86a23b64603c08117912efe2a28bbe980310cc5e448899e7a015c44445958b26165244cc8c50e0222621a2c345066e0b1a5fdc0b300350a7614e86ca97e3183c3914bed83860b2a3aec6ff0eb92e6e2a283d7173612c25f4c0eb00350846218843304212f667678bd903150836106835097b300cc0514bcf83163b3c0198fdc9793066c76c8055017522662b483a7118a066c76c86ff00aa22625e1c019029519de33b81c080f301e42154bbf87ae118241fc8c5107e029a5dbc569074e1da25d7c66d0b3d2cf62a48b3c975719a414186b2973f20247874b5f86e62d7a5cdc51d08c12e5630f8ddc971b03ec25b4b8187ae12da0f3c59f0df6079c17746fb8df61c142cf4b7786e63b3a5bac3911a11100620a840085b7105416d4655802219525b8c3911ac102de2d980b696db0dbc76242c9891e3c2a062c3730591012602480c4822300a40884027804e408a5b3c04320992d2e1408b4a9673157459c49d1871a2742348c3750d211076014841c8faf012c3eb4b638a66365a3c3c36f0f0d1eae01387aa906b013c41a4b5f8a92328a5abc3990b192d4e77c8f8c906305cc418482b82ea20aa1a3c36d03110ae615c83468577170c15d4a4986de37823a8c54f1e990ffe2138a4880bf017c1ff403d807a3fea35dc39b0ea21aec3a34b4f87323d7a5a5c3a50cda07847844b478ac616025a0c18b1f4a028a59ececf031601ec07f4b3987261d52597c1df1fd527462ac89d0952b15841d0874693df14fc23f857c93bb0ddc69a49898cd2141e3c480a685bb3b543ab87530a0e0b7441749478f3a3caa43dc39d10f523162b483a70e8d22ae28585150e371b9469b46918dbe162a324c36f07323b12320c6ff0e41177e01d84ad1ab9149632483c889e30e94334876288b71bf4833444d874e15a405387470cca419a1fec3a71acd0f46226845b0a4d0d2e7f6819a868f032430c43419e4a1fbc34842bb80760aea166c4270e35088e02780c702ca052a08ac1a1035223f205bc2b30381027e00783fc81170b540ce406596963f14032808b0696146c1a08521013e00740298051009a013c13384dd016e04541118c2b18462ebc16690ca8447027c00e834100a20d2c0268267022a02dc029851b0a42013c26e808b02ea2dc4166834700c2088a1a3cbab04962d5a166c2cd0186105c4f7411580a6146c290804f09ba24fc4a3806109e2233a05bc09f003a022c05b8347068201441a5804d04ce014c6118bfb167a04521a3c01d009a0d04028834b04ce149204fcb4b0116146c2908a95168e3bbc1a38fc500a60144026804f09ba000c04f82cd0bbe178459788c51311027e0bc8173013e084c7e1843901162d1c59c83d111550d1e0458b4b1dde0d1c3208fc487a316d41e8464196963f0c045817902e6027c31a8b470c82014c028804d059a2d045978b38868f2d2c0458a950a360d041a3852103e207f45538b4f016e01340278061165e13741768c23175e277460d4b4f9f8a2d2e007802b00392d1e0b981790476027a455cc57180222ac5b343d180520f4259ccbd3183e00a459c49ef93de309a5a1c5dd009619d47db81d8965f2d7c1a5834104d2250a1f8c0290b6a06fa08acc23009630cc0ba804d009e2d8c5978baf04a6200451a87f900c20fc408a89ce8c8305cc0bc809f0c8202825a0c34b06823e4259ec5d50bba) (ReplayFast.packedGroup 6 0xf9421180c303ee07ec09287110e1a00ec3068715030e338c75d8ecb1cba1d843f686750fae0f1c52c4ce3824a0abc1d682d519c639646bd8227009e345603780e71245338e15783b112ab1fcc3fecf61031d061e305840300620f9424d83ff08a610e421180c303ee07ec092803b0e1a1c4405b8e0b1c12370c2ee82250ffa002468a8d6f009a01bc07381651a72061c158817d14151ff65b380730f8a1ff213fcee10ecd0026262883305aa1ffc8068f611e8a002413f81ab09f51b463688eab08223a4a368c3e90816428a184c2cd1c8902de1668dec807700ec36887150e22182c306803108060f941f182cd03ee07ec0f88e751ba638c4708840b0096177473e80c30846111c7418ce30ec21fb433a81d916ce092468d8ccf016e02f201dc6d10e2a1c343888e870c1600c421383e50076360402781f700de374c0b280e71a8e0acc4aa403b8e221c5436882cd1cea182c3868e87084e00ec0f88e110bba05641844d09809a01ba5a1c6f90b3d0fe676b83f88077126c25083e50076351a368c7110e2a1b440fd8e30908f17747d946d18e221c5484a870d1d0e39a42d88d090c1617848538e8303ee374c014902b1082211c425867511361eec307860d03e2044470882130da23a1445484651cea011c25f8d9a8da319d43098f1116861cdc73a86d10f6a163c5b38d1aa14f1c4438a90a70e221c3438a8d091cd242540888221214f07dc6e950958e2a1c4473485e108064252851ce9b080e3aaa84fce691d46377c6c190a31c29366e6cd8d81213e35ba851c15b05aa0abc18150a18da6163c0dd509f80520ec284ec76d15c935161598d44a137014c7a550998a7e263a684cd091d0d42562038aa71ce9424e70e84071c2940ee1b6903a961b147428784b094f729ec3138b0ca123157c688508f8a2a15f2846c5450961422e0058ec1055e39f2843c36920b60f0a841c5150b0142066f684071bbd2d4e1aa827b0c422d4a83ec53d1dad3fb614b8feca0f70e8c2b488bd20f3066c0948bfa89ab1b7c26a4ec584f60eea2bbc7811d8a15dc462507786de1e74221501d8f324072819c3a50ec53f3e3ca8ec4918f1cb410188c716e1064e1c98192863b0de4819431186223f3a07bc31d01ed30ce0748c32816f14f45a34025804a02da7b4c04b1ed11efe29987be913f015444f42dd871a0b725f1c38d17c541d61c68a7c95170e1c1c18381151541ce1b2873c98b704e484940e78642316a055c0e7015541be2e183e6a0db15542ab891ea0d71414493506987520d42833c5f10b3d418601b83e2841f083c30d44d586ea135282dc33d06660b1a051c0190026028a82bc54f09a941562578462822b15b408a4f499fe6119a14dc493053508ee11d8f48a0a312fc39148d591aa13d44be40ab892e02aa827c221043e33ba826c54f1e2601ec5a04ae78bae3e024f2d04d13ca13bc573504d89ea139c4f3504b8b120b1a785c937129e09d44c34115822a232c0d788e8822b0454778c1a511910d2e48f81a911cd016e2f7805b0695288631382031e150a6e14d8ef081570a6c055452b8a5a14bc2958a2091eb14b4295899a90bb25dc0d888f488831104536435986b20d5c1ad8a128a0305ac0b4885c85331cc414c8500a08b05940cd4f8f9f1e23cc0d788d49eab3d540d881ab11d141064a0827512552c3e4828275120d14a6296852b0a522c3a7f5cfeb035206cc4864feb919606ac46a4f7386ae0d6c49a4bc3802a2f0a36bc6d71ee5201e6db880716e13b162a38fea945b05d4762819e939728b40d089ca846308c43e4503f96e22e567818b94a07b3c0c39f4f318b7a3cc432541e5826a079417945b78b6e3c42164c549059140ee2a4818a9fb317040e74f65807a073c2e084609d8b03341a8426384c63f626f0c37b1d890ba604c80f10309033617480cc846323141b68de1074e15a40cd82e706e222f405381730e6203341a88263046206141378f649e1f0044787503982d2066a819c6450c631b6c2c545778c6215da066c0cd0d8d190e3218d0692ff190c2c3453586be14d44bf502f8b7a1ba280cc54d01e240627e7c12b1f9d20f641e89d0a05b0d6c17d8b631dd73bac7cd4fc584063f12811c11b106d048e1c681228e77159c813421b86ba086c15782a70e7540761b78be4a0370d5415a50198136061a80ac13102d921f643e81d6846f08dc1494cbd86b61cfa3a0ccbd0e81404e37c849509b5404637c87030c5d3e762f68f9c9803145c6004dc986463722807c20306ba1eca3e4c36d0f91401e14885868e830d843a04b2f86262cba2b5c2fd05690c2e2b5852682133b6c7d28108839336ac3a8837b0e5e05cc1cc8de11e263b6c1e2830b05720a1414581c88a4b0de42924b2786f22c9a801c1c70479333e2a28469199e119a800c1c703fd15c62b883509f93006400b80ba9a631bfc8134ccf87ae1222171c2fd05c520861b5828b199d1b26364849705451d6615082ee85cb0e3441082e4850312cc25a86e107c50366367853301b234c2093c39706d60a047e441238ab21d62004c1270012048a7fdc36117292f962a38be4814300ac0504f0187323c027f7c28b07320dac7e44fed822e20da178c29f05e115de22d854b8a9615da02bc33700ad3f0e7e181fe8c87029c13088bc8aef190c1e4c6db0aed02362a583c90d2618c4321808c9fd7))) (q (q (ReplayFast.packedGroup 6 0x15d40b189de8b4f07ac0f981f50046113c126824906920d0c177804f113a169c03687350e661cc405d8bc3097a0fcc379859f0cf21af42e28ca68b4f07ac0fa834906860bbc55f444f8cea0d0c1a48bfd183a174c23c8bb1089e220479285a705de30ec16b8fb90ece30942d58c2108362afa2d5c001005e0b7c7a3902b1712126c61b82c302ca3f8a2d3c675183a113c4408f2508f22ec47ca87350a460d3c28c85110eb630942f684bf1f3a0f3c20f85c10b8a30846148c31038e30da011c1f503e607ac0fb887f004630b45fe8c1d089f113c61d85d31dca30dc39a86c31842180481b90251862179c0618c350d0630a2227c5d30c0217fc81b85a7186230841e780c3185241fc3418c250bd230d2011c87f108207d40f581f7075a3124606802318e641fc0fb81eb03ea21fc1d68841004631cc64a85ab0bce0f3c227801c8b5730344548c90889f07dc0f581f510fe0eb46308c0d1082008c63985dd0096113c0ec88010ff2211c25e8c95005e1ccc1a185110e620d2428f85930b8a072c3848c9305da1eac5cc845382ca031c3a1444f83ee32540f58c0d0e6a1cc4124824d192210662f38678879f1cd439985c70b3d071e2d5849d08760f3a011c1f703d630340fa81f30e6a0d34291834f0a320d0c288851f0812318420c8c951f3a16842e085c5038e12c46478c93093a40ac1e78023087210ec5a28c81202e107c1338b7304962a4a20cc1f703d607cc0fa8c0d18921cd439983430e620d2437585db05ae0bbc20c859f0b4217042e28c8f19261af42278c9108a6117e124867888a7303416b85db00a6075c3ff87e120ca1bca227c24d0c2221f220ccc0d05ae0d341a185e904d232441268a7f07e601b454289cd098e05845de8223173110266068c490e6a0d342918733069e14641a185110692171c20d8f9d0b3e325417785e905ae09a4648824d14fd0eb601787350e660eb420485c70b3e172c2f4885f0c023ddc34a8c9908323212204c7350e6610242cf85cb0bd2117c7bb8c66881317042e284090ba6303c60a868b1141102642f8ee519350eb6204844f0b62114c1d686c318b10eb61d686010e6a1cc433d866f0bce41fc63545b198860eb461f458f8ba2174c60244d78cf602fa229cc05075a300a227c7350e66171c2cf85cb0bce113c42f8c0f0c02030c34a8c08889f113c42f86010d2a114c83f84d398ea030c6374453801a030c644444f98a612e42d186010d2a0fe2204c4091eee31da204c5d11eee217c64c83ad18ce030c7718c8487f331340618c46846b08d41f843d5a10612d213fc043049609fa1e8c5c320f90f1e1e389b90c4e26621e3c6230c42266a1d6c5a708124012184c36d03090be626185d90de509fe2e98fa8831f0dac14783c4830f0dd42a0863a813f0e9c784407387363f9201dc5630732066a004c03b0e1a1c44201800900e607dc0fd81f11c2a389c6d78e0d212600a415783b1097e1fcc6b88f6102b6063a039c7110e1a1c5401d8009013e07ec0398e9b1c72061c68e824b02c63a8c0fb8ddf055e09fc84d8e9284ff1f5c3fe87fe830f3a8c20182f91d2607dc0269081055e061c184806f075a09fc16a8d82875b38e475183c702ca0ecc25b82cb1a96128455243099d4600b403384b705963f2c6a5418782a20584037802d1a95027e388870d007618340048403080e027c25f86d11d7607dc2d8849d210200a41d887f51e9e332c1ea409f830e07dc04f41878e221c3401d80090e2a01cc2038ebb21363b0204fc71100760024203849d013e42046c682af089d027e20185e1154d01ce201846d0da207dc0f88813097e12f403984111d46377c84f8d83104a0b54023815b210a417c1d6407388223852004c711001201cc04f840b059a07c470e409f83e2387a039c0730012100c01d860b0e2a1c342f08711059a00c40fb81fb07fe0f9424d818706123b04005908b1d56393c1e8844f1b220fe437c84d7013d113e0ad80b687f3088c168816304fd0f467608d5502c22554012430980121c4416683ff0c16100c01883e50a8a126c0fd81f700e6183401d870d08163aec1848ded055e16cc22787ed0fe619d444d86d30b1e06ec6c683f909ae0f4476b43f98816100c6f68ebb055e16cc22787f31ec20fe46a78161031d0fe62018ded055e16cc227803107ca126c1fc83d0889f06f412f822119d63bbc75b43f98fda1fcc33a889b0da6163c0dd8b671b1a347c0ca883487a3100c01883e5095237b40c384ad07a2113c75b81250d1e088453b41879916102c63e409f813e167a05bc2d50606209405b8675107102de41388251f7e19d4850409f886212b2039c60b0bc20072004c60b0bc2002400ec7330e6a167a004c009084601cc0fd8053003901ce201800900e6002420185e1013d01ce039860b0e1a17841f283e308a6111c25683f880e7134c17a40098846183401d87150e1a1c440f881f703f6030c092800919fa33ac6698ce119f6336415785b3044206f43f686750fae0f1c50689268013182c201803107ca0ffc21c8423018607dc0fd81250e221c3401d81f10012389c7068daf1c4a0abc010821f0ec21fc43e280731a2e013468a40098076058c305840300620f9424d8423018607dc0fd812500761c5438881870042007c05b8e091b8634e411280091ade05941e383b3138d061e30584030062) (ReplayFast.packedGroup 6 0x1cd439987230b8a167c2f481d3082a0d341a1826906920bbc6358c03187e308463382d70d0a093454441d3869a0d0c134834905de0cec67f841518d6300c61f8c2118ce0b5c12681d2820b0d340f981eb042e0f3c2f48023080600bc2e383e309c607d425f80e103ee0cec20b83ed0186041412183ac87db0d341a1826906920bbc6448c291812311c64282d70d0a09345448859075b3dc40e7421783e607ac0fa802301c2085c12783cf0a32147c38184da869f02f40424217842e0d241a182ef08060d3419d824f0b8e103c6218c25180a31ec16b841718de030c08283bf18ea090c59f83b3044a298a10bc24f042e0f3a127c40f082a316210bc403005e0d3419d85110a3e164c2078415082e1c1462c8c6f044615bc0618105096a090c37281ce8397030c64d40e1804607d40f981eb03ee31246068c2d039631cc02585dd01c2093c16882d7192a0d3c2c985e71922119440087f9042e088c201834d0676144428f840708163184640856f0186041425a82430dca00f2127c24f18910d3e1e7840718c1093e6068c730ece1ffc7b08c2d03ab0ecc85540e183ee07ac60681cb18e607cc0fa8c49177a20cc16a87ff1ec230b40708c48839707cc0fb8c2d03d63034011840303ea072c0ea824d049632443da8b7283ab30346248bbd05aa0d241a182ed08060d3412787b504d20752127cc0d18922ef416a834906860bb41a6826703ab30b4624833b068607520e5c1cb03ee07ac60681f51892008c20184bf192a0b5c1a4834305de07cc616834d0676093c13481d5877e074e1d98a7c839707cc0fb8c2d03d63034126824f1921008e0fb81cb004607546394023839607dc011867503ea31240f58c0d03e630b40e98bbd1f2a1cc402585dd0fae1d9c423846516ce092416883ed097a40d464841d5839607dc011867503ea31240f58c0d03e630b40e98bbd0e661cc41a78b730496010c5b381d51f72172c168845319290d3e0fb81eb03e607d40e58c2d0812008c33a8c49181a074c5de802f0e6a0d34291834f0a320d0c288824f04d232442d585d7049a075c1d682d71f3a32521d6cc9118c230b4288851f0b8217146478c930962127433f86b51531093e7bd85e083a71cd4398804703760b5423285cb03aa117c64841cb804619d40fa81f303d61cd41a187310692113c1d688811e4a072c17681d30ba62f9c12787330a321cc428f8bb316b201341f98bcb09fa2ee426e804b0e1211942f38bc489fb1cd4291834f0a3214442f68f9d079e17042e28bb517822f1c0e38bbb083e0b3a1f9c5190a3e1bac16b907f09be075c5dc824d03022f12127c047037640840ec8465189e314c124841883a707ac0e580231f2a2eb40e9858f028e30120e9c1cb03d62eb40fa8bff06920d0c17681f30046113c1d688851e8a227428c851f03a617b460b84df098e0b6450f806d1585074e12787350e660f3c2cf8c030b8a30540e98c1705b21af442d41d38e661cc40e98708849f1cd439987310b96173c1e7859f182e300c2e28709182a074e25e849d02b613f20e5c1eb03e607d4011844f075a220479281d30b96174c0e541d383d607cc0fa8023089e19d4399873103a6093c5f381d903b6092416883ed07e617b4229c4d90e110fce7ca867508ca076c16881d904921ccc39883f30e12179c3ad8c7687e71cd439884bd07de16ca1f6c2d1004619d42328f9503ea0fb46298c4f0bc2412462143ed804619d42328f9503ea07cc19d8519068614447dc8b7b195217841df8c7b0766211c25e82230f6e2e9476783ed00da286460d817d16a10fb67ca8847097a227a127c1d303d6008c7ca824f07da3012127c1eb03ea2ffc0f98023089e0eb44428f4511023c9401783430692093c17781cb0b260fcc5c282df1806106c271849b10da12f40b084fc87e7013c111816507e601ba0e5c1eb005e1cd439985110a3e0f3c2cf8c030b8a072c60a87ab08a62e12127c7350a460d3c28c85110bda12fc7ce83cf083e17042e28c031812303c0e38c1483a7074c7bd824e8b67106463b424f83d607d40f98023089e093c19d8343077e169e1d9897a83a707ac0f981f50046113c1d688851ec2074c127834306761464398851f077e0ecc2d38c172156058c4c5806d13da1bbc26d89e68b4f012c63d82d72155093e621804b17fd074e1a181eb03ea07cc011844f005e0d342d3824f0bc209a42d585d903a616ca2ecc343069a09a42d585d90b672ffc604833b0a320d0c28885b28bc307d40fb87350e6617a46cf859e8bb30d0c2d585d9188e1464288857f0aea25222ecc33b0a320d0c28882d7191216ce1df857f0aea0ecc4c045ab809e107c05e806f1ebe21b2127c5a703d607cc0fa8023089e0eb444188110cea0d341a18267049e16ac5f38b7b05ae2d922d5cbff0b56302420f898a8b571a5484b424f83a6093a2d3c349068607ac0fa82ef000207cc011844f0cea1cd41a687310b4e099c49d824f17ce09342d88b78849f1cd43988b61049e16c460945a786920d0c0f581f505de07cc011844f075a220479286750e6a0d3439985a703ae2ffc2d582690bd21ed4595859f083e300c2e08c090cbe303a2d5c5ab14fd169e0f581f303ea008c22787350e6209242d38c17049a32a42d8c5e90cf1169e1a4834303d607d417785a717fe2afc2d5c5190a2201b420f8c090afe)) (q (ReplayFast.packedGroup 6 0x2f6c63182210b5e317434a85110a4611841a68273067608fc39a873314da29bc21f86b516763ebc80b8c0304fe2da202ac5110a46118413980410012008c02a85ad02fe172402f81050d16059c00587f100523f320b3c1050046104c0b381c717e90416011834d04e60cec11f87350e662fac640822108761a3c5368a73080a1ad4082859e80bf1cd4399805e82ff1c6400441678d1616b401482211fa901566418c8f08261c6464780230e6a1ccc2e48c9b00aa017e2e5859e80ab008c5f7802908a5010638e8008804b08945964009804a325c0fe8008804b010463f802317f216a42078025195e130c0bf402580be32ac0208c7f0012103c2e8802317f216a438785ff195a220443f87ef1f2a00940a387cd174e2f345be8167018e01547b481d480bf010463f800900be07560f78c1882a740c4421405f881e008c5fc85a90096017c65784b92062412202fc04b00462fe420785d10b521d7c0ce887f05a23e540eb404191ae32bc28c83430692147c0a98c6d00822f3426f84c700be306417b82e1158610544098c968083054c46b8caf03aa010464b41d580462fe463685b500520024399872f0b9e105422982df1f0632b45d38881057a031c0b38f2506820f4c019849b205e11020a9c8d703aa17c42f18419195e325c60c8bcd098e0b843e181530e3d075646b8caf00462fe428c851f03aa325c2d48269097221fc33a8419179a137c810805f1831106602e800900620f060b4806e84d3235c65781d5192e173c0048417191a014c6f880c3059e32ac6528b7d005e07bc43f8c190cea094c02181d883ab1cd439981d482a711ec5d3400998aa0d3428c83430692147c4708c3d02a601340288053009e2df41338c1918fe2f34176824b05aa002465784e509922a120a9c153183240a463f898b0e6a1ccc2078407192e31b42f281d58b76167a0a9cc5511c2054c5e681d518fe20cc83887fb0fde108a0eac7350e6607542f690a503a2093601181fe83ab074401185190a3e137c7b781fe82a731544708c3d02a61ffc3f081d5097e32bc2ed82d70e4a1cd43998f6f0bc612f437986bd195a16e42cf41d598aa238461e815310021fe43ff8f610ff61fbc0e8833b06860f041a68c7f083207546558269049a108c1d98a8c8847008c5fc840b081e101c6468c9718da108c0618b550ec23292004c02314fe002469b441983a231540118bf90a320d0c1a4851f195e0bbc26d82d704462e9c156845e83ab012c2ee8c3d03ae0b440ea41d78bce1ccc3988709097a0fbc2078009192d054e39a873102a631fc02587d708ca3ee41248cab083232ba0a9c4bf195e176c16b84e303ae054c65548e198aa008c5fc88e112aa07b460c81fb192e174c4df840f082a31fc6368df10062030c655806f194a00bc440887f0fde19d47c28479174e05945e649bf83f6325c4aa8053081e31fa4aac955137e07ec64b49bf98aa008c5fc85a90ba617fc440887f0fde19d47c28479174e2f3447ec02d009e059403748e198aa23840fd8c970e4a23f44aac1ed183123f60118bf90b52174c2ff888110fe1fbc33a8f8508f22e9c5e680c7009e12fc0b28f6918fd238664681fb082e325a220cc6d194a008c5fc834d0a460cec2888b55048a11a41138440918f123c25848b786ce022445b48a993ca2ba457884eb13d1228645089fd035e270a450c1a5035226fa38ac7070e29227e2b0874891370a2c78048838aaa2dc243ec36b1d79217e3b7850490b70a143a148598636388a420c391118d20e61918d64904f18845ba4825844e087c72348118c462dd23fec7a30f911fc6011800b044230a23d5c34d0f551f1663281088f5f40f46ff47ab804608fa3adc79910391d0e1b683be8e2b0c4c786463b8c76029a382c39b0f1a3732369c77d18e11b461d3826e8c7b18f46d546c38dbe1e643a846a98dca2e32340c63f1e5d110e2a7837b1b56110c340458b86f218fc2c5468386f23402340c63f168119ee3ce863f1cad06361bd818c8cf30e9c7af4671874e2f22337c3611df22d8a32fc3991bad193e18f8bec8c771c445db46018abe136a2f5c6e90e4d17a62af84dc8bc30e6434045d98ac6171e2a185808b831c2c05345b387463d7a2d8c50b1d9d16ae194806e8b330dac6b145138aca149a0aec3a3033500160be815d000909b6309861704d913f62c985990c9d138e16b824d03ad12be1b286210a5a1cfa22fc1610605030621e80c087a700a41e941c788be071a0a9c24902a5117e79288810f5d038681480e088a734a4815444f8e6a0d341a187310cde02fc2f5826684bb1aa439a873104ba19c2204cf290f8d0fce7c788e1130206b447e43cf882e102c63940e18e6a1cc42f480e10d5219ba0f5c7350e66419a0a9c7350e6216c2082c5e918e5038639a834d06861cc42f487b504ce19e2017c5a302a5008e0f581f303ea008c20180e1020a0f3c46b834906860bb4201802f069a1ccc28c87310a3e137412787090b8e0f8c2f3826907da103c6128c05177231dc16a8685049a105c5448a8518de11fc2768a8687db103c62143cf820a038401181f503d607dc1e7858f0806093c207856f188630145dc8c7b098e41645c984af0e450f3e08280230806146428f84df1a650eb620a841718b9085e0c581d39eaa144a082c1050046100c10b84bf01c207d40f981eb03ee) (ReplayFast.packedGroup 6 0x220443f87ef0cea07040de802106ca188400081d9033a36dc101865905ba2012060c02306920cec163834d0a22147c1278417081e00c46378c791f26030c0b28c75096a017c5c9845709422cfc1228ff6816f009401380b700a617d43d88722816f0094013898b015f146428f84dd06860d24176802306760b1c1f68029081e058c63c8c05177202dc16a84e9153900a62078c79055e310a013c0270e661cd4014406b898e25b2020c02300822f5c5fa82b1170501065d182af05662e2a01fc2d9182d00a630390a4804f00940048027004607fc5f58c49185a0cec1a1872f077e0ecc4c5803f0052084c1108c8f1dde31842088147190100a661683b3124e01540148c60807f30b40118beb069a0cec5a2823d043e249a014c407205231ca013c025004e00a40f6802317d631246068f93002600b40188b9918c20ab412087ed0fe619d47ca8f61007e35840208c9505ae117a020c4bd097e31cc2038846807f30341a1834905a20bbc3b384bf18e500a60118beb004a3124004833b06922ef401f82a5058e0b1423d8c6103da16d40148c0d008e07043f686751f721c2c64a403f977a009c0118beb004a312401f82af055a324c5cc847b005a31840f68c0d00de014c639840720e100fe013802503da2ef4624834306920bb460682d502ae274a013c009004a009c640802317d6312419d8519068614441a4803f02ca0b145cc857f055a15d455683cf097e32540f68c0d05de0b5c54f403f8a32262c0048025004e32040118beb18920cec2888349007e31842bf816d0aea11ec1638c93055e257201fc4111901009e0118beb18920cec1a486b1004e03846488041007e0b1c162847b02ca07b46308bbd181a16d401485d70cee06ea020c0e11922014c0118beb18921cd428c83430e5e0d2415782ad19262e6423d816518c207b45de819b05da303416a85d703761fec3f783f104263cac6478761168a01040c88fbd16e5010651e8621147d00fe19d85110a3e01040b28b991d9e00fc63084b3093e2ad2020cc4906860d245de81ed05da303416a8950804f31cc0118beb18920cec28883490a3e009c0b282c517323b3c156803f18c212cc203849f155500fe5cc802317d60d3419d80310186017c6478457168a09140be82271415009e639802317d6312419d851906860d2428f8bbd09ba05b44c584c5080e07b463082ed181a11ec16a82c719260abc54e40258082009401381f918e630b401f8329009a008c5f58d6700de07bc5a280110062303410f8c610bba012c11a403f96e631cc28c83430a3e00fc0b4903900d62ef201fcc2d16e6008c5f5834d06760d0c0f78c0d04ce092c01f804f1ace2d1411e8920807f2dcc28c8343177a067c0e2402783f200940208027007e2dcc0708c91205230340eb8c2d0bae02bc5a2403f8a32147c16785ed1a66137c0fc816901820442012c1ef02fe009c004803f004a262a088c05305d5014645089cb1421009607080230e321c4c0b381d7022200945a88c1700a22fda012c0e10222059c01185cf0bf6220401287ef038e2f42088c6850d16326420a80c318cd00962e7805302ce0384440887f0fde19d45f3902103aa009408882150bf206fc5a6800108c908560118bf317ea184435e887883ab0d34139833b004608f439a872f0d56030c0ea864d04be164c1678b5c83af014c1948d6683ab105459d411180462f045f781690bf2359c5a4403f82fe07bc1398027001200fc088871902ce093c2c780230062030c2078bdf180a31d434585fb110221fc3f786750bf22f9c59f8b6b08ae3f720a3c6ab08b1044602a824e807f05fc0f780090b1e008c28c83430a3e1c64389816709b60444440887f0fde19d47ca803f182e2fdc63d8be70fae1d9c2fc814716f609241688b511796306c3db403f80460444440887f0fde19d401f8bdf180a17e45f39021167e2dac5dc802b009a0f0201fcf950046130c8248847007e0ca45e88d67038f17e4598417f804e07e40bf81ef17f905fe0bf898b0ba6103c20a8c251842014c0708031018630d4618802f11021fbc3b08b3508ae359c0b5805e82ff008c0fc8bd4804f262c020802702fe07e4616417f804e07e420b8c2882cf008c2d485a517e904463af85ff0b9e305a028c5f90ba63f1a013c98b008209cc1a68343004e0144029804d02ce099c7d6817f16e5009e088802682ff2dbc2068b6a82cf3034602840d1811044601885aa80bf144428f8df4804b008c02f802517dd017e110821f16910156011834d067608f477787aa804f010402f8c8118c201541a682730676008c11e821317d616d401481ef181a06fc3f687f51e9e059c639811102d62e64208802682cf3e5416941118056014c03740558082017c6308c8108220152060c34d06861ed413e40558082017c630802317d6320402a80090e6a1cbc0608c910d0e059c08886530872107442287d508ed0446020802317d616d40148b230e52144439787310a3e16f431c8fb5192640ac24e884b02222c045848b0b0f76085410e8505038222b4155882f071a0c4c56041678e6a1444397851f0c9a3cac7da8c93093a2c1a060cc8100462fac0608b4504e61a7c0b3844f00560d2428f807b0a0201ba0b3c04d089d041603d80330fed017e1d6898a80ab0104004802300aa017c38c85c880bf31841d68c610046))))) (q (q (q (ReplayFast.packedGroup 6 0x36aa211c69b117637fa1a4d04f069104ee2b1813b033510761ab8ec488330dec82644138c3a1dac6d5440d86ee062a202c2971b410fee3c5889e808f011c82943f992f223dc0d1891087db0e4476e43d38a863fa21e7d05b208a0b2a12bc20304ad0f1e1b285050c4e33021e0c77713790efe3d0898e8213028c08443b58b62066a1d8c5470dba1e547e786370c561a4c38f83350c0a1d942cf43ad8c163e421bcc6dd1e7d0d361bd905683b71e2461c83150e02198433286d70e4100fe3c081db0dba00fa1a4c82519b9056e1cb815a868314e445b432d86d2197a195c2fd1fd90c163b9888283b31e0c0ec43038d3a16da11ac315046908762a3821c82af159c0ab41d7874a075a17bc53d118d064e2ae819280ab1e2c02a402788a2009a176c41f1dcd0bae0118bd4844f1de4257421b844e086a0f3c39d03cd0b8e1ae8fc485bb15645f142db86ce3b3216cc32b1f810b563c4844c837f0e6c3c6826e811f306c78b405f8f0a017a010c021011e06fa169c2fb052e406a163c76f13a10afe3c5826e856b1e844f740d9852e0362159c52d0da50aae0fe842a831b153c0c6427f8eda2dc213ec52d0ede41ca134c2971081097e45a88b910121f047ae832d077509760878836849f14f46d4424d8f161b42125c6cd056909061898bf0847311f42be423582722782112c7971a15087636e8ed6842f1594698421588fa16120f5c29705c5076e37e86f71eda3f3a0ecc62b03b21d1428585171e4e0cdc30d41d986660cfc793850f0c35075e334876883ab262c23989a483a70f1c49589330c3e24d20e5c6a91ea2039a0e3c3a30b1907162b4867083831bf43369032821b0e8c08641bb84ea3e6a0cec78b01c105fe2af87970b01051e1b6854310de051c76741679db20dc459e415b864a216a0abc497027a137a0a3c03b020a2d5a088c32102d904362b1858d0fee066a02fc5610a821d1c02f874481c3150c6f540c187621af43f6889d0de502de2b080be80c701a403140af8d26142c22d874680ff103423a8fa3218d01de1bc8b27063a3c9c035c6330b3d017e2f38f270c26043202ac7011529010e02c83fa80833e1c25386e8807f2f947e7833506663df43b180358cca3db2017c55f023900a601a8239057e3cb2013c61500fe10da012c5650dfe1d22004c03107c1001e4c58007004e00fc0048025004e001c02086cd00460d2419d82c70b4a103c20b902917be00a463780c318ea010c63b85cd005e22043f781bd044207b4612404380462f7c12e86a5184a0154110868b14bd010602083ed18a210540f585c3187d01062078417082a010c020805f00d607ac269824e80d7170c2de8c6280bf321c0e58c688087105420b840f008607ac02f85c3190e0384653405f875a038463340438e6a1ccc1278c7918ee170c7d74041881e008c2e69029049e31e45ef847b172600bc7a98f84807f40a41274007801200940138007007e262c148828d050e1ac4356833b0a320d0c28883ad006215fc0218ed903a6062c76788fd08f60104037818901ca3d6c7bf40438a2214642bf803106760d0c026804311fa066c7f082168087148c19d85111d9e3d2402f40418046146428f8053009a13740578002807f009c2fa80250499003646b84dc800f009c01280090e5e1cc402080070b5200fc47e870b001a305c5ff8b850b9e3e140b082df0fe61fbc0898c031e8a22041d580310b8617fc3d483e5081e15b424d8c05018213ea006c03f11fa001c2e9800d016e00c402f898b082e0fb462383f901c2115c6278b37094600ba006c349068600fc47e802306760b1438582ef000e0d34006804300d600c402f898b082e103c5cb8b930186038422b8b9d17420914594867d044e2992035c5d30e661444397851f171e12cc20a82db1e321ba45638ac50b7a187c5ce404385ae1c2c5d2400d8ba616a47c28161055a0b7c3f987ef1ec22204181875f05ae105c207870b18f6322463580c301c200340178ca8807f001c0218bff175a056c01f8b8508f6022c601403f9f0a0ab43f98f6106061c2c01f404386860d24176800700862ecc0358b8b0e1601dc62940b797160b7c61f406b88f6022c61f4043808601ac5bf847b176a022e20a898a80d73e140b082ad0fe63d84181870b05ae2f2a021c5a90a32147c16a804708f20b6c04587fb081e1fbc7c2870b09be010c23d8d331725010e0358c6a800f008c5e885d317ae148c28c85110e5e1cc428f80b7175223f45c1816105be2f6c018805f0b8610e41f2849b0e162fdc16b81110ffe22143e3876703b622c4000800700862d743da8bf3005e2fbc77789d9165904467b08f45060a0eac3d4856d076a13ec45880c1897a21b205bc5d300460b5402382db17b611ec5c190590e16131c5fb4041804e009401185230a32144428f8167016e2f5c5e885d30182010447e8ba905aa011c23c82db011619d45ed8417081e21fc00588b10bf603840618bf30cfa2fba060c02317ae2f440608ba902b60b5482140c180462fd41a4833b058e17d429185190a22147c47e84b517061284555840f0e4612fc45840b7804a009c2fa80b711fa01040608723097e044460a84a117090306288851f069223f425a804100460cec16385f5155641440604111804e174c01280b702ce008c1a4833b058e1ca4397873101821d7c5598ab1155e) (q (ReplayFast.packedGroup 6 0xf9e01883e684631b1c11846fd937611c44ce46d3855e3512289c7310a251b2e018802d09651b26018906e8d2f164c34b45218a42147a31fc4bb1fa613822f5c6bf0bd5136e2868119199a136a28fc51f0d920d42042c01b041a0212103c2070c7d1b164d3877d12f515ae1b0835f1439035614b80d50ad517ee30683290bf51ad626985a90b3d1ac64bd877f13491aae355877f0eee1df459046ad8efa2c5a355c6ab0ede1dcc57c46ab95f61de457e443b8ace04cc21d46a58aca3bfa34fc3870702290234ec4df09b604dc6f8454b8e761c0c2a5444f8266159c227469b8062222a34ac17710611446288809700351a3634688fb11ba03544ad4693934a11c44c94691976e1ed41fe4077826e04b41068f1280d7153c381806b00ed1a3e4d2865912851a1e62d90290469191e17d896a8c6b18d416441198a1a046231acd2f185d177e32386350b3d1446288801a88cf122423185df08cd19ee38f82bd0e4919de21a85ac8ce30e1c1c8907480d71be4385806a88770e8c21d45b5892a137a2ccc3610e79152e24786d70b5a0f7484645119f762f72035c06b06990d2e09b834a841b024c10644ab95b22b5c5b18aa0881b0cfc1b88fba827b159c1d18ed9033604f45fd4111915e2d8c56d403980721034055c1a511f100e601c81110156056c7f54111815621f4088440d8072244a1a7c1ab12f50d2e096801a815700e408880ab069e10341848773037e0d2a206c5b10b320d2c3b788e5035224721a7c0ab0222343c0df818f0ce50c2648d81a911c50ade48381a9119d02ae01c80ab12260a3e0d488da848b23640d48910815704442f380ab02220d1c04e81bf1a1e063c12289b1128a19c44d7424582220c9c1418111007213cc4c582450126018a141c12d01ca05b2122c309081a03942878063040e0d3a118cfbb06a1063e3cc8d12822300e44bd80fd8356244a055c0f30156379c049801b026e044201cc1750ace3dac2558377013a063c1d182051db2066c05985b51f16026407e8185081a00e4288823d048a0d44141888f0f95063e25583770a9614041cc828f0ed60f0c0c782b7046219ce32f89bd0ef226ea32fc76f0ee626e2147c28f037e26a2147c501134e197c2b38399013a059c147867306361d0c139894313260e444d286590b6d19ce27a89450ce326544ad89ad06c22e54182466d92ce03644ab465f969e236a15bc5670732066c09e837102ea03f47dd8c1b1e420c2428882b68a97152c329c97b0c8b06cc46d463f81260214287840c81b30bf406c454b8a9612aa31cc63907831df41e04639930e1dbc571415785d23d8c09984e102ae2aa402c850d003601ec206454b85d23d8c09985670652317c02680e500da006c03d840d0a1a137446b84de89fb23e426ac1af11b512ae7f78f8f00da217422684ab036213cc47d44ab89e625f2226c1330ace34441e4c8d7204d0c2e0d8897a804f009c185408d8a9e02320e4c799039107663c1866903b23bfc28584f10dfa1bdc2268f6d0791116e18e845a889b116c819423b86f21132106c099003506362a780f30dbe0c8426a823b0319023631f83a506f605cc3978c270f0202343a88dab0daa1b6c27e8baf041a12ac15c82a301460632046c37b0f021d442a5808d0daa18e231fc781063a01dc5938639975e1bf481940ed892603b2319c6c51fe901ae322806a8c5f2d2c33483a50c1a1e245d587630dee18ba2f7c5ef0e11186e1d1820506ee0ba41da84b917f604846ee8ed8876b04a407283b48c2b0da474045798b2e1f4223ec53f0af211f422c4571810215c4293461386d6226a308c33318350ba61bb82e88bff225c42445919e062d8a217c42f0b2117ee14690008bf3166c2ce85ed8ce62eda2f3c0f101320c22086c543021910ae21580798bda01e22f2c6031efe228a019c373006517765fd8f408b9f0a243fe45cb988a28b47e482a28b730e6c3c68dd68b6f15543bc8de489471e3425141c78a821e5c5a3413b874641e40e340338a8621bc767803302751636310880682770e7c09d807b0b1916d676d81051e2516c62a7867a86eb1e845a340ed81da3cca150c7a5103905363808dd10a2a0a840a684ab0cca19847b683c90b3d0a861508a5c815f0a7434886df06423db43818720806b2e1c34883750dbe143428586370c5602bc22d833d0d9600d43a445af8c1a1c9a1d8c3b10c6e18ac2d6c703168516a633081d8842f04cc10b44e58732159c27285e08b1f018400d4135826a026a0cfc5671f16067a2c1c515092603e4220cbfb1db1026e04a809b003505060c483331ebd03fe2a481411f1603fc220457585f619ba292c07b009a00ac00d45018ace17841cc8f131db61396082819a851f1e8c14787c889c704cc0798110892f141413a8eea81d7125c09e80eb1121134e3328024897f062480c8f17066a0254619812100360ccc026819689730e8c5fd819682cf0db41cc8166895f1e8c19644a3865a08c2250d0471e263b6c08288bc88ef3b447e844758f4a171a239c5410f3e1602232c5830f0a3b4222fcf3500360f7c2594459800e149a229c7970a4903863c780e0821b0ddc3a680931d9e02640864451890a1eb2227caa909ba1c0c167444d9e26028c3e2444187b63de221fc79f0a822d1a11cc53f04710e8629f8f3880bf0e8402f443b97f6067a21bc63f0f06) (ReplayFast.packedGroup 6 0x2db416340999dd2096c6f380990a16405c7764229818a13544bd865f12f60e6418d822911ce0e444e084af0e8609cc47288e30cb20c142db88bf11b222bc04e8227119908a61b4810911f22d7c11489a109d6267a271c22900a10b1e47f890111d616a418242b391fe240411388ea845315346fc84e5031508462918210838b04244eb41678aaa19643118de281df059c45f40cf853603bc0678dee818b031432289591de62c12062c9430c8a03144ac81b1013223e2062c0c512b106e68238129117a19e42b4873102ea153425f81c50106149c24c85970b36167437b82d50bd9031632283ab064206e4582825b1bce3ba447a850b1836379c043825b067a0e9c06289bd126e3c2c4ce86cd144106e6322832103621adc27189a1160a03cc6f38ee9010e142c58d81b91dd2142c58d89a1134e25a4496885f1e060b1a0dccf7313364104495896704060b1c45f8865115e08a40dc82b289c7138c47c46b78362096c47c409981e6379c5bb80990126142c0908f89033118de0d988d08563350415682b11b763cb472a421b86ba0e3c10d446b852e0e24807846a88bf1e2433486b685e3151422f4219872615740b8872b0eae1ebc45f82190f650aa682e85931e2109ae09582f08437080c310872b04560a9c10d844e84571cac6ec82a904d608aa068c33501a1090636b82408b2b1a9c2ca86e885730ae4439429f853e03a469645ad8c5618dc7b685ad0bc10d8e1b18e00889f09dc35c4413889e3d8a116c2d3040609d440d8817101220ec116841303750cbe41688231ff909562ae839102361bbc09182e511860cbc12a4749870e20f2394c29705f6408a390c65904f2396a06fc0df13151c560438de681bf11bc06f46fd8abe11d2368c0d319611ad6781827e8d671dac4c743bf8a860efa352c6270a0a2e7c45a469f8ac6237a189c39d03be0c4c37d87588d070cdc1058bd88cdb1e2c78d43fb8dfe0fea333c5370d69199619287868cbf1e6419645a99e06089a2c5c9030ee623fa280c3691039116e13c89b8863b16a43c186830b16142c18e845b0daa1d24332859e89ef15a41d38c0711790dbe3c4898911310a261b687a3103a25a2084c05109de268207fc36f0eb503663cc8c9c80a303fc3b580d900a2042414486d109ee1dfc3b989ec89ef27ec3bb89ea851303fc0288109037e27cc3b989f6821315b406c80ff00a20a2427b876b02123e3a27bc76b0da21a7a144c0d900a203fc0df82890a0226a43b981af11fd0a2602880ff037e19ca11dc2870d65014607f876b00a21a9411d89f704760a2407f877713c50a2611d80ff00a2251c3b586a50ec627da11dc03901fe1dac02886a505123e3c11d863887e71ddc4bd428981fe1dac02886a501b20a243e481af128e1d9a07fc8db01fe06fc0d9897a81ff06cc07f435786ae0d5449140ff81b201440d780ff0d2625ec2e788f881ff0364028813d035e00e42b680ff090e23e47d2865103a63afc0ad87a881ff0364028813d00220e8c2b3819b07e6173c27b88d501fe25da1f9c56d07e60a2467c414382861c52329c4871d7d036632980d91389194e0d580d913c6014406c815b1de1178624a8a5c89eb247c3b9891a83c30a1c33381e087db249c3bb8936862f41ac4c242b791d2022448240d9836606a4522805102b603620b3c8af10bd03660d781a91401014632981bf00a2059c06c894082cf01444ce40d980a2194c12289f10bc202a47b585670aaa06bc47b873b0a02059c101899b132a1dbc33684af13321c8413b83ec80a3014432982b7139e159c3c2816709ea2512028c7690ca6014406c85e1015227dc01c88e3060a230c40582571199036602889f700a21da43c7855500a21da401c88cd0ec20c22028c65300a21da418b85010ce6194c3b48051062e03642808039137a26ec37e89370e021ca206cc5010cbe0e442aa856702ce3dac28083990072074c4d284710cb22dd466480d904e63b4a18bc3170352295218bc769062e1dcc18443178aaa06a43b4803906121d8448240518ed2194c02889f70ca61da402883170f1f1dcc47143178aaa00e4466876111c501460d781a900a20c5c2f080a9007223fc47589030cb21dcc10182770aaa0fb23b0c47110210c5e27a901d140501460d780511ed623c401c88ff11d6240c48083890cb209dc2db4051835206bc2b68a051412281c238861f0ee615541c883050cb21ccc2db8729117e0d4c3b0827300a222bc76981c3062e3e5c19e8d968f0b06bc47647699fbe194a3b3c9030ede240206cc935124a248c06c892e8ecb06a448947638ede27d23b0c36706c227fa3afc61f0c4628ba3a5c903011224da399c76d207d02167dd808488fb1dac23e46b58ef61cca355c7830d6903561af80d488b71e0422d408d83b20232057c795015d095e13b82568d3f1aac3a545c3870a1a7a01ac7810069134e3c484d2829b1e0c0a645b986d216e2020c5c30081086e395821a84bf0d5c12f47478ef62d4a1eac53d07a90de61bc87c48e8b0e0c1c3894e8e7700e449547338c3e32f21d8c3b11f9d06ee1ab81ba892f0d6c24b472986ca09dc43541099e260dec2a78c9d17ca00e408447219332267432c89408e0326944a1865913511b1e32c8ae08ad7264c313892c886b0a74371859e841f10d4107435986b215ac52d451f8e26137a289c51f0a25))) (q (q (ReplayFast.packedGroup 6 0x3d9400580b3016a065403d84670da6354c0be8cf0823f15b407b8011064e01a409083990026300404c8b6d001e01b41af83990a5e0b442a28175015615b4003848903aa3d9484583bd016602d40ca8570816b3b6428a8def211a034c1ee8183010e0312059c7d90fc63b5445c89d1125a26ec40c89bc802715b407b8011064e01a41cc8b6d015609b4094812117f6082c0cf8ed9010e14540098f2d050a2f84133865703a203dc136810f05a2154c25e8257052e088449b86ef05c9004e07b800f0a5e37bc84680d307ae0a14780835303061f643f18ed5117227444dd892d09da089c4c84011801e03dc2b6827d023e00444e4829304b5004607b83a30022065c05a80b31e6a004a008c0ab01ee09f436e837d0ada0b44034801084fb13940078099036205bc21a8983124e0b8c49e4043897a15b4600819b032e14547f9908d199e0f5c22a81d5008635d42628e3a84b702fc72d81b1086a1b1c49e40f39b1e1314754400f81ee10340078a1504b60e645b68a2913a222fc46188af101603cc76c851504fa37dc36681651bdd09f613e82c10b32284a13ec27d144d03ce05480f2818b333c0628bdc84b7272450d835504b610d2007c0f7081a0b4425e80ab0ada0e8c0078b6d064e01a413684a11e5a0884507426d897203a40b6422189420e8c2b6812904462fec76c826d0a2a3ccc24481d500160a1418c82ad1cf2088471543199aa2088469e426d850a09b2034c0f907be01a4244802b15fd003e07b82d10156139436e837d001e004425c80e900270ca40b64011874605d4094812117f6186418c400f815603dc36e837d0dc20e8c2a281750ada0044009800f07be0bc430c851d0dea1934230806d0911139607b82d1097a125c250c4a1097203a42498dee89430e8c094822317f637bc28a8ed8892f03e41ef84b683730d5412d40f78a5a03dc27e81b90a0a304427284a109462654564894515b60bec24b44a189422c42272c52d01ee13f425081b90a0a304429484a3131226bc4ca8ac915b60d841c082fb125e189c2728d588a5b14140558ab4892f2b6c24b8a748a0b13f433c80ae837303440dc44fd933e26a427e85050a5a139c4d080f71ec63d7c1998bcf0a1a3dac5a786710132155455486eb0eaa22fc4578b63134d14b607b84fd08323d8c0574523862a4052282c5b3015d13f607b854d01a202bc7b18f5f1f920ccc0c584f7809a026a1dac0bf13920a4c3d487011cb5034680c80d10252177409040d1874612e40cd80e5076a145406840ef81de2742169c2d3150113be3c6864289cb09ec4d640f7933e03dc47c44af969e2682206c0ab142d096e17d874884af02ac4ac40f78362139c4d08b4f12f503ce5128257141d03ae46e81a9122902ae20680ab01d6042446d40eb9f1e2d7c152818d1fd615b407589a1115206cc07940ab81ee02ac12d8de71dd2142c15280990746405c76c42c783a63afa07bc40d054a3d5404c84af0dca03dc16344af881a0a947aa809907463d7c4d084e712fa06c447d4435920606c44c3440d881a02ac1b4843509c611064d084ef11b510d627e840d86d20a940558ebd01310f064d489d112d102ae0558912871f19244d340ab869e06a405588da80a30144057c4e7134102ae15280ab015e01b4276898a8157056c05543738f123bfa160c52d0a5e284a147c6d9051d091e160824686333b641058fd6858f0e8c62588ab08810a6614c8372851f1b8c1478baf014d0a562f78724851f1b8c36c870b175e2eda136c26d1e55067e1058bdc81d70e8c0758be917f63d040cf418d815e0264277811516be03ce27388dc81bf165c2c98708818b185c32640af934202bc4a18099051e0a5416381a5071e05c421c805106320da401c81bf018a3bcc1a380f31bce19cc04380df137626e4499872d0319037e33980390872074c2ab805108e20f041178937125e0c1445f87e900da037a1e0c93516ea26f2062c58b11fe23ac0628902831b080c0c642c7807206fc27a891b08e241b44828811123d063628283650c4e063214ac4391d920142147c0af12860a541478ec9034a0f0447b8ef3058d0f0612d80aa858f26644cd88f70e761c54117428f851e0a5604c8912845f080c13b85ff044d02be05789a0831b22b445a882f10120a54611822e815f0b1c0c6894301320144057829d12f60f044bd840d035601440578f550072379c48e8905010e1a92206cad50356292a163c099058d0a7614e87890dfe134c0128661086a167c304871e86e71ab457042998ef21dfc571418d831a026452781ab15b9063604c818d15c206ac528418d928602644bd82c70356063414c82790ada00e414984870ca2074c723418d84f206340d88a00853311c4525418d80a20c8436f8299017e15b40c68293090e1a4c3808e48858f3fac12d8f5485331e043204231927a1ddc4a740998132250a114c9d11275059e0ba82e906ee0ed458d83711e2a1034118818506a22edc3e5859705aa1a9a04fc73102ea20fc10485ca8133256404c8167013e0b1a0b3c1670b7202620b3c0990ad20e9c0ba88bd208e0dc427b8fc902ce052c14c83731f1d059e02886551f1d031613b8166813303141148099058e26a430983991c061dac2578649134a0c1445f88af125a20644d3439189ce267a163c0c512f502664bd80991452184c04c84af0732) (ReplayFast.packedGroup 6 0xd60ea80cb006a1b120eac1e103aa032c668876b065a13d20f0c0cb19a2078436181d5034a162a0f0ccd10ce607562dc80cb807a2562053c607038100f601e80a713521dcc4d240a7807a1dac1058cd1014e006431c40a7841607547d386810ed618f420c81e104160754340803d19a20fb47d386051e263b6c3b5844300fa36ac31587510db618f420c837b0e5e05cc11882111ece032c053897a84231dac0e083a91ee9006600c8442841700f466881e387e610d20edc5530aaa27e20ecc5eb01be1c920eac03d19a218e200cc01906f1070618a86fb0e49032e4ba877712c500f60e0803d0ed6032c3bf81ab0362246c6f088fe8197032c4bd41c1819600f414c4131961a333a065c0cb0ef219944d340cb807a269201fc785119d00f6668897b007a032c3b58131134200fc6f081b103c5032e01e81d9063a05344a181ab0196242c7aa80a79e7e1b340eb403d807a0dbc7f5803d8ada1dac01e81db05aa3f6c46280a71112411c45e86eb0cae17ec08780a903aa25ea01ec4f10cd2070411d82870dee18b401e806d0905076e1a781da83cb0ea415c413189a609bc19e8333026216b431886aa83c7139c51141db948a1df452941d785f60d547898edb010e034c11641d58efa0ebc1dc8a9714f20cbc56640b5816a3c5a0e8ca371472199c51941978ce22a441c48abc804b1bfc34e8024832b187c17d8d58831b1dd439041838a6610120bbc36d09c505062cb831282631be42f0412f854a0632084c151021103a628584da81671db46b5400f801e069407480b3068e23e2090c349001503a6074899e81f3021c1178906801f003c48940e980da03a207bc91d034a2402074c4f31315033607a848f016a1f3a065c92703562412062c4570965015e1998056816725ec00780fc811f04ac14f4081931a1f7c1b1403d8c1a117a01bc10b02ee032a009c31503ca0e74135801a80230ac4717400f801e03dc0098011064e0332008c00f00260044324856d090e1a4c328878d058d004e00783a70ad203dc01b808f002500de00780f7007a03d483d8f17006e020201ec0f7001e085c4d0806d0079020625b80811f6e2eda01ec4ed10b90046007801101ee15b40ba87310ad20e9c1b89047025200f4248851d064e02cc3c684ef075a1aec60d8cce802303dc0078569074e031410b8010818b3c5c0688c1a81670b543c48329075902067db85c08023003c07b80ab01660df4040801101f2048406283fd1f9203a2090c0f7001e02cc0408011131203e623681d507ae10ac31d870d06062e6a008c0810166003c462878901ee003c0088bb708da0e9c0ea82a918022efa008cbb7074e15a40eb8fb700220752074c3a70e6205d40ed82630a0d033616a87890759031600783a70e6205d405580cc810303140078081015602cc1be9047074e1cc40ba80cd819a302a062c00f010202cc2b4837301560df400783a70ad21cc407b856d208e05d40978129019a00f437a83510a3a082c79a812107be12dc795802b199d0206059800f134203dc055856d118a03143c48bb706fa0e9c398817505520a4c4e486a701d203e41fe80811f923c3c1518ff3062a0bcc66781e30862090207cc1311f1903a61a8821110aa333a062c00f176e03dc7db849720f502ce007857701ed020634884891c7639342648d74807b1514293843305e1003e00784af010203dc00789a1028200f429580ab06b2159c09990270dd626a42aa8f5f06fe269c3aa88bf115e15ac39f403d81ee003c4d0848f0266159c04080ab0ada151c1d886dd043a121c34984b101f203a401e843b0016026414989c91c9e392c28f82af1c55020607b800f134215140ba85670266123c26e90270a961cd421884cc801f26a407b800f03120cd4619833301ea3c5c1a380ab0102248c4938523018a03bc492408193520204059800e823f0a5c17d8836818b14940cb40b381ee36940c4833301ea3c5c1a380ab0a4602cc062806d016a14544b4819b01df0a5c17d825c818b25e418b886312c502d607a854914c212cc37090608167255c4af80ef12a1020607b84bf001d01a60d88952801f003c7648012801f01a407b83470ada36943d4800f134a03dc6d281d30ca215b44c984710ca501a600786930ada121c009839916da194405281d30d4233ba021c74b1339004e18588f8801f03dc25f800f1ece004c58d8517061a04c407b856d00d209b47f98ccf0c3a01b40ea89a9134a24b42a98b7509da24fa007c00f12d1004e00788f90362258c1cf813101ee15b418a806904da272414983b50dba010a008c3d70a8a2e042c184b0801f01b404080110732004c60080990ada03dc193806916da003c29782d10a8a02ac24481d5016602d46fb816d1fe6415205ac32700d23cb4244800b000e1b841af839916da12f40ba8129024221b430c80c5010e02d40c18d07055a1c2c73d84c31cd503162a28175018a118c0ca84a6816b0d7c043807d03060d4415683bd1cf90206007801301320d7c0088399180215b407b832700d22db429782d102ea02ac05a8df7033605b47e48ff30a2a1464069804d05e2333c84680810af23f6406183d7054607541a8800b211602cc1de8183008613b410f8928816b004c04c8011073230042b680f7064e01a45b6800f0242047c780833b00da0d7c297854502ea02ac2b6848903aa)) (q (ReplayFast.packedGroup 6 0x9c3d084810b0a11fc2e38515016a2454274890e804f00440284019802200641d580270e6e0a9401c80f500a206744518f37013e021c5878293014e28ec51b8a2b03721884518805f03a2194401582b104bd029e07a88a3010e067404f8f3706c2247c48d89050ab2163201cc011007228d204fc77b0ee2295a01cc02700320044028819d123e245404f80391235014600789188023014401e80110f4212042e385850a2a11fc05a4011804e006401e819d00221dec3b889ba802301440138019007a3cdc1d58293139203d4451819d0e6e12f4008805f135206e44b4405f81ea017c4514011854a19440e980a3183e3d6468c81911aee053c18a802b0021017e18a805e80a30064013808f013e01444a1409f8ee226a2028c051011e267c04f848109d2262a04fc02716c622b476a8019070a156c1d58075139219bc4d2817116e2086c49b407580c22772028c00f011e00641c2855b02e2009c1b0872b135625244db848d0a661dc45b188ad116a22e476a850910121f046ff8b3913a2196c32e86ed12de0144498820304ea06ec41782a705b20f1c11580750c4a10ba028c55b0e5614cc0b8848d16c622b4284842d1daa2ce43f282e900c2014404280a9098e064a028c37701ca04ac0288184811f003c0ce89a2806b018404d4019804e1cdc15284bd006a00644bd836d068e381c3d38869036a3f4419386af03b1006601a8fdf0031017e047813502d901461bb8ecf0a1a018465d820c806b00d40138051121a241c48d83471c0e245448f855904fe1db42c84051806a009c028894b127a0db41a38e07128a253c3b68b630f4a22b44348ed5045101462ad8171006a009c1b0897b06da21c47038087036a1e947e8827310d211b402889a90e0224b410182dd12e21db42c640519c0e02744d489930166269201ccb630ab21ad201ac00f004e0d844c08949123226cc1a3855b0e0a26ac4db86cf0a6609fc3b68c9e804f003c0288035004e0eac152894900722532028c9a700a200d401383ab054a00e60ce879b1e263b6c6d58233007101460078b15001e00d4013891902e201444db872d1e7e3cbc3ca8fa70d021b6c3158931014e25bc08d86ef05f611aa028c00f086e1e0c49887510d9a05340eb896e806b269c4a18027007a0dec43783ab006a1e5c6d582370b8e02dc0c689a4806b3b6c1bd886f0e5e0eac0b980350f2e1d446d5819d03c900d61bd805f1351009e4bd80271b92269a013c97b00a2009c04f89a6804f003c4bd8051006a26d42a68df901ca3c8c1a3874f097a1e6439781730ea236ac01386c10931014601a897b007a01441b6891d137225340b887a510d225cc1718d0d126900f600789a280731e6c6d5862b0ea216f41bd872f02e63e9c36a860503821f2c8344035806a00e43828b19007a027e3cf84768073003c01c8035130e119400c4035806a02ac01a8dc9013d02ae3828b18813f1c1401e80518f3e00fe0368d02807b003c4db403995ea067457e403595ca067400ccadf001f003c0d988db001e06c401f400f8032135401c8035001e343c4bd4039806a003c04f803901fa02aa01cc0350032003c01c89a100a2139c2a983670a5e05ec01e856d086a24f44c1897d060a1ccc27688bf12f221743ed88af07ae14ec260861d0d9a04c43688b80815700640d2891280a3006402881af11ca05ec7c78fe70229027e43e897a80a300644bd838f02f603dc01a800f051620e200cc8f90032056c4bd401992f6006401f8fdf00a2045c22040518612014408481a9013a3c8c07c890480a30c240978737007a233c0288039013a076c122809f0e660d84468409994d22bac4138a8e807f23e401a800f0072268479b8390803306ac01f8019144e06ac01f8019006a026483b879d02122324686800e813306ac01f88f30033006405580af0b9e02bc08b89a1006a02640a5816711c902be01a891d035223940078347007202bc4d740ab95c6006601a801912f500fe0d588f9134e25ec0e4818f061203ac4d0803901fe056c01a80ab1db6034c78980870aaa00fc48489071196242c482830505fa0a5c1ae8807117e187440b824b069900fe01a80ab0aaa05c40d4803f11a2233c469835d04d103ae0c784e7203a03aa00cc5b10f3a003c00c41ab807a26f44818987031e239c0d481c9123d063e01a818f001d05de80e89a682cf0cac144414b806a343c0074117969e05da07ec0350c26003a04fc109007a239a034c377041a3bf201ec09f0e6200f405580fd02ea15a41d38099208e22f44158c2b10ee2fec01c814b06420a3c0e6403d813e00f401a8069022e059c0078637013e00f44a94167813e026404e861b0389045e04f803d022d01a603488ee822f254c0d58908813f027c5828116813f045c07e809f0c8903f607e8117807a25ea065c33717b9027e1d38569054a1cc401a800f0c36059a039c9ad04f624ba01ec1d5007a1e344bf403f806a003c466403d8cca075404c856901960544097803d07361e340df84a31a6a01cc57b89a1007e1bac0d788f10712045c0f5881f115e0acc1b5809e83ab1d94065409f8ad2027a065c821006a003c46d4051806a003c47288cd061208bc0438f2320760144075403d8f22401a01ac1e1019600d40ea803d18ca078a065c035019507860ea86b08197075431c403d83aa00f44a9877712c1) (ReplayFast.packedGroup 6 0x3ec37384b480af0d9c1b088ee80a301ec05040418abe0e8201cc33301b900d602c81808053014400889a1007a157c2a185810ed60efc0ce801306ae2564014801700720e8434385c3016a25a403182fb052e246c4d6866f030614cc13989c90432034c32b88a300ae3b3a014c03d0a8600444d08fe9033a0efc009804112b201442af85810ed600d4242802900be170c4d2806384f6267c2ba896880bf107c62d4051934e010600780111342153c0bf89a2807300444d08f631ebe16cc7e4833309ee21ba00bc0f5185e123c0c48f171e7a0cd404a801702d23b1c178870f00a6138201ac01113423d8c0558f5e8053004c00889a102e630bc0c48f1705920f6c19d844b008100662a6809b0036032c0c540178a9203d42478f170d9618d4141816d026e026a00ac4570c05004e00889a100260c9c141887d0bce2d3c030801b017a081a009c01113420274009855f0a863fa44ee8581002a005c3d0805e802700444d080190c360ddc0c480130dd61bfc035800f12ba26044da89b7123226ac3b885911671004e194801113420064014803505d2004c1bb8189050600e4049818501a6003c4ae898112de0bec02840398696006c03184e107ee2a9a01ac0771db63c4c27080e500a60832014c01113420064009861b040a0ba41bb808d0aca0e943ae85210d3a137c071834b006a081a009c2e906ee1c1c09c80130232024c0c540198022268400c809d00d61c1c0348039005240447af833f1ec63f241bb804d041a0a34121406985d202f4103832900222684141858e80bf018c2424019802226840ab80bd0022268417482070696138408c8f5706ee3b3c029801880a3003c4ae8981136a26dc4b789ab0ee2060a01ac20506ee00444d08173074a18bc3ae8fa11f7a3d0c335884f04ca01a480182350c9615342894029801e25744a4898100a226d200cc0f101ca0212008c00f00223bd44d1401192b200f40088ea1007a067400884bd00321e840598029050e0ca430680271f861afc14a4029803202cc01e87a100220c5414381df0c1a3f0c0134019807a06742a1803500322d1c2e385850a2a017c04e8ed1014600a4070809f0ee203aa04fc09f015d028e2a180f5018a3c5a014cae515c62ae401480a280bf00f400c803e80531db45704019806a00f40ce854300221dac3cb805f01a2027405380f51e2e03dc366871902da043c07c8019023e25a200cc03d033a00d43b587970022017c068809d014e06241a98f170a8603d407b86cd0e3205b4027809b09260cec0b984b308ba154407c80291f7a12f422b800301da043c38b870b15c62ae414b86ef13a2006441b88c10a060ab44c587bd0996103c6ab40f995ca170c4de8acf05f626ec3a3893681ef37bc25b851508ae15fa053c03d00be02743cb876b006a067407080a701d700440688969052e0bec8118912814f00f40ce80350ed61e5c02f809d01c22b8c55c80a393a2044445f405f865200f43cb876b006a12f4059806d08a203dc075805f015e028c06980a68147028c45140a7814e0bec0dc818300e5029e4b584e912c9017e02f80a7115a3b544e88ab709d22aea07bc0f51e2e028e7ac80a281d700f40598797006a0674070c0e1130d028e451816d0146053a070c0b5137902e62b1813a816b25d44dd89b1126e0bec1c086cf0e8d02ce03a803c814f029c25540af92e61ca448e40a796c63fec575405f95a613a45764035807a017c0088cc5097a00d204fc7751371017e01e803f007a027c02f806d014d027e01e8011097a02bc6628035806a228c4378335013d02be01e806d0bca02643cb876b062a00441ce8cc50a8612f40ef806113ba194434180b503e602bc5e780b904c20cd410782ef0282079c38587110b9102be2ac82710cae02bc1c38757117e22bc1aa81d30166269a057c0af15c60d8452287af0a6614dc56b40b58a861a0c43d8bcf1f7a0cd404f88a281672d8c39f8537132902be05780b316c622b476a8dff148e1d7c52140af95f229ac3118ad8814f121405a85152011027e41a8b2e806b0c4401a4099807a06744d44027865216ba008c03d1dea00444ac401990c61cf2008c011007a33140a38543004e00645a3819d06ea00e43b589c9014e03d45478a9b03722a0a00cc027007a150c0088147198a00643678b47033a1dac5b188ad11663b543f580a701a60b4c53e89d11521009e01e85430022051c66284bd004e027c04c80af168e0dd43b589c9014e03d458981b9159102ce53d86210c3e29c2057c099013e12f40088019007a009c2a18147198a2d1c1ba876b13922d8c81688ad15963b546518ace8133027c25e8011003200f40138543028e2d1c1ba876b0f5a11b405780a701ea2bbc2ac8098815f00f42a1801106ea027c25e8019004e051c2b18a6709d202bc1d08ad0815f02fc4e482930e6e194456a86270e02394a055c333179d029e2a1856311461844767409f802200e401e402781c2009a028c00f07060d844d9899712de1dec13c8537032900e63d6854306ea27743a680930072005c0314039813a1212013d04702520e9c45e87310a86158c0b98c1b17923c5c04185271bb617e424c4019801e004400c894d038e252200cc011007a150c1ba8019007a150c0088cc5038e2d1c0ce897308b61dac0dc89bc8033004401e8147038e2612008c0110032)))) (q (q (q (ReplayFast.packedGroup 6 0xccc19f802b0a4a3eaa015cf5f06860cfc7b181330ac6013462f801b020a01b40418ef70232113401b400f8a6a1f7416d400380a6000c0158427083636e46da85d100f20324168800f0092357c0f782e71b3a3704025817310a63d143f0806905f2126c35e86c91b7d0126007806b00a600ac20d8db5084e36e42e8800300de002c024815510a61fe46958f45110e0aec0348dbf093616941f3817f0b7e1a246dd400f8872052c06482d100f2014c015841b1b6a109c6dc85d1000601bc00581ef05ce36746e0804b02e6003c42988570ff21f8433188870de20774446874f0492135a064c06b019201ac0a8802b0062014c20d82eb17a6043c0a5804f044605140818fe30ace3e2c2a483d9095a19dc09d414b82b201aa087c079057a36fc029802b083636d42138db90ba2000c0f78d9d0096054c0b9407980d6058c6d8406b80a600ac20d8db5084e36e42e8800300d6219c7ca8170805701e40158cbe820b01ec7de813d017500ae015800300de014c01e89a100823fa4805854300a204146f98f6311b62c7c0644105807a3f44042c14b122501e66d9800300de002c029843d007a26842c2804500823fa48058543132a3f4447b849d07f225e46df81ad0e162aa446d400380de014c0428db10006106c6da84c31b821c4c01ac5850079000e03780851b6207bc6ce84bd0006041403c8db50bae00d46de407980de12f4001800b00a636cc03c8cbf020a36d42108035032a36e2082c0851b6201bc02983e9055501e603c8d5f010a36c403784bd0006041469581fd05be36e203cc053098a36d4210841b198e01bc25e8078810b01bc25e80030016014c0c98db50842106c01a8db91b6636f408780850b9a20346958cbf020a357c2158cc68327014c26184c51b82357c0c9860f1ff1064e029806d03262144695415f874200f2037c0530852107c2128db91b6a36cc0378db1010a34ac0af84c3098a064c6e08ff91abd057e02984291b7210946d9841f1b6a17447c1805300de36c44428f4502c601aa037c15f1a56014c20f8db500de064c029841f1b6a07bc6ce804b085236e42e881730ff2221c2128f831b65064e25e84c50325057e029806d02be236a037c053083e36d403782d1085236e42e881ef1b3a012c4ea81728327088c6af415982b2357a064c15f1a5501be26184c503263702029c03d00a636d40b38db902ae36cc1ff808d02c2002c22382eb17a6032403789a08193157c78f406f80de014c6da81671b72055c6d9808d09863704388870d07a901be0298db502ce36e40ab8db3011a12a447e85e90ae6357a029caa7032e002c1768dbd00a6178c2f88db91b3a022c0378db31abe00c40618dbb0b4619f406485ab1b6101be0458db3006217d4037419d8b262a9a037c05300de40a40b481fe832f03740a78db3059a36e20cac10f1019064e1738d5e801f21840074047808e0b84831418f8342236a08ac29706ba0452053c543014d06361b58868823700c408d418b931e0466286811911ae17a20a6c14d122906260c4816102ae3a620c4ce8f01ba3a9a072c53d050100362af8045001a03920c3ce3702ae38f20c2c1671c65060673281571ce505fe20185fc80d7100c0354069880601a20b9c40307dd05c620183ea82cf103c4c541618816262a0abc4071315053e20b898a822f17dc4c5410f95e6043a064c5d3022d031e06380c88157187405540cb8ef6032a066c017019900a61d5802880b3151c02c41319516065a074c4d10c6502362dd808c80bb061c01e4025807a19b41fd878b004a1bfc6e7898f114e036408c805d1be23d2c38f82250902165206ec4111315009601e85650dfe1e2c02a824d01ba19ec307814f0afa04c401280e8829f1bfc3c580dd0cf60a7430790990909037637f878b057e0cf4199831f01ba07dc162414d91f6068c4be414b92f6051e0d188f882831be42da413f898a130c6bc41239ae6131c72140fd8a661ce425240d98abe03f2043c871010e150c58189a1028e050408080d9194209cc09f86590fce048c2758255117e26bc128886510920a2c497413f8f4a04fa0a0c959028e09244d081510281051e3d2836d1b8a051c4d08151127205060a0832a828f02d46504141813e0b440a488db0ed6381c8038325017e1c0407a413fa00e269209dc48f2112149a09cc46f1315008e0118f510ade111c78f4137879a262a09ac7a5007904c6286908e825f2684095c98b09d2267a094c2b71221047e2a0803c82370f8c1e883e0822f407c23c4115840609dc19841118a86228c7678d67009a3fc2087c8611b710426084877b0eea26f2084d09d130900062ed800081fb276c2c0407f893e01fa07cccdb02fa34ea07ac16302b235fa064c2bb01920a6c82540458a1a0112078c33318ad03b62ae873281d7143c6b640e582323fa205cc0670171038e1b682a081c31b9483e40dd863e1c92068ceb30d163aba065c62106ca0e0413d82ff1ab103163d2850081831e9419640b5850a250a057c593027d02ae0e98a490079029e00885810abe2682051c2fd052e1b3c3a0409f828e00f204ac35b1ab1024e2148338811b109c7cf408582c20212000c2d70d7a03043798001114a198c7dc407f882a3c74401400f801e01fa042c00f080101de00784fa80d7003c27f4069801e13e2031c00f036d017e2af88de80b3) (ReplayFast.packedGroup 6 0x3b402a4121893e353206ec0ed006902860458e5e80ff397c736807f1a850226044814f03310226044816101ba3a2a044c1cd1d29020e0458eb080fb059c72f404982ce3a7a007c06d087200240dd84bd02a204dc00781fb03e6002c024821307e21fcc7a28076809323ec21c80a5125e0224024400f837601b409b88fb087200240e4800f014a24bc090808903ee0122007c06d0d0e25ac0dd88fb0392003c092807d0141003e0fa81f70386256c04182fb001e25f2041c08b1ced01f603e81bb0392020c11f8f5f06d605320e6c1571d4906660b3808b1d1105ae04f81791df5042e0b2816b020e00b409e8199079e3f2408541c982fe07240b2811f013e00d40768697008a041c26e806d154d072619481270376317c04240878392058404341c99cc2055c73540e581ca058406e8e3281cb38ec0ab8e34807b071c247816501c900a6014803c821f043c01e411b823600f208cc1190079029e053803c8317062c01e41c7a12200f20e2c5e900790396072803c816302c401e41c19c0a00f2035c06b007900ae015803c8083010401e40e181c200f2006c00d007902b6056803c837f08e401e40d981b200f20ddc3d300790446088803c8373229c01e40e381c600f20dbc453007900ce019803c808b011401e40eb81d600f20dac6b3007902e605c803c8367089401e40f781ee00f20d8c3bf007906be1ba803c821b043401e41ab88fa00f20d4c475007906962e3803c834711cc01e41a1856a00f20cbcb47007900be017803c816f02dc01e4195842a00f20c9c5d90079063e17b803c831b2c0c01e41879dea00f20c2ceb5007905fe7f4803c82f721bc01e4177931e00f20b9cdcf007905c6662803c82c706d401e41599be600f20aac8a30079054e805803c8273120401e41279fa200f208ac4450079041e2af803c820314f401e40ff8ac200f2076c7a10079036e2b1803c81af11fc01e40d58f2e00f2062c78b007903062c0803c815715fc01e40a98af600f2051c5430079027e29f803c810f037472f40818c0200f203acda9007901be7a5908880bf00f403a88db024e043402f405580aa264a02fc97b00bb069c48940578266344202ac139134900fe4e480688077003c4b4803d007e1e94127901d007626940bd8993103a0dac05280ab0ca201544d4876d00de33ea02ac177007f003c4b4803f0076269401e87a500aa015c75a8081031a3cec055805d00be258406d89b080bf05ec05289a702fa1db467d405d80ae0e5401e8e81066a2d6c4d0803b0f4a06341a98eb501021b340da8055134a264c06a8559134e1ccc05a4057807e00ec0bd81070d1a00f402a89a50f4a264c40e80ff06d6029405586511972356c3a5876d010d00fe04f805d007a030401d89a5001e1e944c9897312160d9c0c7803d0f26380c4ba839701da24ea01dc03d001e18a41878968801f3f7c01e87a5001e340c01d803f134a40746e789a100ae017c03688da80bf068448f891d12121db41954057807a237c28a853d0636017c3dc400f801e267a01fc00f007a1a7c4cf400f801e031446d400f807a003c060843f1fbe269c4d2817b01ae264c29c80570c3e028c4ac400f807e236c007805d06360da401d803d0f4a328431483c3072e0a2c055865102f6029405f8701015233da01fc00f063600f43d28629007d035649b83411379003e00780c580da0c9c01e86291a090206193803d036a1e940fd8726801f00ec46d80c50102003c36781a11239003e17e829706be264c0bd816f01aa068440a87eb123e2474459872d071a003c426882f02522694100836b05221efa062c8db007a13ac11289a08153068409440818342242201dc993007a34942dc8081007602a448e89091b5a208448240a9893600944d0803d015213ac46d40a9888a34943d28fd1036a0c9c2778291090a16541fa403b810216e401e84450cae0e6c692816f018a1cac063895b149a2d5c054803b11b606d474084ef05220dac4a289a5022a24ba01dc081007a031c52687a50ac20b442228b5707360dc401d802502a22f0c6618586818f093c01e40c5807a26bc34f891c810300f46928081018a093c4d740c5831e16e40bd80570e5602041c5839b007a15840b78993036a0c9c740862911be0dac4d2895b125e02ac14b8089089e02d2040c5b9007a0e6c4c980810342236c740836b125a36b44ac40818b720e6c01e8d251326257c0d088db036a0c9c740862906d6269449a8081016900a677a8028810f266c4808089126901be044892c80bf017c043836900de031415d905b018e3ec430a803c818b1b24165406f80be00f403782bb0f4a421a037c05f0dca0b2a02fc03d0b123d4429e8e05013e2164314806d017e1c0446d805f00de03d202fc03d00be162204fc0c50079021e01e8e07135200f477a88db06d2027c37e87a5103a021c4b4409f807a2c0c080809f149a1bf409fc4eb1341048e0d3897a819304fc091407980f203240b38e8c829726941fc861f028b240448e81a315c5020e1998cb680f7020c03d846882773ef47a18468808f176c023410f8ed615ec22c4103834e2932079c2470dd1032674e80798116055c756406f82922f0c1cc8563179101ae29f8b4680d3061c045818480a703cc26384c31b09012e659808b19690126673808b19d9004600889a080573d7c7b18f0f1f92)) (q (ReplayFast.packedGroup 6 0x4aa018c91711f100be2428025804a00bc0768192805b044401688fd1a120562012c02b1fbe009446d402f8056236c4898fdf024500ae09c860d065203b406e80d70e4e00ac0188d2e805700ac69980ed002a00bc1db803701063a4a01bc157009100be407897a8057041c07681a50272062c0998169101e0212013c1bb002100964bd8023835a23e2010c9a50076264c30f8900801703b4005401993920a4c0344015802a018a005c48501aa1a5c55380d50ca20154022869b026a0224388871d0e2e07dc0408087031207ec00589a1055e039402983b311fa193c551400f84f2241a003c00107d2041c04f815f0182000c3b5848f0d96071c01780070045002601d88f88007002409a80090ed6000c343800107d206cc00781c509c2368c245871102da034c00c80b30056269400a8047124e055c0104015802a055c7314019801e00041f480091b4605b4016800309c21c4438581c50a3a04643b58007020e00dc04285b31ebe3d8c085833f009a04140f98ef7007d003e0078133010900561f48b3300f9003e096804f02ca06ec0aa809b09090026075803480070ca4004809f020e05fc22380c10ed6001c34a80310b1e000434383cb006202340048d5d07ca15bc76f809f02fe0054223810701821dac003800f0032059c00083e900460714245816d01a6027c08380c10ed616840d980251e0a000c01b80b300562694010892f124e249449a804703050086032802a800701c40008107087205441528187079e0d145ee80bd049226940018e7f1d8637ec6c98cf30baa00847c0821f1c4207b47284003804e372c6fe8d690baa19fc7c0800303da369a013c0270c420512013c1bd0fda19d43eb802119ea335433f81ed19bd008e083834b09a205aa00cc0310045003e004809f020e003609a80c08003041c000809f0342030409a800c80030004036806707c60f840ce803c801b00040368061172200640468329001a003a00cc15302e6123c24284470355003e000806d0d0e0184033810700120f942b7809f0b2605fc0da8015088e001c34a801b0a22067c14981e8801b0ca401281b3001e01840008b91079601b43438067020e3d0c0258119001a062c0b68019036a030c08780d308f60334015848b134a02341f287231e0a235c013805700cb00a44be8ae30d9e188407e4057805602cc4828927126a24bc49b8393008e19ba025c32900c200045c8806d00ce041c0b2811b013e05fc060810f091e03a4011c08d1dbe1c8a00cc107001e02f412480611e86019c194802500022e440368151023200340c5816d036a030c087847b000e123c01b808d07ca0a943918f0511ae008c0f68019134a009e06886850cfe3ab2011c9a5004e045c0118e6f1b123e0470c40279c2e3abc7368ae71b0d008e08b867d1ce2386c7c08d8a8033390471e8e3f0cfa2692007c06100022e440368067020e04cc7af84131ec60034199848f020a008c76f817b02160ca462f400180da01840338107001e000400c8b4f027a04cc7af8f63028204641998105017606bc0bd848500f6009c38188d70bbe015c01f402780323d8c033813d00c202ec03681330232003c0d7848500f618747af8333020a05ec5a78025036606d41a186870c7e11341948c5f000211b439180270d9a07fc13989a50e021a6444a88af134e3e644bd4019803200040218084803b051c48940198002010c0d98107003a068404f832900da1a1c030806701660a0c00c813b015e2a9c0258063814239b2025c02b12f6011e059802905f62492015c1870166248c0148952804f041c3918f57058600da00ec00100860ca40d9806d097a054400e802b036203b4013818b0e4a059426c807f029a264c09b8e931d1635241db81131baa17142f582a503860c1c052882919ca1f4c0be8062805700ac007401d80da019c00e803c80870ca401281b300da018408381a91d9204d40b1828b016a05dc39281ed013e1c0c03282cf1be21364328804303a6388469082531d85010e0528651134a011c09480430cb2074c69181911b29011e025804704a619f466b406580da041c0d18ec9051619440e9807880af041c04f80c103e607e462f80570266042c38584e0808f022c674402b80da121200ec06d020e123c05881650791000643a801d000207ec0b181fd03ee01b4343802b031e011c0b282cb00ca256c323897c80cb1274090404789c20714388850d02ed007600081fb02c618340fe806d003a02e443a8e290056063c0c0849d029a02cc039897c80571c3438b80d8803b00043058607003a07ec0b1860d004a06cc0fe81f700da1a1c08384bd02a221d48098dc7188238a42cf89c90412084c059802b07e20ea43f98f4500ee126c24e849f030203cc6a1400180021c3438b887501b1000600088751d1d0006054812503f6187403281f103fa07dc007806d00c2041c25e871100de043c02388750001011e25e8e5f1c1e399c26786bd008e35f2054c60b0c0e07c40fe81f7001e01b40308067024a02a443a8e5e824b1834007806d01d705dc056c09f090902a600e8107097a02a4388806f0d2a006c0bc810f092a167c10782ed0003375470980011d21003e0078127006a041c055806d008a104c08f80eb039202b40dd80ed00aa052c74b400f806a01b407581c9015a049407581c9015a054c0078992824b) (ReplayFast.packedGroup 5 0x267c4d38969125a14cc065402b80460052013c1b30035008600d88db003f04cc000401b801a04ba00cc09f00e90056001897a801b002c0af40078056001a004c00907260e144c34009921a0e1c48f40038006002c09a81bf001604d40d28008800700940018485024d000e001800b802a009400d80db01fe0034380815b001500360838015001a036c00f801b0292009400c832501e9007e00a801b01b6038c0054019802a036c0068031002a02dc1cb80ff1e0e146c28c818d06da04d40718dd7078a1f2c12c4015820e005400880db0109005646d897b01b60172006c01b11b5002e01888da8007027c006400180da00ac0018485000e000400880208007006c01380850003036c0ae801b0056000c14989c90002001c4d0815f02b201340cd8343208e05c400f8d331e1e3f2405d80c902d61c443898d3701be376c00281ce800700ac000800701b6057c04f8159009a066c19f833302ba006c69980bb012e000c01c823d03ea07dc05580c3002a169c034400381b6057401581f903da07ec000800702be027c0cd904702ea007c001861d01562c74699846d0892002c39185f31f0e177a005c01b04e605c4098876b0dd600ac4d287010d32224c76a8753135100060ac80db03360ccc00080a301662f3a001c01b00560062000c15900a201b400f802b0036036c0ae819b001600044d0800300330a4c0f980f08007007c005832902da056402680db02ba066c0b8801b005600e44e480190976016c06440018056000400140198056006c4e484bd00321c4440980c880330ca400d802b03fe3d44351801905ea1c8a010c01b0109007e00d80a7003e065c042401f806a01b401580ac8037058c00d8011064600ac09a8127003e045433281c10b72031c17681fb013e1c9c0108f310d9201b403c401f826a006c4d08011006e23e200dc02b003604d407581268037010400d8b4f0056001c1918001026a1c9c3648042800300041f481070202123c0b9811d038e05947ff401b82c6024c093400580da03ec080849b030e0a9401581cb08721aa41ef801f007600f40628135064222ac07386e501c205b405581f303862c9407b80cf10da013c00d8071000a02e40424005939200fc7168e511a7e337c6f48005144a1884513403f817e059c71f80f91c8219f4512403d8d52072c7a6805908aa011201dc1011156030200fc1f701cd001600f817d000a10240484037804a26940b789a9097a058c01d8195013e00dc4ac803d0eda269c0c281b712d224b417180b4807b00ec0358913024e11b40ca8273004a0a144d280bf0d1e02f469384230322059c6cc886d1d7100de06085150e36))) (q (q (ReplayFast.packedGroup 3 0x24b2002c023011e017401280050756269408489a7004a0e1c24d8001132626941ad866711721f04003896900620bfc08683bb04f2250a003cf6b027d00160128001132614c41d589a5021226f4003800504f609e449b894f021a069c48f4005804a00044c989a50c3e02540d3891f05fe0c040028974800f0eac1c080090e8a25d40a1813e800b00cc4b04001803226a40128017000e00544d28775001a004401588db02e21134002800112d226840778958802300440164017802a0074003802711b6004600b8010800f006c010800711b50086010802780ba0052010c021002a006c7b5802700560274018c025134a) (ReplayFast.packedGroup 2 0x140d388e8800b009400289a706b626943bd80011326199c45c87c1000e040c0128101075626940d3807516be24240048301083a0eec482805f001d001e002899f000e2d7c011400792b2269c00381ad0132031c4814007804a0c044d280011326199c45c87c10ef60d6c1c3841d077609e40118943021a)) (q (ReplayFast.packedGroup 1 0x400288db001206e4036802e801300944d280011326199c4568ed50ef6001446d800702e20f02003c00511b600740c38013005224b2002c1ad000e) (ReplayFast.packedGroup 0 0x312f6002c000811f01aa0302000c9a7000a236c003801f1342))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26560 : (runProg 6 (evenMask 217) (s26560,get4 s26560 0) p26560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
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
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h68 h72 h80 h84 h103 h108 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u17 := (R (R (R (R Z4017 u8 8) u39 39) u72 72) u103 103)
  have u81 := (R (R (R (R Z4018 u8 8) u39 39) u72 72) u103 103)
  have u33 := (R (R (R (R Z4019 u8 8) u39 39) u72 72) u103 103)
  have u97 := (R (R (R (R Z4020 u8 8) u39 39) u72 72) u103 103)
  have good : Claims4 f s26560 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1042,(R (R Z5065 u39 39) u103 103),Z1042,Z1042⟩,⟨(R (R Z1817 u97 97) u103 103),Z6410,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R (R Z2653 u20 20) u60 60),Z7555,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1228 84),(R (R Z5524 u39 39) u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2073,Z6608,Z2073,Z2073⟩,⟨Z2845,Z7725,Z2845,Z2845⟩⟩,⟨⟨Z504,(R (R Z4766 u8 8) u72 72),Z504,Z504⟩,⟨Z1425,Z5754,Z1425,Z1425⟩,⟨(R (R u44 Z2268 44) u60 60),Z7054,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,(R u124 Z3032 124)⟩,⟨⟨(R u16 Z684 16),(R (R Z4854 u8 8) u72 72),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u29 Z1554 29),Z6178,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7352,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,(R u124 Z3291 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,Z5163,Z1108,Z1108⟩,⟨(R u68 Z1854 68),Z6456,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2749,Z7618,Z2749,Z2749⟩⟩,⟨⟨(R Z295 u72 72),Z3855,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1293 93),Z5599,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2152 44),Z6683,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2869,Z7761,Z2869,Z2869⟩⟩,⟨⟨Z534,(R (R Z4799 u8 8) u72 72),Z534,Z534⟩,⟨(R u124 Z1455 124),Z5871,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2324 109),Z7158,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨(R u16 Z778 16),(R (R (R (R Z4877 u8 8) u39 39) u72 72) u103 103),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1592 93),Z6220,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,Z7491,Z2522,Z2522⟩,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3632,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1144,Z5257,Z1144,Z1144⟩,⟨Z1943,Z6498,Z1943,Z1943⟩,⟨Z2776,Z7656,Z2776,Z2776⟩⟩,⟨⟨(R Z352 u103 103),Z3883,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1352,Z5665,Z1352,Z1352⟩,⟨(R u44 Z2196 44),Z6948,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u113 Z2927 113),Z7816,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z556,(R (R Z4817 u8 8) u72 72),Z556,Z556⟩,⟨(R u93 Z1491 93),Z6070,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2358 109),Z7233,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3183⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z4913 u39 39) u103 103),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1654,Z6276,Z1654,Z1654⟩,⟨(R u113 Z2555 113),Z7510,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3694,(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1184,Z5441,Z1184,Z1184⟩,⟨Z1971,Z6548,Z1971,Z1971⟩,⟨Z2815,Z7689,Z2815,Z2815⟩⟩,⟨⟨Z483,(R (R Z4746 u8 8) u72 72),Z483,Z483⟩,⟨Z1380,(R (R Z5728 u39 39) u103 103),Z1380,Z1380⟩,⟨(R Z2239 u108 108),Z6981,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u44 Z581 44),(R (R Z4837 u8 8) u72 72),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1507 29),Z6120,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2411 109),Z7309,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3258⟩,⟨⟨(R u84 Z969 84),Z5002,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1760 u97 97),Z6369,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2603 113),Z7531,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3531,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1077 93),Z5072,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1821,Z6420,Z1821,Z1821⟩,⟨(R u124 Z2665 124),Z7560,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z267,Z3800,Z267,Z267⟩,⟨Z1236,Z5528,Z1236,Z1236⟩,⟨(R (R Z2081 u72 72) u103 103),Z6624,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2852,Z7733,Z2852,Z2852⟩⟩,⟨⟨Z509,(R (R Z4771 u8 8) u72 72),Z509,Z509⟩,⟨(R u84 Z1441 84),Z5772,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2312 45),Z7085,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3051⟩,⟨⟨(R Z720 u80 80),(R (R Z4859 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1564 29),Z6188,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),Z7365,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u124 Z3295 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3583,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1116,(R (R Z5171 u39 39) u103 103),Z1116,Z1116⟩,⟨(R u68 Z1863 68),Z6464,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2757,Z7634,Z2757,Z2757⟩⟩,⟨⟨Z300,Z3866,Z300,Z300⟩,⟨Z1311,Z5606,Z1311,Z1311⟩,⟨Z2171,Z6696,Z2171,Z2171⟩,⟨Z2876,Z7774,Z2876,Z2876⟩⟩,⟨⟨Z539,(R (R Z4803 u8 8) u72 72),Z539,Z539⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6036,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2330 45),Z7202,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3105⟩,⟨⟨(R u16 Z784 16),(R (R (R (R Z4882 u8 8) u39 39) u72 72) u103 103),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1604,Z6240,Z1604,Z1604⟩,⟨(R u49 Z2526 49),Z7496,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3314⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1148,(R (R Z5269 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1953,Z6512,Z1953,Z1953⟩,⟨Z2780,Z7663,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4733 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,(R (R Z5680 u39 39) u103 103),Z1356,Z1356⟩,⟨Z2209,Z6953,Z2209,Z2209⟩,⟨(R u113 Z2939 113),Z7846,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z561,(R (R Z4821 u8 8) u72 72),Z561,Z561⟩,⟨(R u93 Z1495 93),Z6084,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2362 109),Z7248,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3207⟩,⟨⟨(R u84 Z923 84),Z4957,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1658 u80 80),Z6286,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2574,Z7514,Z2574,Z2574⟩,Z3382⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3726,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1196,Z5457,Z1196,Z1196⟩,⟨Z1975,Z6560,Z1975,Z1975⟩,⟨Z2822,Z7696,Z2822,Z2822⟩⟩,⟨⟨Z489,(R (R Z4751 u8 8) u72 72),Z489,Z489⟩,⟨Z1402,Z5733,Z1402,Z1402⟩,⟨(R u44 Z2244 44),Z6997,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z2997⟩,⟨⟨(R u68 Z599 68),(R (R (R (R Z4841 u8 8) u39 39) u72 72) u103 103),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u93 Z1527 93),Z6132,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2424 109),Z7314,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3263⟩,⟨⟨(R Z988 u81 81),Z5007,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1765,Z6378,Z1765,Z1765⟩,⟨(R u113 Z2613 113),Z7536,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1091 u81 81),Z5097,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u44 Z1829 44),Z6434,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2682 49),Z7587,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z272,Z3823,Z272,Z272⟩,⟨(R u84 Z1245 84),Z5541,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u109 Z2115 109),Z6660,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2857,Z7739,Z2857,Z2857⟩⟩,⟨⟨Z513,(R (R Z4775 u8 8) u72 72),Z513,Z513⟩,⟨(R u84 Z1447 84),(R (R Z5821 u39 39) u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2316 109),Z7092,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u16 Z729 16),(R (R Z4866 u8 8) u72 72),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1568 29),Z6198,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7376,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3299⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3591,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1124,Z5223,Z1124,Z1124⟩,⟨(R u109 Z1905 109),Z6476,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2768,Z7642,Z2768,Z2768⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3875,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1323,Z5615,Z1323,Z1323⟩,⟨(R Z2183 u108 108),Z6887,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2886,Z7786,Z2886,Z2886⟩⟩,⟨⟨Z544,(R (R Z4808 u8 8) u72 72),Z544,Z544⟩,⟨(R u29 Z1483 29),Z6052,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2334 45),Z7206,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u16 Z793 16),(R (R Z4888 u8 8) u72 72),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1617,Z6248,Z1617,Z1617⟩,⟨(R u49 Z2530 49),Z7501,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3645,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1160,(R (R Z5288 u39 39) u103 103),Z1160,Z1160⟩,⟨Z1960,Z6524,Z1960,Z1960⟩,⟨Z2784,Z7673,Z2784,Z2784⟩⟩,⟨⟨Z455,(R (R Z4738 u8 8) u72 72),Z455,Z455⟩,⟨Z1360,(R (R Z5709 u39 39) u103 103),Z1360,Z1360⟩,⟨Z2231,Z6957,Z2231,Z2231⟩,(R Z2967 u60 60)⟩,⟨⟨Z565,(R (R Z4826 u8 8) u72 72),Z565,Z565⟩,⟨(R u93 Z1499 93),Z6096,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2382,Z7267,Z2382,Z2382⟩,Z3216⟩,⟨⟨Z936,Z4975,Z936,Z936⟩,⟨(R Z1735 u33 33),Z6352,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2578 49),Z7520,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3422⟩⟩,⟨⟨⟨Z194,Z3733,Z194,Z194⟩,⟨Z1200,Z5474,Z1200,Z1200⟩,⟨Z2044,Z6578,Z2044,Z2044⟩,⟨Z2835,Z7701,Z2835,Z2835⟩⟩,⟨⟨Z496,(R (R Z4756 u8 8) u72 72),Z496,Z496⟩,⟨Z1409,Z5738,Z1409,Z1409⟩,⟨(R u44 Z2251 44),Z7013,(R u44 Z2251 44),(R u44 Z2251 44)⟩,(R Z3022 u60 60)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4845 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),Z6146,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u44 Z2446 44),Z7331,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3268⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),(R (R Z5021 u39 39) u103 103),(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6386,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2617 113),Z7541,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3566,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1099,Z5138,Z1099,Z1099⟩,⟨Z1845,Z6448,Z1845,Z1845⟩,⟨(R u113 Z2720 113),Z7600,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z290,Z3843,Z290,Z290⟩,⟨(R u93 Z1281 93),Z5568,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2133 u97 97),Z6676,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2864,Z7745,Z2864,Z2864⟩⟩,⟨⟨Z528,(R (R Z4779 u8 8) u72 72),Z528,Z528⟩,⟨Z1451,(R (R Z5837 u39 39) u103 103),Z1451,Z1451⟩,⟨(R u109 Z2320 109),Z7113,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 Z3091 124)⟩,⟨⟨(R Z772 u80 80),(R (R Z4872 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1582 93),Z6212,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),Z7394,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u124 Z3303 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1138,Z5233,Z1138,Z1138⟩,⟨Z1924,Z6486,Z1924,Z1924⟩,⟨Z2772,Z7651,Z2772,Z2772⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3879,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1343,(R (R Z5655 u39 39) u103 103),Z1343,Z1343⟩,⟨Z2187,Z6912,Z2187,Z2187⟩,⟨Z2892,Z7793,Z2892,Z2892⟩⟩,⟨⟨Z548,(R (R Z4813 u8 8) u72 72),Z548,Z548⟩,⟨(R u93 Z1487 93),Z6062,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2338 45),Z7214,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3179⟩,⟨⟨Z883,(R (R Z4899 u8 8) u72 72),Z883,Z883⟩,⟨(R u16 Z1626 16),Z6260,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2550 113),Z7506,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3668,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1178,Z5422,Z1178,Z1178⟩,⟨Z1966,Z6536,Z1966,Z1966⟩,⟨Z2796,Z7681,Z2796,Z2796⟩⟩,⟨⟨Z475,(R (R Z4742 u8 8) u72 72),Z475,Z475⟩,⟨Z1370,Z5723,Z1370,Z1370⟩,⟨Z2235,Z6970,Z2235,Z2235⟩,(R u124 Z2976 124)⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R (R (R (R Z4830 u8 8) u39 39) u72 72) u103 103),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u29 Z1503 29),Z6108,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2394 45),Z7285,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3237⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z4984,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1752,Z6362,Z1752,Z1752⟩,⟨(R u49 Z2589 49),Z7525,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3767,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1210,(R (R Z5486 u39 39) u103 103),Z1210,Z1210⟩,⟨(R (R Z2054 u8 8) u39 39),Z6592,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R Z2839 u103 103),Z7707,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z500,(R (R (R (R Z4760 u8 8) u39 39) u72 72) u103 103),Z500,Z500⟩,⟨Z1413,Z5748,Z1413,Z1413⟩,⟨(R (R u44 Z2263 44) u60 60),Z7029,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,(R u124 Z3028 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4850 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),Z6156,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2469,Z7341,Z2469,Z2469⟩,Z3278⟩,⟨⟨(R u84 (R u68 Z1032 68) 84),Z5046,(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6400,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R Z2649 u60 60),Z7545,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u29 Z1044 29),Z5066,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1818,Z6412,Z1818,Z1818⟩,⟨(R (R Z2654 u20 20) u60 60),Z7556,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3795,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1231,Z5525,Z1231,Z1231⟩,⟨(R (R Z2078 u72 72) u103 103),Z6612,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2846,Z7726,Z2846,Z2846⟩⟩,⟨⟨Z506,(R (R Z4767 u8 8) u72 72),Z506,Z506⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5762 u39 39) u103 103),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2298 45),Z7082,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u124 Z3033 124)⟩,⟨⟨Z696,(R (R Z4855 u8 8) u72 72),Z696,Z696⟩,⟨(R u29 Z1555 29),Z6180,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2485 u80 80),Z7361,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3292⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3577,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1109,(R (R Z5165 u39 39) u103 103),Z1109,Z1109⟩,⟨Z1856,Z6458,Z1856,Z1856⟩,⟨Z2750,Z7625,Z2750,Z2750⟩⟩,⟨⟨(R Z296 u72 72),Z3856,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1304 u81 81),(R (R Z5600 u39 39) u103 103),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2156,Z6684,Z2156,Z2156⟩,⟨Z2872,Z7767,Z2872,Z2872⟩⟩,⟨⟨Z535,(R (R Z4800 u8 8) u72 72),Z535,Z535⟩,⟨(R u84 Z1456 84),Z5930,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2325 109),Z7163,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R u16 Z780 16),(R (R (R (R Z4878 u8 8) u39 39) u72 72) u103 103),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1593 93),Z6224,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),Z7492,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1145,Z5259,Z1145,Z1145⟩,⟨Z1947,Z6500,Z1947,Z1947⟩,⟨Z2777,Z7658,Z2777,Z2777⟩⟩,⟨⟨Z406,Z3884,Z406,Z406⟩,⟨Z1353,Z5666,Z1353,Z1353⟩,⟨(R u44 Z2197 44),Z6949,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u113 Z2928 113),Z7833,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z557,(R (R (R (R Z4818 u8 8) u39 39) u72 72) u103 103),Z557,Z557⟩,⟨(R u93 Z1492 93),Z6078,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2359 109),Z7239,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3195⟩,⟨⟨(R u84 Z920 84),Z4922,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1655 u80 80),Z6278,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2556 113),Z7511,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3710,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1190,Z5443,Z1190,Z1190⟩,⟨Z1972,Z6552,Z1972,Z1972⟩,⟨Z2817,Z7691,Z2817,Z2817⟩⟩,⟨⟨Z485,(R (R Z4747 u8 8) u72 72),Z485,Z485⟩,⟨Z1383,(R (R Z5730 u39 39) u103 103),Z1383,Z1383⟩,⟨(R Z2240 u108 108),Z6991,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R (R Z4838 u8 8) u72 72),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u29 Z1508 29),Z6122,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2412 109),Z7310,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3259⟩,⟨⟨(R u84 Z971 84),(R (R Z5004 u39 39) u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1761 u97 97),Z6370,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2604 113),Z7533,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3540,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1082 93),Z5089,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1823 44),Z6426,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7565,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R Z268 u8 8),Z3811,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u84 Z1238 84),Z5531,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2083,Z6626,Z2083,Z2083⟩,⟨Z2853,Z7735,Z2853,Z2853⟩⟩,⟨⟨Z510,(R (R Z4772 u8 8) u72 72),Z510,Z510⟩,⟨(R u84 Z1444 84),Z5773,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2313 109),Z7086,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3079 124)⟩,⟨⟨(R Z721 u80 80),(R (R (R (R Z4860 u8 8) u39 39) u72 72) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1565 29),Z6192,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2492 49),Z7366,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u124 Z3296 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3585,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1117,Z5208,Z1117,Z1117⟩,⟨(R Z1865 u108 108),Z6470,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2762,Z7635,Z2762,Z2762⟩⟩,⟨⟨(R Z321 u8 8),Z3868,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1316,Z5610,Z1316,Z1316⟩,⟨Z2179,Z6700,Z2179,Z2179⟩,⟨Z2880,Z7775,Z2880,Z2880⟩⟩,⟨⟨Z541,(R (R Z4804 u8 8) u72 72),Z541,Z541⟩,⟨(R u29 Z1469 29),Z6046,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2331 45),Z7203,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u16 Z787 16),(R (R Z4884 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1606,Z6242,Z1606,Z1606⟩,⟨(R u49 Z2527 49),Z7498,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1154,(R (R Z5277 u39 39) u103 103),Z1154,Z1154⟩,⟨Z1954,Z6514,Z1954,Z1954⟩,⟨Z2781,Z7664,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4734 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1357,(R (R Z5683 u39 39) u103 103),Z1357,Z1357⟩,⟨Z2215,Z6954,Z2215,Z2215⟩,⟨Z2942,Z7847,Z2942,Z2942⟩⟩,⟨⟨Z562,(R (R Z4822 u8 8) u72 72),Z562,Z562⟩,⟨(R u93 Z1496 93),Z6086,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2363 109),Z7256,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3208⟩,⟨⟨(R u84 Z924 84),Z4961,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1712,Z6288,Z1712,Z1712⟩,⟨Z2575,Z7516,Z2575,Z2575⟩,Z3385⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3729,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1197,Z5462,Z1197,Z1197⟩,⟨Z1976,Z6564,Z1976,Z1976⟩,⟨Z2828,Z7697,Z2828,Z2828⟩⟩,⟨⟨Z491,(R (R Z4753 u8 8) u72 72),Z491,Z491⟩,⟨Z1406,Z5734,Z1406,Z1406⟩,⟨(R u44 Z2246 44),Z7008,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z2999⟩,⟨⟨(R u68 Z605 68),(R (R Z4842 u8 8) u72 72),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u93 Z1528 93),Z6136,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2433 u103 103),Z7317,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3264⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),Z5008,(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6380,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2614 113),Z7537,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3548,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,Z5100,Z1095,Z1095⟩,⟨Z1830,Z6436,Z1830,Z1830⟩,⟨(R u113 Z2708 113),Z7588,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z281,Z3826,Z281,Z281⟩,⟨(R Z1251 u72 72),Z5544,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u109 Z2116 109),Z6664,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2858,Z7740,Z2858,Z2858⟩⟩,⟨⟨Z518,(R (R (R (R Z4776 u8 8) u39 39) u72 72) u103 103),Z518,Z518⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z5822 u39 39) u103 103),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2317 109),Z7093,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 Z3085 124)⟩,⟨⟨Z750,(R (R (R (R Z4868 u8 8) u39 39) u72 72) u103 103),Z750,Z750⟩,⟨(R u29 Z1569 29),Z6200,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2506 113),Z7383,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3594,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1131,Z5226,Z1131,Z1131⟩,⟨(R u109 Z1906 109),Z6478,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2769,Z7643,Z2769,Z2769⟩⟩,⟨⟨Z340,Z3876,Z340,Z340⟩,⟨Z1327,Z5616,Z1327,Z1327⟩,⟨(R Z2184 u108 108),Z6891,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2888,Z7787,Z2888,Z2888⟩⟩,⟨⟨Z545,(R (R Z4809 u8 8) u72 72),Z545,Z545⟩,⟨(R u93 Z1484 93),Z6054,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2335 45),Z7207,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u16 Z796 16),(R (R Z4894 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1623 16),Z6252,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2531 49),Z7502,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3321⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3647,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1167,(R (R Z5290 u39 39) u103 103),Z1167,Z1167⟩,⟨Z1961,Z6528,Z1961,Z1961⟩,⟨Z2785,Z7678,Z2785,Z2785⟩⟩,⟨⟨Z459,(R (R Z4739 u8 8) u72 72),Z459,Z459⟩,⟨Z1363,Z5715,Z1363,Z1363⟩,⟨Z2232,Z6958,Z2232,Z2232⟩,(R Z2970 u60 60)⟩,⟨⟨Z568,(R (R Z4827 u8 8) u72 72),Z568,Z568⟩,⟨Z1500,Z6098,Z1500,Z1500⟩,⟨(R u45 Z2383 45),Z7269,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3233⟩,⟨⟨Z953,Z4979,Z953,Z953⟩,⟨(R Z1736 u33 33),Z6354,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2579 49),Z7521,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3739,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1201,Z5477,Z1201,Z1201⟩,⟨Z2047,Z6580,Z2047,Z2047⟩,⟨(R Z2836 u103 103),Z7702,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z497,(R (R Z4757 u8 8) u72 72),Z497,Z497⟩,⟨Z1410,Z5743,Z1410,Z1410⟩,⟨(R u44 Z2253 44),Z7022,(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4847 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),Z6148,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u44 Z2452 44),Z7334,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3272⟩,⟨⟨(R u84 (R u68 Z1027 68) 84),(R (R Z5032 u39 39) u103 103),(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,⟨Z1799,Z6388,Z1799,Z1799⟩,⟨Z2626,Z7542,Z2626,Z2626⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3568,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1101,(R (R Z5140 u39 39) u103 103),Z1101,Z1101⟩,⟨(R u68 Z1848 68),Z6450,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2731,Z7601,Z2731,Z2731⟩⟩,⟨⟨Z291,Z3847,Z291,Z291⟩,⟨(R u93 Z1286 93),Z5571,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,Z6680,Z2136,Z2136⟩,⟨Z2865,Z7747,Z2865,Z2865⟩⟩,⟨⟨Z531,(R (R Z4780 u8 8) u72 72),Z531,Z531⟩,⟨(R u124 Z1452 124),Z5864,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2321 109),Z7127,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u124 Z3093 124)⟩,⟨⟨(R Z773 u80 80),(R (R Z4874 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1583 93),Z6214,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2512 113),Z7396,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1140,Z5234,Z1140,Z1140⟩,⟨Z1936,Z6488,Z1936,Z1936⟩,⟨Z2773,Z7652,Z2773,Z2773⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3880,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1345,Z5656,Z1345,Z1345⟩,⟨(R Z2188 u108 108),Z6918,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2893,Z7795,Z2893,Z2893⟩⟩,⟨⟨Z550,(R (R Z4814 u8 8) u72 72),Z550,Z550⟩,⟨(R u93 Z1488 93),Z6064,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2339 45),Z7229,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3180⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z4900 u8 8) u72 72),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1628,Z6264,Z1628,Z1628⟩,⟨(R u113 Z2551 113),Z7507,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1180,Z5432,Z1180,Z1180⟩,⟨Z1967,Z6538,Z1967,Z1967⟩,⟨Z2802,Z7684,Z2802,Z2802⟩⟩,⟨⟨Z478,(R (R (R (R Z4743 u8 8) u39 39) u72 72) u103 103),Z478,Z478⟩,⟨Z1374,(R (R Z5725 u39 39) u103 103),Z1374,Z1374⟩,⟨(R Z2236 u108 108),Z6973,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u124 Z2983 124)⟩,⟨⟨(R u44 Z575 44),(R (R Z4831 u8 8) u72 72),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1504 29),Z6114,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2395 45),Z7286,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3242⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z4987,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1753,Z6364,Z1753,Z1753⟩,⟨(R u49 Z2590 49),Z7528,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3773,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1216,Z5490,Z1216,Z1216⟩,⟨(R (R Z2055 u8 8) u39 39),Z6596,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2840,Z7710,Z2840,Z2840⟩⟩,⟨⟨Z501,(R (R Z4761 u8 8) u72 72),Z501,Z501⟩,⟨Z1414,Z5749,Z1414,Z1414⟩,⟨(R (R u44 Z2265 44) u60 60),Z7030,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,(R u124 Z3029 124)⟩,⟨⟨Z671,(R (R (R (R Z4851 u8 8) u39 39) u72 72) u103 103),Z671,Z671⟩,⟨(R u93 Z1536 93),Z6164,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2475,Z7342,Z2475,Z2475⟩,Z3279⟩,⟨⟨(R u84 (R u68 Z1034 68) 84),Z5053,(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6402,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R (R Z2650 u20 20) u60 60),Z7552,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3527,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1070 93),Z5069,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1819,Z6416,Z1819,Z1819⟩,⟨(R u124 Z2659 124),Z7558,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z244,Z3797,Z244,Z244⟩,⟨(R u84 Z1232 84),Z5526,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6616,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2847,Z7729,Z2847,Z2847⟩⟩,⟨⟨Z507,(R (R Z4769 u8 8) u72 72),Z507,Z507⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5763 u39 39) u103 103),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2299 45),Z7083,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3034 124)⟩,⟨⟨(R Z718 u80 80),(R (R Z4857 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1556 29),Z6184,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7362,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3293⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3581,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1111,(R (R Z5168 u39 39) u103 103),Z1111,Z1111⟩,⟨(R u68 Z1857 68),Z6460,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2752,Z7626,Z2752,Z2752⟩⟩,⟨⟨(R Z297 u72 72),Z3857,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1307,Z5601,Z1307,Z1307⟩,⟨Z2161,Z6688,Z2161,Z2161⟩,⟨Z2874,Z7770,Z2874,Z2874⟩⟩,⟨⟨Z536,(R (R Z4801 u8 8) u72 72),Z536,Z536⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6030,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2326 109),Z7165,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨(R u16 Z781 16),(R (R (R (R Z4879 u8 8) u39 39) u72 72) u103 103),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1594 93),Z6228,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2524 49),Z7493,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3635,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1146,(R (R Z5260 u39 39) u103 103),Z1146,Z1146⟩,⟨Z1950,Z6502,Z1950,Z1950⟩,⟨Z2778,Z7659,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z408 1),Z3885,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1354,Z5668,Z1354,Z1354⟩,⟨(R u44 Z2198 44),Z6950,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u113 Z2933 113),Z7835,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z559,(R (R Z4819 u8 8) u72 72),Z559,Z559⟩,⟨(R u93 Z1493 93),Z6080,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2360 109),Z7240,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3205⟩,⟨⟨(R u84 Z921 84),(R (R Z4929 u39 39) u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1656 u80 80),Z6280,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2557 113),Z7512,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3719,(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1193,Z5450,Z1193,Z1193⟩,⟨Z1973,Z6554,Z1973,Z1973⟩,⟨Z2818,Z7694,Z2818,Z2818⟩⟩,⟨⟨Z486,(R (R Z4749 u8 8) u72 72),Z486,Z486⟩,⟨Z1386,(R (R Z5731 u39 39) u103 103),Z1386,Z1386⟩,⟨Z2241,Z6992,Z2241,Z2241⟩,(R u124 Z2988 124)⟩,⟨⟨(R u68 Z593 68),(R (R Z4839 u8 8) u72 72),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u29 Z1509 29),Z6128,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2420 109),Z7311,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3260⟩,⟨⟨Z979,Z5005,Z979,Z979⟩,⟨(R Z1762 u97 97),Z6371,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2605 113),Z7534,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3545,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u93 Z1083 93),Z5093,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1824,Z6428,Z1824,Z1824⟩,⟨(R u124 (R u84 Z2672 84) 124),Z7577,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R Z269 u8 8),Z3813,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u84 Z1240 84),Z5532,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u45 Z2084 45),Z6628,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2855,Z7736,Z2855,Z2855⟩⟩,⟨⟨Z511,(R (R Z4773 u8 8) u72 72),Z511,Z511⟩,⟨Z1445,Z5798,Z1445,Z1445⟩,⟨(R u109 Z2314 109),Z7087,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 Z3080 124)⟩,⟨⟨Z722,(R (R Z4862 u8 8) u72 72),Z722,Z722⟩,⟨(R u29 Z1566 29),Z6194,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2495 49),Z7369,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u124 Z3297 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3586,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1119,Z5217,Z1119,Z1119⟩,⟨Z1871,Z6472,Z1871,Z1871⟩,⟨Z2763,Z7637,Z2763,Z2763⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3873,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1321,Z5612,Z1321,Z1321⟩,⟨Z2180,Z6708,Z2180,Z2180⟩,⟨Z2881,Z7782,Z2881,Z2881⟩⟩,⟨⟨Z542,(R (R (R (R Z4805 u8 8) u39 39) u72 72) u103 103),Z542,Z542⟩,⟨(R u29 Z1474 29),Z6048,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2332 45),Z7204,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u16 Z789 16),(R (R Z4885 u8 8) u72 72),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1611,Z6244,Z1611,Z1611⟩,⟨(R u49 Z2528 49),Z7499,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3318⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3642,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1155,(R (R Z5285 u39 39) u103 103),Z1155,Z1155⟩,⟨Z1956,Z6516,Z1956,Z1956⟩,⟨Z2782,Z7665,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4736 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1358,(R (R Z5685 u39 39) u103 103),Z1358,Z1358⟩,⟨Z2229,Z6955,Z2229,Z2229⟩,⟨Z2946,Z7848,Z2946,Z2946⟩⟩,⟨⟨Z563,(R (R Z4824 u8 8) u72 72),Z563,Z563⟩,⟨(R u93 Z1497 93),Z6088,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2364 109),Z7262,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3209⟩,⟨⟨Z926,Z4967,Z926,Z926⟩,⟨Z1723,Z6292,Z1723,Z1723⟩,⟨(R u49 Z2576 49),Z7517,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z3730,(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1198,Z5464,Z1198,Z1198⟩,⟨Z2030,Z6568,Z2030,Z2030⟩,⟨Z2831,Z7699,Z2831,Z2831⟩⟩,⟨⟨Z492,(R (R Z4754 u8 8) u72 72),Z492,Z492⟩,⟨Z1407,Z5736,Z1407,Z1407⟩,⟨(R u44 Z2247 44),Z7010,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3011⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4843 u8 8) u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1529 93),Z6138,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,Z7318,Z2435,Z2435⟩,Z3266⟩,⟨⟨(R u84 (R u68 Z1021 68) 84),Z5011,(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6382,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2615 113),Z7538,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3563,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1096,(R (R Z5107 u39 39) u103 103),Z1096,Z1096⟩,⟨(R u44 Z1832 44),Z6440,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2713 113),Z7596,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z282,Z3827,Z282,Z282⟩,⟨Z1254,(R (R Z5560 u39 39) u103 103),Z1254,Z1254⟩,⟨(R u109 Z2121 109),Z6668,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2859,Z7742,Z2859,Z2859⟩⟩,⟨⟨Z519,(R (R Z4777 u8 8) u72 72),Z519,Z519⟩,⟨(R u124 Z1449 124),(R (R Z5830 u39 39) u103 103),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2318 109),Z7094,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 Z3087 124)⟩,⟨⟨Z768,(R (R Z4869 u8 8) u72 72),Z768,Z768⟩,⟨(R u93 Z1580 93),Z6202,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),Z7388,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u124 Z3301 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3595,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1135,(R (R Z5227 u39 39) u103 103),Z1135,Z1135⟩,⟨(R u109 Z1917 109),Z6480,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2770,Z7644,Z2770,Z2770⟩⟩,⟨⟨Z343,Z3877,Z343,Z343⟩,⟨Z1330,(R (R Z5625 u39 39) u103 103),Z1330,Z1330⟩,⟨(R Z2185 u108 108),Z6895,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2889,Z7789,Z2889,Z2889⟩⟩,⟨⟨Z546,(R (R Z4811 u8 8) u72 72),Z546,Z546⟩,⟨(R u93 Z1485 93),Z6056,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2336 45),Z7209,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R (R Z4896 u8 8) u72 72),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1624,Z6256,Z1624,Z1624⟩,⟨(R u49 Z2532 49),Z7503,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3649,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1170,(R (R Z5291 u39 39) u103 103),Z1170,Z1170⟩,⟨Z1962,Z6532,Z1962,Z1962⟩,⟨Z2786,Z7679,Z2786,Z2786⟩⟩,⟨⟨Z471,(R (R Z4740 u8 8) u72 72),Z471,Z471⟩,⟨Z1368,(R (R Z5717 u39 39) u103 103),Z1368,Z1368⟩,⟨Z2233,Z6965,Z2233,Z2233⟩,(R u124 Z2973 124)⟩,⟨⟨(R u44 Z569 44),(R (R Z4828 u8 8) u72 72),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1501 29),Z6100,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2385 45),Z7271,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3234⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z4981,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R Z1737 u33 33),Z6356,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2587 49),Z7522,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3756,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1203,(R (R Z5481 u39 39) u103 103),Z1203,Z1203⟩,⟨(R Z2051 u39 39),Z6584,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2837 u103 103),Z7704,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z498,(R (R Z4758 u8 8) u72 72),Z498,Z498⟩,⟨Z1411,Z5745,Z1411,Z1411⟩,⟨(R u44 Z2255 44),Z7023,(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R Z3024 u60 60)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4848 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1533 93),Z6150,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z7335,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3273⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),(R (R Z5034 u39 39) u103 103),(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨Z1800,Z6392,Z1800,Z1800⟩,⟨Z2628,Z7543,Z2628,Z2628⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨Z35,Z3569,Z35,Z35⟩,⟨Z1106,Z5146,Z1106,Z1106⟩,⟨Z1850,Z6452,Z1850,Z1850⟩,⟨Z2734,Z7604,Z2734,Z2734⟩⟩,⟨⟨Z293,Z3850,Z293,Z293⟩,⟨(R u93 Z1287 93),Z5592,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2150 44),Z6681,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2867,Z7754,Z2867,Z2867⟩⟩,⟨⟨Z532,(R (R Z4782 u8 8) u72 72),Z532,Z532⟩,⟨(R u84 Z1453 84),Z5865,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2322 109),Z7136,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u124 Z3096 124)⟩,⟨⟨(R Z774 u80 80),(R (R Z4875 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1590 93),Z6216,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),Z7489,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1142,Z5254,Z1142,Z1142⟩,⟨Z1937,Z6492,Z1937,Z1937⟩,⟨Z2774,Z7654,Z2774,Z2774⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3881,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1349,Z5662,Z1349,Z1349⟩,⟨Z2189,Z6946,Z2189,Z2189⟩,⟨(R u49 Z2895 49),Z7810,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z551,(R (R Z4815 u8 8) u72 72),Z551,Z551⟩,⟨(R u93 Z1489 93),Z6066,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2356 109),Z7230,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3181⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R (R Z4903 u8 8) u72 72),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1647,Z6272,Z1647,Z1647⟩,⟨(R u113 Z2553 113),Z7508,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3689,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1181,Z5436,Z1181,Z1181⟩,⟨Z1968,Z6540,Z1968,Z1968⟩,⟨Z2805,Z7686,Z2805,Z2805⟩⟩,⟨⟨Z481,(R (R Z4744 u8 8) u72 72),Z481,Z481⟩,⟨Z1375,(R (R Z5726 u39 39) u103 103),Z1375,Z1375⟩,⟨(R Z2237 u108 108),Z6974,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u124 Z2984 124)⟩,⟨⟨(R u16 Z577 16),(R (R Z4833 u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1505 29),Z6116,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2398 45),Z7307,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3254⟩,⟨⟨(R Z962 u17 17),Z4996,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1755,Z6366,Z1755,Z1755⟩,⟨(R u49 Z2591 49),Z7529,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3774,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1224 u8 8) u20 20),Z5521,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2067,Z6598,Z2067,Z2067⟩,⟨Z2841,Z7711,Z2841,Z2841⟩⟩,⟨⟨Z502,(R (R Z4763 u8 8) u72 72),Z502,Z502⟩,⟨Z1416,Z5752,Z1416,Z1416⟩,⟨(R (R u44 Z2266 44) u60 60),Z7035,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,(R u124 Z3030 124)⟩,⟨⟨(R u16 Z682 16),(R (R Z4852 u8 8) u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1552,Z6168,Z1552,Z1552⟩,⟨(R Z2482 u108 108),Z7343,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3280⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),Z5058,(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6404,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R Z2651 u20 20),Z7553,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3528,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1076 93),Z5071,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1820 44),Z6418,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7559,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z247,Z3799,Z247,Z247⟩,⟨(R u84 Z1234 84),Z5527,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6620,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2850,Z7731,Z2850,Z2850⟩⟩,⟨⟨Z508,(R (R Z4770 u8 8) u72 72),Z508,Z508⟩,⟨(R (R Z1439 u20 20) u60 60),Z5770,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2305 45),Z7084,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u124 Z3035 124)⟩,⟨⟨(R Z719 u80 80),(R (R Z4858 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1557 29),Z6186,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7364,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3582,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R (R Z5170 u39 39) u103 103),Z1114,Z1114⟩,⟨(R u68 Z1860 68),Z6462,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2754,Z7631,Z2754,Z2754⟩⟩,⟨⟨(R Z299 u72 72),Z3861,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1309,Z5603,Z1309,Z1309⟩,⟨Z2170,Z6692,Z2170,Z2170⟩,⟨Z2875,Z7773,Z2875,Z2875⟩⟩,⟨⟨Z537,(R (R Z4802 u8 8) u72 72),Z537,Z537⟩,⟨(R u124 Z1458 124),Z6034,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2328 109),Z7169,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨(R u16 Z783 16),(R (R (R (R Z4881 u8 8) u39 39) u72 72) u103 103),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1595 93),Z6232,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2525 49),Z7495,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3637,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1147,Z5264,Z1147,Z1147⟩,⟨Z1951,Z6504,Z1951,Z1951⟩,⟨Z2779,Z7662,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z434 65),Z3886,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,Z5670,Z1355,Z1355⟩,⟨(R u44 Z2199 44),Z6951,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u113 Z2934 113),Z7844,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z560,(R (R Z4820 u8 8) u72 72),Z560,Z560⟩,⟨(R u93 Z1494 93),Z6082,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2361 109),Z7247,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3206⟩,⟨⟨(R u84 Z922 84),Z4955,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1657 u80 80),Z6284,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2558 113),Z7513,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3376⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z3725,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1195,(R (R Z5456 u39 39) u103 103),Z1195,Z1195⟩,⟨Z1974,Z6556,Z1974,Z1974⟩,⟨Z2820,Z7695,Z2820,Z2820⟩⟩,⟨⟨Z488,(R (R Z4750 u8 8) u72 72),Z488,Z488⟩,⟨Z1396,Z5732,Z1396,Z1396⟩,⟨(R u44 Z2243 44),Z6993,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z2991⟩,⟨⟨Z594,(R (R Z4840 u8 8) u72 72),Z594,Z594⟩,⟨(R u29 Z1510 29),Z6130,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2421 109),Z7312,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3261⟩,⟨⟨Z980,Z5006,Z980,Z980⟩,⟨(R Z1763 u97 97),Z6372,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2612 113),Z7535,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1088 93),(R (R Z5094 u39 39) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z1826 44),Z6432,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7578,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R Z270 u8 8),Z3821,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1242,Z5535,Z1242,Z1242⟩,⟨(R u109 Z2110 109),Z6656,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2856,Z7738,Z2856,Z2856⟩⟩,⟨⟨Z512,(R (R Z4774 u8 8) u72 72),Z512,Z512⟩,⟨(R u124 Z1446 124),Z5800,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2315 109),Z7089,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 Z3082 124)⟩,⟨⟨Z724,(R (R Z4863 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1567 29),Z6196,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2496 49),Z7375,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3298⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3589,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1120,Z5220,Z1120,Z1120⟩,⟨(R (R Z1894 u33 33) u39 39),Z6474,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2764,Z7638,Z2764,Z2764⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3874,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1322,Z5613,Z1322,Z1322⟩,⟨Z2182,Z6712,Z2182,Z2182⟩,⟨Z2885,Z7783,Z2885,Z2885⟩⟩,⟨⟨Z543,(R (R Z4806 u8 8) u72 72),Z543,Z543⟩,⟨(R u29 Z1477 29),Z6050,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2333 45),Z7205,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u16 Z790 16),(R (R Z4887 u8 8) u72 72),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u16 Z1616 16),Z6246,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u49 Z2529 49),Z7500,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3319⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3644,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1158,(R (R Z5286 u39 39) u103 103),Z1158,Z1158⟩,⟨Z1957,Z6520,Z1957,Z1957⟩,⟨Z2783,Z7666,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4737 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1359,(R (R Z5686 u39 39) u103 103),Z1359,Z1359⟩,⟨Z2230,Z6956,Z2230,Z2230⟩,Z2965⟩,⟨⟨Z564,(R (R Z4825 u8 8) u72 72),Z564,Z564⟩,⟨(R u93 Z1498 93),Z6090,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2365 109),Z7264,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3211⟩,⟨⟨(R Z934 u81 81),(R (R Z4971 u39 39) u103 103),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1733 u33 33),Z6350,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2577 49),Z7519,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3417⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3732,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨Z1199,Z5469,Z1199,Z1199⟩,⟨Z2042,Z6572,Z2042,Z2042⟩,⟨(R Z2834 u103 103),Z7700,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z495,(R (R Z4755 u8 8) u72 72),Z495,Z495⟩,⟨Z1408,Z5737,Z1408,Z1408⟩,⟨(R u44 Z2249 44),Z7011,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3018⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4844 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1530 93),Z6140,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u44 Z2440 44),Z7319,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3267⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),Z5015,(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨(R Z1789 u33 33),Z6384,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2616 113),Z7540,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1098,(R (R Z5119 u39 39) u103 103),Z1098,Z1098⟩,⟨(R u44 Z1835 44),Z6444,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2714 113),Z7599,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z283,Z3830,Z283,Z283⟩,⟨(R u29 Z1255 29),(R (R Z5564 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z6672,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2860,Z7743,Z2860,Z2860⟩⟩,⟨⟨Z522,(R (R Z4778 u8 8) u72 72),Z522,Z522⟩,⟨(R u84 Z1450 84),(R (R Z5833 u39 39) u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2319 109),Z7106,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 Z3089 124)⟩,⟨⟨(R Z771 u80 80),(R (R Z4871 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1581 93),Z6204,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),Z7390,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u124 Z3302 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1137,Z5231,Z1137,Z1137⟩,⟨(R (R Z1920 u97 97) u103 103),Z6484,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2771,Z7646,Z2771,Z2771⟩⟩,⟨⟨(R Z347 u72 72),Z3878,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1336,Z5653,Z1336,Z1336⟩,⟨(R Z2186 u108 108),Z6903,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2891,Z7790,Z2891,Z2891⟩⟩,⟨⟨Z547,(R (R Z4812 u8 8) u72 72),Z547,Z547⟩,⟨(R u93 Z1486 93),Z6060,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2337 45),Z7210,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3158⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R (R Z4897 u8 8) u72 72),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u16 Z1625 16),Z6258,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2549 113),Z7504,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1172,Z5309,Z1172,Z1172⟩,⟨Z1963,Z6534,Z1963,Z1963⟩,⟨Z2787,Z7680,Z2787,Z2787⟩⟩,⟨⟨Z472,(R (R Z4741 u8 8) u72 72),Z472,Z472⟩,⟨Z1369,Z5718,Z1369,Z1369⟩,⟨Z2234,Z6966,Z2234,Z2234⟩,(R u124 Z2975 124)⟩,⟨⟨(R u16 Z571 16),(R (R Z4829 u8 8) u72 72),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1502 29),Z6106,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2386 45),Z7281,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3235⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R (R Z4983 u39 39) u103 103),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1749,Z6360,Z1749,Z1749⟩,⟨(R u49 Z2588 49),Z7523,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3763,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1205,(R (R Z5484 u39 39) u103 103),Z1205,Z1205⟩,⟨(R (R Z2053 u8 8) u39 39),Z6588,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R Z2838 u103 103),Z7706,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z499,(R (R Z4759 u8 8) u72 72),Z499,Z499⟩,⟨Z1412,Z5746,Z1412,Z1412⟩,⟨(R u44 Z2260 44),Z7027,(R u44 Z2260 44),(R u44 Z2260 44)⟩,(R u124 Z3026 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4849 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),Z6154,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z7338,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,Z3274⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),(R (R Z5035 u39 39) u103 103),(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨Z1811,Z6396,Z1811,Z1811⟩,⟨Z2634,Z7544,Z2634,Z2634⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3574,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1107,Z5152,Z1107,Z1107⟩,⟨(R u68 Z1851 68),Z6454,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2748,Z7611,Z2748,Z2748⟩⟩,⟨⟨(R Z294 u72 72),Z3854,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1292 93),Z5593,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2151 44),Z6682,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2868,Z7758,Z2868,Z2868⟩⟩,⟨⟨Z533,(R (R Z4783 u8 8) u72 72),Z533,Z533⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5868,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2323 109),Z7144,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z776,(R (R (R (R Z4876 u8 8) u39 39) u72 72) u103 103),Z776,Z776⟩,⟨(R u93 Z1591 93),Z6218,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7490,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3306⟩⟩,⟨⟨⟨Z88,Z3620,Z88,Z88⟩,⟨Z1143,Z5256,Z1143,Z1143⟩,⟨Z1940,Z6496,Z1940,Z1940⟩,⟨Z2775,Z7655,Z2775,Z2775⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3882,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1351,(R (R Z5664 u39 39) u103 103),Z1351,Z1351⟩,⟨(R u44 Z2193 44),Z6947,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u113 Z2921 113),Z7811,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z555,(R (R Z4816 u8 8) u72 72),Z555,Z555⟩,⟨(R u93 Z1490 93),Z6068,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2357 109),Z7232,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3182⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z4906,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1653 u80 80),Z6274,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2554 113),Z7509,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3691,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1182,Z5439,Z1182,Z1182⟩,⟨Z1969,Z6546,Z1969,Z1969⟩,⟨(R Z2810 u39 39),Z7688,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z482,(R (R Z4745 u8 8) u72 72),Z482,Z482⟩,⟨Z1377,(R (R Z5727 u39 39) u103 103),Z1377,Z1377⟩,⟨(R Z2238 u108 108),Z6976,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u124 Z2985 124)⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R (R Z4836 u8 8) u72 72),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u29 Z1506 29),Z6118,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),Z7308,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3255⟩,⟨⟨(R u84 Z967 84),Z4997,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1756,Z6368,Z1756,Z1756⟩,⟨(R u113 Z2602 113),Z7530,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3793,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1226 u8 8) u20 20),Z5522,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2070,Z6600,Z2070,Z2070⟩,⟨Z2844,Z7718,Z2844,Z2844⟩⟩,⟨⟨Z503,(R (R Z4764 u8 8) u72 72),Z503,Z503⟩,⟨Z1419,(R (R Z5753 u39 39) u103 103),Z1419,Z1419⟩,⟨(R (R u44 Z2267 44) u60 60),Z7039,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,(R u124 Z3031 124)⟩,⟨⟨(R u16 Z683 16),(R (R Z4853 u8 8) u72 72),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1553,Z6172,Z1553,Z1553⟩,⟨(R (R Z2483 u80 80) u108 108),Z7349,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3284⟩,⟨⟨(R u84 Z1037 84),Z5060,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1815 u97 97),Z6408,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7554,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3503⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26560 ok26560)
