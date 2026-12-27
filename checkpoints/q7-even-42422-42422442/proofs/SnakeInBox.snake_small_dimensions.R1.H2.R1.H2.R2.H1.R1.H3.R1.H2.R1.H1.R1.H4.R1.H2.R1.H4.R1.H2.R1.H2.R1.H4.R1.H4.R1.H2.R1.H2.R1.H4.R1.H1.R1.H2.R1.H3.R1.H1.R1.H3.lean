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
private def s31817 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326211) (lf 57349) (lf 57349)) (node (lf 25841409253391) (lf 131952334995496) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668971721) (lf 9298122870339612098590) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642341) (lf 7674728314962298044424) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7305658333200028598407) (lf 3506491) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 65424767508503) (lf 1135012667535679552) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510223437) (lf 9298122879135705120814) (lf 6510223437) (lf 6510223437)) (node (lf 9298240007368016167084) (lf 7969930266636251168782) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 151736094466052) (lf 3309933) (lf 151736094466052) (lf 151736094466052)) (node (lf 1564851) (lf 136350046027806) (lf 1564851) (lf 1564851)) (node (lf 12691900407449987498056) (lf 1130531058946473992) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 68727597867061) (lf 7674674288259443916838) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 125906229502117) (lf 12885450816) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953832472922519257092) (lf 138551351017536) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 876611) (lf 1130512371275055172) (lf 876611) (lf 876611)) (lf 66528440295513))) (node (node (node (lf 1204363) (lf 3457297) (lf 1204363) (lf 1204363)) (node (lf 96218744414351) (lf 1080971124496269356) (lf 96218744414351) (lf 96218744414351)) (node (lf 1925323) (lf 900818886352863272) (lf 1925323) (lf 1925323)) (node (lf 136905372803301) (lf 134149546344456) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476770955) (lf 3211591) (lf 11476770955) (lf 11476770955)) (node (lf 135801968418967) (lf 1008918477656555596) (lf 135801968418967) (lf 135801968418967)) (node (lf 12470512451469747699730) (lf 9298276004821570879540) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140203907735783) (lf 7231862349700968775702) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10256777044239291965446) (lf 3342709) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1581245) (lf 95669054717996) (lf 1581245) (lf 1581245)) (node (lf 1007709) (lf 1130537656284774412) (lf 1007709) (lf 1007709)) (node (lf 139104933028021) (lf 7674737348549831868472) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 127005875298439) (lf 16107044899) (lf 127005875298439) (lf 127005875298439)) (node (lf 12027736542807803314182) (lf 131955757547606) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990819) (lf 16845946950) (lf 1990819) (lf 1990819)) (lf 136905775325369))) (node (node (node (lf 4630814725) (lf 3326245) (lf 4630814725) (lf 4630814725)) (node (lf 12148170899) (lf 1144009973803499566) (lf 12148170899) (lf 12148170899)) (node (lf 114912724033677) (lf 1117004865827602472) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 118756651761676) (lf 1941613) (lf 1941613))) (node (node (lf 2080497675) (lf 3539287) (lf 2080497675) (lf 2080497675)) (node (lf 66524279136297) (lf 1135024764781297750) (lf 66524279136297) (lf 66524279136297)) (node (lf 134154915823812) (lf 8855355999663247949896) (lf 134154915823812) (lf 134154915823812)) (node (lf 62129856946257) (lf 8560036937906308562980) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1302559) (lf 3506557) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 112161863598126) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 1130533258775068692) (lf 1826911) (lf 1826911)) (node (lf 69826975260759) (lf 8707800059272789360708) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10920724715757726105608) (lf 878296495940796446) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 48933703852103) (lf 900806791724859422) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241445) (lf 1130534363923857512) (lf 15638241445) (lf 15638241445)) (lf 2089211))) (node (node (node (lf 1543626759) (lf 3457327) (lf 1543626759) (lf 1543626759)) (node (lf 103916265447589) (lf 918834384642531382) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040681671) (lf 7527172396562072010796) (lf 16040681671) (lf 16040681671)) (node (lf 132507057873101) (lf 6789149494732342476814) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5435924489) (lf 3539297) (lf 5435924489) (lf 5435924489)) (node (lf 136352328261814) (lf 1144046259834699888) (lf 136352328261814) (lf 136352328261814)) (node (lf 119311441649815) (lf 9150666036628746534988) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175145169) (lf 107763145932836) (lf 16175145169) (lf 16175145169))) (node (node (lf 15033958558) (lf 11544059948) (lf 15033958558) (lf 15033958558)) (node (lf 175926223028284) (lf 139650057355316) (lf 175926223028284) (lf 175926223028284)) (node (lf 1843297) (lf 1130517866820010022) (lf 1843297) (lf 1843297)) (node (lf 140204310421719) (lf 135253218738246) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11068532865973856059428) (lf 1080971123556745246) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 99135754527527676485877828) (lf 7379508364282998194206) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7986798631) (lf 7231862342004387381256) (lf 7986798631) (lf 7986798631)) (lf 2089087)))) (node (node (node (node (lf 548871) (lf 3482023) (lf 548871) (lf 548871)) (node (lf 11142328850567594852390) (lf 139648916504616) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8560262142083443769540) (lf 9371954882630858309662) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 57731139051561) (lf 7674737322161552801800) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 4899282953) (lf 3440961) (lf 4899282953) (lf 4899282953)) (node (lf 93694038668630720082395158) (lf 918844288233209928) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7583965257) (lf 9372026949020989390894) (lf 7583965257) (lf 7583965257)) (node (lf 9298240007367613317292) (lf 114358739402766) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12147925125) (lf 3285391) (lf 12147925125) (lf 12147925125)) (node (lf 2056371) (lf 11677319208) (lf 2056371) (lf 2056371)) (node (lf 16711885015) (lf 1130538755527983112) (lf 16711885015) (lf 16711885015)) (node (lf 112434676557187077582389300) (lf 108862791794726) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1026915284114751620) (lf 13423370312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758963909) (lf 123158724870216) (lf 13758963909) (lf 13758963909)) (node (lf 1925349) (lf 1130533261996294212) (lf 1925349) (lf 1925349)) (lf 66528306077753))) (node (node (node (lf 1597587) (lf 3277079) (lf 1597587) (lf 1597587)) (node (lf 16174669997) (lf 1144021519279570988) (lf 16174669997) (lf 16174669997)) (node (lf 51132727140421) (lf 1116992771199516712) (lf 51132727140421) (lf 51132727140421)) (node (lf 1117024664621465828) (lf 6125057699778824273932) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1155085) (lf 3342663) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 1080976073842098252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309215443) (lf 9371846809433940754486) (lf 16309215443) (lf 16309215443)) (node (lf 140203907735727) (lf 90170020102166) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 100615985488007) (lf 3408249) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980091061) (lf 109962706092076) (lf 16980091061) (lf 16980091061)) (node (lf 778267) (lf 1130517865209397262) (lf 778267) (lf 778267)) (node (lf 16980549861) (lf 9076734934150581715000) (lf 16980549861) (lf 16980549861))) (node (node (lf 1035927981061849222) (lf 16644333688) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503794375) (lf 131956428636256) (lf 15503794375) (lf 15503794375)) (node (lf 7852597349) (lf 1130534362313244752) (lf 7852597349) (lf 7852597349)) (lf 136904835801273))) (node (node (node (lf 13221568645) (lf 3309863) (lf 13221568645) (lf 13221568645)) (node (lf 8929043885775664726162) (lf 918833285130903604) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 936861435992506508) (lf 1080981565829988392) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 68727060930661) (lf 6051207674188580175886) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9961448981879698046982) (lf 3359067) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 66524816023593) (lf 1144031966183538774) (lf 66524816023593) (lf 66524816023593)) (node (lf 134154915709076) (lf 8855401035659521736776) (lf 134154915709076) (lf 134154915709076)) (node (lf 1657386792662171728) (lf 7305739405685070168100) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10551960982613777399830) (lf 3408255) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575599) (lf 136351119769646) (lf 12953575599) (lf 12953575599)) (node (lf 8523604055) (lf 1130504671606538262) (lf 8523604055) (lf 8523604055)) (node (lf 69826975031351) (lf 129755526299716) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7181033515) (lf 810734798842003486) (lf 7181033515) (lf 7181033515)) (node (lf 48933166964745) (lf 1116979577059868702) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 1130534364192292972) (lf 16443547845) (lf 16443547845)) (lf 68727329366109))) (node (node (node (lf 4764917767) (lf 3359031) (lf 4764917767) (lf 4764917767)) (node (lf 103915996881045) (lf 1080963977066709046) (lf 103915996881045) (lf 103915996881045)) (node (lf 16040648847) (lf 9150548925446248644652) (lf 16040648847) (lf 16040648847)) (node (lf 130307900154029) (lf 8560036925811680657422) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 149538950184968) (lf 3309923) (lf 149538950184968) (lf 149538950184968)) (node (lf 499755) (lf 1144052856904466556) (lf 499755) (lf 499755)) (node (lf 9076798002144061571270) (lf 9372026971011221946454) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 111830139851395719213236274) (lf 114360215797796) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 417827) (lf 11678277678) (lf 417827) (lf 417827)) (node (lf 1581245) (lf 117659958689846) (lf 1581245) (lf 1581245)) (node (lf 1585320401457348688) (lf 1130534359494672422) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204310192311) (lf 8707908152260916215888) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11611234469) (lf 1144003926154002462) (lf 11611234469) (lf 11611234469)) (node (lf 110514274869385) (lf 7896026205547059920926) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 7231871349203642138632) (lf 15638257863) (lf 15638257863)) (lf 14093884496544365527102)))) (node (node (node (node (lf 1138821) (lf 3178761) (lf 1138821) (lf 1138821)) (node (lf 11745452175) (lf 864785697394393132) (lf 11745452175) (lf 11745452175)) (node (lf 8560262142083443769480) (lf 963864884028997672) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500509225) (lf 7969930263337716285448) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 109960357789828) (lf 3547567) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015777091751) (lf 1080973874818842696) (lf 105015777091751) (lf 105015777091751)) (node (lf 16174948557) (lf 9371810779537410097204) (lf 16174948557) (lf 16174948557)) (node (lf 62129856897071) (lf 130851414065166) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1237015) (lf 3457393) (lf 1237015) (lf 1237015)) (node (lf 4362575925) (lf 13422362664) (lf 4362575925) (lf 4362575925)) (node (lf 15101272265) (lf 1130494775330652172) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028083) (lf 129753513033766) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 30239724216359) (lf 13691805772) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490495621) (lf 139651399532616) (lf 13490495621) (lf 13490495621)) (node (lf 1925351) (lf 16845930564) (lf 1925351) (lf 1925351)) (lf 13872496543863466033208))) (node (node (node (lf 1409359877) (lf 3473695) (lf 1409359877) (lf 1409359877)) (node (lf 16107552940) (lf 864786796906020910) (lf 16107552940) (lf 16107552940)) (node (lf 59928551661581) (lf 1008916274136809512) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117024664621449416) (lf 7969732107153134878732) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 11610988683) (lf 3391821) (lf 11610988683) (lf 11610988683)) (node (lf 9076653869361651826838) (lf 1135019264605519939) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564352149) (lf 9371954895824997842998) (lf 14564352149) (lf 14564352149)) (node (lf 16040943791) (lf 101165136543766) (lf 16040943791) (lf 16040943791))) (node (node (lf 819742003734659206) (lf 3539321) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 131952938975276) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 1130537656418992142) (lf 2056415) (lf 2056415)) (node (lf 9298276040563618513076) (lf 129754720993336) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 57727112241189) (lf 16912769148) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430036103) (lf 136355548954736) (lf 14430036103) (lf 14430036103)) (node (lf 7315693637) (lf 16846028880) (lf 7315693637) (lf 7315693637)) (lf 9187586568371679461560))) (node (node (node (lf 11074183301) (lf 3162411) (lf 11074183301) (lf 11074183301)) (node (lf 31339638464533) (lf 1080971125033140276) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027415751) (lf 1144037459110920232) (lf 14027415751) (lf 14027415751)) (node (lf 62129722466349) (lf 6125057700878335901710) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938911367) (lf 3539291) (lf 96217938911367) (lf 96217938911367)) (node (lf 11511308769138242388008) (lf 1144037461594194016) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 65426915254295) (lf 9372026963314640552008) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107217) (lf 8781478931584518651940) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14966579351) (lf 3539327) (lf 14966579351) (lf 14966579351)) (node (lf 17114325175) (lf 105565196386356) (lf 17114325175) (lf 17114325175)) (node (lf 1843423) (lf 1130533258909286422) (lf 1843423) (lf 1843423)) (node (lf 136905775538391) (lf 8560226107782356140102) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 15772000427) (lf 918823944785068062) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 7379472335485979164702) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 16846274670) (lf 7449944167) (lf 7449944167)) (lf 14020088513050675216444))) (node (node (node (lf 11208302727) (lf 3522871) (lf 11208302727) (lf 11208302727)) (node (lf 9002857885867424759972) (lf 900827140743299136) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1071978771065159822) (lf 8264961095818015064110) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 139104396091597) (lf 91268994875406) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10134659219) (lf 3228009) (lf 10134659219) (lf 10134659219)) (node (lf 516123) (lf 98966650126366) (lf 516123) (lf 516123)) (node (lf 9076798002144061472918) (lf 1130484879457419272) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880275) (lf 8707908128071660404772) (lf 16577880275) (lf 16577880275))) (node (node (lf 1466531) (lf 12080144436) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 138550679928886) (lf 614467) (lf 614467)) (node (lf 15101321425) (lf 1130511270958104632) (lf 15101321425) (lf 15101321425)) (node (lf 9372063017957968232630) (lf 134154378182736) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12684992677) (lf 105564055535656) (lf 12684992677) (lf 12684992677)) (node (lf 128107668906183) (lf 9150449838557864919070) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911015) (lf 9002758780282980319240) (lf 16040911015) (lf 16040911015)) (lf 1148555360443547838)))) (node (node (node (node (lf 1138823) (lf 3326217) (lf 1138823) (lf 1138823)) (node (lf 16040452263) (lf 963864884029186092) (lf 16040452263) (lf 16040452263)) (node (lf 12175328511995280900106) (lf 1008901980485435432) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 108807751456828358694338600) (lf 118756383326216) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1006739467) (lf 3260741) (lf 1006739467) (lf 1006739467)) (node (lf 135802102669479) (lf 1144024264971190307) (lf 135802102669479) (lf 135802102669479)) (node (lf 132505178579145) (lf 9150485879449511854132) (lf 132505178579145) (lf 132505178579145)) (node (lf 13503584177088541540398) (lf 8560027921910960783380) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 47830836371463) (lf 3178869) (lf 47830836371463) (lf 47830836371463)) (node (lf 8389107765) (lf 16107044904) (lf 8389107765) (lf 8389107765)) (node (lf 1117015867454570696) (lf 1130517865075179532) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104664576181) (lf 7305793459875714990136) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88859811120685952352403462) (lf 14362894422) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 136353133035596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 1130533262130511942) (lf 1990891) (lf 1990891)) (lf 136905775554777))) (node (node (node (lf 2483134469) (lf 3195173) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 963865983540813870) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114897932) (lf 1144024264971190312) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726091) (lf 101164465455116) (lf 15906726091) (lf 15906726091))) (node (node (lf 13758472325) (lf 3162451) (lf 13758472325) (lf 13758472325)) (node (lf 31339772813353) (lf 1008923975214694486) (lf 31339772813353) (lf 31339772813353)) (node (lf 16443449541) (lf 9371909865326282195008) (lf 16443449541) (lf 16443449541)) (node (lf 17114718383) (lf 118757322850326) (lf 17114718383) (lf 17114718383))) (node (node (lf 963870386419851398) (lf 3391869) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8523358271) (lf 98967723868206) (lf 8523358271) (lf 8523358271)) (node (lf 137453853360330) (lf 1130512368053829652) (lf 137453853360330) (lf 137453853360330)) (node (lf 66528440377399) (lf 7674737355146901635140) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 31338833158153) (lf 17046683715) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453701) (lf 139654620758136) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 1130537661385048152) (lf 6778560549) (lf 6778560549)) (lf 1024123))) (node (node (node (lf 1006706695) (lf 3457325) (lf 1006706695) (lf 1006706695)) (node (lf 93091568025198314593337364) (lf 1144021519816441908) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027382927) (lf 9297942734051098345516) (lf 14027382927) (lf 14027382927)) (node (lf 110016824881924623630630988) (lf 7674584203072756809742) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 783713206178758790) (lf 3440993) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 136902151184565) (lf 1135039058432458864) (lf 136902151184565) (lf 136902151184565)) (node (lf 103366625961301253300994070) (lf 8265105227498765598796) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16175194321) (lf 7969876235535350530084) (lf 16175194321) (lf 16175194321))) (node (node (lf 1581215) (lf 13087522846) (lf 1581215) (lf 1581215)) (node (lf 1581121) (lf 123157382692916) (lf 1581121) (lf 1581121)) (node (lf 14967038111) (lf 16845668388) (lf 14967038111) (lf 14967038111)) (node (lf 140204444672183) (lf 118760544075846) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1417261) (lf 963877533244899358) (lf 1417261) (lf 1417261)) (node (lf 57730333810761) (lf 6715398556030482104350) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986864231) (lf 78074452492296) (lf 7986864231) (lf 7986864231)) (lf 139105000128748))) (node (node (node (lf 13355835527) (lf 3326265) (lf 13355835527) (lf 13355835527)) (node (lf 9002857885867424645268) (lf 963875879145463872) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750395977) (lf 9298077843139431333934) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590573) (lf 7674728318260832927758) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161207443) (lf 3178861) (lf 14161207443) (lf 14161207443)) (node (lf 1564861) (lf 112160789856286) (lf 1564861) (lf 1564861)) (node (lf 66526963769431) (lf 1130511267736879112) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007157) (lf 129753378816036) (lf 2007157) (lf 2007157))) (node (node (lf 88255274378863047984037892) (lf 12214362166) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 117660629778496) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 1130533261190987832) (lf 942181) (lf 942181)) (node (lf 2039929) (lf 130857453863016) (lf 2039929) (lf 2039929))) (node (node (lf 15906218125) (lf 112161125400616) (lf 15906218125) (lf 15906218125)) (node (lf 114912455598217) (lf 9150503881753393463326) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 7674674271766769500168) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 61026049810471) (lf 131954482479144) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311039013001) (lf 9371909846634584522782) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129454227529) (lf 8560172030501967134728) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (node (lf 30239992635415) (lf 1135014321366990912) (lf 30239992635415) (lf 30239992635415)) (node (lf 7583965261) (lf 8855446057362144362542) (lf 7583965261) (lf 7583965261)) (node (lf 8855504637150434525356) (lf 8560226076996030562318) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12147925139) (lf 3162479) (lf 12147925139) (lf 12147925139)) (node (lf 1564843) (lf 138549069316126) (lf 1564843) (lf 1564843)) (node (lf 1549304248956297288) (lf 1130533257969762312) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 66528306044981) (lf 101166210285606) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 125906229436549) (lf 13087801408) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681079912863791333380) (lf 139650862661696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942147) (lf 1130517868833275972) (lf 942147) (lf 942147)) (lf 66528440295481))) (node (node (node (lf 1335435) (lf 3490065) (lf 1335435) (lf 1335435)) (node (lf 131403384938639) (lf 1135001675037114412) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663115) (lf 900819985864507432) (lf 1663115) (lf 1663115)) (node (lf 136904835899593) (lf 6051171644292049518604) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476787339) (lf 3227975) (lf 11476787339) (lf 11476787339)) (node (lf 105015642742935) (lf 1008918473160097859) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761491) (lf 7896107283534492270646) (lf 1761491) (lf 1761491)) (node (lf 16175194343) (lf 7305649325995941199894) (lf 16175194343) (lf 16175194343))) (node (node (lf 100615985488019) (lf 3228023) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980123837) (lf 98967589650476) (lf 16980123837) (lf 16980123837)) (node (lf 761883) (lf 1130538755796418572) (lf 761883) (lf 761883)) (node (lf 16712114405) (lf 108863999754296) (lf 16712114405) (lf 16712114405))) (node (node (lf 819750800901554310) (lf 16107462768) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821732469624815622) (lf 136353804124246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 1130522267685158992) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 136905641238745))) (node (node (node (lf 9463472261) (lf 3162407) (lf 9463472261) (lf 9463472261)) (node (lf 16308936883) (lf 900818892459933748) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323533) (lf 1135019264605519912) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930667) (lf 129751768203276) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3154239499) (lf 3178841) (lf 3154239499) (lf 3154239499)) (node (lf 35737953542185) (lf 1135024762163740739) (lf 35737953542185) (lf 35737953542185)) (node (lf 118761350267028) (lf 9150503904843137646664) (lf 118761350267028) (lf 118761350267028)) (node (lf 62129856913489) (lf 8707610890496253411364) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 34636696838159) (lf 3539325) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341871) (lf 117659421818926) (lf 8523341871) (lf 8523341871)) (node (lf 6510338135) (lf 1130538756333289492) (lf 6510338135) (lf 6510338135)) (node (lf 69826975260727) (lf 114362363281476) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10920940896786378440712) (lf 783715955963707422) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57729796874311) (lf 918821190502776862) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 1130537662458789992) (lf 16443613413) (lf 16443613413)) (lf 2056435))) (node (node (node (lf 2617368583) (lf 3506479) (lf 2617368583) (lf 2617368583)) (node (lf 101716973625493) (lf 963870386754863158) (lf 101716973625493) (lf 101716973625493)) (node (lf 13624729743) (lf 9371846803936382615596) (lf 13624729743) (lf 13624729743)) (node (lf 132507057873069) (lf 7231871352502177021966) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 149534520999944) (lf 3162467) (lf 149534520999944) (lf 149534520999944)) (node (lf 136352328261812) (lf 1144050655733727352) (lf 136352328261812) (lf 136352328261812)) (node (lf 135804250415255) (lf 8855446079352376918102) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367919587536) (lf 8560181053094384680996) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 303139) (lf 11543273516) (lf 303139) (lf 303139)) (node (lf 175926223028280) (lf 105565330604086) (lf 175926223028280) (lf 175926223028280)) (node (lf 12986944728738600517712) (lf 1130522264866586662) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310421687) (lf 8560262142076933308496) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 11068532857727317475340) (lf 1134996726899245086) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912455614661) (lf 7527082316872943042590) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 7305649318299359805448) (lf 6912794663) (lf 6912794663)) (lf 69826975227999)))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 11142328842320922066958) (lf 139646432993320) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 7969930299079227113608) (lf 9150666011339979096094) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642313) (lf 8560181037701221892104) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9740205152082650513412) (lf 3473729) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 93696104730989123407855654) (lf 963880277192015907) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7584096337) (lf 7379517383576880857140) (lf 7584096337) (lf 7584096337)) (node (lf 1957999) (lf 118756785979406) (lf 1957999) (lf 1957999))) (node (node (lf 1220741) (lf 3342703) (lf 1220741) (lf 1220741)) (node (lf 2056363) (lf 12080021544) (lf 2056363) (lf 2056363)) (node (lf 123709622509769) (lf 16845438984) (lf 123709622509769) (lf 123709622509769)) (node (lf 13724936103172250681396) (lf 114360350015526) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1026919682161262724) (lf 13690830883) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125907840344261) (lf 131954818023496) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 1130534361507938372) (lf 1990885) (lf 1990885)) (lf 66528305946681))) (node (node (node (lf 7158066364012550996100) (lf 3293463) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16174817455) (lf 810743594935025710) (lf 16174817455) (lf 16174817455)) (node (lf 59928820162629) (lf 1144014369366392872) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080992019110461640) (lf 6789140486433576091660) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5167489035) (lf 3457353) (lf 5167489035) (lf 5167489035)) (node (lf 9076653869361651925158) (lf 1117004868713644108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134419) (lf 8265060179407863906358) (lf 14430134419) (lf 14430134419)) (node (lf 16175194287) (lf 6789149499130388987926) (lf 16175194287) (lf 16175194287))) (node (node (lf 118208171532423) (lf 3424633) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548461) (lf 112161729380396) (lf 1548461) (lf 1548461)) (node (lf 104576584825608356753915930) (lf 1130522263255973902) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664461493) (lf 114361557975096) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8486322024707295297670) (lf 16643981379) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512007) (lf 136354475212896) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 1130537660848177232) (lf 7047258181) (lf 7047258181)) (lf 1121531563521933528))) (node (node (node (lf 10000375941) (lf 3326247) (lf 10000375941) (lf 10000375941)) (node (lf 1482805) (lf 963877534721294388) (lf 1482805) (lf 1482805)) (node (lf 1062963875027697804) (lf 1117010363385823272) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 62129722662989) (lf 6124994650483552600078) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 96217938911371) (lf 3391835) (lf 96217938911371) (lf 96217938911371)) (node (lf 11511308769138242404404) (lf 1080987063388209219) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1761367) (lf 9150548940839411433544) (lf 1761367) (lf 1761367)) (node (lf 1657386792662138960) (lf 7969822192339821985828) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10551960982613777399822) (lf 3441023) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114341567) (lf 138550143057966) (lf 17114341567) (lf 17114341567)) (node (lf 6376054815) (lf 1130517865746268182) (lf 6376054815) (lf 6376054815)) (node (lf 113039213253971786519593014) (lf 130855037943876) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 90068884478223274941366282) (lf 819744752982736926) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259986953) (lf 1134993975837786142) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 1130537662727225452) (lf 16443547813) (lf 16443547813)) (lf 68727329366077))) (node (node (node (lf 4765048839) (lf 3408183) (lf 4765048839) (lf 4765048839)) (node (lf 134702859460773) (lf 1080963973643788342) (lf 134702859460773) (lf 134702859460773)) (node (lf 1071978771065159878) (lf 7379508373079091216430) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 139104396091621) (lf 8781397854696597929998) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1543675923) (lf 3342691) (lf 1543675923) (lf 1543675923)) (node (lf 499739) (lf 10603528222) (lf 499739) (lf 499739)) (node (lf 8191327264458147414166) (lf 2056219) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577896691) (lf 8560262117887677497380) (lf 16577896691) (lf 16577896691))) (node (node (lf 1351843) (lf 11677491246) (lf 1351843) (lf 1351843)) (node (lf 1581241) (lf 123157516910646) (lf 1581241) (lf 1581241)) (node (lf 1585320401457315920) (lf 1130537658029604902) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 135805189939383) (lf 9076843033735778336848) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11611234445) (lf 1144021518340046878) (lf 11611234445) (lf 11611234445)) (node (lf 119311039013063) (lf 8264961087021922041886) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638257831) (lf 7305658325498614562824) (lf 15638257831) (lf 15638257831)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 1204357) (lf 1204357)) (node (lf 16040452267) (lf 900827139401121836) (lf 16040452267) (lf 16040452267)) (node (lf 8560262142083443753096) (lf 810743593928343592) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205487820872) (lf 8560226073697495678984) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 109960357789828) (lf 3178821) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015777091735) (lf 1117002671837872200) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101206729) (lf 7527172400960118521908) (lf 15101206729) (lf 15101206729)) (node (lf 69826572574767) (lf 6789140490831622602772) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 30238650327059) (lf 3482023) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362575917) (lf 13690830888) (lf 4362575917) (lf 4362575917)) (node (lf 16711950553) (lf 1130504670935449612) (lf 16711950553) (lf 16711950553)) (node (lf 16712114419) (lf 130853024677926) (lf 16712114419) (lf 16712114419))) (node (node (lf 56628540153895) (lf 14362001443) (lf 56628540153895) (lf 56628540153895)) (node (lf 15369609413) (lf 117661435084876) (lf 15369609413) (lf 15369609413)) (node (lf 1990887) (lf 1130517868967493702) (lf 1990887) (lf 1990887)) (lf 13872496543862660726840))) (node (node (node (lf 2483101701) (lf 3490079) (lf 2483101701) (lf 2483101701)) (node (lf 131954281660588) (lf 900827139535339566) (lf 131954281660588) (lf 131954281660588)) (node (lf 100344827939109294114947140) (lf 1080973869248479272) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 8560027917512914272268) (lf 7449976939) (lf 7449976939))) (node (node (lf 13758472331) (lf 3457357) (lf 13758472331) (lf 13758472331)) (node (lf 9076653868811560468630) (lf 1135019269370642508) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443400389) (lf 9298059838636526469184) (lf 16443400389) (lf 16443400389)) (node (lf 17114718439) (lf 107762206408726) (lf 17114718439) (lf 17114718439))) (node (node (lf 963857191810515078) (lf 3187075) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592311) (lf 136350985551916) (lf 4362592311) (lf 4362592311)) (node (lf 1728715) (lf 16845488142) (lf 1728715) (lf 1728715)) (node (lf 2023543) (lf 130854232637496) (lf 2023543) (lf 2023543))) (node (node (lf 31338833174537) (lf 16912449603) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503777927) (lf 138554572243056) (lf 15503777927) (lf 15503777927)) (node (lf 7315693605) (lf 1130531064315183192) (lf 7315693605) (lf 7315693605)) (lf 1121531562716496056))) (node (node (node (lf 13221666949) (lf 3195179) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864357) (lf 1116991674574110772) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040730827) (lf 1117024657037197352) (lf 16040730827) (lf 16040730827)) (node (lf 68726792429645) (lf 6789140487533087719438) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10671480967) (lf 3318163) (lf 10671480967) (lf 10671480967)) (node (lf 106115288719541) (lf 1117024657037197347) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426781003799) (lf 9298276015816687157320) (lf 65426781003799) (lf 65426781003799)) (node (lf 16175194349) (lf 9002839860469435924516) (lf 16175194349) (lf 16175194349))) (node (node (lf 12819095695) (lf 131954482479139) (lf 12819095695) (lf 12819095695)) (node (lf 12819226783) (lf 109963242962996) (lf 12819226783) (lf 12819226783)) (node (lf 17114603743) (lf 1130537656955863062) (lf 17114603743) (lf 17114603743)) (node (lf 136905775538359) (lf 8707800060372300988486) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 11745452171) (lf 918841536971112478) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745221) (lf 7527046288075924013086) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815079) (lf 1130538762775740532) (lf 7986815079) (lf 7986815079)) (lf 14020088513050138345532))) (node (node (node (lf 13355786375) (lf 3178809) (lf 13355786375) (lf 13355786375)) (node (lf 9002857885867424759956) (lf 918839888039215168) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1071978771065127054) (lf 9371765740242601426990) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 139104396091565) (lf 7674674275065304383502) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12013707411) (lf 3260777) (lf 12013707411) (lf 12013707411)) (node (lf 1007679) (lf 100066161770526) (lf 1007679) (lf 1007679)) (node (lf 9076798001593970114710) (lf 1130485978969063432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880243) (lf 9003056033251550101540) (lf 16577880243) (lf 16577880243))) (node (node (lf 1351717) (lf 13087703092) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 139650191573046) (lf 680003) (lf 680003)) (node (lf 15101272273) (lf 1130512370469748792) (lf 15101272273) (lf 15101272273)) (node (lf 9150697582724241866934) (lf 129756868477016) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11611185293) (lf 109962102112296) (lf 11611185293) (lf 11611185293)) (node (lf 119310502125705) (lf 7896107270340352737310) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 91268592222216) (lf 16577781959) (lf 16577781959)) (lf 1148555359906676926)))) (node (node (node (node (lf 1204359) (lf 3162383) (lf 1204359) (lf 1204359)) (node (lf 12819226767) (lf 963877534184423468) (lf 12819226767) (lf 12819226767)) (node (lf 1679563) (lf 1116988373152940072) (lf 1679563) (lf 1679563)) (node (lf 136905372803303) (lf 127552476479496) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2885804043) (lf 3293509) (lf 2885804043) (lf 2885804043)) (node (lf 135802102669463) (lf 1144024264971190339) (lf 135802102669463) (lf 135802102669463)) (node (lf 132506252353741) (lf 9298059832039456702516) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735787) (lf 90169885884436) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 47832447049751) (lf 3195253) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107757) (lf 16643981352) (lf 8389107757) (lf 8389107757)) (node (lf 778333) (lf 1130522263121756172) (lf 778333) (lf 778333)) (node (lf 16443662517) (lf 7674728341350577111096) (lf 16443662517) (lf 16443662517))) (node (node (lf 100617059360903) (lf 15033720928) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 138552156323916) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 1130534361642156102) (lf 1925315) (lf 1925315)) (lf 136905775554745))) (node (node (node (lf 4630618117) (lf 3227941) (lf 4630618117) (lf 4630618117)) (node (lf 3691421747) (lf 1008901984982138926) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323595) (lf 963882476215304232) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943819) (lf 107761535320076) (lf 16040943819) (lf 16040943819))) (node (node (lf 13758734477) (lf 3359063) (lf 13758734477) (lf 13758734477)) (node (lf 66524279136309) (lf 1008923970718318659) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564237461) (lf 9371954901322555981888) (lf 14564237461) (lf 14564237461)) (node (lf 9372026984762366017710) (lf 6789149506826970382372) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 253979) (lf 3416479) (lf 253979) (lf 253979)) (node (lf 4228309039) (lf 100067235512366) (lf 4228309039) (lf 4228309039)) (node (lf 6510321741) (lf 1130517865612050452) (lf 6510321741) (lf 6510321741)) (node (lf 69827109511255) (lf 8560181070686570725444) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 57728185999397) (lf 17047249022) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166964805) (lf 139654889193596) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906709733) (lf 1130538760896692312) (lf 15906709733) (lf 15906709733)) (lf 1040507))) (node (node (node (lf 1543577607) (lf 3522861) (lf 1543577607) (lf 1543577607)) (node (lf 101716973740197) (lf 864791194952532022) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040845521) (lf 9371729710346070769708) (lf 16040845521) (lf 16040845521)) (node (lf 110016382146554406048989228) (lf 7969732108252646506510) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1006739465) (lf 3473761) (lf 1006739465) (lf 1006739465)) (node (lf 105565532897460) (lf 1135039055815114819) (lf 105565532897460) (lf 105565532897460)) (node (lf 119311441748167) (lf 8855401037858544992332) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507057856721) (lf 8560172045895129923620) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1843359) (lf 1335336) (lf 1843359) (lf 1843359)) (node (lf 1441187619047702584) (lf 131953475846196) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2089183) (lf 1130504672680280102) (lf 2089183) (lf 2089183)) (node (lf 136905775440087) (lf 127556637229126) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 59926403964965) (lf 1008895937332641822) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933703852041) (lf 7379481342685233922078) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927751) (lf 82472499068936) (lf 7449927751) (lf 7449927751)) (lf 139105000128700))) (node (node (node (lf 11208417415) (lf 3359035) (lf 11208417415) (lf 11208417415)) (node (lf 1499191) (lf 1008911876090257472) (lf 1499191) (lf 1499191)) (node (lf 62127843418185) (lf 9371864819434403758126) (lf 62127843418185) (lf 62127843418185)) (node (lf 130307497500845) (lf 107761669537806) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 945853788350218387) (lf 3195245) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1548467) (lf 117658348077086) (lf 1548467) (lf 1548467)) (node (lf 66526426882121) (lf 1130512367248523272) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727597867123) (lf 130852890460196) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 88255274414891845003001860) (lf 13087719478) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1728707) (lf 123158187999296) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 1130537659237564472) (lf 942183) (lf 942183)) (node (lf 66528440393833) (lf 134156257230956) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 130303739076749) (lf 112163272884264) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906181) (lf 8265105202209998159902) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 8560117987306438590472) (lf 1908841) (lf 1908841)) (lf 3195139))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 61026049777679) (lf 138549404860456) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035209) (lf 8855446048566051340318) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500738633) (lf 9002893888271801679880) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2751537159) (lf 3375425) (lf 2751537159) (lf 2751537159)) (node (lf 65424633258007) (lf 1144019869408149568) (lf 65424633258007) (lf 65424633258007)) (node (lf 62128917192777) (lf 9150593962542034059310) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368015970476) (lf 8781587005880947834894) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1220755) (lf 3211631) (lf 1220755) (lf 1220755)) (node (lf 2056383) (lf 139648580960286) (lf 2056383) (lf 2056383)) (node (lf 15101272279) (lf 1130534357481406472) (lf 15101272279) (lf 15101272279)) (node (lf 68727329300533) (lf 107763280150566) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 810742502000967812) (lf 13423108168) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11953940559313576148996) (lf 112163608428616) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 106994141370981130044981282) (lf 1130522266879852612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 66528440164409))) (node (node (node (lf 1597579) (lf 3522833) (lf 1597579) (lf 1597579)) (node (lf 8781505959233624260750) (lf 1135014320024813612) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679437) (lf 963870381587218472) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 6051198665889813790732) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624270987) (lf 3260743) (lf 13624270987) (lf 13624270987)) (node (lf 135802505322663) (lf 1080976071694614604) (lf 135802505322663) (lf 135802505322663)) (node (lf 1990867) (lf 8265042165009354391606) (lf 1990867) (lf 1990867)) (node (lf 132507192058031) (lf 8560027923010472411158) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118208171532435) (lf 3252619) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058221) (lf 100067101294636) (lf 12685058221) (lf 12685058221)) (node (lf 778323) (lf 16845471756) (lf 778323) (lf 778323)) (node (lf 136905641205941) (lf 7969930289725995352120) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1035927981531652258) (lf 16107044931) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027736550504384708614) (lf 138552827412566) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876069) (lf 1130531063778312272) (lf 1876069) (lf 1876069)) (lf 136905641238713))) (node (node (node (lf 10000343173) (lf 3211559) (lf 10000343173) (lf 10000343173)) (node (lf 12282388627) (lf 900827139937992756) (lf 12282388627) (lf 12282388627)) (node (lf 130305886822541) (lf 1144026463994478632) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478797) (lf 135249326424076) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3154370575) (lf 3211609) (lf 3154370575) (lf 3154370575)) (node (lf 66524816023605) (lf 1144031964036055126) (lf 66524816023605) (lf 66524816023605)) (node (lf 134154915823764) (lf 9298077857433082495048) (lf 134154915823764) (lf 134154915823764)) (node (lf 62129722695761) (lf 91270471270436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 52228882882575) (lf 3359103) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341855) (lf 123156980039726) (lf 8523341855) (lf 8523341855)) (node (lf 8523620447) (lf 16845537300) (lf 8523620447) (lf 8523620447)) (node (lf 69826975162455) (lf 118760409858116) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1400875) (lf 783713201077731358) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 1008893184392364062) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 1130538761970434152) (lf 15906676933) (lf 15906676933)) (lf 2056427))) (node (node (node (lf 4764852231) (lf 3391797) (lf 4764852231) (lf 4764852231)) (node (lf 134702591025317) (lf 1008906383028650038) (lf 134702591025317) (lf 134702591025317)) (node (lf 16040681615) (lf 9298077842039919706156) (lf 16040681615) (lf 16040681615)) (node (lf 139104127639757) (lf 7674593210272011567118) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 149538950201356) (lf 3195235) (lf 149538950201356) (lf 149538950201356)) (node (lf 516157) (lf 1144052854756982908) (lf 516157) (lf 516157)) (node (lf 135804116164807) (lf 9371954913417183887446) (lf 135804116164807) (lf 135804116164807)) (node (lf 1990771) (lf 8707755005684329529380) (lf 1990771) (lf 1990771))) (node (node (lf 319523) (lf 13087637548) (lf 319523) (lf 319523)) (node (lf 175926223011896) (lf 109963377180726) (lf 175926223011896) (lf 175926223011896)) (node (lf 12986944728738600517712) (lf 1130531060959739942) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310323415) (lf 9076770976141740277840) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 11068532865973856059404) (lf 1134993975838007326) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119310502125765) (lf 8264952079822667284510) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040927463) (lf 90169080578056) (lf 16040927463) (lf 16040927463)) (lf 14093884496544902529086)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328850567594852366) (lf 139651063988264) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8560226109437932765320) (lf 9372026940224896368670) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642281) (lf 9002902895471056437256) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9195012228) (lf 3506497) (lf 9195012228) (lf 9195012228)) (node (lf 93696104730989123407855638) (lf 963880282359513160) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027432137) (lf 9150404814656219037748) (lf 14027432137) (lf 14027432137)) (node (lf 62129856929839) (lf 127552879132686) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1482901) (lf 3375473) (lf 1482901) (lf 1482901)) (node (lf 1126004373065187498) (lf 12214255656) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 136904298930391) (lf 1130481581190922252) (lf 136904298930391) (lf 136904298930391)) (node (lf 13724918087124272316468) (lf 118758396592166) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 8412526040113556504708) (lf 13691543628) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342661) (lf 136352864600136) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 1130537660042870852) (lf 1876163) (lf 1876163)) (lf 66527500640313))) (node (node (node (lf 1089541) (lf 3359007) (lf 1089541) (lf 1089541)) (node (lf 16174817453) (lf 819750800632234030) (lf 16174817453) (lf 16174817453)) (node (lf 44535388872717) (lf 918844280247222312) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117020816129425608) (lf 7231862344203410636812) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5167489029) (lf 3162443) (lf 5167489029) (lf 5167489029)) (node (lf 9076653869361651925142) (lf 1117004865827602499) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564352197) (lf 9150548930943806783542) (lf 14564352197) (lf 14564352197)) (node (lf 17114718443) (lf 7674593214670058078230) (lf 17114718443) (lf 17114718443))) (node (node (lf 118209782210711) (lf 3449251) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091053) (lf 117659287601196) (lf 16980091053) (lf 16980091053)) (node (lf 1827027) (lf 1130531059349127182) (lf 1827027) (lf 1827027)) (node (lf 16980549813) (lf 118759604551736) (lf 16980549813) (lf 16980549813))) (node (node (lf 31338833174565) (lf 16644595832) (lf 31338833174565) (lf 31338833174565)) (node (lf 118210990497927) (lf 138553498501216) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258149) (lf 1130538760359821392) (lf 7047258149) (lf 7047258149)) (lf 1121531563521933496))) (node (node (node (lf 11074117765) (lf 3424553) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864371) (lf 1008905283517022260) (lf 64325255864371) (lf 64325255864371)) (node (lf 1062962225558880396) (lf 1144031961552699432) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68727060930637) (lf 7674521152677973508110) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671480971) (lf 3440987) (lf 10671480971) (lf 10671480971)) (node (lf 11511308765289750364200) (lf 1117015863829921888) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 65426915254343) (lf 9371909869724328706120) (lf 65426915254343) (lf 65426915254343)) (node (lf 1657386792527921232) (lf 8560118002699601379364) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10671546511) (lf 3473791) (lf 10671546511) (lf 10671546511)) (node (lf 12819292335) (lf 139649654702126) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 1130522263792844822) (lf 8523603999) (lf 8523603999)) (node (lf 113038991888536552793096246) (lf 134153572876356) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 11745468587) (lf 864780749256523806) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852101) (lf 1144001175226744862) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369543845) (lf 16846258284) (lf 15369543845) (lf 15369543845)) (lf 14020088513050675347548))) (node (node (node (lf 9597689991) (lf 3424567) (lf 9597689991) (lf 9597689991)) (node (lf 134702322458773) (lf 1135007172595253302) (lf 134702322458773) (lf 134702322458773)) (node (lf 999913480043151502) (lf 8264952088618760306734) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 132507057823949) (lf 9002758783581515202574) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3422740499) (lf 3178857) (lf 3422740499) (lf 3422740499)) (node (lf 1007677) (lf 94568603549726) (lf 1007677) (lf 1007677)) (node (lf 9076798002144061571222) (lf 1130480481410842632) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443662547) (lf 8707836070477622345764) (lf 16443662547) (lf 16443662547))) (node (node (lf 1368227) (lf 13087653934) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 131953610063926) (lf 565315) (lf 565315)) (node (lf 1585320401323098192) (lf 1130538757541249062) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9372063017957968363734) (lf 127557308317776) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 15906218155) (lf 107213926793256) (lf 15906218155) (lf 15906218155)) (node (lf 128107132035271) (lf 9150404802561591132190) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 7674593206973476683784) (lf 16577847527) (lf 16577847527)) (lf 1148555360443678942)))) (node (node (node (node (lf 1335429) (lf 3260681) (lf 1335429) (lf 1335429)) (node (lf 12819226791) (lf 918841537910636588) (lf 12819226791) (lf 12819226791)) (node (lf 1663051) (lf 819750793317302312) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820840) (lf 8707800026287440527368) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13422895238) (lf 3195205) (lf 13422895238) (lf 13422895238)) (node (lf 135802505339063) (lf 1135017068199903304) (lf 135802505339063) (lf 135802505339063)) (node (lf 16174948553) (lf 7896107282434980642868) (lf 16174948553) (lf 16174948553)) (node (lf 110621361578709332567834670) (lf 7231862348601457147924) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 47830836371475) (lf 3506545) (lf 47830836371475) (lf 47830836371475)) (node (lf 8389140541) (lf 14362001448) (lf 8389140541) (lf 8389140541)) (node (lf 16711885001) (lf 1130511268005314572) (lf 16711885001) (lf 16711885001)) (node (lf 136905641320629) (lf 134151559610406) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 88859811084653856798556166) (lf 14362632278) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758931077) (lf 123158993305676) (lf 13758931077) (lf 13758931077)) (node (lf 1892547) (lf 1130522267014070342) (lf 1892547) (lf 1892547)) (lf 13872496542763149099064))) (node (node (node (lf 4630585349) (lf 3522847) (lf 4630585349) (lf 4630585349)) (node (lf 16107700398) (lf 918829992434565166) (lf 16107700398) (lf 16107700398)) (node (lf 100344827885064449117683724) (lf 1117002666804314152) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960491) (lf 8781388846397831544844) (lf 7449960491) (lf 7449960491))) (node (node (lf 112711552835723) (lf 3490125) (lf 112711552835723) (lf 112711552835723)) (node (lf 1515577) (lf 1144026466477916236) (lf 1515577) (lf 1515577)) (node (lf 14161584277) (lf 9150503900445091135552) (lf 14161584277) (lf 14161584277)) (node (lf 140203773452463) (lf 108861718052886) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 963870386419851410) (lf 3219847) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362592303) (lf 138550008840236) (lf 4362592303) (lf 4362592303)) (node (lf 2056403) (lf 1130494775867523092) (lf 2056403) (lf 2056403)) (node (lf 69827109511283) (lf 134152767569976) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 57728185999399) (lf 16913031292) (lf 57728185999399) (lf 57728185999399)) (node (lf 8486466154191170060422) (lf 139654083887216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564549) (lf 1130533263338471512) (lf 7852564549) (lf 7852564549)) (lf 1121530463204868280))) (node (node (node (lf 13221798021) (lf 3375405) (lf 13221798021) (lf 13221798021)) (node (lf 64325255864341) (lf 1116999922052169780) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027415695) (lf 1144046255204073512) (lf 14027415695) (lf 14027415695)) (node (lf 68726792429613) (lf 7231862345302922264590) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11745222791) (lf 3375457) (lf 11745222791) (lf 11745222791)) (node (lf 136901614297269) (lf 1117024659922944112) (lf 136901614297269) (lf 136901614297269)) (node (lf 65426780905495) (lf 9372062992111659581512) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192074449) (lf 9076626836764408348708) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14966841503) (lf 10940039198) (lf 14966841503) (lf 14966841503)) (node (lf 17114325167) (lf 112162266251316) (lf 17114325167) (lf 17114325167)) (node (lf 1827031) (lf 10067337238) (lf 1827031) (lf 1827031)) (node (lf 140204444672231) (lf 8781587036667273412678) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 15772016811) (lf 963859941058854942) (lf 15772016811) (lf 15772016811)) (node (lf 48933166948361) (lf 8264916051025648255006) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 16846323828) (lf 7047274567) (lf 7047274567)) (lf 114852565098911132447113276))) (node (node (node (lf 10134610055) (lf 3211577) (lf 10134610055) (lf 10134610055)) (node (lf 9002839869819446395028) (lf 918841539252813888) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1071978770662473870) (lf 8265006131814288850990) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507057627309) (lf 9002839848374808018958) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161191059) (lf 3309929) (lf 14161191059) (lf 14161191059)) (node (lf 417835) (lf 105563719991326) (lf 417835) (lf 417835)) (node (lf 1777753) (lf 1130494775062216712) (lf 1777753) (lf 1777753)) (node (lf 16309182643) (lf 9076843009546522525732) (lf 16309182643) (lf 16309182643))) (node (node (lf 29140078370853) (lf 12214255651) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 109964048269376) (lf 1614019) (lf 1614019)) (node (lf 123709958062288) (lf 1130522266074546232) (lf 123709958062288) (lf 123709958062288)) (node (lf 9372063017957162926262) (lf 134154915053656) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 15906218149) (lf 109964249595944) (lf 15906218149) (lf 15906218149)) (node (lf 128106595147913) (lf 9371846796239801221150) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 7231952413996934955016) (lf 16577781927) (lf 16577781927)) (lf 9408965512754617893054)))) (node (node (node (node (lf 1335431) (lf 3375377) (lf 1335431) (lf 1335431)) (node (lf 16040583343) (lf 1080958479508570156) (lf 16040583343) (lf 16040583343)) (node (lf 15772262603) (lf 1135002771930857512) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404873) (lf 129751499767816) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5033287691) (lf 3342661) (lf 5033287691) (lf 5033287691)) (node (lf 100617327796375) (lf 1144024269602144328) (lf 100617327796375) (lf 100617327796375)) (node (lf 132506252353737) (lf 9371846808334429126708) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194347) (lf 101165002326036) (lf 16175194347) (lf 16175194347))) (node (node (lf 10256632915856606773254) (lf 3228021) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559221) (lf 16912449576) (lf 12953559221) (lf 12953559221)) (node (lf 761939) (lf 1130531059214909452) (lf 761939) (lf 761939)) (node (lf 139104933028069) (lf 8560172056890246201400) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 127005875364007) (lf 15033172035) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736550504451858498) (lf 139651667968076) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925283) (lf 1130537660177088582) (lf 1925283) (lf 1925283)) (lf 136905775456473))) (node (node (node (lf 2483200005) (lf 3260709) (lf 2483200005) (lf 2483200005)) (node (lf 7717969971) (lf 1080959575597277230) (lf 7717969971) (lf 7717969971)) (node (lf 112713566560397) (lf 1008918473160097832) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 8707800028486463782924) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828891447050372) (lf 3424599) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737953558569) (lf 1080981565829988419) (lf 35737953558569) (lf 35737953558569)) (node (lf 16443449493) (lf 9372062987713613070400) (lf 16443449493) (lf 16443449493)) (node (lf 1974385) (lf 7305658340891777351716) (lf 1974385) (lf 1974385))) (node (node (lf 1220749) (lf 3441021) (lf 1220749) (lf 1220749)) (node (lf 4228309023) (lf 105564793733166) (lf 4228309023) (lf 4228309023)) (node (lf 8389402717) (lf 1130522263658627092) (lf 8389402717) (lf 8389402717)) (node (lf 69827109511223) (lf 108864805060676) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 57727112224777) (lf 89620801191966) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 783713199668396062) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 16846094424) (lf 16443580645) (lf 16443580645)) (lf 1007731))) (node (node (node (lf 2617319431) (lf 3359023) (lf 2617319431) (lf 2617319431)) (node (lf 99517816152213) (lf 900819991971561526) (lf 99517816152213) (lf 99517816152213)) (node (lf 14966988943) (lf 7084360466799689891884) (lf 14966988943) (lf 14966988943)) (node (lf 110016824868412175078228012) (lf 8560027918612425900046) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5435940877) (lf 3490145) (lf 5435940877) (lf 5435940877)) (node (lf 1116998273120780468) (lf 1135039060579942512) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 122610110881991) (lf 9150548943038434689100) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175177961) (lf 8707745998485074772004) (lf 16175177961) (lf 16175177961))) (node (node (lf 15101075615) (lf 548904) (lf 15101075615) (lf 15101075615)) (node (lf 1441187619047702584) (lf 136351522422836) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826975) (lf 1130511269750145062) (lf 1826975) (lf 1826975)) (node (lf 136905775440055) (lf 129755660517446) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 59926403915789) (lf 1080953531370700830) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 7895990176750040891422) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 6125057697579801018376) (lf 7449927719) (lf 7449927719)) (lf 139105000063164))) (node (node (node (lf 13355901063) (lf 3391803) (lf 13355901063) (lf 13355901063)) (node (lf 31339772698647) (lf 1080969474624847936) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436448841) (lf 8265105211006091182126) (lf 5436448841) (lf 5436448841)) (node (lf 139104127393965) (lf 7674737325460087685134) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1220629) (lf 3244397) (lf 1220629) (lf 1220629)) (node (lf 1548459) (lf 123155906297886) (lf 1548459) (lf 1548459)) (node (lf 66526963769417) (lf 1130517864806744072) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528306159669) (lf 134151425392676) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 88255274414894044026257412) (lf 12885426211) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1613893) (lf 131954281152576) (lf 1613893) (lf 1613893)) (node (lf 843843) (lf 1130538758749208632) (lf 843843) (lf 843843)) (node (lf 66528440393817) (lf 135255768875116) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8707709974640019669132) (lf 117658683621416) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502109321) (lf 8855401012569777553438) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642343) (lf 101164197019656) (lf 66528037642343) (lf 66528037642343)) (lf 3219847))))) (node (node (node (node (node (lf 286727) (lf 3449251) (lf 286727) (lf 286727)) (node (lf 11142112669538808283150) (lf 138551552344104) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128107668906121) (lf 9150593953745941037086) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500738601) (lf 107761266884616) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 4899020807) (lf 3408193) (lf 4899020807) (lf 4899020807)) (node (lf 65424633159703) (lf 918844280247222339) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510223433) (lf 9371954891426951331886) (lf 6510223433) (lf 6510223433)) (node (lf 9298226494919463764140) (lf 9076734911060837531662) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12147925139) (lf 3244399) (lf 12147925139) (lf 12147925139)) (node (lf 1466539) (lf 11543085096) (lf 1466539) (lf 1466539)) (node (lf 14564384969) (lf 1130537656016338952) (lf 14564384969) (lf 14564384969)) (node (lf 13724936103172250681444) (lf 7674737338654227218470) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1026919682631049378) (lf 13422362691) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11953940561512599404548) (lf 117661166649416) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892581) (lf 1130531062973005892) (lf 1892581) (lf 1892581)) (lf 66528306077785))) (node (node (node (lf 1335443) (lf 3277077) (lf 1335443) (lf 1335443)) (node (lf 12953444525) (lf 1144008874291871788) (lf 12953444525) (lf 12953444525)) (node (lf 44535388921925) (lf 1008906378532012072) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150666052579048063176) (lf 6051207673089068548108) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 909820592747806859) (lf 3293511) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 135801968320663) (lf 1080976068271767619) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728659) (lf 9298059833138968330294) (lf 1728659) (lf 1728659)) (node (lf 17114734831) (lf 8707601875600417259542) (lf 17114734831) (lf 17114734831))) (node (node (lf 118209782145171) (lf 3309943) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548469) (lf 105564659515436) (lf 1548469) (lf 1548469)) (node (lf 778315) (lf 1130494775464869902) (lf 778315) (lf 778315)) (node (lf 16712114357) (lf 8560226100085774745656) (lf 16712114357) (lf 16712114357))) (node (node (lf 1035923583015338118) (lf 16107724912) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430052551) (lf 139652339056726) (lf 14430052551) (lf 14430052551)) (node (lf 7315726437) (lf 1130533262801600592) (lf 7315726437) (lf 7315726437)) (lf 136905641107641))) (node (node (node (lf 11074084997) (lf 3260711) (lf 11074084997) (lf 11074084997)) (node (lf 16308953267) (lf 918833290969448500) (lf 16308953267) (lf 16308953267)) (node (lf 1062963875027697860) (lf 1008923970718318632) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 68726792478765) (lf 7674512145478718750734) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 25840603750407) (lf 3277145) (lf 25840603750407) (lf 25840603750407)) (node (lf 66524279119913) (lf 1144031961552699459) (lf 66524279119913) (lf 66524279119913)) (node (lf 134154513055892) (lf 9371864833728054919240) (lf 134154513055892) (lf 134154513055892)) (node (lf 1657386792662171752) (lf 7231952429390097743908) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10551816850382935736334) (lf 3383707) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575607) (lf 131953073193006) (lf 12953575607) (lf 12953575607)) (node (lf 6510338079) (lf 1130494776001740822) (lf 6510338079) (lf 6510338079)) (node (lf 69826975162423) (lf 127556503011396) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 3154485291) (lf 810737553727979550) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745223) (lf 1080950779504033822) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 16846225512) (lf 15906676901) (lf 15906676901)) (lf 2072701))) (node (node (node (lf 2617434119) (lf 3424565) (lf 2617434119) (lf 2617434119)) (node (lf 134702591025301) (lf 1008913531129298998) (lf 134702591025301) (lf 134702591025301)) (node (lf 14966907023) (lf 8855401020266358947884) (lf 14966907023) (lf 14966907023)) (node (lf 139104127639725) (lf 7969741115451901263886) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 149538950201352) (lf 3228003) (lf 149538950201352) (lf 149538950201352)) (node (lf 499763) (lf 1144052852273938499) (lf 499763) (lf 499763)) (node (lf 135804116066455) (lf 9298239994716249522262) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913395) (lf 108862657576996) (lf 7986913395) (lf 7986913395))) (node (node (lf 352291) (lf 11677319203) (lf 352291) (lf 352291)) (node (lf 1581247) (lf 112162400469046) (lf 1581247) (lf 1581247)) (node (lf 1585320401457348696) (lf 1130533259983028262) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140204310323383) (lf 118761215164496) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 11068532865973856010252) (lf 1135014319085289502) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595147973) (lf 9150395795362336374814) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 6789149491433807593480) (lf 16577798375) (lf 16577798375)) (lf 14093884496544902398014)))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 11745452199) (lf 819749701120606252) (lf 11745452199) (lf 11745452199)) (node (lf 8560262138234951729288) (lf 900814488306286632) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129453998121) (lf 108860778528776) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 109960357789828) (lf 3522881) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107957927) (lf 963880277192015939) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101206733) (lf 9298023803242437673012) (lf 15101206733) (lf 15101206733)) (node (lf 69826572574823) (lf 129751902421006) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12147925125) (lf 3408241) (lf 12147925125) (lf 12147925125)) (node (lf 1548349) (lf 12885426216) (lf 1548349) (lf 1548349)) (node (lf 136903762043081) (lf 1130484879725854732) (lf 136903762043081) (lf 136903762043081)) (node (lf 13724936103172250566708) (lf 127554489745446) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1368103) (lf 13690830915) (lf 1368103) (lf 1368103)) (node (lf 15369576645) (lf 138551887888456) (lf 15369576645) (lf 15369576645)) (node (lf 1876131) (lf 1130538759554515012) (lf 1876131) (lf 1876131)) (lf 13872496543863466164280))) (node (node (node (lf 872488965) (lf 3408159) (lf 872488965) (lf 872488965)) (node (lf 12886327468) (lf 819750794189783086) (lf 12886327468) (lf 12886327468)) (node (lf 59928820162573) (lf 963880277192015912) (lf 59928820162573) (lf 59928820162573)) (node (lf 1117024664621465800) (lf 7305649320498383061004) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 5167751181) (lf 3244363) (lf 5167751181) (lf 5167751181)) (node (lf 9076626847213796245654) (lf 1135019267223158860) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443449555) (lf 8855446061760190873654) (lf 16443449555) (lf 16443449555)) (node (lf 140203773485231) (lf 91269531746326) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118209782145159) (lf 3506553) (lf 118209782145159) (lf 118209782145159)) (node (lf 2072765) (lf 123156845821996) (lf 2072765) (lf 2072765)) (node (lf 1827019) (lf 1130533258372415502) (lf 1827019) (lf 1827019)) (node (lf 16443547829) (lf 127555697705016) (lf 16443547829) (lf 16443547829))) (node (node (lf 22542605918217) (lf 16912449571) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503909063) (lf 139653010145376) (lf 15503909063) (lf 15503909063)) (node (lf 7852630117) (lf 13959299099) (lf 7852630117) (lf 7852630117)) (lf 1121531563521802424))) (node (node (node (lf 13221601413) (lf 3457321) (lf 13221601413) (lf 13221601413)) (node (lf 64324987412517) (lf 1080962877555081268) (lf 64324987412517) (lf 64324987412517)) (node (lf 1062963875027648652) (lf 1080987063388209192) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 68727060930605) (lf 82472901722126) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745222795) (lf 3490139) (lf 11745222795) (lf 11745222795)) (node (lf 11511308769138242404392) (lf 1135030262339436640) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 48934106488855) (lf 9150666034429723279432) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107241) (lf 8707691955289546227748) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12819095703) (lf 3506559) (lf 12819095703) (lf 12819095703)) (node (lf 12819292319) (lf 100067638165556) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 1130531059885998102) (lf 15101321431) (lf 15101321431)) (node (lf 140204444672243) (lf 7969930297422576746566) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 11611234443) (lf 900827138461597726) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 6420241643651337650206) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 1130538762373087342) (lf 1892455) (lf 1892455)) (lf 14020088513050675347516))) (node (node (node (lf 10134560903) (lf 3506487) (lf 10134560903) (lf 10134560903)) (node (lf 6936804533563976614036) (lf 1144014371850010678) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1071971074081079438) (lf 7896026214343152943150) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507057823917) (lf 9076545759876487626766) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5570224147) (lf 3211625) (lf 5570224147) (lf 5570224147)) (node (lf 516139) (lf 95668115193886) (lf 516139) (lf 516139)) (node (lf 9076770979996205891734) (lf 1130481580922486792) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443662515) (lf 118758262374436) (lf 16443662515) (lf 16443662515))) (node (node (lf 1400995) (lf 12080930868) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 136351656640566) (lf 581699) (lf 581699)) (node (lf 15101321433) (lf 16845684774) (lf 15101321433) (lf 15101321433)) (node (lf 9372063017957968363702) (lf 129756331606096) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 95119232770189) (lf 95668450738216) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614601) (lf 7527136360068471586846) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 8560036922513145774088) (lf 16040911047) (lf 16040911047)) (lf 1148555360443678910)))) (node (node (node (node (lf 1597573) (lf 3293449) (lf 1597573) (lf 1597573)) (node (lf 11745419407) (lf 963864889196724268) (lf 11745419407) (lf 11745419407)) (node (lf 5167996939) (lf 900815587817930792) (lf 5167996939) (lf 5167996939)) (node (lf 108807456308923179341512744) (lf 114358336749576) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13422895236) (lf 3227973) (lf 13422895236) (lf 13422895236)) (node (lf 101717107859607) (lf 1135017070347386952) (lf 101717107859607) (lf 101717107859607)) (node (lf 16175079633) (lf 8855337974269622157364) (lf 16175079633) (lf 16175079633)) (node (lf 13503521126143666995246) (lf 7969732111551181389844) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 30238650327047) (lf 3391859) (lf 30238650327047) (lf 30238650327047)) (node (lf 4094074925) (lf 15033172008) (lf 4094074925) (lf 4094074925)) (node (lf 136904298930377) (lf 1130512367516958732) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980549875) (lf 135251071254566) (lf 16980549875) (lf 16980549875))) (node (node (lf 88859811120682653817520134) (lf 14362001475) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15369543813) (lf 131955086458956) (lf 15369543813) (lf 15369543813)) (node (lf 1892515) (lf 1130531063107223622) (lf 1892515) (lf 1892515)) (lf 136905775554793))) (node (node (node (lf 1409392645) (lf 3178789) (lf 1409392645) (lf 1409392645)) (node (lf 16107700396) (lf 918841538044854318) (lf 16107700396) (lf 16107700396)) (node (lf 100344827939109294114947084) (lf 1135017065582231592) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 90169349013516) (lf 16040960235) (lf 16040960235))) (node (node (lf 11610988677) (lf 3539277) (lf 11610988677) (lf 11610988677)) (node (lf 35737953558581) (lf 1144026468625399884) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443400341) (lf 9150548936441364922432) (lf 16443400341) (lf 16443400341)) (node (lf 16040911023) (lf 114359276273686) (lf 16040911023) (lf 16040911023))) (node (node (lf 963870385950048390) (lf 3375485) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592287) (lf 139649520484396) (lf 4362592287) (lf 4362592287)) (node (lf 2056395) (lf 1130504671472320532) (lf 2056395) (lf 2056395)) (node (lf 66528440377431) (lf 135252279214136) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 57727112241161) (lf 17046986878) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 138555109113976) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 1130534362850115672) (lf 7852564517) (lf 7852564517)) (lf 2056315))) (node (node (node (lf 1105927) (lf 3391789) (lf 1105927) (lf 1105927)) (node (lf 64324987297813) (lf 1144013272338382900) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040730823) (lf 1144050653250650152) (lf 16040730823) (lf 16040730823)) (node (lf 68726792233005) (lf 7305649321597894688782) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745353871) (lf 3408225) (lf 11745353871) (lf 11745353871)) (node (lf 136902151184567) (lf 1117024662070427760) (lf 136902151184567) (lf 136902151184567)) (node (lf 103367511432038939215151174) (lf 9372081006510169096264) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175194345) (lf 101166076067876) (lf 16175194345) (lf 16175194345))) (node (node (lf 999903581552427150) (lf 10603749406) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114325151) (lf 117659824472116) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 16845553686) (lf 17114587351) (lf 17114587351)) (node (lf 140204444672215) (lf 114362497499206) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8633859947400709554314) (lf 963857187447791646) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 9371720695450234617886) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 16846340214) (lf 7047274535) (lf 7047274535)) (lf 139104664527037))) (node (node (node (lf 11208351879) (lf 3277113) (lf 11208351879) (lf 11208351879)) (node (lf 9002857884217955877012) (lf 963875884313002048) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1712209) (lf 8855355985369596788782) (lf 1712209) (lf 1712209)) (node (lf 139104127590605) (lf 101164599672846) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013723795) (lf 3342697) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558540946620442) (lf 109961766567966) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332287348809) (lf 1130504670667014152) (lf 53332287348809) (lf 53332287348809)) (node (lf 9224480056519836713138) (lf 127554355527716) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139809902597) (lf 12215148598) (lf 29139809902597) (lf 29139809902597)) (node (lf 1630403) (lf 112163071557696) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 1130531062167699512) (lf 876645) (lf 876645)) (node (lf 9372058511608756486326) (lf 135254426697816) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12684992653) (lf 112155286634531) (lf 12684992653) (lf 12684992653)) (node (lf 128107132035269) (lf 7896125284738862252062) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 7305739390291907379208) (lf 15503777959) (lf 15503777959)) (lf 3162371)))) (node (node (node (node (lf 1597575) (lf 3408145) (lf 1597575) (lf 1597575)) (node (lf 16040452239) (lf 1080958476085649452) (lf 16040452239) (lf 16040452239)) (node (lf 13758980235) (lf 1144009971319816232) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915977) (lf 130851011411976) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9597722763) (lf 3162439) (lf 9597722763) (lf 9597722763)) (node (lf 135801968418983) (lf 963882481382768716) (lf 135801968418983) (lf 135801968418983)) (node (lf 1080987069898653896) (lf 9150503893848021368884) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192090799) (lf 6125057705276382412822) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10256777044238822162438) (lf 3277173) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559213) (lf 17046683688) (lf 12953559213) (lf 12953559213)) (node (lf 761931) (lf 1130533258238197772) (lf 761931) (lf 761931)) (node (lf 16980582645) (lf 107764488110136) (lf 16980582645) (lf 16980582645))) (node (node (lf 127005338427527) (lf 15033983072) (lf 127005338427527) (lf 127005338427527)) (node (lf 12027664485213765386246) (lf 123159664394326) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990851) (lf 1130538759688732742) (lf 1990851) (lf 1990851)) (lf 136905775456441))) (node (node (node (lf 4630683653) (lf 3309861) (lf 4630683653) (lf 4630683653)) (node (lf 12282405043) (lf 1135002774548742190) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323589) (lf 1080976068271767592) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 114358605185036) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 3490135) (lf 1171471) (lf 1171471)) (node (lf 66524816023607) (lf 1080981571400237142) (lf 66524816023607) (lf 66524816023607)) (node (lf 16443285653) (lf 9372081002112122585152) (lf 16443285653) (lf 16443285653)) (node (lf 62129856946281) (lf 7969741127546529169444) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12617678988) (lf 3473789) (lf 12617678988) (lf 12617678988)) (node (lf 8523341879) (lf 109962840309806) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 1130531059751780372) (lf 8389369933) (lf 8389369933)) (node (lf 66528440148023) (lf 8560226106682844512324) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 57728185999369) (lf 774708756708950046) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 810734797835272222) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 1130533264412213352) (lf 15638241477) (lf 15638241477)) (lf 2072827))) (node (node (node (lf 4764803079) (lf 3408175) (lf 4764803079) (lf 4764803079)) (node (lf 134702322573461) (lf 918834390481076278) (lf 134702322573461) (lf 134702322573461)) (node (lf 16040730767) (lf 9297969755648862617644) (lf 16040730767) (lf 16040730767)) (node (lf 139104396091627) (lf 90169483231246) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5435940873) (lf 3514795) (lf 5435940873) (lf 5435940873)) (node (lf 136351858475188) (lf 1144046257687216240) (lf 136351858475188) (lf 136351858475188)) (node (lf 135804250415303) (lf 9371909871923351961676) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175177937) (lf 8781532974780047196196) (lf 16175177937) (lf 16175177937))) (node (node (lf 1843393) (lf 11543085091) (lf 1843393) (lf 1843393)) (node (lf 1441187619047702584) (lf 138550545711156) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114587295) (lf 1130512369261789222) (lf 17114587295) (lf 17114587295)) (node (lf 136905775308983) (lf 134153707094086) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 11068316684945203691532) (lf 1080950779504255006) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57730333745161) (lf 8264925058224903012382) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798663) (lf 6789140484234552836104) (lf 7986798663) (lf 7986798663)) (lf 1139548161054703804))) (node (node (node (lf 13356032135) (lf 3473723) (lf 13356032135) (lf 13356032135)) (node (lf 65424767508519) (lf 1135012670153392192) (lf 65424767508519) (lf 65424767508519)) (node (lf 62128917192781) (lf 9150548926545760272430) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167116) (lf 108861181181966) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 151736094466066) (lf 3260781) (lf 151736094466066) (lf 151736094466066)) (node (lf 2056381) (lf 131951999451166) (lf 2056381) (lf 2056381)) (node (lf 1549304248486510664) (lf 1130522262853320712) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 68727329415221) (lf 135250937036836) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 99517413499013) (lf 12886237248) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940561512800755778) (lf 136352327729216) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 942187) (lf 16845832248) (lf 942187) (lf 942187)) (node (lf 66528440393785) (lf 135255903092846) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1433647) (lf 117660831105064) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 9150548917749667250206) (lf 128106595131529) (lf 128106595131529)) (node (lf 57731273269289) (lf 7305793433487435923464) (lf 57731273269289) (lf 57731273269289)) (lf 3293443))))))
set_option maxRecDepth 524288 in
private def p31817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x164c3ba502d82da06ae2fa81aa90db24b4436502b8e7e1cec5b950298ede1db415384eaa04f129437b491b926a246a812c16f039e00aa811c27f032d408600e85a2a03f178c1d0c36f074140761b7806b0745406e41e891f9212247a80cc23f0619405e0b685f10b4540567ce8810a0233e74476500b913e24cc40846f18b461f0c3788538a00f17943144fff82c63f140be4939866a0d72402c939100a235c2b3492b927a1e44403c80712553fee18a87ce87070db41c14fdb906e3f36499889e9f8709fc6114fb382c605e23e7c7b90f9d3e46037808e8f9b1ee43e646ed8f861bb27b5c36d0b560f3c1c14f6583da0c32376c6ed0a713d5612885ad007a05ea783c5ab07a6186275ac2cd10e7210c49988729d5b1cb43ed4e878abe0d5c3f94e858902039228fc51f0acd3a0e1c484489d031f042ab87690fe1083e19a820e9cff1ca438b85a29cfb0c6c32b87d29cf30c5429e85431ce715a428fc3610873237446f888c886b10d428f84389cdf1efc38f87de9cdb14fc3268f909cd71f041a587f28fbb1efc3ed87dd0dd6170c2d1409782d6011c2e582650315025604b800f012939a603780948ffb204c3fdc00d0ffa1fea733c5690fd239967c288d49cb30d543fa4e4f8b8218aa726c5ad02f107c60b681f09c970ddc7ed41f1852e06a2042c08500b607c402f8eb490830d443f741f1810a038402d805d00b2015c0f88ead1c9a0a8e0b685f7034d07c6042805b00ba016472585f702da015c0d3808500b6016472740a389be0ed2042c0e100ba017c02c8057010a028c73e8f07029a085c0b680d90042108c15181f11ea90a8e02b868b08d615540994221896614e2051c05d00be02140518f0883e317c40d340a3810a028c02f80591cfd03e60b685eb034d028e02b814d010e021402f821720020a8c14e80a31b420c32051c36902c2125c1958232810f028c11080d8810b0384042808700ba016402b81f1108239946b08e59029a04cc07c846788c6119c29c4e639ffe2cfa420c1f100ba016402b84591cc61de473588411cd239b4733857307d61462736c7790f021e343c38e6f1cc239b42f986eb05361dca735c77909c2139c7338e6f0f021df47348e6d0dc20fb47d94e6388b201640f8805d08ae39ac02b900b108239a404280871cc617440428087000300240008fcc9cb30e9c5884d29848e0c32420c37707da17a41da43e5847e0aaa0f8c05702da17dc0f881a684d7053480a80d8841f0c541b041f19ff60a7415182a7052e40440708085010e016410b8219041e34a47398e871d0a0c3458885d904d60f941f88e791d061e0c4208fc31cb202bc0f88b0684d703848088059042e34a47fd829d0546083c1868369010e021458882191d0a0a9c74382971ce605b47408785163609ac3128e47865608da135c0591d0239cc0418e8308261ec41358e59200e12fc723426b8b9201540f8826b03193ca67b28f251e4e1e047944f659eca3d8c3c28f6a9ecb1e343c18f6490eb20e443a5015804204ca809c93311d940462fb816d00ae069c2fb805706ee402c1da848d08b2021402c8ffb053a2c4c0578b07065634cc7fa500f82da06a2806c0f1026d402e1d38085010e2c423fac7c10fe921de4848876a013128c29c500784a2001c00085d10f1a16b48034e639cc60f8c5884ffb80ae3fea481c9331205401e30c817b200b20e447750038b9a01541cc489b91a6226a800c14d0262008406c4fff8d262e427fec7fd112a0e120d1c16d0345392e22c8e4a907324d441c4ffb82da3f4a7fcc6eb0ee53fde15b8b0a9fb713841f583b4908317442d5800700023f6c30c80af11ee05e4401c80310813fd610a820f06193f362d586191f7e0e12463c909118d20b67e6882c9c9b393410b8eac9fe7106c24784489fcf3f9c416480f905a203c46a85689fe324343664e4f842e393a7f7c7c1035617c42fa87f49fdb17d40d44feb81e204c27f4c15b15e93f9e4a388d49fcb042c082802a9fc716643984fe19f9e15a27efc7c10ab61ae43f94fdd82da17dc0d54fdb8ba23f0a413c909104d23f649288fc9fb30ca47ebc7bf0fb93f5649a88949fa717dc0d44fd191fa249444b48bb91aa251c45d48579276215a7e7cf8f11ad3f364a38936917f237c45f4fcb900e22f27e4cb051f8f05645c14fc59136234c41f47ef8f821fba7e1c009000216ac1c18fc18c323efe44a893511dd3ef638083190fa13eee31b868090cf2444364463190ce24b449e462f8c5e161c31849458bda1dba488c945128e2432404c80912213ee67c289369f6f0acc18382249f6b05bc0b8830c9f6716f43184fb1908624cc4494faf8f7e0cb433e87de9f5b202441080e490a33e841ae4823911a0394405c80b10451fe63fc885103952196443893b10c93eae1bc837b0a71243e48786cc9f53193c0f24fa7847e3e960e6832506193e8e3dc82c50e020d743e78fa19f1e221a7cfc23b05193e7649988429f372544447c35d101b203444748e38ff2238c2c24f998fd22534430c91310c13e5e106890d10bb251c42e4f9581e200aa7c9c4a309893e4636487d3121f243c7c7c93b12713e3609d833706c2052c7c5c8851f13251c4164f87929e20ce46f88329f0b251c4a24f8386c20d964a2894711090d8e1b282e506c515b609d8547066e05222b5c56d0a3615aa7c0c42108d5) (ReplayFast.packedGroup 6 0x20623ffc8d30ffd229e46988a69057234c41548b3922622ca455c9131155213e489884e9043244c410484d925a2132374c93b0dd121fe49d887e8fef24ec3fb48b1927622c2456c947115921a64a388688833249420c41cb926a072a250c933094121f6499887c801b24cc00646e9922e1ba22c2c8eb0b0922e64748584915f239c2c2452b91a214aa456c8c90a552206467852a90ff232c29544a19172128220cc8af083121f6456841885ef220417b485390fe0bda3fbc87d05ed072e42981ca801b1fdc00647ff8ffe0032400c801001942d603290b4a24b01bc869509780d6425a158c377056142c61e490b0a08705ac82150278f86409a0bcc5b302f13f7e3e08fdea03f01ac80f504d8aa641327aac1bb1ea907c603d81f09c9701f47254e4f8bd6393a043c077010d1bde3e186f683af05bc0eb47ed8f821fb23f8c7c10fe11fce3e087f2834f05b40d341a582da06920c6c16b0319062e0b5818a830f05ac0c3418982d6062231fc7c50c7d1f6e3df87da8fb31efc3ec43b586ee0ed2124c171049106160b581848fbf1efc3ef439986ea0e627f6c07b1fd939662ad8e5889cf17cc273509580f6425285fc077217d3a061a88e809d0f1f047434fdd80fe3f72801c3752005448e032806b1ca144862208398873b17541b7907d0739442625184e8a1d30f4c884501180de43a20cbc5d702ca40440cb511f80e205b410b81a6a23b01cc046511ba18e41ca88ac6bf0c25211e29582f7222a233a414c06702ca047c4148846870b00fc1c2511982820582809c0710119210e2ea88432026411a85dc5c52175445e11a8fa5046d3e9e1a68fa6a22b237c440511380e24292425c8831095433e0da90cea2230114851c06f0119227e1a98160908705941b78843113e065c85183a2851f0a3c186510f8836112a885c06f2215443602483fd1f21442e09b80130119442601f8f071f7e0e12883c071012544160da87830bc2404680886189fdb05b41538feca20741d430b4ff98f323fe2880c53309e543fe0b682990bea069287ec55d083611aa0d4c16d0352069c1478ff4a14b05b4852438586da16ac1c248cd86de2332461c8c3113d42661b685ab213143ee0b28196a19f05942eb90ce835701ec0b682a7035543e62ea83a0a1ef16a43c390469fa705b47e950f58062022a879c0cf0055233626783a2917b135c29588bd125a23327e9c2971fa541de2ea9076a14b17d485250f18c7214e272cc6b91cb112c6258853889cf0ddc03e84e70769239634b8585120a24d44724e678a8a399a47dc93511f511ce20d853888df11bc2978472a1df16d43864eb5836609fc75a85e0903724cc40d4907924a241a876c6971096220c48550eb829a04ca874c049011d439e2ad8faa90f7251c43d82f6a1cb0dac11b50e3864a09da870c5510ae9437e375876c8243031409050dd84fa425a86dc045011d43660b68fd2a1af179c31450d58a6614bc27450ab808a023244ac895126a01ac85550d380860232868c043011d42861ff90a0918724cc46184fea19f09f40cb50bb86ea013c85d50cd83fe1a5a865c41b08e1432626784fe8bc305942f050c7912a24d44628502a18b18cc32d50c38b7e18a208fc0eb023d43062538538a17f085c07c5087a10e229a85ec05f011542ee2228398a173155429c40a386ee179c1f880a2a16f176c34b50b58bb60e82278c4f1109542ce3a785a2a163017c84842a5853e0a9418650af86d608d27b2c93511ca16123ebc67f0d061f5c7b250ad8bd20f9c85050ab9142407a854c36d0709408e0b2805d0bc3178481150a78c6e1a0a852c2990351428e265827b026d42862df862ca13f0754186509d806a41ca84dc36d213300d41c2509782ca178c0cb50958bd607c2849c5eb201d42461b785df099a0e8a847c21901f142361db8094a117128c279508983ee07ac1864ffd806a022c1b68ffd1025421e4698848a0f7229c83d8612a10b14bc2235033a066224a841c61303fe1af411a50818b321aea83fc1f9088a02f283ed0750c3141ee46988f4a0f3186483bc3a120eb3f34476507386da16d41c244f1910622a41d0439f86de0e7a277c4ef0a5a13c2838c4a309d941be37585c90b4541b601a808aa0d70a1c83050698bbe13541d15067a08e017c47a808b102f234c40b42b18be601cc1da42af855e0c0415850658b7a1e8c31650638b7a1e943164f5582c63d52830c165108d417e023905d80e6024a80ac013001e04c2484d0150115211e2eb8067032d20a642382fb921220a213cc407012909d613c82fb04e9416e09d87bb0a8a0d143f38f87029141662aa83a709d13f4e03f8fd29fbf156c35387ec991f0d547ef4c5d98be323c18d8c5c98bf0c54188831318bd04e6021808d003202f209ac139003604d282bc75910814156161904ea0a705ac0268184a0a30cdc2a3851ea09f2d741648b508d13106c23646858d121624342504d85fe0be43f9504b8f7214fc0578e7d0cae0794824c93f10b3244c42c40a588e611ac05280d890b7224442d50478baa1862822c1c70419410e2e6818ca08312d429c503f8dd61cc281ec5c90e6138f60578e3ca0770d34154503981e204ca81bc5870b121aea7ccc20d0f763e6281ac5c51f7540ce499889f074105e60b1803903ba05e2818c10d04e540be04f80d88eeb027c05e47718ee2)) (q (ReplayFast.packedGroup 6 0x37471b46999dc61e3476445038f1a3b5a1cfc42b1ed503ae3f0889312061a6201bc095076e3ba401b840707ea0ffc0758e511cb6395c72a91230bc60e7c72484cf0746229446383b70a022e8c245862517410e7e89290a31c4600b42168895070103ae04a803707ea101c1db8ee901d63af475f80650a063a7c267839f114a231c7134503a24a037471440eb812a00dc20383b71dd203ac479850301ba38c402190d300323ba480f88a101ba38c47768fd5027a3a5c750c03f0701140e7748095076e407c45288c711e6140c7134e2d8dae401a713c095076e389a281d1252146011406e85031c49389e8648ea891e702541ff8ee08a07229446388a11faa00fc281848107011fee2de85e70f2e18a22bbc41b088d03ae04a803707ea3b9a01bc0371cbd030e1a8830c806f23cc01b8095076e3ba472e84091dce0dbc0328ec502ca44f480f88a1115203747ea884b0aee3b6c71991251d4a228c77881f90272109409e8e99007e03ac1c187fb0b6a030c779819904f609f4766836b0f4e0b82451c42b0b620dfa2bbcec5203e3f3447688a91096228c483913d229e38b48928e271dae0dac2bb85ab0c261af411b81f91df115de76e81f9046e08bc35e86d303fe184c76f8577216d38b6762901f1f9a23b44508fd501ba44f471685ab0c26120c1bf4e5d87fa3bba713c0631c4e433c7504e278b5606d430c88ef11da3f54874902900de434c71b48f3806e02541db84f5081201244798e511cba395c89e91232146392426783a31152212c8678e5306d6395c26783a3114a231c7138ee89d474244266908291e7025401b84f508120edc77488f31d823af403285d507423f34476914f1d86037471481f9088a04e2479c095006e13d42048049076e3ba489e8ecf11e63b8c80f88a5118e0dac046806f1d4a133c713c5010ac21204753816091e7012404a808d003201bc1db8ee901ba448471390c71c5e41fc77285a70d8a184c8a688f29c4f3a8c713901f0b4e1b1483d51219dd203741b58561091612040b08ee7203e3f3447686130b4e389c2678ea7a2422e4a713ce2720fe3a9a8a4c5c50cfd3b3e0318037227a025427a840900920edc7678ecd1dc6407c45288a905f6212c046806f1d4a133c090c27d02420662767c095006e13d42048049011a01bc00c913d076e3ba48a48ec9203e3f3447680dd1c5641fc767914f8b4e1b143095149a27a0edc0da8ea904fa453a874c0631f3a3f34867901f1d45431e80f84cf210722947e0c8c70a0100de76280371cbd3a5603390ce806f025403983f31dd200dc74a90d301ba38c274ac09500e60edc7748fc1210642ac03990d300c605948638ea51d323a5471950c78bae16ac8638fd511de184c06e848b11ee3892863c38522ad420e03990ab00e6434c031915f0bae16ac06e808d1c4a0dac0098385026e224c7ea827b1f3a23bc84181989f8302541f4807322923ba201bc03700e63ba47e090d322bd3f060da8ed69d2b00fc04c842d1d293b660fc8ece91ef431c1c24037812a0fa403983f3076e3ba486980371dd63b6471885d71f8100de03990d300c605948ac803711ee3a947198099007610b474a90ab1d313a561b680eb001a457247bc0730bae3c1c87488ef1faa40a48558e24806f434c0318e2d013242ac76d85d71d42059474a915301d600dc4ae88f6a2b301cc869806322b2456c8afc0dd1c6545764498380a2b7175c2d58f0721d2065c477827b1faa40348ab515980e645268699148a2af40a47125155822a0032881c3a10d86440a8a9c6190b563b828a8cfcd203d453e03190fb1092229c80f8ee6a29b231c2814eed884a10ac05e81f91dd9452e2d5878d032d452606e8e2ca0673b3471590331d8d451e08380faa28b16a43c48618a05300ec81451438aba0d3c0ab5141809216fc1cc513f8d5611ba89ec5d70bc63b8a89dc5e70f3e18b289cc04920b944de01f9072a26b179c3cb90dea267091407d513188361122819c03b20521754819512f80e23ef247bc80111ed44b647686129deb17148874ed59dea3b543c08ecca25701cc73e51298abe055a893c41f014d3ede1a68fb6a243157434451058f46131a87bc47f186543767df9068a10f41a42d5803f11de3f54854506f89f22e1a834c5ab0c2d419e2f783b4a0ab407c825d087212d40a62168f6a9fd33fa480f50018b8a0e6277ac7850f1a3bd27f7c52d0a6611b27e0c42d007616ac7e08f6a9fd322a442581949f7b08647d4c5f1034d3ad648386969d5b17dc1da4e7d8bd20ed23ebc5c30fad39b62fa90289c9b0f2c83349478f7239b249dc5d7220924d602e8eb492670c6c825492d80ea4002135c07504d524960b68fee922f0c6c7d4491386ea4482475c06d011923a61e390f691cf0dd483748df86de41a246ec06b21b9234e1ac905491a3058c72648cf8f7239f2465c7bf1d5923260af8fe8828f04ec0a3414b8276052a3eac7b90fa905f60b1817c82f7058c0bd437f86da0dfa1c0c36d07010e1e1b68386829304ec0a4419982ca06621d1c36f074506560b281948fcb1eec3f247eb8f761faa3f3c7bb0fcd22463dc8fbc8fa31ee43e843a586de0e923e9c7b90fa51fa63dd87e8870b0f4c1c24871912221c241ac8911069209644888249103237c44048b591be2372441c8df11692006441880090f3220c43c48199106) (ReplayFast.packedGroup 6 0x478e19791bd1fae1c44395513f892a0e9c06b913e90db21b444451e18f8a18ec29c410f821e1c9c26451df824a04ac01551dd8946141c26151db86ea0de4223472b8cd6197c2d147198e321cac2d151d98a8a44f473285669973150c2a28cb8a27b0cfc89e51d78ad60394412c82511c1475604480e8a3a702e409f51d18296079e7f3856683c7079c17481e2a39f3e147c483452346052c34591cd817e11d2880c555220211d28e5c4a30aaa0e9c283905909d64726399811120b5471e24890caa14f106c2264f3f9e7e384c1df8f508da31b4485351c587720f446fb51c387a20f3c70d51c19e86381c1ee8f46a37f1c7c8de517d8f7245f28dec32f0fb5464e1899192a3771d5c2ab87f0a3731d5c7ef48cf8a76458446751b78d5246da8bed17d0fa546de1aa87f2a36b0d943f351b38bea06928d8c53d112146be0e38932a35b12ac07d51ab86463f5a8d4c0770345469e86c846ea34b139c75682aaa3470d142a687e8a343108c053519f8152077a840c5c70311164e2c99080a33b14fc3e9519b8ab639aa0c3c5c7030d46663ac87f090c720cc4315197886e149c2b15195838e24dc49f885d10b2202410481e103621b1a89ec5452279464e0e381e48fab195c29f87d4a3230cbc7eb518f8a7e233a8c6c6a920ad462e1d9846ea3131a2c3f4466f833640ea331c66f0cc6168a8b7c54922dd461e19c87e68c631c043185185916a24ba8c1c19b0449458e196916286bb0b0c1ae51818d261fa28bfc23f04e545f64408940a2f71ccc08882aea2f315348a651779f421f4a892c32d0fb510ce89284328c6308ec18c86310fa145d62f881a4a2e73e143f45171848a129c07d4931901a24c28b7c73b0fcd45b630686cca2d719043e95169894613aa8b3c3af0b4545960c8828a90cf1a4c43351638ce63f5a8b0c941116a158a8afc73d0519219e43387e8a2bb13e42b5515b868a1f9c7c3814a8c6318c412c5159894613028abc527086d3ee67dc87d0a2a712bc29c51518e921f9a8a6c33f227b1cf43f3512b847621ea45fc8bf129d44964418940a247172c0c3493d927a201c3ca48b3927e22cc21b500180a640020c2c0510309448608887330559440e2e081869d0b02bc062814b1d0a43a64108830851f0d341478224a01701741e485e30116402c1d150dd8b82011c0c450cf87ea44aa43acee504a621d2864c0411dca3f148394f9580ea3e52863c5e3032942e60798248a16f154c3f8422380ee088a847c6d50c55420e0268188a0ff0dac2b981609de30144778507b8b7238ca83cc6ef049140ce02885cb04da062a7fcc55b1f530d443f844dd84ca062a26dc4dd09b614e2714c2051c513bf62e89102922716fc1fb804f12253bce2df8ed29de31704776c26303153b961298ee49dd716e41c14ee58b6e05ea1d0c3bf07413b8e37083f70c55107620e863e9dbf17a43154edd847e0ab243ac87505993b6e8a88810835301fc0d44ed98f523b56200862e89e313c40cc43f18bd21ea41f8862c9da70f9c1cc4ed184fa2c32767c4cb0ae61462766c3831f7e185a765c06704fa43ea764c3bd00d238ba763c5cb03153b0e11f834d05593b062e081889cab00fc72a4ebf894642e275ec89d100605ea753c04721450b4643a82d09d4b16e47d98fc521513a862e6818a9d3f100c04a4e99880a3a5e370862a9d2717340c44e5d83e6062272dc5552195395e1f990da9cab22548544e5180da38c2724c06d011d38d60ec82369c6701048544e31808e0232714c5d7036e0652713c05d036e43d2111c2231f51389686e90289c470d3c1564037806e397a466c069119903ae2fa80ea91ef056c58047e18e22168a075c2a71ff100de01b80eb012a0fd4038908f08dd1b3e2b3887f11ad03ae075839b006e01c47de846e81d7025407583f3006e3ba403890d31c451a663558b1887d307542d142918a5a14cc23840eb806e01c404a80eb06d6023402484091fa6436414888f321c20582075c03700e23ba436780dd1c4a00dc03890ab1f7a0254774869907d217dc0d381ff11ee1e343c38ed11d8e3a4c3f085d10d8603ac1c246cf806e01c477480dd0d9e38968698e308d9f00dc0388fbd08de3ba406e803700e21b3c47bd0d31c651b3e01b8ee901ba025471385ab00e242ac1db8ee921a638a471285d10d8623dc36786129c5f17542d590789c5301c47de90d31c69389e04a83e91dc123ce2ae81568c7b18f4451c0a103ad1f863bc8ed521be3b4a367c4810b56181e71388ee87fb2ec427c8ba0824317942dd86cf0c5100de72f8121006e02541ff83f5080e1de42378fef0dae401c133c5bd0981048601b88f31d8a3ba404a83b7203e22847ea812104ce3bac1fe8edb01ba38cc4518ef103f204e4212813d1d423a62133c3b71dd2407c454884b0bc601943bc826706d60b8413d90550332181c0ff822f1cba1f840fc8ee11c5210ac77c4e299142389e7ea837e8a070d3c0b04267876e099c80f88a9109622847ea80651d52433c76583fd20663b1c2d5837f084a10ac76c813884cf44943f04121812a0edc774901f1152212c45282fb0bc601941cd877909ea102402490a304ce3a9426781211d9a0dac170827b01ba047c719813d1d31099e03287790f0e140c1b582e105c609ec75484cf023e3a6c1338efc9c47037471748f39dd23b9c03990d30fc3))) (q (q (ReplayFast.packedGroup 6 0x3fe1d3846e8007040400180fea5ff49b497ecf8702914486936912102914be62ae86ab25f14bee4438360a5f3035c8e352c382e24b0a447c339111d4b1e35c92c6a5ef1f140e8830ca5eb0c940c0872504e10a0e09d8f8910ba0a0c43d52f38aaa471a642c54d1909202e40580e6911f24dc4a19265111d4bc63ac92d897ab301448b8bd4a5b7193c0e381e099074b6c6414fad8ab61fca623cfad10612496069892489cb2f149738c4685eb471c20d80d309c9080e17a820305154bbe1a0814aa5db3e3c3e950f381aa43ca975c2411f494b3e06892ce9d6f3c2c75b827d1e554ba608491d2a5cf03141a09294a5a705845d7924f25a549ee19281ef24f54b9603d81a69fa33f4432d52e38206042401552e19f160d82227c389089d4b7e4998b94a0630c9c81852dd9f16052a94dd29b06c14b6e0628c04924b033401541ab8356249403b9128a5a74b4c11a52d98ab61fc2969d2d3175d4b5e18382fd07d14b565cf811b15f94b4e9648236a5a30c1c17e8270a59f032c01551ed86f247b2966c2430ded4b2e138827300a20622964c6b902c24b1e1aa929f039a035c9318fed044907ee192810d027e07ec13a52c5884218fa961c24100554b0639287aca57f0e2494584c08507081c1418146a57b485413b52978ece4a5a405c80b11194aee193823f06aa1f043b3876307d33ed41f4830c9d83013476052b7866a4ada95cc077201d4ade1998c70a56b090c18652b386ea0ddc2044aa18a7e2a82642c0c50295301e64280c5180d4ac62c585870ee54abe1868fb503a2168a902c37924094ab67d59024a557023420652a991da3f3485a52a7804204da952c07103454a8e1c48446a537221c7c7928925354a86283916884b7096c186529f8abe0d5c3fa529d821a04fa94dcba9253346745ca46b58d6a168a94bc7630b4549fe32b927e90a30ccc42852958a96052a949c48d1d0524ce18a918f1266250c1779291901a0d82947c34f061939760268e5ca51b046c2a58148921f1934241890f23394a2e2998446a5130c940869287817604fa8cec64d23394a1628a810d07121322941c5a30ea60674155528183fa073411a47538ea61d742d1527f815e079293ec1e10fee05cc11c8270a4f704f4137469d8d3a1a8c2d14e23847e388a93cc55508e11a961d384ee8d3f1a7c35285a29d0b0d0474252318686219a733c7bb1ccd3bf61e18efca41b175c90651e7862a479a8fac05d23e947e61e491f8835317dc0d44e25879e38928a5c3d3229538be1de8e2ea4071c9c90151818686460277ac41b1de93b4e2e88ed2a45f16a491850eb8b6e48ba1d0c05f0741389e1ef8e269dc716fc771506f80ea43aa714c05d1c513a960208ea48f7b13f483744a186e61282374c7bd0dd11fe60b387f88397059c0e5441986e2106243ec37110f949b62a6926ca2a30cfc8a8526b8aa249aa92dc55124b549461949250a49b156c926523980e648e2775c0411dd5431e03590c6a4ef0f5484e47d586361f52075c4e301d5237e03488de9f470c547d152638aba498a079c25f01e53a4e02a8e92a2830ffc8a04ead80fe3ab2821c055208549d61a28f891f0a153493681490e66044427652738a7611fc2b45271821604fa901c23f021a480a937c80d041d49b61a287e6a2a315248a84fa98aa63ea2935c41b091e11c2934c49b0ae9499e189835aa4cb15347c48f8502920a043f3526386a6035c0ab44e588d614e42f984e5076949862a285669deb3bd4224525f8d523a1a68dcd1b0a7149760969142a4b7123c2ba5259857a0d8a874c14b21d2039a92bc56724ab39943f352538abe0d5c3f852518e421f7a927c6a71d0d493635987550fd9492e24b8574a4930d2c5ba523da47a11c2923c67d1fad491635685a2a48715840b05241901e052a91fc491221d48f6817807908d548ee1aa86a90fdd42ce3aa90b2a2530d5c89446958c661a5283cc0330b5a3932079c0f320f148e61f790d0a22b3f5483d4ed38b4e44521fad0cf0aaa0fd48a084a308e539f62df83e71da601fc73e923788363afa91ac5e70f3a18b28a5c1b5229548ce037900ca463174c3bd8618a45f095c0bd4efd80d63bf2916c48d0d1148ae13e8196a4531c7c3ed52238b72488a75ec5b900823af2913c06d08d93fa60358fe8a44701049114ebda0e6095c75e5225808216e47d95021803e4082911c3831f8a3eca7f4c5e31fd1487e2d5838287c70f8c90f4fe19fc21f4a910cfcf0fa5487e21f9002a42b013490a521d80a2051290dc0550289486602884c8a42f247c38652158b8e07ec0c450a18bce428286bc79f21ad420602381449dbf1b742dd8682908f1b742dd8ede828b07d484041438286051442344dd8b96137276cc6e11db1484e2f483fb8b7e0fea908c0bf08d9483e2a6814aa41b169c0db8616a4173e2c1af52098f4e1462151c07f0545481e42c888aa3f716ec31545c58b8a01241fc91faa40b0ddc235515b8a9a456a7f1cfe30d01480e16a8272a403017c1d151ff8ba61e0430c51fd837e39328fdc43f073147e602f91f78372022a8fac1b3011547ce2c88686a017133480543fb87f61ea431651f19ffe0e0a8e8c54723a147be26f82aca1db43b40ca51ed86ee11d28f5c33706bd232e19488ca8cc3198433685a2a3d317142e184c0a3cf14f442887d2a3cb15643af812d09d9) (ReplayFast.packedGroup 6 0x4ddc97f8159233d4dd6057865703c5467e1938bad168a2ebc57e87b90636071c6048c85027620bc42b87f724fe08e45ca827102e6467c91f52ff9bce1c9c5a28159181201bc5978baf15fa4e3c0e38c85018a0d1c41892ff10c24dd29c7cbaf17562dac57e873d018a456a9bfc18f05554b6e9bf87d2980f0d0409d834b063a1ee418d81c7268239ac42a868b25b608340b9885f180e09c29c6c33906c14e2e03a813084070cec7c28869040621ea9c4c1c703bd4e1e2848f92a70b1d6415652a1847e4a829c1cbaf162e0d0c0d78206a703182c366537f8a361fa29bec31b0faa412493f537b8aba471a9bcc5f30edd4dde0378b2ea6830d047c4885d029608342a09340a6574cac8cd5375831e081a3fec7fd011537be32787ce98130d041a18c089bcf0d2c9834ddd9bce37740dd8deea6e714d42615371a03e3c8a9b7c55f1f5531c62f28c70a39b22c4410843701ca10548e6532b8d5a4caa9b6d0d908e94ab60a8812902464ab29b0c3a709d523c647e88f0a6b7468435b802b033f067c11253598f7e494c743855f0bda1a329a6d36116894c9e851932701190a36146811124c54d269a68b6a80df232c03753478be21aea99fc55b0fe61fc43569296a6571acc38c52ff8a9a0d1411f82ab1efe1ccc08892fe814f02c40535329875211ba037c06f267d4b3625487510e2a4b32991c663258a168a037c36700dd4a9635c822480df01bc99f527b81ae0892037c22700dd38261de8e089eff08fc1544f7983222daa746c92511e5376620d847499074d745d44c718bce1fd2603c2390fed2f7e1d384e58aaa11aa0d2d32b1be501be0d2806f06d62dea0d2d33f045a31c40b681a5047e13945ef8e8d055a17d40d3801f00ee01c411f8325180e320c31481810b7a09c2641c23f064a4bdc7bc4c07847e0c9497b8f7918a237641868c83180e07a43068e1b1e5e06e477b4f79847e4d1a746d33f18e20694272823f064a01ec07c81a70b2a4ca49a28c51061a07a49919024996335fc6e381bb1ab131466bf8dc7037e342a60cc30d0a6e029a5efcc7117be06946388c5118322d12628c23f064a0ab42fa81a700ee055c2988559061a07a496886eb0e4e1db260cc1a5047e31c499f84e5265208b409480f91f7a30645d78693175130667bc8f33037e387a5e2c5f500ee069a272c23f031e08b41928c19189e05640808bc506824d7462887c11d0213944188861040e07141864bdfa4a63a1c7f682232251069663882a3267e08b40d2917523664a940d191a90bd601ec746927b0fde32c48808bde996337646588c83018a3024880869317f61d247bf527b8fde4d6a746d34918e137666ec8e8d037e39da638cb45064a31c411f9359267e08b4155873326da1f0493d929ca6234c4471c536d975e4db4641915b18094db61a193699f0e2bf2638cc71162e4da45b5536b9cee4d946fe5369968a4d340c88f02a6cb01b49b2808ca00f18a480385e70fdd4d9e2f3876ea6cb004406c53638912182c3654c71a6b22c5c63891bb026a2dac9b1819116894d8e96a8eae98e34cfc116935918e22d1419d936098e332c4638536197522bf47c38baea6bf1a2c8cd52458ab6493492287f297bf31c463e8c8717be4bf62a5834522a2046c97e4cb1995e2fac658935d86823e1a9adcc19189e309c5e28c5106763e1a9acc159267d4d5e7979355a69606d40d98e1aa6a70d0c8b7535184ba0c329a7c415086d4d361608baaa6973c0c6f981b91d894ca6192901302fe4ca29a4c1a3235201ec4795347a5ea1d4a9a2c32502fe04241375343847e1d6415553418d161fca99fc06f16f54cf639987eaa67701ec7de5339a2ea46cc3f75337802604da969c071201d3e1e3498c851f0e468a037c35900de2eb294dc75924a54a46948894280df0c54969833900de4a6a99ac5492301405680a90a2a65b0d4c7d2406f845201bc5d652a1825a0ab2037c32500de480c9698b1700de08fc95080950a060c945c480891a16422494e52a1968a0c5419c8361110a3e147c48c8525414c9e03688f2a5430ce45d58afd22de15745cf812d074e4a8295bc6a720ad3cde1a8930680df0c5495b932706b622147c48f8525a63cdc170806f162d44b68ba932ca1ff238c896406f968a2dac642819122a22bf45cf806f012a2e240448df321fe45d47ee81a323524cce03d9100a66302ec8874f37a5a64adc18a932706b622147c28f3680df1564312850f092a0e9c20884090092023403780d31fde13aa79bcb4516d62c5c8a88191173e3cdc9988095171202246fe53318a1e3c0c997d1b31fba068c03d84ee9e6f2c5c5a28b6b03222eac39e8f0323663cda996cfdd235211ba995cde50362386a98ac23f25ea3e9c3e19314a6530114137532796d60af458b532581122e22991c24101e209ba990c3150fa14c7e3b487f4a63b1c848de531b90b220c298cc5290fcd49ee93d830ca62f19cc928420384061f9298ac23f1f4e0d343e29282a62717b43bb531181b637f2987c0a9027d4bee32081e4a327464c189885725f5481e90381dea3171adc01590f3231533662418cd8a61b075496251d588fa4752985c3a7081513962728c188d1b3eac3ee41ab86ae157c8ba81ab253d07260e4868d04194c263998fdea60f1a9c7d653058ab6471a981c6711fad4c062ad86a72479040660c80c51789)) (q (ReplayFast.packedGroup 6 0x448c0c387dea7d31d7c09953e7864648a212cc31104b14f9619580bb250e1574820c41b208211327d1c64f1f454f8e2aa9274a77f04b4931531983f208ca101cf850f764c64101514d862a1f4a294cf85277e14a48a653e18ea212a427446f18be61bc29efc1c7062e1fda9eec53f112147ee2aa91fb24f14f6e05b813ea6d32ebc9b48b44a7b3215c3fb824f03c14dfe41788310fee218411c937f040d491e196924690db08ec199934d10da0a2a9ebc32d0e221f6a9eacf8b26994f4e196830ca7a3171c33f46918046007406c45fd8d2217f436553c18eae4f02895c33b22554f3e2ad85a3252e1acc3fa53cd856e4d329cac33927294f2e18893bca77f08ec9df53c9863246729e3c8f10cb54f162c386baa787175c87d53c18a1241c29dfc7bb0e7a080a9cdd39b11094ef619c93bb858a0d7a9dcc8851f0a45ba9dbcf891f0a082c8d180bf276d208e4118362a76f1a2c11253b5833a3eda9d9c19d04494ec633b931f8e3a1f623f0c351263d1c0e7eb87db0cca19dc3f046fd8dfa1c0c2c253af8bd2168a9d6c71f0fb14bb61078f8d110e146c97652f186a24bc29d5c4f509914ea619992669fc7170c7f153a78b82062a9d2cdcd030e35629cdcf8904154c9e0229326a00f1c043068f351e5e16f4803444f8932113a9bbd39d0a663a0a9b6cb59058e2eaa391c7230f694d36199835ea51b0cf494653499c72414c76b4ea180aa3a8299bc06f16b10ae65b582b916b14c962de8730a5bf004c00d808c9d8f1c8c2d1470f809a3b1a385c37b06ea130235ac04d009609ba2bcc70f0af21c2a357c6af0d69499680993370179483e2d6817aa3f711d41d3849ea34f0c4c0f2518b84e6014413850138032003c05e406f919601ba657c54d068a0522655c34524c90846021910684170d149074121889a14cc2634109a6da0892081c6ab238d01be5d6820b02420d3411f806f202632bc0848237064e040c3e0855f0d520c3494f82110536055a0c1c52d02ad040e4cd806f195e040c090810920262cbc15a820b16f60d8c49988851f0a2ebc19c8182821332ac0904103864e0484809899b133e082c11f82d527320d34037909f0e4a4b2c0848273020604f49cd5081836a37ca809c161195f04841698cab80de329611f938e824304845d64c278abe035c931841b0d723964487c4711bb21234273412182420584037890f046d299e0e980b3224d243e10592f926ee4b7c5bd4121975a05641b5820b0456243c1b5820b0456299c5d4806f26ee193c58b93491bfa3cc404a86852102123493e8ed7011a404c03680731e0611bc0d881211e5d299e0ac8bad041608ac1b58a67121f2dac1058c8f00de2cbc5d4864f06362c5c57e8baf264a243c93e848d184e3cc4795814501be3b5c73b81af042e3c0a613c33d24ca06e40df8855121a078c07086cc921f1a145ca8f31037e243a533c36b041608ac9bb8349063a01bc9d38c27195e193c5338095194a38743078e1b0b764d348fd4a67984e299c6fe8e1d0d0a49f424681451bca06b46f98219042e469a533ca6714ca323c655927d091a023400c801b00da01cc8c5868908de155410986b1256a168c3bb8623258132ae34293a519554e9e57e8b17041608ac5d48c8f26ee2ebc327833d06d64e9c04a8b891bfa122430792651fe14e9e327820b045601bc9d392858e4e4a129d3c685172a38749d2c0af0272390a9d1c5c10b7a09d2974c60f09121b320c1c99f172a4ba40968182a5b7190434592daa7432c5c5ca848d2649060e1a9855902ae0344065927d030600ac08191ac8b3316642c88772a73f141c251939d8712130a9cdc02b259e074c60c5399825219ba9cbc5c30d01060e120830902e249f47d592ce821304240c18274a72b3e6c3f4539388423afa9c8c5570fe94e3e193929d270704346f7535f84de301c0c452838b8e1a02392c23f0e4a1c54941509f8f8a427a35bc6b10d6e168a9acc4a30a0e0e24260534d8b221a02995c129024600aa142c33f0a9a49b41428148a56b1f0c95a52ff8096013413a52e9975645bc5cf528fa3224d6431b8e86a4fb0c9c97442f5a53e157c3e082f4841701bc105920382b208ba105c20b06d605828cfc4a3098e131428390baa33322fc26b5167895614e2890c36521cf0c4c1b04fbb88e211bc21091669d230c9c9014e8f8e4e40c2135c72704d537be603908304dd320e2a683451f123e148904c0986a24662603c26f0b9609ca602c55b0d4e106c248923c97d71ccc279420b80de082c1174bd580fa04da42fc23f251d082e193820b0f7e46f442f834b1f6a1efc873932a90bf056457e8b4510be320c5d7485f864e05645a2820b232201bc9818afd02b22cbc6048641018a071c5d78b95190a02bc417883110ae208443081e32706038a105cbad168a4ddc8cf927d0416056457e8ba9018a156c603426b821a4e1a105cbad02b2467c93e834b26ee01bc18d8b45038e37bc602935f0c9e4bfc5ea885f041a082c19d818f17d63a047bf826b1d1e3a442e18fba97ab0c9c42b8bd501524a7297fd35f180a1be43e7893f10b220245ea80dd0d9137be0e3834b018a4d0449b831b0df237bc5d4527da33e05645a28c092699467e6f3919e85ef20cc17b519f82b22bf48cf864126ee4bfc0ac813b064e2eb45a28baf0f720c6c0e38c09190a20bc42b927ca33f) (q (ReplayFast.packedGroup 6 0x1d7c86c4f7b85a21704311879f0f3a0254608cf2d18223bba624c5bf0b76188c10890a6982306e470c42d18b7e16ec31085c10f3e1e5c3ce942b1ef6496c3ce87970f3e188c2e086210b7616fca158f7b0b4a3124a18877906b20b4432780871822313e05d90a69823303c27b9159182131263ce87970f3e188c2e086210b7616fca158f7b0b4a30cc6278c4928633d142128eef1eea3cb40208ee51f8b3f141c34c4989ee45646244f7b96322c4c32683590ef20b467bd8f311df23d24129804105a23b92a17c0951c3950b680d8578a8571e5c2dd939b16393b9e77383bb1dc14e6e19187de9f2714147c950f1a3d219fc3e290f0a6434e6c1b15261862a498492b88d711c23e3c40693210efe0d7a495c92b264150a618a864f22ee439aa13c6c91012236aa12c2c52835508e19193028fdf0d543f754218ad610e49de541f8a2a187c204441d8cca1072a0ec2bf283700848ae54198cee1ca43ef5417868a45ba9ddc31127754fe62a184f90acd4fc69fc846e978b2f149f853438686495a986c2d5268541e60de9078a3f300cc8fc4679865a19e2875c03d21d51ac6358930ca82b00cc774484380d6210a0a1c13b028545f618a917ca39f15348e74fe18a7a3f828d2c07d2349504e19392e3258609da8b9c54522e6159aa08c4e1280131ce19c8335066631ca8ecd1d91699503e58084f915f5503618d87d0a81715142a38bcca81315142a385431805501e298846c98db0314636503980f640e2977c0c525dd5016298853708e1500e2aa84ea91cf14b4473540180fa0ed27f3cfe70ad14ffe2fb85a2a7fb1314261872f009e0e629fdcbb909fa2e429fcd27907694fde7f684e8a5534aa476953238b46074499153f58a661312891d123129d495692a8568a2e745cc46a48bb8ace22ec26c53f38a8a461a9f8cfed228646ca9f7c54506720c4c73953ed8a8a0ce473953e58ad6008621c83628027008400980bca7670ce4733535f86ee0906298853708d5041e0098241020e4d7a94ec32725394e961a28c1ea743129c8a350278486409a9c6c6731fb14e2e62b84fd18714e0618a938ca6db4bfc3ba536b868a47429b4c5bd0b8209c29abc3390a3d4d5619c8ec6a6933f3c3e853398aba0582993c3290e321f7a92bc54524ad4c4619392c304e609c40b592e2a5bb0d1419e8b72a55f0e6400a85a2a28f09048a351f38b0e47ca953c33706c1409e38d902684db3a4c261826d09810046008800f01b13d8e19292ae9e9f3d3c7b183cb1c213f9e7f3814883cf151c0f38148a5330cdc96e4261808e392212dc26104b5030e3e0823f01854a462a185669d772c3458d82bf161d37769ab93551d7606c40de8ddc9d77377c0db8ebaa50f0c4c18a8a22a2cb14f49905123916a15a2803cfa106c53e6e33a849126613de60c88f009d8f0c54948932098db0d048e849c193a627048c789e698130cec8b24be5966613e459648e78a6611d23dec7bd174613dc5c6480b90160d8a3b1c54309ad006600c92a684030d0409d82008e271c4c763447b88f64e02346c3391f3645ba15cd29902ad0a2673f87da84033e24434887b028e0804144425584764f7a080d287010f01bc1b582550696323c043933902023c0c7bc8b1682030ae458b408786d609542ad8c090f820c841a58fb50fe239ac35686b30d1a021c9b68b16810f448c12a8c8f0ab63024190834b17521fc43e08bab175a040473b80870ec5040689182550202401c5f24763a2460954647855b18120c841a587f10ec609ec73586b30d5a1f047da80bf08d21a445d588e7175a3cd43808b5891cf239c2de936b1e0631b40db8f2ea5ab4b545b5530f862a3e3296dc5cb0e6131b67918f2f25b60ef478f4087810e0a92348c69118da168a96dcf0320aa3c8a94cc2a106194a3e06d8e3ea50f448c0b05043a0864e2a938c3570f820cbc7da928ea24709541ab855f1d0e494c3e08159046a08dc0e6821f06560c340ab806f05411bbe1e5905485430a843775103a62239da821c02100360362636d021004a03625f2cbe5018a31b237ac171004e007409982b28de7156c22b8e6a8cf319e438e87de8ddf03dc3798248853b0cac9434255975e4cdc821816104aa0cac037829d0f7e46f48c885c30cce440c0e68353061a3ed437783530aba498c06b8fab01ee168c35b93b304910a765d49043053a2dec5d6833906220d844438f8f25310a76881904304aa109414e8b7b175a0ce41888361110a221c7c28f8f0aba035c20d93a126624b6c238429d84aa440c037832b250e0d4c0e6855d24c6035c20d932701e2342c1868fb527ca3eac29c86f50cf6092435b829d0449440e8218234a1d30cac05b9270a0870954113815917522d141a193689ef33de45a24e9b818a43a2642c3431909061e2ac90708243448c0c39053208606140904255a66e095411b8b2f21ca0c840378b1702ea4db474d4255846e4f9c58b8255165e0dac0ba832100de0ae474dd3491dae06149874255965e2eb458b8175064208c416b8159068e2ea43278afd133e01bc9d28fb5062e09549ba81e103c62e540e280a9061a04fc1228185021643cc72f80dd01b63ba46f2848d012909564cf93ed062e215442c8f891f0a320c49f820b24da0c1c8c787cf017e1ccc9db8b950df2095453387ad0336440c7f28e9aa7db3cc40c38ed6a7d7) (ReplayFast.packedGroup 6 0x20dc41e827b1f3a247c384857b1e7a139c86c8f051d963aca030d01b02f500e601c8e1d07aa3d2201cc77900720f241ea8f1f1e7a3d3477084e700663acc43a827b04fa436478240398c9e19346f28e07244a01047e2400d813616fc2e086230f3e179c3ce800d0072383460883d5077638146f2875f035a4d2c707807f201d00e63ce87970b7616fc04380391e8a003416585c10b4a3bbc7ba8f730082094c326864f1ffd00e60068087059616fc2e086230b4a1e7c3cb85e70132193c0648f4d1dc213240d68f05217e08448978fed25a639ec71d8f4b1d661d7c0308039219e05f479e8837099e176c7e683a48193021c16580990c9e1934006809b0b7e170431185a50f3e1e5c2f3879d079a0eeca1980c90ebe4b4c78494371d8a139c91c845908ae38dc72f8ea900ce3bec01d827d040a17741c38fb1033103261dd85a5219e0b44a1c8f5e8133026c2df85bb0b821e7c2f38f491e220eec038900f1eba1d7c867400d810e026c2df879f0f3a3cb478f83d51bfa026c3ce87970f3e16ec79685bf1e3e0eec1e6836d0f720b2c2e086230b4a3cac7918ed71e623cd422c84e7219e48e40b180410c9a190c32787cb0f9239dc75884570ebe38e41c3806101323ccc86c8893001a3c0c40d887d01de03b410280c90ff2050a043c11901ea021c5c041198232026c2df85c10b4a1e7c3cb879d0ef2313c7068c1107aa37946fe8e2100820b0c2bc901b02f9046604386211c6903d62dd93ac8137021c2dd8623013603d49d68cb281eb026c2dd862301ea4eb461b40f58f3e188c2e085bb013603d41618ed70ef21e743cb879f0b4a188c2e086210b7616fc165809b01ea04641618f2d02ee16fc3cf87970ef23cd488d8f1e82330b0c2b08f351e3e3cc476b804102ea42a444b889911fa247c383857f0cba109423f849f286103d607a93ad193503d69288b8e81370b2c04385bf0b76170431185a50f3e1e5c6f48b75013603d46108ccd057a322a07ac09b0f2e1e7c31185c10b7616fc04382cb16ea0c542d2873302320b0c07a8f1f1e6a3cc476b833906da1bfc326864302c60d74775888511263e14471868f0fc9046661182b71e3e3cc476b864d0c9e488a07ac09b0596179c3cb879f0c4617042dd85bf010e2dd42d282c31e3e3cd47988ed706da1bfc326864302c63bac4498fcd11c60464781819301ea132c6514119a57243648d98e771e46086485a8f3281eb06bc2f18dfd219e3c8a04dc2cb0f3a1e5c3cf86230b8218842dd85bf010e37a45ba858f0b1a1ccc3af875901360d3c08c824f18720b0c79a8f311afe3b5c326864f04ae331c6318e9d28561134260804b03d607dc11a852d01ea4b3c15c424f8e661e5c3cf85a50c4617042dd85bf0596021c6f48b750ebe1d6408c83150672093c6178a8b151e0b0c1ae8f1f1e6a3cc476b88850dfe19343218f851dd61f94449868f11c5093e311808716ea1ccc624409b8eb21d7c16587970f3e188c2e085bb0b7e021c6f48b750e66026c08ccc9d1892325204dc6230eb21d7c13d87970f3e17042dd85bf010e0b2c5ba83150f721ccc6f58c3919462a6c54c8bf5058604ec19b854b06c63c7c79a8f311dae2214443864d02ee093c7c48eeb0fee05240a58893013604648aa4deb98922e1a6f4cb75049616946668de916ca08fc19382709bd30af45884ccd9e3e3cc476b864d0c9e01048f84ca399461d7c3ac8ccc9947328c3ab8ca898930ce42a491b5270124867ac84e721b23ae413e8f0c90f301c486d42cb85961e5c3cf85c1021a09d2165c62116b6188c31082cb17151bce2a29123230d0b2e310808705962df2264cf1f04a63b82165c79d0f2e1e7c31185bf05960b0c79684c91e3e0eec1ea8f231bfa01cc86d42d18b7e17047778ee11dce0f548678de48597188458c40878b7618843cb939b010e2ecc3ce87970c4616ec16880871c22022416580951c310b2e31187970f3e17042dd82d1010e025470880891bca37f43ce86230bce1e5c3cf85c10b7616fc1688087012a162c708808909121bcc1ac8779035a0b2c3af934b1fda4ae499790d92806086447342cb835a02243bb8df104f6094c2bc892110f20b2a379c759012a323c37991b31bda3ba2379c6f3191e31248d98de9035a37d41dd8df69bd337ac1dd8de89c234e6c5c74de38a8e15a4732926c9bc33ba470881b91e4931266f083bb1bc5021e62482d10b7e18842e086230f3e1e5c3ce8c4f010d3836a178e06810f021c6084ded9bda06b46fc4e059c0a37940d68dfc9c0b4d2c7038ead0776383a6f8ce051be20eec7568e0c810f45645c58ba109ee057c043543b81122e2aa15c53309813dee24384811981313e311809498931e7c2e085bb05a2313ca158e1d1ef63124788543780823f14a1b4c4f8f3e3dec3cb85a50c4617042dd85bf189e0b42a1bc17d035a094c78a4f099dce3c240d68f22a4ab151492a4c4f884a025462794370c9e02247038de51bfa3884a1cc04104a63ffaa1bc64f165150d605d844ca85f3b840dc8f1e9ef73dec16885bf0b82188c3cf942f0c9a193c5959437044e50d2a1bc64d170950d604a80891c0e37946fe83bb035a383c1518df2a8673ba47a1943100823ffe7ff8386a8633ba47b882531e5550be16885bb0b82188c3cf942e9e233cc477c81ad1e2150bea17942b9df206e479850a79d5a))))) (q (q (q (ReplayFast.packedGroup 6 0x11646b28dc11a5a059402e8205182a09ec0cc88451eca18cc6df921501b6347260ac535201a131a54dc083076e0c2c18283091aee36ac54d807d1c9613846e290670bee469422c8dc11aca089469681b304fe081460a4dab9aee0c141848d4f1b56359415481b31da11a3e3e187c10be61a3a6d5d0d923de3ab26cfc05b0dc9365e22c8d309ac300d41cf4ccd8f8a1f0c1bb93fe9967138c65940058c8a00147b24cb38f861f042fa82a70eed328e3e187c10bea1db264ec7c30f821e846454c9b8f861f049bc4c95877a44da5fac7c30f7e2fd2645c5f309be1db2631cd9d0ef6367a627c5a70b52372c6d583e31b3930463e187bf04ca1e9c96d4bf584ca4b6a54dc3b709ce0ffa54cc051098d2a3e3e187c10eda1dbc265827b11892a2e39d8dd6924316ec6d048c5a09603d2461c7c50f860ddc9d74899809a07cc3ba487d8796017c83b47098dbe1c22439c3d72131209e3e285370a62363c6c0803186ee1bc2017c02f0062343a40dc77b09fe12e46bd47f988620e0a3f2c4591a5d1f2e6b08d5d1abe0f8c6b347098f8a1efc38447c983e6347a387c7c50f7e1af435f8d030e1307d494146e587ae41b2347c4df0eed19761e583d71b0117762d386bf0c2916ee6c883bf1a1515fe2bf8cff1b2a0efc6c2457f8afe33e41e48d808aff0eec1ea8cfa8af735fc3c18dd68af335cc0358d5a89ff1e0c3c08d7489931f143e1816b06ea17342d143ff9b2e361c1df8d0087eb16ac2d48d8c80e301c4023809087db11fc3268fe087cf16ac1de9046879b175c30c43a584c6414a100c337062208ec1ad820111090e1e19c853d24c10b461b082e904190b2e3498e6684af122c062825685730cdc2a38e7284bb0c6c3278fe084af151c29e9240849f151c7f0409b8c5e026c2f3862a84230afc9a641f7806a16c48544177880643420a1c2650e1d026604c81771c1d046613d9096801f0edc01c87970bce1e743158119002e003c00a814300a6012410890a7034e403c0fb87530db61b540ea93f50c7d08463ce80030232050c02980490f2e1e7c02a800f0bce064c7718275076e07dc1cd83b50ebe2c2c586943112420f6c71082531bc907de0fb82111eb20f147b3421187920f6c7ab41f79c32385c1e08e0e83274d2c0d981ad1bc9050e1db879d032602540a14087810e3d5c79e83cd1eb1064e01c85e7076e3a5a08cc0390bce0edc315879d211a0464370814282ef3cf41ea8f588287050c7038e19079a385a0a1c14307b60f547a141439e8a0f447b341198ef21e742f387970072000c8468119076e18ac1cc81431c323dd46de8f591cfa139c7868eb9036609f436e817708ee443c0768eef006621d20a1c3b700721e742f3908d0232050c1ed817780720e642f3862b00061e7c3cb87791dc61b747ab8db11ee2443c2738e7d01da3adc78594151dd206cc43a414380720e642f3862b00061e5c3bc8e211a16383c73e84e71be6376c033827d1dc6211c36b910f1c3e03b42ee8de504a606b4166887321f504661db862b01320e6408c83c107923b8c70b41199c320f142488f668133026470c83bf1e8902661dd83c91c0d021e0438f4507723d9a043c39b0782021a001c0390f3e179c3ce8f2d1afe000c04c81191bfa0fd479183c1028504662f383db023102663cf8003013237f41ff80948133000c3cf85e7013238e407081199dc63caa04cc79f0006244c795879d1e5a026475881191e46133c3bc80df1cee42fc78188c301e904663cf80031afe1e5c2f383e702323bcc0bb89131e56037c73b8079246e0ed20bbc0831c72440c07084591e55046679a805300aa09d474e8ed704ae2d4a04cc0030f3e026479183e709cd02663cf8fed1e06000c3cf85e71db60264454901e8133026473b8ee301be3caa076c1f31d25026603a884b029a02640d78ed71dc63a4c79581f301c238e204cc05f21ea425c74e827b1fd5000e3cf8f1f0f3a3cb43cb8f35023237f493b889d103200d404c80ed1e56000c758805b0116037c0708e771c7242fc78181af1dae03260f98ec080071e7c0768f2b1e3e1e7479687971e6a04646fe927711263f3404c80390bce1de4064840b0c4a0ddc7f68f0300063ccc23480df1ced000e02e8f1f1e5a3cd493b8899123e209c4498f9d0b6a1a2c2ee81771dae05ac0c9824b0e1a1b942d180031d3a4874028826904ba4b140c4830325ed064e90c93a68193139c0648f2281db00e42f386e10c561e7c78f879d1e5a1e5c79a81191bfa49dc44c88c701321de41f68f2309fe37f493b88931f9a03b20bbc1af1d4a06540ec81ff0461046604c87970f3e1e747968f1f1e6a00e42f387790232050e74c8f2a823316d40a184cb219e3c8c2678eb11fda3c0c0bb8119114105de8679370828713fc2da88c502333f541bf9073085610b40208f311c72485476b40f58bc64072076c4cf1d6203267f6901f1e0502663cf8f1f0f3a3cb401c85e7076e0f3474b8f2a810f3d0c1dd8f568073313c006c5bf0f3a00e47a2879d007238643ce879f0c46026c01c8f2d001a17043cb8035077e1de47778f7510ea09ec4904039801a026c16585bf0b76170431185a50f3e1e5c3bc8039010e02647108de51bfa0104129942d1dc902663cb879f0b4a188c2e085bf0596026c00685bb0072381c043c3c907aa3b847a68f1f0ef200cc129817b10ea) (ReplayFast.packedGroup 6 0x1543e287bf206630446c88d450b5600fc30988ef11da3f547e6838311be10946ab867f00f637342188d2502ee31447268d0a8fcb1dec3a6c57f1b711c3e0238403220d00be04d8dc6800f026c3e287c302d61d3400385a32042005c0c487e51b8e30442ef836f00aa1f04049802f0b4e1c3a049c7330af500be60890330126206c38481f31b1235e401785ab23f9024e00b80928fcb05ac3e187c50b46026c3f28dc690371c2468147e58f8201541b785df01361a541fa87cb0e1f1afc3878ad70a1e2a423e5c7091b99024e2018092800f026c2e380071b9a1afc6e340078136172c34a85c70b4a177c02a80071b7e36246e5861311de23b47ea8fcd192a237c85a8d411aa234bc078807520de38c426592011a05001e04d874d0b961a5402a80070f96143c5c547cb8a0e333a34acdc7034f1dec6ea40078b9616943a6809b00aa371c31985df06de1f0430988ed1f9a240c46f90b5000e238c3738d531a6201d43e5874119a21a5462a840303fe341c0d381b71ad51f2e66492010806341a003c5df0c2623b47e6800721f11d362ef873301360e6c1b780550a6214d46d98d8509d216ac3a685c70b9636d46dc86bf0c661b9c3bd861311de23b47b28fcd02ca2b4c46f8d630f6207c46a6474d8b5601543e287c30f8205ac2d1870f0e1236d2387c6bf0c66254c5708abf0e761d0487f409b8136100436dc57f0cbb14d426045ff8366408a2bfd03326e513762188d1a8993364484e8dd484c317fc4fd409b84c217042fd839b00aa14dc29887bf0f82137404d87090dc2132472784750afe30e461b8c33185a1a4c2ffc64d1fd2359a2bfc7c10afe035c3e083050afe11dc18587bf28762bdc5c88b8f170a4edc3268ff08aff398ca1d42cd987230cc3498c168137170426e826100be015437084c90c5e026c24f87791b9e15842b98ea31b6d098668585c1073614dc298840509ba098423a4055876e423416690030b7601546d044dd8bca423a264c3db0a6e1c24064844c87b714dc2249215088d0b368468055124215fc1668ef12066423402a83b7099212ec2f383db088213743d7862e87b717fc67d8d9307b636522bfc2cd076e15fc31780c909b917fe2ff8cfd078233fa2ffc3c50792368a26ec53709ba3a4c22486db089915fe166908d00aa14d42ff8ea1220a15fa2ffc2ff061214d439384c50f5209ca26ec5370cea1b8422542cd859a423402a83b707fe3a4c750928920050b3602a908d06fa0edc166900286fb197467d83bd19f10b3602a908d06fa33ec1de82cd19f10df602a83d707963604166ce9325123a8202ac3b700aa417c166405580aa099660a8dc680ab0df41db83dd07be099432d83e30c1e17fc0df81b700aa360c6c28d711aba1c2464e8c11054643647568d891b1e36340ff821904f6132c3738d8b0e9a18cc75a892280ab0ddc1cd87c50a6e14c40b580551d26173475084c92006076466686f1049617bc21287cb1ab635b46b484dd218a35ac47f86e7242d196e3bc86090cb61e0c3bd881b17ea375232dc53106ee05ac3e285370b9a1bc46eb46098ef21f0c3e08d850c06322c6c746038ef21e0c3bd8d7117ea36321f1c39b02d6364474985cd0992400c0ec8ccd0b9e17bc21286031ba213242e783e30bba486c6e643e3a006109474981d911de23b447d8f9d1c520f8c302c6330d7e196a1f1c3e32436369a1f1c3e30fc9180e3e58d690c661afc9e385dc84cb0df41bb839b0f8a14dc298816b0b4a18242d38605199a1bc43e58d91060a0c247508c4f04ca1c9c25c82ab1aea36ec2c0c27f18510b361be8c15076e340467c8e931d42400c16686090b4e16a430186051a06341c33a872718a50b361be8cf9099217bc682853106ee05ac3e285370b9a1bc468483b720061094750824b1d26076460a8d01059a16042c1870f19fa0f643618cff0972341c3bd870d123a23f432d8a988e1f0b342c1837d19f213242f78d050a620ddc0b587c50a6e17343788d09199a33d41db85cf1d42092c60a8d010f82242c47c88ff11f61c3c7ce891f11de246430881b50e1a33dc1328d069233002487d86150e7a282a166c16b06fa33e42e68ccd19ea059426485ef1a0a14c41bb87c50a6e1bc468485cf1d42092c1db8055182a340448c8cfd07c6242c68188ff11fa18cc43b88af0dce341c26e8cf70f0606d413f82cc9233059426485cf1d42092c1ec8cff0972341c3bd86e70e1a246447186331533486c681490b899217bc6829003084a3a4c0ec8c151a020f8c681870f21890df60b587c30f8a0ddc1be85a30bde173c29885370de2333454d83cf07a60f5c2d5836d076e417c67f8cfd19ea3424682845919de081403181650e1e1c2468186330d2e24144858f6510961b9c0ca8d07036a304467b437d95360f3c1e983d7076e066482f8cfc8333172c2e385ab06da0c14184845906fa015c03e807f00e633cc67a8cff1a06341c67785d708ae341431982050332342464e82a90d1d06660b286e7050e1614425819886fb172c1be85351532024c6854a9b982a2a6c68083b720bd30560b585c111852a6e1ea83d106fa0edc6d28db3153630546bb8d4f193a371486c8d65050e0c2c182845708b237041128d2d040a2cea6bbcc9d060a0c2415982a324c641fa60acc9d1b8a30446e186e70b6a0db41be807d1c9613847e990670b9e)) (q (ReplayFast.packedGroup 6 0xfc00283db06de01543e287c30f7e1f040b58e5d0076346435f8431074236a462189fb13ee31144498fd50c86168c47788e30bda0f9c39a8dac80e300b4000803f000a015435e80711cba00ea038c6bd005a16c4000803f000a0f6c1cd80550f8605ac6d2842b185a27ec1c1840d112e011c47e818903b2431434e8dc0807716c42ea861711de3f541cf83a11a3100b60028db1000203f49b9800101fa00141ed839b00aa1f1429b87c30a6214d40b584c70b9600b404d8071007630b428a8c40807714c429b839b08d605ac29887c30a6e1f1402a839b0b96026c0388c1108da088c01d85150a2603aa01dc3050f820c2401d8c4b18ae1ccc3a482ab185103ae4fa8c310d3a43da04dc5070a0a27d46168c310b4611fc61986a308d501c660885cb07361f1429b87c30a620c143e0830900761ccc03889ff189a1cf461282ab202e11aa038c7330f8a1f0c18287c106121cec39f8a0d18560aac80b82408077172c3e287bf007601460fa868680771f046df91351ef900b63e287bf0baa421c35e867f1b99000600283db00aa1f0429a80712066130426e8001007610b461689fb188a0e0428a85070a22224c7ea8c41187630f47ce88ef0e7600b404d80510baa122c712409b8f8a1f0c3df816b0b82168c2f3861d0cfe3df2016c055005a15e4028c7c11b8a328c3b881191ac9000626e8071206614d4260800507b60e6c02a805101d600042158c2d06fe10347ea88ef005a04e468e402d8baa1b1483440018002206c13185c70f920612000d0330afe014402a802d242a344c68e87890baa000404d402d9af236fc3c485d5005915fe6e592151a4103ae2d585b51b85014602880eb0af3170402a87c50f861f040b5842b185a27ec62285150a0e168c6208c3b0bce2a2a26ec0051b6104e60f98138874300ec3fc40eb8b8239740a28d1e8137344c6908d1d0f1238ba038c0051a7603ac1ed80550a6a131c9b985cb013601c469f40eb885610b46a092151a1d026e3d187c1185a31046228507187644d439d8d4280e31f143df85d51cba343c71286bd0d8a19fc6a0402f8c4a4aca016c0011c5d0016002802d09ea15fa016c00509ea1972002c055000a01c4016802f013636146ba8dbb0f1203ac0df81b519fe358c2fa8709225e447c6da8db7255234aa075cd750f1236ec2d485d5228a23bc4768fd51f3a3f3464a80eb1a7a33fc1d08d631fda3b246a643a180d63a540cb80f51a9a09ec2659232813700bc016807100aa0e84201809b1a1635fc2ea914511da3f340758d9081370e842018071013631421d0c02f00e2026c6bf83a1036a15e462843a1805e00b40388d7f0f1236442b985a90baa1be400280550f7e1f041848619186e30e461888ef11da14f49a192571faa3f3460b833f068a23e40758c23178201446859399011d00b6017802d0b563642075c5d50741017e29b85310a6a1c2426e402d8e9a01c402a8dd5206603ac6c88d7f1a8a00fc8548893113a3e7440c805f1a1600b46ab88dd0af31c3c6b7405f80be1b92075d0330baa01c4002805509fe35f46b88d370f3200fc85488931f9a15e40758ca31a92132c03483a28af317541cd8055060a1f0418485791ab60e8c0db84cb19ee1dc401682a889ff06fc0da84ff1d3e33d227fc5cb00aa1f143e1816b0e1e34243cc85f51946168c283898880e300146eb80711b790fd63e187c10bea0a643b74071982214d403884c6812722847ea88f880e31e8404d80550f861f0440d8263030a16942c385c705be1db414c84cb1d3e01c46c38d011b7e359401a80f511423f540f9838308623472038cd0b1ade06dc547400787ea185a002c09b073601c400280071216103a003c00700e200140498263030a145411682e2812701c46088535098d001603880071b7a3644017809b0d7a024c0168c110bbe0dbc29a80051036131a002c5ab00aa161c2e381f1000a341c6e58d6b21363efc90640058b561b9c3bd861311de3f5448d887321520dfc38380051a05024e6e380550bbe16ac049861311de23b47ea8fcd11be21cc04a8cf289bb36d472e84dc80e3001c35e85df01360e6c02a8d91123e36cc6ba84ff0b5624643098d6311da3f3446f8d4d1242248c0df807119fd248e6d984ff0e661ecc61a49219d4e103a48fc02f1b22001c49085ab0d7a177c02a8d7f0f0624640df861311da3f3446f891f1a15248635e85df00aa41a44768fcd11be24846a4802d074233da490c0550bbe1af483488ed1f9a237c2d58919123e0e84685491f805a1c3c6a3491980d624ea485c535012e130247fc7c50f8208649a3402d808e100c7c84007800e026c6e38dbd1ba2364404987091b9a01543e287c1005a161c35d81ff043235bc7f481b71d3e342a016c5ab00aa00b472e8d250862487c4498fd51f9a23bc46f90471aae23fc485933b1add242e0db90a31a1523fe3e287c3002e011c80b83f59a1606dc6b7402d805a00ec0c4817783e63492049c7330d2a30442bd4007805e001c35f87ca800f026c0038587005e36f402a817707ea30440498ccf18a6100c62843f58bbe026c02a869507ea333c6298613080623bc47f8c5082ef026c0038587005e177c39980550ef205dc1fa87ad0c2623bc47fcfd5103623e66ea8d91192a351240dc0511dd905de3bc839b0136001c2c3802f1b7a1ccc34585f90bbe) (ReplayFast.packedGroup 6 0x104c1ed87c10b563dac449889d1faa3e7440c88ef005a311404b85ab005a017c00080550076359c2eb805d079a43ec13d873d0d1e3df201dc5ab005a017c000805502d633342e58dcb245e3df4659803a805b017c000800708ee0f6c02a81bf036e01446bc8d67005a327403f8fbd1b963df46e485d30ef61b0c309400580be3054000800708ee0f6c02a8537185a01446df81b71ace0a8c2fb807f1f7a085c9f84001800a000460a8cfb21ba07646c085c1000e11dc1ed80550f8a14dc29887c102d6014472e8d991a2e16c421583a1112e23f402386bd0d820dfc6cd40478f8a1f0c8628d9b0bca1b5c55485a2800b00040028cfb008e023400384770a6e14c49134005800e11dc1ed800500ca0144681406580ca1b6a04bc00708ee0f9a049c0511b1101c60288dbe800b0014023911c807f3ef410b9404800b00141bb800700aa1f143e1816b1a02341467c85a70bde10ac2d185cb1a0e00fc0388607229d01c668085d719ea01fc7de403f8ef61e1c3c48d0919fe327467b4005800e015431986c1000a340467c85a70ba210ac01f8ced1c4a40a444988971faa23f44778659229e0374677807119ea085c151407199f20db40b281b511c633dc37d802d1a0d00fe003868b08ee0f6c44c9404800b417c00285cb07e61972002c005008e06240f98047031207642d38007000201540b5803f104e3454301842f1da623c4302403f808e06240ec853106ee05ac3e285370de217442d38073000e01542158605120223ec44d88ef20520e7c8a78d23007e1e043f28e571a1d001602380070d8218cc02a8d870b6210ac03881891cba07640028d1c80e3172c32e806587e6417a003c05f04ca001c02fc0011b41001e0038db108ae3742003cdb10232026c03285d10f961afc2d380550f7e025c09c8fd5000e017c27a83eb00e206fc61b8093006a0e8490f865702ee303a049c65b07c5017e3e585a7000201540b58143037e185c47688f51f3a205c02f8d8d0b96333441385ff1ab9017e2d38055006a0e8490f80931b72172c02f409380aa00d490f8425037e0e148fa86e500b2024c69088991a61024e0b585cb2066024a0a1cd711aea35ec1c290331a6d001e0038db10f96026c08c86bf0ba2019404b81391faa169c02a83eb028601c40df81f707c501c63e585a700aa0bfc1848d71074201c468941438f1235fa09cc5d10d7e18cc2d3805511de241430b920d037e06646ad40978f96169c02a8cf7012e23bc30b86130f121e0c3c68d0709fe33fa04bccf90f96169c02a85351faa0e846768e5d0b96025c27a84c08233026c03285d10f961afc31985a700aa046447788ed1faa3e74481802d033204e467c8d07074244dc676814319e1066686682a2827300b47ea87cb0b4e015409c8e291aba35ac1d091371a2234d40a1c1f3074904e601680550272365a016d033005904e67ea86f9099104663e585a700aa184c3bc8bf506ee1f2c02a87c50a6e14c40b5811902721e1c6eb86f1193a0fd46b1920d012e182209ccd071ba648341fa8d6a82331de45fa81a6813701942e887cb0d7e169c00080551b0233ec04d81191faa23bc90686131abe1de41fa8bf518c5046602a83a11a2e07cc0a190531b3a098c89b8d388137174435f85a700aa0bfc1848d73037e41a44778fd50742345c038c1f32706414a032c7cb0b4e000402a853500ca360404d84031b2a01c46b9878d1da623bc7ea83a11a2e07cc13690528137011c34585370a62392423a409799fe0fac0cc4093999a34d2038c535012e3a7c260406587de417a01dcd9f1aa100b66089372800f1be432e40059fa20e82000c4dd000a0e6c3e285370a621f0404d80010bca1b5c08c400181363644003842b085a000400283db0736015429b853100a200b46df8d1f1ace07cc72e8899036a414c2e58d2f1af2098c049803a800f026c6c8800507b6001c03883831b7e16c402a88ff1aca019444c84311a3901c6003800507b60e6c02a81391982103402388eb00e104e604d800711fe00141ed838300020e6c29b85310d8a359c0db8d031ca211b2003c0070136000400283db073614dc298802d080e15e409c88991a2206dc7288cec8273349c68681b7027233ba2bcc39b0a6e14c49084407873614dc2988d1d009a07cc3ba846c800f1af404d8d91000a0e6c02a85370a62101c01680071b7e35942d88431912a0e82003c5310a6e0e6c002809b005a364406e90291faa23bc6c885ab0baa01546998e51000d101e00283e787b601421c1c7c50f7e4f421c0c3430a7a495a1bfc5e502331aec075c21f08d9026e1cd8005048101c60028065873614dca0340518f8a1efc2e380508077019487c402d844611b2000cd91000a0f6c1b780550f8a1f0c3df87c102d6000401f802d0b6200ec2e08071085630b462189fb13ee31141c185a31126173c30f85e50bce18746208c3f0d82190c6e7873511c501c601d85c1005a16c4000803f01fa001402a93732152224c44e8fcd103242f467e8047080e3e4491a8d4b11be36b201dc00101fa14d401d85cb098d00ee01685b1000200fc00283db06de01543e287c30f7e1f040b58071007636942158c4313f627dc6228383187e190c2d188930d82173c7ce8dc111c6405c2f68d651b8a1d0c84b403b80e200b400283db007610ac3628c3e8077175401685b10002))) (q (q (ReplayFast.packedGroup 6 0x267c3728fab02ca0ddc1ba8d911b4236c41dc851114e1021e01482d1133e1b947d580eb093a1b54538402985a2267c0ad870906720fbc37282d1133e05943458573010e066413280290df21dec49b8f850d8a468c28589ce8ef70c540b287cf0c8210ac8ed851115111b96168899f0ade059236ac0eb06ee007c00b83750daa023c1be43ef8dca26d2014c02907dd1d0e1b58ddc8e0f15cc0b246e585a2267c0b2856f09911b168d187e90a922762309c9fb140e195c4f642d18d8a03ac11682d10e0e03ac2c6801f002e1b5c3a1808d1f7a0dac0c486128d8b260c16887090d8a1a2c37289908eeb27fc525817514350b4638485450e0e1b14075868b06ee0de424086ab146e0d0c3f4894d129e25444308833101a3214076855d08da02fc3ba82d114e91dd624086c50e1203ac3558a370d1615141a187e9129e20cc642815901d91d362408487151100be28a802e8e8703ac1bb801f002e0dd436b92aa8e6b12f4137470f9e863d5c1df8e168e1303ac06c89ba8e0f1b6407546fb8742464457446e58a764eca36dc33f1ccd1b16075837906ea1b1436984468d8b1244075465b9c0e196c707465d866e439a32dc3bd1c350e161c28add144a194455945b386f20dd422643ff93da27ec4678a0684c30cd41b040eb8c12269c2ca859b0d7609841bb837901d60ffc13085b309ea1a2c1bc8375133e122c22386410c87509c2b540eb8aa203aa22dc22702c110168e191c087ff166c2ca83ff0aa21aec130865b0b661a2c4cf84f50272190c2b543ff8b2a166c35d826106f20ddc07542618b6615cc13086c487e719343644261933e116c23b85950b361aec0ff85b30d1616341bb801f0f7e00041ff8da11ab20fcc372849f0cba19fc20184010e0e342c6e381bd14063ef413043ff87fe267a1f9c3771b420dd41db83f287ff11dc1ff848d080a1b921ffc7bf0df50df61be83fe8cbb3eac3df85b08b67197422d8fab02ca267c32e86db08b6132434580990b36165435d86e50b62163433f847706ee0dd417f830b00021bec6e68d911b4235642d98707070a07f410c813d1ade39546a2470795064ecc57446fb8b62056411386fb0ad215142a389ea8df7235446b8f851f1e27048d183a115d11b962648477091a2a4454b8a9d0a7a1514733825d0672284c1138a708db71f0432e86c588b63eaa361c37906ea02ec224464391aa3e14321465d813205dc4c4465b86ee0de42ae80d708d91966623814a8c8725648d189ba8c4f0c548ce461d862a147a30bc2b706224f5494646139bba172c4fa46098ab61f047d54143828615aa303c48b090e2a42301c48b1ef5172e1bb83750b963cfc1de85cf879638022e5c37706ea3ce41318f508b8f10e41af45b59f124a3206cc377003e0de4012855b0d4e11d49278c8f01b116c629e853b156516ae1a08e9a8ac70cbc1bb801f002e0dd4a119191237a19cc0ac8563027e08ac36f86dd011a10342648541133e16ac25e80988b57284c54489cf1d0a28ca2d4c7c126dd169e33891908b230de41ba8675286915fe33991aa8af33e848f544cf8672133a2b1c017004a508c8b180bc86f70dd41bd84c289ff0cbc09f4431863a10c2139c32904e5137611f83512709133e18893b9277913263df8faa886308fc1698272885f0d1c154402980523eaa203c33924ad00a6385840706ea0dec263810d005210bc2838405148910be3e08a5914aa16542cf876d1516292a014c0011ab20dd46c885b506ee36843e085950052007c2cf82531afe10bc1db85071c661db44498dd71f9a237c6ab8137052e407c6b7442f8f7e101454b87011525101e28a8989080b0ddc6d0837507e7007c00b808f0b750fbe1bc837b1baa14e21f5c1110e6613ba1f3c4811ce50f8e1a8930c87b712042b4439f9cca158a0b2c165073e1b84870416586ee007c00b837507b6124c0b243db813216341cf85950c4e154492d837f15122a442cd858d06f20dec54b867f0c9a373429c43a58aa615d21d0cab7231e28a21cfc37706ea0e7c2498408873f02644c44385870a2aa432b8a20870b19343278a14870713dc4cc4099802e0edc00f808f01310dfe38f870a81330ddc1ba809884db151c19e8fe681bb1544902408781ba0ddc1bc837b010e06642b783b91b4214e2043c08701ba0ddc6de83bb1b41021e1bb837906ea0dec04385710a7103761bb837501ba11dc043826586ea15bc6c88faa84c70f5c7044257803e005c04741f782ce05a43fb41a78682095a0ccc5730ade36c47d5417786ee007c00b837502cb023420540dd81ba0dd47a141438ace15142a1854108ee0ddc1bc8ac908d61a9c2458abe8273264423f89a6823326b427c899881db12044e940dd86ea36442b88faa813706b48644097880a1b8431740938b0e164434140618b6e010403090ee80cb016c03240718b5a185a032c03323ed017e18d864f0a7a1f4a02ac78910e9014631b93c50cfd011e3ad84e8807f133c6ab403b9afe1e346e34035812a342a016c5110ae9001e2408ce080030004750800581da4a72000c00708ee017c00082a300fe00fa000c05f182a371c6c880550002001400386c51ac23f54477920d1add001604b8007000a36242168d1f000211dc1ed80df113234ba002c00708ee0f6c049805f182a001c23b83db00e2000401a808300be30540038477000a) (ReplayFast.packedGroup 6 0x34cc3bb82050bda37422cdc799097216346c888731b8d04566b780571afe00046ac80951a1606e4019827f0bc221144248839114e3b946ea811500fa36842cd9054822b35fc0008d59012a342c0dc80331ade015c2f0884510723b946ea8849114e205c13f8d5700ca166c6d083b10229166e68590b10b7612e46de41159aae35bc02b80011ab200cc0b1830b0a620c1403c8d3302ae037c6d884571ba208941028a2f17b231bc08a80c10ffd164600087c305fe1efc18485908b2b00046ac87c30f7e092c1298dd50f464c922c8c735264916363e187c126cd158e39a903e899300046ac825304a2375425e8d448987005c0b687c50f860f1c1dd8dc71b2217ac2df85a282f300046ac83c1078e0eec6d88dc71b22244c2e28d2502f2373221ec5ed0f861f044a2877709960e8c1e3800f1b8d0ffe2c3876c87df0c14184873305563f0a1e1c0011ab20fbc6bf81b9035a0f0a1f7c017000235643e287c30a6a025468581bd035e371c6b790bf02da17ac69985a320c616fc1f58ed909810fae06f8db08787342c43c8d6e877b00046ac8ed9012a371c0de8d0a874304fc26184c5009e172421e839885eb1a9c17a4385841e3e2c6424383891639ca1bfc34b27210dee18382fd04dd0de631785e7001a18aa1bbc17503c50d765878b1b058a2c2a168c2c306c505de27c925682730b241b1411986220d72043c23f1905005e00b8087133d005e00b84f50e16005c27a8119021a0dea08cc1190df204e208cc0170b1a167c08c873102ee13242a085590aae0b4400b84f506ee26ec4b98959062247ac1bc888482730b4400b84f50c120dfc4dd89b5004b14f49aa4017802e00944c1402f89164f92012c0250ac2005c4dd85a902c100960128387136a13242ae8561002e0582012c0171306009430489ba804b26b419c802512ca439c0c6888d116a15ac23b848b090e46fc56e802f152d00964d683390a8a00941c187bf12da04e446a88e11f0a20348c38361062213244b985551f4e26643a4897a827315ac23b91630d8604e21c1c9b5031b0ce42a2853d0c39009619c8545004a0e0c0c691730a3e1a4c188916314a1063629d832d0a8a39bc0c686410ce619f4303923115510e0e19c8545070614f42d886c30b2202ec2d9847715ba19044334025804a0e0c94485b087070ce42a2851f062a26d2012c545262e1c847d781390ad623547c48f85190a460401289e086fb122c2b543799f123e142b683eb230d0dd6320919085a3005c4c142578aa61fb20c6c51506fd05de00b8983135a0b144b940f986a21fca014c8d50ad500962ae84c8802f056400b80250052166c2ca858d06ee0de42cf869108ea156c07c401f868e007a07cc9a7137625649ae896c81db0b4c1f240eb8a8a460200bc227002d0366245809986860b2a047c54507b500961168016803f0b4c76e401781320b440758fab002e009405e8159253a021c4cf80ed04ae16c42a084770ad2235c7c789c1010e267c2d8854101da11dc2b488d71f1e23547c28f8901b2005c2c6818d0b361a1c1bb801f092a155407c808f07061bec0bb834524da05240448e0f1bca13543ba42d18132021c2cd858d0ac61a0c8d541998e76378a04cc0eb1f5603b404382d127ce0dd42aa8519013206621bac48d01d90b4616880eb1f5603b40438257933e11dc2a0825685a312440764265834a06bc0de8f0e84af25944d3825d136906662468988831318943d94143912213e48b040f994262a248c78a9681db25940768375226200a41bb837501da15dc320846f017e0de4235855b21fa03e45ef8189010e267c4d39423033213d412b89e70a7a0c6c910814284af13d44dd89b50a7a4daa0c4c0ed0d7a062405480f9010e267c2cd858d06f20dd422386810916095c014837706f22f7c2378119017e475a12bc377003e0dd48de90d308161e8c206418986f20dd422440f99312021c4cf848704ae0ddc1ba870e81db021c4cf80ed0e9a03b41bb801f002e0dd407c82651ea63d040488e15077e0622132c59b1dbe021c2cd858d04ca1a1c2b1868284cb03e4076837706ea3d4c7a08f69077a06265448a13002e009405e8e3c81f303b4014864101f21b8c13282570b9503e607685950b1a18ac07685950b1a18b49f380170b1a0624774801f01da024407c861284cb284c5448651152103b62cd858d04ca1a0c07691ab0b36163434183851edd0996043899f01b203b42c68377003e005c1ba856304ca102c20684f503123ba40bb80f9845603e470b81af1e1505de1ff8545141903b61bb802908de02fc1bc846b0aba156c2a0817709ea021c4cf813901da158c2d891d10ace0d1446b8ae91f1e0e82132c01f002e0232075c02906ee03ac120419986ee007c1ba90d3081503ae3df87c1010e0b440758099133e099423b848d14262a5c0cc8a9c84cb1efc168859b04c90b4624a849101d602643df8a971426166c2c686871512195c6e641998a8a097454840eb85a2066405f80eb08ee13d43df8087133e0de41ba837d089a02a48eb437d8b36163436f868085a3066407587bf0b3616341bb801706ea1a1c1688dcd0dc21254724837d1512284c32b8a9685a3166c3df82658b1a1a1c1c28dcc833314c401491ec82cb20143e940eb80524d7a06ec3c307ba37fa043c0290e0e0372014c2d1133e057c043802905a2)) (q (ReplayFast.packedGroup 6 0x1b9c91787e3110223b407784d30941016e01d80951a16015c69280011ab236442dc80410006375c3e285370f7e10942238eeb03f2211c7ea8dc711de174c766922f0d7a4e5c6ea405781c236c201dcd910076371c1eb8034807736440128dbd001e00ec68583d100ab3b646d8403b8bd200946de853500e6436c83284c6804b00ec6c8802507aa00d2012c0170006375c01d80551b8e17a43e287c3004a13d429a826680ab00046ac8d910ba61e041e98f07222a23ba01dc003007617dc2f48dc700aa015c1ef805a80af000c01d85f70bd2015403e8d6f00ae016e8088d0a80ab375c6e387811ade13d42988305061214d46ab84ed056613441438cad1052028c3d5403b89ea000c6eb80011ab214c429a803b1b8e16b402a91ff11da3e7402d8d5709da41ac7568d6e80b7000c01d8055001e01f48088d0b00ae07c46b74057800235646eb8dc70b5a47fc4778839006605ec12588f5102e23b47ce85d309ea003c02e8e2721f6351413d84bf1fd61eac0ac82dc80ab000c6eb803b1b8e1e042e984f5001e14c429a83df07b2342c6d8807308ae171422c83b51ba2373469984ed0bba3f4c4768d6f1f3a081403181948077005c3e287c30b7e256c2d14025930a168a001c00f056a00946e38003193a17cc29a90ad20c61302012c4e71aae003c64e8dbd000235640128d0b222635bc0d885d700ce00ec1ec83d31b62364422b85c508b237446e68d330c661afc10290ec8077139c6ab800f004a342c8898d6f00ce00046ac81b100e616b401d83cd032e23bc13d883919361e6c6ea90eb2156351201dc0011ab2003c0128d0b222635bc0d882b1099616b42738d57193a36f43bc87871936375413d9061105221146a28fd5097e38cc6c8402589ce355c0078c9d1b7a00046ac8033037a016c1ef808b10223e74012877907ea326c6b7827b278500960078c9d1b7a139c6ab80011ab200cc1ef81bd00b6022c40b88f50b5a0f346b7807f2149003e0008d591afe025468581b900ae009401d800f1b8e16b402a80611b421a3c2738dbd1aae0f7c02d80652456205c6b788f5205a18642e882191ba1018600090791ab101560008d59001e371c012803b012a342c02a806120f2368202ac00f1bae01543d68dc71afe00046ac80951a1606e46b785ff07de21141eb88391b223d54051c4bf1a89018601290d880ab003c6e380250076025468580011ab241e46d090d9007635fc0008d591a1606e42c08d6e801f009401d8d7f0002356404a8d0b03720bfc18480551b7a003c6eb80a31baa09c43d782530dce3264529893500c20f246b78d911b4216fc66640a3802e003c6eb80951a1635fc02a8dbd000235640dc80330f8a1f0c2de80a30b46230c2f58da1201635ba051c00f1bae02546858d7f00aa36f4012803b000235640b68d6f04fe24d452e825107aa351425f8d90801f005c0128d7f000235643e287c305fe0c242f3858d00721e5c00785a31baa09c41298a4280ab009402a8dd70f3a163202ac02500ae35fc0008d59012a342c0dc803300aa1e8c6ea8ee5106e3e742ff90931add015600b8d7f0b2a009401d809500021f143e182ff061216441388c99191a294c13f82811ade355c2f594110b4636842df85ba807735fc3bc803b0b1a375c3bf87851baa16446de403b8ef235fc00087c305fe1efc3e083091b8e00ec3c4857b1b7a37543b785870ac5009608a82a71b423ab40518dc7004a00ec2bd84df1b79009604a8d0b0146371c08a816d054e368466680011ab235fc01981b904f601546ea85c91b220f5c75684cb0bee0c143df87c1061213246ab82ad00ca137c3af88151b7a33546698877118e0b3c01285008993139ca0887b31719028e08a816d054e368466685f700ae35fc0008d59012a342c0dc8033060a0c242de85bf1baa3644772883f113649dc6de80a328220ab2153c017022a05b43e287c3054e371c2f5859b0b450a9e1cd81151afe00046ac80951a1606e401987c30a620c143e083090a6a0f2c2d682a71aae0ab4032907910261de441c8e6d099205ea153c0011ab202546858115054e15ec83c411584f635fc0008d59012a342c0dc8033060a1f041848d6f05560aa42738da1212e21144248839102e3b948fc8dd51b7a1324271817b226a16b46e340579afe00046ac80951a1606e401983050f820c2402b827b022a167c6b782a9025e01f46d09097108a212441c88171dca47e46ea8dbd226a13249078dc68b3f015c6bf80011ab2025468581b90f8a1f0c298830500ee01fc03d81a1033634cc0ab8da12042166c6e383cb182e03145e0459b9afe00046ac80951a1606e417f83090b7a16fc9b48dd50b76094c6104115860a0c24155807b0559015e6bf80011ab2025468581b90a6214d402b807f00f636846ab81151bae13cc14084d51849045603f8da11a1600046ac87c50f861f042fa90210ede00343bc90791b8d015e00b8057003a35fc3e285370a6235bc08a8dd70b36368403e868f19361bc46ab8dbd00721ed42e4827d1b8e452c6c8459b822a375c6b78d7f0002356404a8d0b03721f1429b85310f820e6c2f1859b1092431c76581ff1aae01d469982051ba217b435d86d908d9166e6b785e3022a375c6bf80011ab2025468581b900661f0c3e08817113647e46de859b1baa3b9441b8f9d218e3b2c6ab807509c6) (q (ReplayFast.packedGroup 6 0x23d40bd82bb0c3100ee02e81b90066242201ac53d0a8a495c2b382e52691009629e854502c9003e40693cc801b4f7c4434003801a003c1e1800326e5003e00680251b8e003c0008d59012a342c0d78d6f217e3b641f58d32800700340128dc7001e00046ac800307f617ac6b781af0069000e00b80031b4200946e3800d001e16fc89d8dd70bbe0f0c6a280011ab21f143e185310a6a36f427484cd007e00ec54688a50b460bec2f58d6f035e01ac68580491f22355c143811e807f36f40128dc7001a0f0c0018da1001e14d41e483c11a1636c426287a5012d00360128dc70006368400785310a6a003401f879f0f52015c2748dbd00ce0f241dd8d0b2022364201fc00d004a371c0018da1001e14c43e08535007e016c02a8dbd07920f046858db1228242843178c572716126c27484fb19c901560128dc7001e000c6d0800d00b616fc29887c10a6a44ec6eb80551aae13cc26a8c4c80b736441dc83bb1b623b646de403f801a00946e380031b42003c2988535007e179c2c6805b053601a4275403f801a00946e380031b42003c2988535007e13a4279806500ab443468583c500a900fe00780031b4200946e3800d007e375c03180671b7a0c141848c4b0e7a309415985eb00d30fec03240679aae375c1828309098635bc15982871849018e01f800d004a371c0018da1001e42546b78c4b0e7a425c422883900c636f41e481791a15018e00680251b8e000c6d0806300cb09e42dd40638002018c6ac403f804a371c265805b007e375a031c4b9097637548758d4480b71f0c3e085e70ed900fe0128dc70c5e000c6d0800d0996003c2668dbd0a32125c6d88241077217941fd8d90801b00946e380031b42003c3e0800d0996015c01f8d6f194630e45458c3480af1e7c3d48dd7099a36f201fc017004a371c01f8dd10bca003426580031b4200046ac87c50f861f044f98c390b4616942df8d9100b6211484b827b0e921ddc6eb403f804a371c0018da10d16015c7f4400d804a371c0018da1001e30bc0068dd10bb600ec454884b007e35bc035819500af07fc29b85310f820b34370846a807f14c429a909509e613ac3d083f4807703d41d18d6f00d242546ab400d802e30bc0128dc70006368400780011ab21f143e185310a6a17944f990630b4637542d285bf1b223af46a2805b114203d46b7909510f213cc00683f4804b000c6d080011ab216b401d8dbd078e00fc6eb84cd0f0200941ce403f801e00046ac803f036206f46b791131a1500fe0318dd10006368401d8dbd078e003c3e0806507ea35bc547858700ae1dc413d829b007e231202bc0031b42018c6e8803b1b7a0f1c0008d590baa14c429a84cb09d603d473480570066342a032c3c70baa00046ac85ad0ef21e6c30c8dd511de23b441c8fcd21d6233485a8d451aae34cc078829b00ea210c09b8d6f0996444c9008d0a80c7000c6d0803b1b7a0f1c2ea800f000235643e185310f8214d40318d6f0be20194736829922261e6c3bb8d0b1baa132c0de920120ea23a2032c0170f8a000c6d0803b1b7a018c6b785f102da0f1c2fd85310a6a375c27484cd0f02332c38987aa80c70f1c0008d590b5a06c403580631bae47fc83a909080c701ac0008d5903620f1c2ea85ad0bda2a3c3bc83cd032e23b413d8fcd087900ee01a800f00761e841fa8d6f004a000c6d085d5000235642d6803307962a3c2c385ed1ba23bf46d880571d9e480202bc0011ab21f143df88a1114e20e447a88d100e2076435e86bf0d02373201dc0250006368429885351bae025468583cb0076355c27984d5185d00ee0018da1012a342c1e580011ab200cc6eb80250baa16b42fd836f02c61efc3e0803b1ade21f482380710d2a018c35e827b00ae425c4628dcd108a212c39d87371072161466b864711a1018e0018da1079600046ac80330baa16b43e0806300ce1cfc03292011fb63eca033c8c50e7632a2032c1d90bf61a543bc83cb0002356401985d50b5a0dbc0b187bf0e7e1ce490088a1114e20e47b288f502f6191c038824b1b9a1af47f140638f7e1f0466b873d194d015e0008d590f8a1efc9cb81d909723a946c8403b800235642d680031b42003c3e082970796175461c8c230e921cf483e9200804b00046ac81bd0069000e00780011ab214dc29885350006009401d8dc7036206f46b78d0b225e3ab47e985f7223e13b41de9278807700941e1800f0a6a17a483184c70a6a0fec2624025801e00946de803b00ae484c6e34061850e25da02bc03b00ae01846d883dd2272342a030c00f004a36f401d80011ab216b40318d4500c220e4477883b11fa000c6eb84571ba2019c22080651a49019e2e980011ab216b42fd87c50f7e12e434a86150bba1af48a48dcc80cb00046ac85ad084a10fc6e681dd0c09018e01d8025097636f2030c0011ab200f43e187bf02f643ac1258dd50f4e40f202bc0251b7a00ec0018dd70002356425c84bb1baa3514917900521d500ee0128dbd001e14d46c8803b012a342c02b8ed91b8e01846ab84e108b234cc06d8d250ae604f490484c680c3367c0008d590b72204c02dcfd51c65015e6d880951a1600ec6c880251b7a000c6eb8ceb0f8a1edc3df87c100ae349461b8c3900b630b4214842b084e37340fc91f30d0e1a144238c0f2822170c3698dc7231e355c6ea8dd11282) (ReplayFast.packedGroup 6 0x6600c926485370d3414d42f589220bd2120c55504811dee19a9192877707c41dd42b186a20ac23bac31b24fd1dbe05791d4822b0b5408a425b8002096a0cac3510329047e185811e8ecb155c21f87f08eb3155c3a9c323069611023a6c4a30a0e0fd21cdc53b16260e6c3a68b1488831104735474d89421c4a3a1c32f1f5e19f405d829d20664a0239ac0bf0aaa040a1cdc53b07362c4a34cd15d1cca505a1cdc71302a6147439a8b1b065e50641cd8b1f26062c64245915d11aa3e24215928d16121d0c586439b89f21ceca0b915b1296253c05f80c51f9622d4584876322ba0e6c23b848b0d3211ba3a1ce590d72107407a473582821c4c395c5610e4b4f9c0b047138a7a2c72387c34b23751c1e8e586068b8f171c2b346f582da1bd2381c16f02e21f041a5830c8db31efc9e946d586aa0c322cfc3b508dd158e34981911e25096615b823b04b1055636c87031461054e2b183670e261c1c196859d0b2e05bc0b5870f06a605540a9859f0e4a1aec36a872b03fa190439a47378a8a48c239ac71312d226dc2a2923113451cae38783530e4a4c648c84725a2c61c1a2cfc70722c6167c080471986220e0a389c7130696158a389c707065a181438747078f7e1c1c19183671f691c3e2cf81608e133b7c8c84707845e167c44f85628dcb128c9b046af8a8e3a122cfc5630e0e1abc8b1859f069a1a561ac822e8b3f0cbc357930322c646448de859f027e1b9434a86df097a0e9234ac5970b421dbc4db869512c226340578e448d5f1c1c2b186e50e120d4c1a683550d5e0d8c4428f850e1d1a9628586a48e1f26dc4aa869524d91c2e4d189b712d23e1c4aa47098e0e0d6411a45eb862217aa383c15f12fd1c0e1a089cc8df70ce419a8a408de3297c55a89d125fa2a7a372d31d09d513860b6816f09c10b2e24582ca8dc3190473746d9946229f44e68f8715091b5623b90cb0902122c55246c58856031462346c382da0c7c1b38d6f1f691b060b6816b0e851ade0b8816b064a09ba357c9a9057e25da34fca35018a274234ec17102d6438a34ac9a90e7a25da347c55324d11a0e2a991b68d031ccc82c4673920a1a5a331c31510a21f422bcc315058a15e444846619f9e4fe231fc3cd110918de7c791b08c3b0cdc19989ca8c33153c28285748c2b14f42b346138f2224c41b146098a7a3b1a303c003246d18163e083571f6917fe3e092368bef25544db8c8512d117d619a851e8bd70d949de45e186be24c43c945818b0225da2efc5470bbb0c6c1f644858636193c2428fe08ba7174c52345db8a220faa2ebc499254517563f486c10ad1174e3808aaa8ba3293c56a870115b1172e5668a4d0e022b3a217c2d7085d17264e8919d13b917165368a0f1266297a2d8ca1d231e2a92275c5b1056a17142e483150b6647ac4438f8f0a260c542d484eb134517268df89b08b8b16c41b5897e8b770adc1b145b182be25bc8df89b112fe0c6428985b10b66268c19b8361110e3e3c275d19d24b62632217c16d003a009c0b8834709d610ba2d8c96f0b6216ce0ad89548b630c640b683370b6226dc2a69381110a3e247c28caf0fce044439982af12ee0adc1438f028b630cdc1ea8977056e0d6c4428f89251a46e44ca442f82da05c421745ad800611ca2d4c5512495168e19b833913d1167e00a802322c64c0c05e459b811206922cac71f270d16464f18353147d16362ab93c08b0b35fc7da458192de0adc4bf457b82e205ac39382708ac71efc1978fb48a6b14f49fc45318a9a12ca297c9a912de1c044d84501a5320d8a277c7691cb113ae9f482aa89c30d3411242fd8cbe13843f9852f1fae0bf431f44e185f23f5a26fc0f51081135635487f4899b00fc1e985e5081113262aa83a724590cf608d82bb0e7e0cf47cf44c3a4160522259c33725c24bba20ec1d5083912863df923683f71cb40fd8fd888e313dc243856a857314ec24082b888b3195c2144457904a039a220c0550fe110fe3b28761007d10f62a884ef08ae15d2215c54725dd10a618a917706c10feea0c87bf0aba11cc252841b08e21a241fd83d309661f7a213c32f0216474a1fdc41b08e21a241e9844687eb0e9ca0140cf839a02c406791a087df106c48743eb892643821f4c5530fe201543f943df8e020b14495409f8d661ab401f404b843a08d41a586ba802f027c025801687b30cb49eb86791fae199c01f40558bda3f5c31b805487ab1d647d443d38c6e17bc01f43cd8a9a0f321c6c38d017211221e6c3451f123e1410587e9017e1a2c93543c98ee6030c3b64017802e3e521e3c017255d0f0e00b93108783005ca0943bd802e3d8a1ddc01726450e8e00b9326873b005c9614289802e0a2217dc01725c50b3e00b8712859b005c99542b1802e4f3a153c0170e050a6e00b872484cf005c35b4253802e1aba128c01726b5090600b8fba83e3005c34e41dd802e49120dcc0171d19065600b933e82f7005c8794179802e24920b2c017259d058e00b83e8823f005c96b4115802e4c5207ac017252d03c600b92ba81df005c85940a3802e198a045c0170d3d01fe00b875280e3005c8ef4069802e478a033c0170e55019600b866080c7005c38c405d802e3f9202dc0172049015e00b8e7e80ab005c3ee403f802e168a015c017005500ee2eb805d037200cc01d90fb011616b440988171072)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd3410d927902624bf40488a168263299453184d1031902469c088851f0a49b419c854d1f120524105813b111a22d4445884f062a1ee465592fd050a0a1c55c89fd10f614f42b484ed03b6012e06f81c0804f054c4d8401d807607fc0a985970b1e05b400a801d02d6009c0258ad902aa29fc502817115ca04c40ae834d0b2229b43e48a95012218ac2cd413182da005400e813082bb172c0ae41718096054c01d802715b205540ae87c106aa172a0aeca7f03fe4a1c0b889e30b2209f457280d702b909f60b6816f0a8a0ce41b0888501ae3e148c4822482e3288c943848b0a8e3e3415c865d017e2abc442888d1f123e1445a856d0ad60574572870724da1344560415d82da05bc1aa92a48097012c013856102c20556297836b02da005400e816b12b602340c9404b82b200ec1a9804b02da005400e89f11c8e3ed4098c78d04fa35ba030c5470fc9012e013856106b2058418a80270a7a00ec0b68015003a0d4c019804b0b9602343c68d6f1a1606bc50481311401012e02583150a7a221c7c7914d00c2193c513813189164fb2030c8871f1e22147c283150a7a16c456f854506724fb43f484770d16035c2ae90ca80974e044db4027804e00ce647803a804f26dc080815f0076055413f815d0066172c1a9815302be00ec2ce85970b1e05ac025834d0436009c53e8a7f24d619fc539864d1df1009e0b6816b1d8a005400e8027011a04c42fb8de51d523b5c0db82e11dee1e7c0308efe82bb00ec0a9815f0b3a165c50289f102ba0ce4281804b043649ac29f89f8806704040af803b02aa09fc0b68015003a05c40b582a900663c0c0c990a3215640ec35b8580806700ec0ec81010b2e163c0b68015003a05c40b5808d04ca37cc314862b0f4a1ea486b80330ef213ac16a83b70d3a3c547868f1704964cb47f585b702fa3abc41e84d11f810aa60aa85970b1e05b400a801d02d606b40d781b10552023413286290c561ea41f542a98b2e163c00e8f2f1bfa18a485586b709d509fe01d815302da005400e83050f1a35bc0ae827d835e20520aec16d02de28144f8938102b61fda0aac15f046d00ee2cb858f002a00742d9815505520dac1b4803b02020574046857b0c521b044f78a0914024d744de403b8d2a0aa41ac859d0b2e16cc0aa86bb00761b0c2d0853d0a5e09f45208a09032229ba13ec42f04fe09f482d81590ac62772297c36b0b0910be51680d914d10b2e1a1853d059505560a986950b6600ec217852f02aa25fa2d0c03b0d2a054c53f8a3f14da1b0c0c88a048a5f26c40ad861d06b20c541b088871f1e140c28d853f0a5e4a2418a85c90d3e4c3a297c5a10b1e16742cb869109d6160439882dd0a5e39d43e7869f0c8202ec37b4503862a0d844438f8f08523b1c32086f90dee04f405d869d09d617448ce85d2885f1a54217832b0c0910be0b0815586d21c0a01dc5b30d2a165c2c781550b960aa41b58159085e18a4361858500761e32154c5b3046905560aa83670a0505562d990af02b605b400e802702e205541a882a905561da409941558b66057c0aa86fb0e1517de15e89768b671a5411685b312fd172e1958fb48b67054c34a85f7065618143e08fb506a2205c2d0858f0b3a165c34885cb12d2256c0b685b30f5625da2e5c7c106563ed4198831506c222147c483510c0a206440d8ec708521be432086f7027a1a742e58787146a0ae44e14787885626f44e589c703224c243c345cb9476276c2e592e70fc5205e2d0858f0b3a165c348816d147e28144f187ab14d917de34a822d02a617dc5428a4115ca1bec10788871f1e206455a853f1d8e10a437c86410dee04f434e8a5711222b8c9c384eb158a2b442408e788bef1a542fb822d12fd17de0a989b1270222147c4881702b617da40bc6951032205a40dc53d1541206605d86750ded205e4c69381111a22d429f808f133500b624e802c8af715ec27546958d2a0da41b3836b102e3ed40b68d6f0f1a35fc0d689ee902f205c2d0858f0b3a165c348869506ce0da440c836b02da03142c28fb51ade1e340d689bc903334cc7da481782b21a5634a897e902b023468548138d4e4c12408c547096520163808ec68ff3154499c458586ce0da42c247f7910a4edc4de403b80060edc00a801d1b8e023401d8d0a8fcb122c12e47e3a3722ae23eec32501851f2e7dc94168f9315340b6816f057a496497e8501110a2b0405f8f891f0a4edc2aa83a7195e461c10e88e70f6f04445f5456382da272c4de856313851eae06281911ce1175e20d85d705e91bde0b7816b065607f2276c53d0851139e7c48f85195e45ec93643978946141427642db859e0752087c22b021e14242d48160808f128c2848555075e011a0eac05d270d043e9318125025644fc9df80d706a61aac25185090aaa1eac112822b060e05bc0e981d50056043c27387510eb611d401f82cf072e50aa087c4a30a12155427483af059e1bdc01f8621072e1ec408782da8f5743649fb47a786460a9a122c24523591e8e47e891c8f431294239472380721c8a3cec31b200e1f4a3cdc2cd24c51e6616285c68f0f0c443c3429b85aa0a6a131c3cf04c51e5e0008cb089ab0d5426a40ed868e03b226ec2d509b9047e181811e8f1b00046ac4789862e4f62141c33b0505080e19d820284a3165c1284787856e21b23c0c3272705) (ReplayFast.packedGroup 6 0x37e1a881dc811715648b4404d853208643fa403d82a6055a01ac08b02b601bc29e80df064e08fc0868159049600d4061885f0002000c3c68d4504ee0edc01e86f9009a36f425c85071b2232e42dc907b0ace227446b88031f1e50340be404d864e043401a885f00060d3c27a93730722110427581ac806b056c03780df01164a741938159021a3a4411f81c5009a1be405082b5006a038c078812d094a2f949be8b7681e3498c90140e3a53a08fc185834f2111028694e810d064e4e3c0f7826e809b02841a7823f04ee01340f78e93035a10bc26393a10b1214b401581d701a2055a01ac08b02b601bc29e834f047e0c9c37c872f0e3600d4494892f1f1e22d4a0685670342038c97b81a4806b1c6c39786f90116056c037853d01be056494e8e91006a038ca068941116a159c2a181a101e21ccc3b48791196d06860ad806f0a8a037c7e340f1a53e05e431e40e381be056459340358e361cbc37c929d01420c2c0ad806f01be022c0ac8e91069e08fc05b92ad077a4e8401581a105661ccc3b380350f2232f206fc08b02b6037c0378327047e043494e843f0e260c541a780e30df24d547638b1f066a323c58440e3815208fc8bf8277056a05cc12d81ef06c607149038b0681bf022c94e832702b6043407182c906c6221c7c7834f047e037c03740e381160c9c0ad929d021a3a4411f8bab01c60d8c9c0820f056a2ee45a48c0709be03c476140e3869e08fc4438f8f01bf459437c917f04ee096c02680a1035a1102045d29d02b60d3c037808b04264a74086823f064e37bc15a815b087e01bc04584cd01523a441a783631116208407180df01ca120414b8b9a81bf02fc06f925d09ad038e07180bf22850a5e93e8440842702dc220408b869e053426f8297253a13ac0d680b7047e0434193804d04ee1cbc38d84f101160c2c84f803f087e1294343815909c211dc88b82130dc617a423744f1a53a13ac0d680b7240513ae26f8297029a4a74193823f021a05641a780b101424ad412d82770e5e08bc045c22501164392270c4df056a4a7409684cd064e08fc086843f1d22135a26fd29d047e0c9c9c786b5016206b2252d27d0949135e5d2941b176d1336193823f021a4a7421f81591701129605981ac88834e840b5443f9fb21cb495e442f847e420c13b441d9e5e386c0d98f0e87970f2c7a383bf1eb50f2e1eb83cb1e79104e469835c880b106c1979419084e1efc29c87a102f61074253803f02ba299c6ec83fb876600aa1f4d2370836157406b92630a721e8453384a702f609fc5ea8dd884e708fc139420786760644103408f8a7e023a1e9c047074e0f4a1ecc0470aaa142425184e920b20f4e1d880031d7e10842118014878f0dc41b9887e8783147428d873b09ad0eee38f942b0982111c2528665007d0e8e312849908250da6365891123450bee15f82bb16a10b6e5ae82b716fd0b3e16790bb200213fa167c5530f823f5c3ec82f9209a1ca438b8221216e17b431d83c6859b0ce418a83870a7a0d7c3c2878b1f724fca15cc41b0aba1efc29c832f01ae3f5c8de86770dda05ec8658443096e13fa158c53b011d025e44688b5110a3e1419c85450a7a175427640238c9a008a035c06b09e100e62f38e990072025a154c639007d005600a82da83ab00540ea42a7802a1e9a14dc01508810a2600a8752850f00543ac4285802a1d9213fc0150f35005e00a801684fb00541fd4267802a137a132c01507a5027e00a809e84a7005421f4241802a133202ac01500a907c600a83d883bb00541f441db802a0f020e5c0150775070600a83a28373005414441b1802a0bea0d7c015059d00c600a8030835b005416641a5802a0ac20cac015054d064e00a829a82f700541334179802a094a0b8c015048105be00a81f082db00540ee416b802a06e20b2c0150329057600a817a82ab00540bc4153802a059208ac015022903d600a80f481df005407740a3802a028a045c015011501fe00a807e80e300540384069802a01a2033c01500cd019600a806480c70054031405d802a017202bc01500ad00fe00a803e80570054015413186224fb2060c757253d02f61a18f98812347042028f6d07ae385a01dc1931e063b5c0d78dfc806706b478740279e5e3c0c0d88ed6804714fc214401d84ca069476281b71ded005601d801d045600cc355815d0122273454280150836124401180bf0436082c8ad88330e66253c0988a7722a21bd452d402382ba2734270927914b64bf453b40158076007411582290122284401381530b3a163c00a80230d0e02f45398657015e390a048c03300760074355815d0b46009c18a822902a60d844428f89018202444f48131158a152c946814b14de02fc2704131803a124401d810f8d560552060c3150d5605742d18361110e3e3c442816d02de04c408793b7069a03042e2410f944e24cc55a40c182763e147c486ab02ba168c18a87b90d7a07fc105926d234645e414280c10bb221ec31a8697120a072c4998aab021e1bc20aec16d02de0d4c93d413193a2463c4df4091804e4e044428f85003a00ec35592f909220244098821b02aa275462491510e661bd44e5415588362f7c3034131883649ac270927913b6272c4ea874927e5024600e84910836009c9c088851f0a3e2419c803b0d5608a40b6816f0a9a4edc0a4926d079a)) (q (ReplayFast.packedGroup 6 0x23c2b491a30416263c23b868b017e396a004c00b06de002429e837306e21eec2a286cf05d60b744ab815902fa2602004c00905da265a1fdd42302c10bb6005836f05da0fec0ac89570942263c3dd853b05b90fee176800b06de05644f283fb0e0e2ac21fdc00b02760dbc2a287bb06e60dc429d88ad11aa12042b242ed9366002c1b7804f237e260425083bd05da14ec5568a4906224f2ca1088851f0a4fcc89e873314c205842ac812d090e41c42838a8685db002c1b7854505da0db44d543bd89460ef43968fd9021a4a7485d84c685e71dac02b429988ce13ca005c04f0016267208ec4ff233e1f62005c2f313560a6429d898f023a0a6417980090016128429d8ae70bfe2ac214cc00905e6002c4d9811d05320a1c4dc4299853226021dec4a30e5a043428384c4853326e414c82ed0a8e00bc93889df1fbe46f439986f90c250db61628970823b00244cb400b809e002c55d836d14f204741fd436d958e013c55d811d0779002e4dc836f023a0db4005895686db0db44d543e186ae1da4950436d86de0db41f082b5057e25e43b4835108ca3b744b84465825a255a1f0c7c10a7a00bc1f08887111222347c78807116a45342b5864108ee12042329237154d11967ef86a70e661b8c2fd879287c30c542ab821106be0cc43f88769260e29aa1b6c53d058a401c44842f38012013c8df89b905e60f841b68abb0e1e29ea1b6c7b90a7a0db453c82dd07f50f86561870f15010bce17989b286df013c4ce436d8eae0f62179c2f306da04741b783bd93ae0ef49278abc877b04744eb837d11ae23847c7880d00be083c50c92c714710dbe3ab925306b2013c0b0436d809e2a8c2ff8aba867b04ac2f781af083e0752179c4f1009e0bcc55d8abd023a12042b589d711c2497c406820f14710bce278804f05e646e456542f389e20474240856b11ae23847c7880d041e0bcc4ef8a3d258e0ef2179c7570aae135492989c485bb0dcc1b8813b0a8e1b3a140c4ab024a451a08ec547023905f629e87b906e60dc436782f10a3d047609d837106e61ee429e887f11ae1852004c04f133a002429e89b3023a013c4ce80090a76263c29e89b3065e50641b6836f232246f446586650e2e25c401f817d12ae038c4dc82810e7e25e413385ef1eb212e479e4281809e26741b9836f0ec62304438833d12f21d9c13385ef1ec105f6027899d001214f44d98779099649c44dc82dd001705644c04009809e26741b7837300121ccc0054009809e26741b783730012002e3b18fcb11b24a42004c009136605f400589b882fb0f8408ed1bf1355002e027899d0a860dcc1b7927112ae4b641a8817d12f100260048979009e26742a1837306de119426c811b0502255c0ac84eb1301002627d87b9009e26742a1837306e209ec24482f30f72013c4ce8583001600241b9857d06e2050408e81591056159c3678981124e235c17584eb0e963e3c3bf87d088cb013c232899c8913013c244899c89f71d244bc804f133a0f844d585431d2225c418c84fb26ae260227dc04f133a1ee42a1837306e20564179c95702761b3a176c37306e2159c17988d505da0bac45644eb8a7a0c5417944e18a7a198444844df89be11ca179c37306e2171c17882f30d9d137e253815489130dbc1b98543117511967e588d90acd0a262ad8288887f1194860815484e70b5413943e187c20bc426f404f809e057c4c043fb82b2275a1f0c7bb06e60dbc1b885490e7622f21decadb231e287a1cbc36b0555013e2ed898702b6013a14bc4eb1fe5013e027895683df153c1cb404f809e263c0f7841b091e15442ed836d06de49a400185390f42129c2568ff30aee3cf405c80b307f601920f7c9a5009e263c24785db077a000c30583370ef20db41b7848903de222c45583e1246e0a5a0f7d0e706c20c544d981ef12c5096e12d843389a249b21efc75f07b10ef6027898f077a496a0f7c67d2661013e0f7804f21c107be24b81ee852f265c27d89aa809f0a5c4dc804f077b144c4d5404f8aa610940f791b70ae6056c02789b322c646f48c884bd0e2e13fc03386a720263f7c2f980a4809f109428281ef02b615cc2a991b70ef213d42ed836d06de14fc35382570fe61ccc17c835107be4ac42cc804f1e7a17cc018877308c60a443758e7b098e04341de404f89760e64027813e877b28ac06289c8859f46f48c885c30cbe094c7ef41ef83de269214bc4f50a2610ca0f7c43f02760b3c2a681ef13661384167843f027615340f789b306b246fc14b89ab0aa2128c93a88850779138627a91bf0867141416ec4e1135507be1b9837103dd0b3e2418433136610941ac832f237e26e48de80df0e5a0b742ed836d059e25e44b882b71e3d14ae32086f90fb110ce1b68371086514761aa81dc8a070cdc2144433862a14fc21944f1862a14fc252439187224772275d3190aed138619c899709bf0dcc1b785490e7646648b744d78c821b8a266c357260e2692252c36d06e2120c219c64d0866467221fc15b12ad0f0637c87d30c824afa1dec36305330b244ae4297852e254440689ab132e2604267865d06c625c44b181fb856a07ea14bc345135645bc4cb425b82760dcc1b8852b106a0522109d0d517bd07be29f864d22f9075e05f8f8c834318fc9c0417d823613644608835251903c605f86b924d5038e1e088bf282d) (ReplayFast.packedGroup 6 0x216c32946618626235c4708857101a194e32282ef21cd192e93880a284fb0cbc3df827c87d3109ca0c83e88c8b02bc32881e487b72e7c05182350e8619140b08b7906a60f6c0e687bf17262e9c29d93ed27660c4434580d724c6192c5ab427f819e43a413f464b844a01ec09b464582c24b1c11a463ba4e20582300c6010c961b321edd2470ad9003e188800e81cf039c366916d010a182c004437988563e2446a85470a760f6a01cc7af0f6a00e41bc436f8f82157c23984a70f420d5c1b74639a092245a31ac53d0ad23f3c8c745fb8c1a0b1c3ca41bf837e42022dccc7f18d22ffc3578cdc8b37151c407842a8b2f122c66c40a3974a023c2dc80a31726165c5d3815b03422bea2cbcc8f0f82028c5c9831516860cd40ad8afb0966146c2cb859b165a50a45d040a382b62bec19b8933165a028c5a180230c6917862a68337004614fc18a84291d8e0d843298645110a3e148c391a30bb21b9c31040a382b62bec4998b2d066e14fc18a84b3070a10a42a08ba70c8219345d086a7092e3f7c3718fad014615d439985fb06a22e8c27a8b69057e178231ac229174118ae193929d047e0c3405481c5122d188634b89070ba918763e18d288c0b0ce419b8c028bef19043bd4597883615442cb8538801300243fe45eb80121bf22f3c0091001175600488ae8ba7002445c45d180123d922e5c0090ffd17260e781ac8b4312742d045c7862a031497645c5866e0cd45ee45b996f2057c04745b7895a11ca2d9cbdd17fe2ff46018bf30d264d8a2d8c64d0906251c36482e905ca3e5a2d1c1c70ee9168628b83a48b3b311c105459b883615443e085390836126c3479301095a3fca2cbc0bb053a12d47f945918522129c0ae458f8df21f322c4c51707d5161606280e5103a207c7c488b122ae4bba047c08f173d0e8e1c48515074515ee28a92be889f19d405d844e89b33e3c3dc914d1ff6148c3c4408f8af613645d28b790b0a2e840478b4325f208a42c4408f8b0a2e8418a853d066a083c76384ed111a1be432088b5249e2e9c9f6818d011e11dc24384f517264afc5c34585878e2e9c2af858516864b1c6138589965a24cc5c94585878e2e9c3e0853d066a13b4a1486410c9a2cb45c980bb20820a72053c34f11e616140d685370616029a2c2c1ad255a160e21180a68b0302ec1b9457d815e1dea09bd2eb1f4e04da1e4d2b5079115ee0ac84d88adb122c2408cda8ac70c641f644d791aa235c7c28f8f0fd21f4c34584d689b313640b0452fa18a1e8c38643c187821f42275c00906360d1429e85691cce235446b8f851f1e49b4a0687d30dce17642d7864711c9139618a881089b32e7c26c84e5191e2e9a272c4e5174a2bec5a181a71741139626c8de7174d13665cf84d909d6089c27244fb89162e82272c4e50a7a13c45a1935d174113c65ee80d917f913ae11684d9973e13642a28ba5165a1f945d044e5980232049ae8ce689b308ac1b3836b174a2bec5968b43162a0c6c64280c5038e13644188b6910c2081a26cc34502761eec64280c5038e456c399937e81db007c81c80ec89ab1d5412b40a3892e028a266c0a909fd05b62ad87f10e9e05b213ec4df04f91316246851889570c7c06182d301ea060496844a186723e0c8c040f781ee128204bc097041d129619a8e72894301ec09b41cba49a07c2051cfdf0d4e1d3c92680a303961884371435f910a235449b835f0c2a1e2c8b2448980b64682232c8d524e50fbe082939c878f025c9c043bb8a2616a202ac05504ca13a2142c6ad05090eb619181b887231d6c3a8803e8717128c9f1437388364a4a1b8c69b05f90dbe1c98395013e137c0b583ef253d0db63be87d085e30e9c20d848d09c90bae20d939d071212342538449071a002c0aa83ab1fdd013e2ac807102ad0026027800913390aa624692a284b3219412c40178946132420d939d002e3a0a109c3a70fd21f9c34587330425002e05980b900550026004800b237e26ca12dc389283212341dd83a9283d061e1978e6f0f7e128c1ec80471d7e47a43a882a88013002c4d989ab0012002c17883bd04b613d44b882eb12ae05644c083390bd6255c2a287e7227a1ccc4bc8465030d0bae00484fd130e128c2a287bb09ea04ec1a284a1131e14ec1e3894905d50bc64d584f9132d096e27a89b3137226ac27e84f9130e265c2ab8287077a26044b8836d0622096c4ab8547066e130c08886e484b726e43df8557094614e427a842304b60e9c045425b825601c402e839082fb193c3ce400b801605f412d853d0f720dcc1b889b912ae05644c0831506de150c2b488d511c222b440682f1041e0e0c4b5925f13490dbe4cb83150f8214f491b898f094a133212dc9b912ae122c266417d8a8e1ee429e813b06e20dcc45688d50282013c2b48161091626e46f389a48017002c004825b132e056427b817d1302261c23b84810672263c1c4841b088e1904276425b80120dbc12d813b12ad096e2a2853d0f720dcc1b8887f1292255c1a2825a86df002c4cb42ed875a022a175c6810fcd0b769f08409071605ba005c17d08ee151400584810916121c4c789a5130e3e6c20d92f917be13244b1896b0d1602fc0e380bc82fb151429e87b906e60dc42b488d511c222b4406813b12ae05649c089808017151429e87b906e60dc44ab813b115a21fc46a8949105e))) (q (q (ReplayFast.packedGroup 6 0x12045cc445784460fd2220cb6305b70bec16d43f5847e0aca1d0c67b0cd200fa0c3c18700550cc620f805c81034e9c750840e80b7016c9448080837f06fc20e42ed8e423eba0a7c4570ad50496000935081f73cfc13185cf1e7102062b0816100b60a042ac90e9021a0ef494e80a9016201c4015803d01f613d4283844102aa0ec4198908b0e66047c92b856d178a02040418466823f14f429d8b9a81f7128c17693fc81172dcc15b8b6080b70c0407d856102c2016c08f92630ab2050419584a321d2022c27a8507000615b475f856b0846235c4708f8f101a04941d0814f24ba034c0aa805d22650e866488cbd236232fa092c0031d7e10848de8057075e422c3b5814f1f91022e251808b07ea0ec40018ebf084601741d0411f829a43a40958125023d016e2b0805b02c1160e15a83628adb121c2408cc689f7158424f82418c060902278c61f0c4600fa02dd0e90a120f6402d843a829f31cc5dc93bb16c100f61a9803c80b70cac092812b029e053403882a100b602c460c44678ad6209407440fb81f60c0605d830087970f2c32d4301a46e0dcc00142419c2e4a3c744418780b6449a07dc0fb0a7a14ec5cd80fb0a7643a4251856102c215643df8539084610840388187237a015c1d7808b09e613d4283873316ee0ce49f9894f12a222d4406856b090e330c9dd8c92830f14240c340fba1d215840b080fb024a090207dd0e9094615840b0855908ce055c1808305066214e421184f1076200ac02e80fa89e3128c2ac808b09e613d4399925688cf43a4251856102c2156493180cd01a6055402e80fb061213c414c84670e66022c27a93431679011602284fe89e3119ca0184f309ea1ccc203429b929e0a6a261c2290e85117624083111ce510ee25183d3280502de05880b688171554a0191c909d10fae18a93ec8537143c14d43db858230221bfd17523660dfa1b4c2c70c1a24f214dc495042509060aa812b023f01c4079c05b0b05037e2a28ba681b7037c051809101b6057ca11864b173d037e04880db0456037c048811f0152057c0798b9e823f024406d822b014613fc04880a301b6508c8de84bf2356197c2bf815f01be0dac36f8edf023e0e9425e8b9f0b723ca4375876d0be610243de8f66832b4f9c048411f9bce0242079c11f15f5036e05180db09fe02440af80df020246ac0fc823101e60e9427d8101281213fc8de85c30c821c5c0ca856b081613d43de866501721114221939d048216420cac8db10122e845d1916d1629047e3628b4281e7024414480a281b702440af80a3237a04f425f80db08ee44c41ed40db8122057c09e83a50202036c3de8373074a02440af8101032a089c06d8be5014646f409e829b06d646ac38b84bd0b86024c07986290eda38fc79480af19b9036e05191bd027a02448d584b7097a1efc7b380f3087614e422e80da81e702440af813d032a0e941b580a3069204048d580f3237a12dc25f87170216041490e8227097a170c04986d1023e05748c183ea81e7028c8de8091235648741a483230f7e03cc84f87d71fea0da422ec37301290e9604893e701450da601d8b1481b73d9c7208e1908ba036c745429b812206541a4829b014506560488367027a02440af80df01460a6c0ca93e709860dcc3de83a50ad6235446d8f8910120da42d943a58916121c66441958122037c0af80a30536130c1ed819528120e94205419597ee14ec0ca4489820a122402e44c399ca338c63e935d17f5102e27885690a76337a1f5c13d01461efc02e90ab2342108c233853908ba102c3de862f1e9e378461743db8b2e15b467143a591aa3e241b4c42b16850a6e191855b0535037e0ac80918146037c2d3809083e3232c051409183e2037c0519163237a464432f8551092e15d42ed84b9097a13fc80990d1170e1c2404840df96f2037c05181f1248e056c073860506d219d431f8afa86d307c406f80a3174e039e20d848f0aa21efc8de91530749037e5d080a303e22de406f8b93237e2e8c07385db170d039e197851d174e232c241832f0a3a056c302860b15f62d5c2a6836906220b149e5868b1f1a130c442888b017e04447c2880924da11ec399873d0c822da43ec86b107b5037e5d08b9303e219dc05181f116f246fc5d38ba309060cbc7eb86410fb61be493880df07d617145a1899316d2031415f850106c6146c442888b0b0a3e244108809015602b40a3811301cd0fae2a88be9057e0d8c445880908f61b245f9868b07d61fb427a87330c2519de33b935d168519de0ad8afa83e307c45cf4661a636321217ec6a905fa48ec3aa874f0cc2019c98f43dba76a015a0f8c0a307b607c40b082218ce21f643df84910836157411085768cc303bc3f745f7815e17dc8c841f18cc22de40f884f1067223844068675a1ce2cb2330c0a322c60f6a325c481172513c61588b9283e3028c31d8ba6816f02dc015419589e2300a0bcc1f106aa0cbc3df931d032a46f48c887110e3a024c0bc816320ae03cc1f4c249002613fa0cac32f237a4ec40ca871107d107c633c81f127ae0fa60bc87550fdd0f6e5cf81611742028c1ed8b790c96198419787bf174e2cb42a2831309420fa45a146618ada19846338ce919b614ec9f7464b8c960582330cb2d0ca62e4a1f7c4a707dd194e189848b0a7602bc328866124e6149c21b88b7101a) (ReplayFast.packedGroup 6 0x1a4202bc05701fe180c2b5824900662d342aa801102b20074052405781fe180c2b588d50066015c0ac801d04a22bfa02bc0ff0c0600cc29d809900220564036801d8f7e3afc211801d075e0ec402b811c81ff120411884950066094c27a84a30e9a007407f83ac84a708c424a85071ecd09467c28f890aaa473c657825124d901b629d85450ad21554129806d179d094e2a2856911aa3e242aa91cf1bc632bc128c5330f6d029629d859b014908c6008823080db1944057806d0c85029646d8809181a2f5c0528651015e01b6345806c84930a1c019401584823afc00e812b08460052120c5090875088e17d8b628403145412d40178a0e005a026c35500990496134812482f30bf40bc406b8bc601aa0fec3590825028618380a083db1f0c3d041eb8022036a0f4c2b7040105c60ae8250825f1c5c3948170825b1efc75f84230aaa04b4097925c837f11fc23c8b8a836f463c5934149868a05220a5c50f036d03fe82c86a30ed624b407f4149874e15547c48f850296052405f811101fe3fbc345933d09e506ee5db91b9176506de2518555074e1254312905927c210241c7839102de3e020d9c64d2299047602e811c82e305bc0b8418b91c22034093414f8c6a463c32b8527116504be06987bf0946017400e829905e60472093c33521cd029632886c881370afc89e8365011b0c4c49c408196c61cf45bf40778a76207c41088b111b6465a036c8d7239a236a02dc53b166e0c4c05790e71ce6221c29388b106ea10da02ac9331775014629e83ea80932ddc59e91af1701011e15f8b3a8087010c82e4045836213fa021c043008900ce008822e802b011c00a40278a76181200ec7c52725004602d822706020074013809500da02340288010804f007402a80110066016c013836b045a42fc05f919b009200ec0f9929d274d0126309804880ab016c33c8033003a08b43178051829a1d32019c05b06d60074019845508ee056405f8027233608b402487971d7d01260dd86948067016c33c801d02b2155403b8027233608b41b581b70c2606dc7958f6d037604ba00ec05b004e155411686790ac247ec299801d0c5e0e9c237840107ee13a43fd84c0803b007402d822d004e15848fd8533012a0e9c23783f90806500c88891dc803b107402d822d004e15848fd85370cf20c7c0248477093e114402881bf03e607ac00e81a3054a00cc8804051a3360c7c09f836b21d201448de84bf0a0e103a028c13f253a1d342838489010201ec6ee81268093016c116802708de0a8c1d38603009207cc0fc91ab06d600ec3494049845a0902013c02700b6088c116845f0cf219dc0248e2d0c5e16fc2e085bd076e110404d8ee8809319dc013805b044608b4234845f017e0144041809500da02347188049081213d413c8613029d0146013846908be0144283841080a3009c22f846900b6088c028822d0b2619dc33c860300aa09ec70b8f6d1e163d5c0db86ee80ab11a42aa8945125a422a028c677004e016c111822d08d2117c7408051014a10342e68ddd0c260152052ce8100b608b430180558366385a028c34b0509009e02d81590cf208b40f490371c5a029402881f3004e4d1c47f9392804f016c116836b004e07b2028c555045a0c7c02881fd206e4a74874818a80a308b42c99037063e01448de84ff097a128c02a41e98d5a155402d834b0fe2094c3e080a5063e056418681e903e609241b5813d0e5e09d2124c1f30cf2016c1168e810aaa0d2c3f8876106fe0b7c12492df007607b630981be83d3029402d831f0f820d2c186822d253a15543f882a108a502960e8805b045a07a405281eb253907a60d18e81268d02960f681d100b608b418f80a50d760ebc2f68fd7083a0c0c183805b072e15540f4805b045a19e416f910904f2184c09340a583d60c2c181805b045a19e420e80a508a71d3404a84fa84f300ec13c8026814b15543f88e81202a138c27d80a508a63afa20ec15900b5026e7858f711e56026c7a1439b8f7e3afa122cbb9169202645d841bf8cfe06ee29d839b178506d62ab87e0814b0e9c2aa8411261631c486140778546088c03b80a4824f502c38981270ad2235c7c781b5236230742cd8bca836b304c2cd8bbe825f1a1c093859b0f06378c60f41279836166c5e44033825e00ca05bcaef24da2d32019c0b7027a049c1224027804e00cc0da81bb1d8906de20e81bf1bfa06dc781403380663bda34ac6870b364e942b646938e2619fa33cc67927ce016a33cc05b045a19e20d1cfdd235245d40d191b326651a46577809915fd1a1e5e68bbd01322f1a340c3910f6506ce795912d125a3c2c75b81b3161919fe584859b15d519e618085550cee128c28483d921e21c8c1c881d123c24b1233bc36b00b519d62a28b048cb714dc5ef80028c9714f429d8c788c53122c2408c768c27122c2408c3e8c0b11fc04c45db8aae46da2e7d16702b917161998b3a8b87122c39b45b98d4e0bc22d9c4a30a124792235c41b092211aa03ac0750149061e287818685bb12042cd4187892215541d3862505ba0bc2014c487005102d60aa8187016a00aa2cbc311094916463e081cd0da910fe19b93ba80b7158402d81610f82155c2518539084643a41ab804f087e3a1a2b6c547248111062458481172d0b6e16d8440800f122c00342db85b62dbc1628b4e88cf)) (q (ReplayFast.packedGroup 6 0x5fe0ad8b02819f2dc497e80db16e209544428081a4b22c7202ec1c1019e2dec02e88c916ee2d8c0bf8255121a02044a78833195e0444326824116fe11ec3a68b74810349b439983d9010109567c48f8504a732bc936811103631ccc0f7405d96ee232411b935d167a2c3c02e84830c9a243449b916d279206c202ed35d167a07341a68f89276e32bc0cd811100b906c65a8811516fd033e0e081b1172a4e044428f85019e2d9c8a880db04624e044428f8522f209441e98b98819f033c118c15b15f1033e9c088851f0a3e2418a854d1f1a0e14657926d234602fc5a081110e661a2c7db819b046e0176067802ba1d201748b8802a83832e5c5d481c1039f056c57f41c197662df44d083850bc106c6326853f067210a20d2cbbb25fa2dc20bfd2fd16f22e8429f8315111e06ca0a6cba9175a189c5bd4109a32219ac1b8832f021101ee16a823f00f61f740e892f50e2a0692092c12503a600aa09bd05707c608c426e410984ce1a840dc407f864a0d3c16a823f22fe462c13892f725ea049403f81088257006427f407b8fba0b5403d92d081eb002406d407b8f820c9442f81cf06a208fc97b818102fe03d40d6929f08ae44a200fc3510f820c9411f830d039e4bdc169934509560f0c00f807b07c904a62f683c8824708fc1a786d9039e0c9497b812a8213172471140f3839a0894084807b0a6e04da066c2d5047e0d3c76e93450252048c0d6815501e5029e87480a7029a034c066815500ba45c20a7c72104e5052e1778644825f4674172916e82570b5439092f5231601fc0d68edc817b45445ec935317d9016e3d982ad0556186c972401d8e764d0a004c009191e0072004c009173a04ac0088b2b00b62ddc189833906c222147c2801d0ac246fc5cc913d017a2d9a095c00900b62ddc19c8545023e2e6c18a838300a2045c5cb84871732052c5c24117862a0ce42a28387059a0d7c4438f851f1e0db49f940bda77e0582036c53d2851016e0d88009172e016c3878b9d0a8a004459587e527ce2e6a02dc009003a016c6478b9c80b700245cc81b1172e15140088b2b09161f945cd815915f201b446a91cb04b615aa022c63711ad0026240801d191e00240a0805b008a02f45da86531f9102f6004801d02b201149df805b015e035c29d856127de0ac45be8b6311ae22c432882850db5011602d8009003a498c09593bf01ae00441a9853b0ac22cc45928b37067e1b6c15892550d16238439e91fb101a2ccc211804f02b22c9c01185bb06c62cd459182b50e424bfc022405b803a00249df80110a7644fc05e80af029e056408b93ef17762dcc199805a822f2e0c5ba82b111b620843b78b0e817b4efc0088b25166e0ac4470880d02b22c9c92c8b0680830ccc01140098012010457a853b003a0044576848127de194c58285db15fd0106004801d0082176c0088aed017a0a1c58140bd95fe02bc23f814e80830024582854500222bb424080af0a76058c58191910ad2190446b88b1086e10541cd40098ac2058409780bd050e1c3c29d84810a8e15a446d88091042235c7c788b110ae004400e81bf01fe13bc0e082530c6a45b44d78b71015e09b408b811303c610dc21a80e908f6105c020800884a7151c2b488db101200448b68b0683832edc12e8b32825f00742ed80bd8382151c29d8561002212042b480bd11ae236c5da8b3711622084404812e817b15840e080110a76151c2b488d5017a235c7c7806d0d0a06fc07f8f6e8383490c0d8c22b0039058e24086348127024c38e871102c642e41f4412f815e194421b80e50d92105405f868b23f502f6129849e80eb0d3480c40678f7e0cbc1a6823f061a074c84f819d033607040318045036219ac21740578a7622d4441919680671c84966925105b2019c36e875b0f5900a61a187bb04a9007602b8b4100ae00cc14d811f050e05642518b9d15f24d745cb801d005213d420540298066015c008829b0052071c29e851b190a03147c4915b017a2354399868b0ad611dc2438279237a155400e812f00ea422a014c53d18ca00740ac8bd3239609440148c608537015c019829b172e122c2cd82988537015c0198de7173a0a8c14c83430a8a166c642848710660a6c5c242a397320a8c27e8b8523960a62151cc6d0533056457c4279a396331212dc4fd1709015e240805683130b5c0c4405780ae096c13c80af029e2d2a142c68b086e10548fd414f8a76053a13cc25b00222c82134c1591605096e12d81590065096e00880570a76166c57691af1605094e1d382508493379c5a642459606463c57642318be24b920dfcb31231e2eca08ec6cd01ff19343288b3480af00cc9f3805681330dac01d4057890203fc02b80a504924fec1a1854500660c8c7eb87db0c8214ec2b4925511ae1ccc4588098814b2cfc27e8b4880af120402b406d803a094202bc03300ae09243df853b0ad6235c458806d02b215fc8c88641014a3afc20a84370b3602bc5eb40a5a32214ec03691bd0c8215ac46b88b126861ccc04cc7bf1d7e007420a90d5086e12f4266406d8ad6235c45888d50066015c12487bf0a7615fc8c8864100da316c75f80af269d01b60198057232219042bf81590a761efc75f801d082a094421b80af179d015e01993e701fe092429d803300ae06fc0ac806d172213f4122406d89ea15142b488d50716) (q (ReplayFast.packedGroup 6 0x4f9c5d692b7175e321498d85a280532d145978b95175600a45d69337165e1c043ea893f028f21642d14029975604b40119337168a0d0409d814716d60aec11d8de7175e1cf42a68029129220bc43587eb041608141454147862e071c79b8baf162e05d48c886410cc20782096c023028e08a40968b6b16f62e545979337029a2eb48c78fa10b75053615b80af2752221c42b91910c820ddc58b412d828e04b45bd8b95004608a45979337162e0c4c8c68baf06720b0c0ba835b110e215c057937506ee0dd45d64147825a2dec5ca8023168a051c5d6814d02e22d145b5924f175e4cdc18a82b7047616ec4428f850406454439983d9173d05c65bd804d014e2cba0a6cb7b168a053499b8b6b15fa05c45d785bb25fa22145cf8509071505c63dc8b6b15fa07a48dc92d4801b0cd415b823b001a02320a6cb4516f62bf495b8385175d013629f804c828f46fc096c12d16f62eac011806f16b20b140b0925f175e0ce426793cb173e221443493bf16d608ec39e828c825b2dec5d58b9500de2d641628311168a0cd41ad88871f1e04b49ee8bac825b01bc5ac8b7b06222d1419a8bab058a0d6c4428f89028e2bf49388baf025a14a45b5412d96f62eac0378b5906222d1419a82c506b622147c4814715fa49c45d78f8526a604b45cf4147990a18ec5d740238046040208cc6411fb1008e0af8023046d044e30c8b9280872c949468b2c808304e45834023804608d201dc54d1f0a05248b780da8047008c01d80410e3e4492020cb1916fa0cb428e8bb506722ec409c88851f123e140ad916f15fe094c5d0403b80460cb428e8041263a3f5c01d864116ee2e745898b550672046444588090b124ba45c24041839a008c196851d0f7e00ec5bb8b9d16262e6419c8139059218344428f8510d245bc5c9814715f209441d380430c5e2e140208112828f07341a993bf24c61b645b381110472457a089c0891bf5018e08881b101210106171807505c100ee011832d245208d41968fd70cce1f6c3df803b03f213fc25f84930082018c12f8fa5043a086c994403b865a1f6c7eb81f909fe12fc04a862f03ea073433387bf119606e487484b7020a0b8c02085710a7205c42288215079600ec58840ff97720b2458f40cf85922c22020c2e3008201761ae81fd209e0b1c5bf4047967a011c5a440419e3e38e42168f2a804704040af802300822e045d6805d02fe2ecc5cd848307aa2edc0678b3501fe1974445880922da2c72067cb9b1766120c1ea8bb70656033c5a580c50226028c2a5850105922c72089c0c5066e0f545db81b50ed21a2c08981391639044e442888b1f1220240a386cb0222182c3528b8e819f0d443e081cd1f4e1ae472c84ef16be0a940518311044a02b62a581d680bb2e0402e8bb281572e045b88bb7057e2d2c58e81a305c23de202ec05d02fd02166478b4a80bb2dc41998b9b090626bc6478b4b018a01745db82bf06c6208c4058501110a221c44580a9015a02ac04285251f1221744048147039218042fe81130b96179c2e98739047a1ba42f5929d16bd01765a580c5066602044428f89251a051c0e18ba48083008c02e8041172a05344a1880d041e323c5a2404180ba0104011404d866a1162020c041019e01345a0820f066a22147c48231018a4b9c0a38b9302221da40f7404d8082033c1ea8b9906a22e5c3e0804d165608c419b865d1f46221c5aa88570c5501361ea8b990aa608c40e68351062a0cdc1b08889100e1ae472c84ef0e662e4c589854b0c1a0b24987878f017e1be4380822516aa013414f9030819f0104118831516ce0ccc1b088851f124a345c98c8f1682031425981470a36044476386f9031e2e6440280cf16a9063e2868757087a063a08ec32b0b2101063e08041037a2db41a883d51762073c4998b310a7e0c5419b857916b608fc7d28b4709663b1c2a586f9023906f60e78333062a06f45d88c8f168e083c06284b3110a152c7c48ba1028e070e2868757031e044421e41bd8a7e0c5415f82110cc6221437c87011f122d6c946811d9742033e0868f9280830c548ce8943101a083c0678041037a04740e0c15b15dd06f649981a982b62bb208ec3d5039a0c548ce8943101a0d8c3ee81fc8083056c0208af2819f193429f850280bb008c5bd8b7d16ee193429f848303522c9c08e815b07aa2bd45bf805d167a03142c285b101521a2c0da80a325ce20bc7c780ce80bb0cac241864d0f82073403a8b51279224fc404805c8353323c024411d91920cac5b18b7d0906193429f8c8f167a03142c285b101521a2c09f80fd023a3e249468b79031e2dfc94e8b51044618c20c7c75704ad04760548937019f4f2494e8b5080bb45b4587402380ba2ebc5c18b9d176a2eec01183370107056c582405d838201745cd8b81175a033c0bf84830672020c59a80ff015e439c443888b10ae208440481e301d204740de8b1c81074d745a5834d06720cac0e6861d163a0904442888b1f123e149db884f101232bc93691a3031e067410b821902221ccc12a86410d7e1ac401f8083176e1cec16480db03861a940448b8e8107063c08a8b5f0586070c0418089171e145c3118493082236940d48f2684ab1ccc08881cd0d9a45b43078bb7171e045428b84930d4a2d7ca0280a305860a3c2688f24848304e408c8bb7022a2d7a067cb81019e) (ReplayFast.packedGroup 6 0xd6404881870c0d01fe2488155028e471c344866d04c9006e00d807f006a2ce20a4d26f11c101fe19a929b062a14f41078887111a3e3c45a807f16c20ac40c693ed16aa13d423b848707822d4a03fc6090df20d6403f822e8037006c18a853d168e2db4107833b110e22347c788b50292150c73c856708ee120424384f5172e0f045c5414986b207ac119401ba49e006c18a853d16762dcc10793ed031a221c23b8487090213d47c78b6507822d9a00dd24f00362d344b38043057a2c22021c54506660c5429e91e7269a198c9ca85af110a18cc7c293f30dce1d1c310401b8666010c00d82bd163e0534304818d0df213d40a48b06829b07ac3a48c4882930ad409388851f0a4fcc39987ae80370ccc18a853d06b24d343318885110e1be47c28857003645440f5822e8037479c320801b166e07ac7cd8e7901a712045ce401b8aba0c543e38561235e071c5ce8491083649f491f80a90166077c0b981db0036034c0a3846d011e0eac73c84871721051e2ac841b02aa48fc23683b10015010e5a7814716b6010c18a934d110a3e1444688b5029a07ac0a4414da2a22d820a4c53d0f8e15845b08b2322a20ac49f7808f16aa121c0c38b52828f493c5ad41398836112c81a9130826701f4099412d8522131a089c5ed007d042605f81ad225103fe1ca8448816f218c82240ab865e4faa046c82d251901a60b3816910f5019e38083190f9501563a48b6e809b2cec3a48b4280532dc43a48ba48047008c0af8028808f2e3c0448b1c80772d2439d8b42805b2edc39d8ba48047008c01d82290059010e02182bd1fed010e58682c3169d00b60148023007600b48b18b9b16822ddc10788851f12010c5ce83850461010e24b924f0c32010c57c402d8052008c01683bb11922dfc59e8341018a01345c1854d190a456c419873b129e024424b805516ea11f40238b0e80ab142c109404da60e0d445b18fdf092e2cf4062814116fe2c3c8d982e103220b047308f01208611f475592490b52046c034402d8052008c016803a808f02242d5402d8776458c01680470382458c02388f7009a083c4428f85067245bc04884970c3101368b1817f008f011c4b385e11695011e1c28bb7163a03141649320805b458c02681c122c60134023853f066a23dc402820f111620840ad8aeb160a2bc42a9802d253a015457b404d809a2d345a58b491612154c29f857902722ce4445802d253a208459f805581524752026c04d092e0152031c2bd16dd015618a84b30a82152c2ba85050121013619b8bbb176e2c740628553059201549778497009a15d202ac8311f122184442835b05d2081c1068b710d1603e2026c54b01223a04055850b08fa2e3a023cbbb249e2c0a021d2e70121010658e82bd16e100ee014802300860eec01d8b1316ee2cac1898683173a2e64164868d1726153c5bb8b9916261a0c5ce8139110a14142519275046100ee1dd8041164e02bc3418b83008e2e0418d8657231e125c49b893f104221640f28f8516fe0bbc8b78091161e1dbc5ba803b227e2bd2023c04116fe464432f8497161e011c5ba809508fa18440448edf1c25011e28885a880830eec3418041008e2cdc59a81ff12be17840d4404780821a0c02a804712662eda023c339224245bc048833921ce2214443888b1f1e20848c78b1d0ede2e3c24e815b160615340a440418082464436f861880831a0c0488047166e2ccc19c916f12a2203402040478122011c19c815b009a2c04890916e809b02448c88641008e1b4c19c92fd21ce22144438f891f0a215c657820b22de49b408880bf16362dbc39980af06ee3edc0338b5c808f02bc3df868302b60cbc8c88b050c820cdc58f80ff24ce22144438f8910ae4a341bb91a716e62d840e28074808700a4011804716562ddc5a08043173a125c0968127110a3e149a98112808f010c0238b3d164224cc5a5815b009a46fc5a4404d95de2cf45a683390cba22147c48f85195e02dc8b78062808f010c0238b83164e154405788c9018a167423e802d16e9011e0218047009a2cdc1c281a880d3142c048404782b6010c0238b37166a01a48df8b3280d32bb46428f89110a0102023c043028e0c4c2be8641232214c45dd404380862ddc5958b41008e01a49278af880d31ee418981c7018a01a4442812680d30a0c9a0835116cd011e5bb8b2b173649c408482cf15f22d9c06d92e70c2e3e245aa8885263a023415f8b988087011c0218b3d12662c82021c0470f72010c593831b038e168c42a924f260e2bd41a880c505062d8a021c04702b6013457684970085011e0238b27167a02bc5c0855324e20cbc1678af503ba036c1a080c50a96196423e802d2491011e0348b4b164249c408482cf15de2cec06d8337251a185c7c48b39110a4c74023926680d3493c0a68171031e01a459a418f829a0cd40b887790d7a16840348b03171e02bc062847d0cb206ec2a580da82e31a8426a414d829a2cd45768109059e2c9406d861711962c8a0a6c4970aa615d409388851f12051c97380911d02142c1678b8f176e2dc423e80af018a0afc41141478bee2c0a096c3bb1731010e1078885260e3e2430c8351008500a60968023045a008c096822b00522bf40ac812c80532cbc5a2812d172a008c0149337068204ec0e3831727ce2eb43dc814d16d608ec0a38852829b))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc07491d711ae0b9c48a886f00b211ec45883db0c023ff421a407b803a04dc1a584cb0ab6466c03d87f08317150c8ae85690a7a2eda0c3c72705b24a740868e8f04ea090c72e8ec10b0e1ddc3d6417f8f82156c2394177a5120b4c65241738a7601220b8cb7d164e1f945c0414d96ce4bf45ce4137810e036a093c065247d03d6a118b02814b071c31c805e810f005c004404d891615a2019c48b0b35007e00f8b388053032413a401f803a007c00d802915de379c5a6803316864bf47488b3a8067379c5a68033169600242a389670d7a004459084eb030e121c59f4029a63a2bbc16c8087169a2d2c29e8547168e029424580111bc615a4026802911a9021e3878b43169614f42a38b47091615a409b88d50b6a2cea014c347010d007e00d801d003e2bbc01480f516922d042408699049100a600f8b4915de00a47cd8b208053508c5a5810d005214f42a3856711ae3e3ca0686f908622cec6f391d8803f049c07a8aef16922d1c5a08543088249cc29d869911aa235c5a68f891f1e4a3459d828916960294326858f003d049e465928915de151c052cb4716421f945a540298052029200ed2430037056400e801b1679048e27c873b0701007600e801b02b22d42066c50f0d0100760ac801c80f71acc03d409787da2caa00ec01d003649c4927814d03d6150c944811f17022df42208b770ad2236c40483f30d163a1a027c0bf009d01fe27c8b7e809313e4093401d8036056400e8b83263a2dfc0248221012e2df2024c54500122ddc048853b090213e41cf9352803b05645c08b830a7a0b2c5be804916fe01fc00e80a280ff0044091404986862e0429e807f014605c45bb804909022c9c92a87330e9203345b1417182e213dc9428b7482e30d0c0b8407f80124b34140927d00fd05c68b9868b24fa4a14001816f8aba137c9bd407f8ab201fa0b4c03b1715059e02f8b6c82ab45445b140cf964e017c5be4017a46e000c24680170e99007627c801c814b13e45a1409b8d46106c0f6816f00ca0e4c223402980524e7c052408f8316457203dc1ed0ee500ee28a83c0803701ec59c807b0036023c04d81eb169213e4008803b249e2d1c067802e807705545a6803b168214ec20341558cfa3f6204dc359029a2c845a48359169a0ce487388851f0a45bc1de8090811f01ec00d809b011e493c0aa81eb0a86059c18a8b4707da4a245a04155811e0d640a6408f811e07ac5a684f906721cec92b92890c95023e0aa808f1699055662c853d02a9023e19c8313011e14f45a5415598b2045c62d409b80362d2403dc01b00f605c45ae8359013607ac9238b550902506c05382da813701ec0b8833506b2026c048854302aa2c8c0b48b5482ab05540b8409b813600220b8c07b066a006c0b881eb02e605dc470880d041e2d7a0b9cca109da39e4320847709024cc464f4171803601ec5ae835918ba098444688b502e205dc0488173046505de2a184f90c2a2d7a0b9c0090b720bd20b8cb5f16c214f408b41278e76495a03dc12700f63f640fc929c824f006c03d833506b2055400480910a8605c47ec8035253a1904054877b1656049c592417196662e640b4c3130a760f9a0aac35901370884119408f86b215841b08123111a023c45a93f880f7006c04d807b066a07ac2a1801102aa059e0f5803525122edc5cd8b71024f1204a0e409b80f60cd40938561011e150c04d81558a7a0c541c1851f07fa13e49278bb8829b493c119409b864e00d494e8bbb06ae4b642cc92b11d0e228c95a809e80f70cd403d81eb00224a2408f814d176e00b40bb407b866a1584093808f0136047c0a68b9b00f62cd20a6ce79022e119a04dc561024e023c19a8035013614f418a820f1cf20634443847709ea1ef40a3cf8f0781026e5db8b3501362dc2093c35902470024140927d00120554119849125e61b4c0a341198e92495203dc48127dd01b619c853d00a2120418a854306c23b1c27688851f0a16bc62487e90e8214ba00dc01b00da01ec59c811903d60bb4091854316822cec93988d51f0a45449388b4c82330d642b08b210c76194c5a68b410672439c442841b1f0a0e6c748804d27e501ee03d806d039601b403d832d003604645b086e10b8504660f5854305da025c5ce927311c220340fd8362812f04642e1407b80da006c1ac85610c7601ec0b38b6080f704642e1814d166d01b600d848b00da2d2c59c83c7169a025c59081eb00f6171473c409786b20f1c5a6853d28521f940be83330a860ad459d83e1012101b6245833500da2d7c29e94291cf207ac591406d866a122c03681eb0a8639e4944811f01b215a45dd88e100f62034020836280db0cd4245856100da002408f808f0a8639e40b484a480db0cd404b806d091615840b8808f1cf22cd4093888d116a0df4086872706de4eaa0b8c335012e17fc036cbbb00da2cda04bc545012e12840b4c3131669059e245854524621284320830f1cdd00a639393868037006c0148b5b168e2ecc19a835902ce2e5c00484810a7602442a192711ce62ed418986f316621d240918b6c82cf1c8419482ed0fbe2cc4320814d8ef60206054929c805300a498e8b39066a0d642d3800916aa024429d84810a8639cc1899163164500a65af924f177600d45b880811736002408f848100521bca040c14d22a225444068080829b) (ReplayFast.packedGroup 6 0x59e2ae81668307157426f417f8882008a0bdc0091725047e08f8022800f092c00341778a9a13aa0b3c42704f9055e23f8198820f010401d8641020d055630681751ded033619182a727623f5c332861f0199054e0ba82c71dad054624f859e829f151c3f2859b09d5053612c93cc8257150c09541458a8614ec93993f9181504ae27c8798824b03b44424123802e024208ac949105e235c0748566822308ec17b928c820f24dc076802481e71eec27b809681db3e247c280e9886632ba06bc01918be17d2069c85725f6464205ed15106ca16ea050c8d511ae3e147c780a122a2059c5b8409d894e05fa04bc0250caa013200ec4f10f61006600c856102c200741258227000d02060db8b7680f70024a07405997262e948c78b2c80ab2bec27b8af6803b0074125800704560152026c13b0ace23547c488d7068a45cc92b820b195e07dc31985d90e82134c2ea86cf013a1062014c6ab05e1007600c802900b2007403d804d172e2bfc0df89371f123a4405e404d8032016400e808101a601ec2a1811f009a05c419b83152852025a069c07b0a86047c5d98b03166a2e045cd8313066e11fc739408180b2007400c8081172e2bfc5988bb30a8e110431a40818496001c647802900b2007400c807b0a860134040811f1d221104079826d0a8605342ee8b248103150c125800706922e6c0748464809b2be458185dd15d9007600c856102c2034c02c802901ae036c026853d003a3a449428b6d1716046c243826c803b00a402c80d301ae013429e80db24fa092c003801d01e64a1464792dd010213dc0f3401d8496001c1a482d90a8e0c9c00c823f25e2427c0c98431003a03b40e98733078619bc088905b0fca2cda079c54702361f94592404d81b6092c00383490a8e03a446a804d09ee4a145c740e985b23e249468b71047e4bc46418bba81af09ac01440d380322bfc02c80190496001c5818aed0fca323c33a4077801205345c94059a63a00a600c80291196047c03d854300ea235c4708f8f101a030c02c817100ee197459a81b31655016601488cb023e006403d807511ae3e3c46a8f8901864a3406b823f0496001c1a6854305a6320c02c80d302a1016601488cb023e006403d807511ae3e3c46a8f8901864a3402c80d796ce2c948c78b708187091457c407b80122bec5c98ba1165a177c5d240758a86002403d40558032490a020c41b055100a61258007191e232c00c8029002e0102014c56100324a74059927d021a058418e824b000e0dac6f7839d047e041c00b80db0ee2057402a8389091a0eac7f7802908dd0106a04804101b5015628c8054805300a4263404197ca0ff427c87e5176d00d601a84c88073132410f82f0806b155420d85ce803b08fc03a800104e1006600e80190496001c01a81eb0a8608a42208227022a4a740fc9251023e15a446a88e11f0a20349638040806b4a2400cc01d0496001c01c800900320b540bb401980720074393929d006a4db412580070072002400e872706a64a740868019018609d201cc0f30071030e7498183098d00e601c84410186047c00480a30a8615a4470880d11aa3e1400e872702b24a7401a81710032160c9b6912902a24fbc0504039803a092c0038017046e15740f6841b24c6035c6138727063a0b64083812517aa03a4344814508ea0c2401c817b262612c49d192c081d34b2c09180e92581049618e8353047e4e64218827123160492061c01d0496001c931855d021a10142ca814f02550106032836300820c5402880c306c1054659b8b9d0c6a2eea0a2c55d2459048e9b492ca81ef31c42fc40c386662dca050cb2522a22cda032c155170500761258007018600742658229253a00d407b82290ac208ac193803505c2041c265925f0ee2409c94e835324fa054c03280a10a321ef402ac0551eed02861148327020e49f40a9835309320e24050908502ad0196059927d0452051403286d3024502861c4849904520c9c083803502a2442c5ea80a10dae103202ad02b00aa2ee20bbd29d01ef006493140a186a60c9c93e938f0142041c0a9803d01ee0892091c13d0f020dec0cf839c81e7092c97c80068187092c00380d7003a132c125800706a6030c0ac929d021a00d4931855d003203cc0f982e1005209d2061c159251208da02bcbb717620fb45cc40298e5e1c6c0bd401d803a00240f8401d802e07c2003c01d026e007c00d800700ae030c01440e98b16161c3bb40c389963a4411681868053006c00f8137003a00a400340bda51a2db2040cb9125fa2d9202bcde700530b642a1931d00ae10ac7c488d5009a13d4393929d021a00a43da4057a63a0b642a18aff16061f945768727253a04340f98274800f007409b801f0036001c04088cb017a015c46a8177023e4fe416e8b98817b2c045818123160902060038059003901ee2b393f907fa49cc5cc4077837e2e5a02cc2d3063a0284061404d8ace15ac29e804c80af3e2497340078036007c09b800700ae235449b84cb0a86232c0c5847700b2069429e856727f2119c3de84f50a7a4a245f2831b0781016658085351605015e7c48f85085602f4582404d89162eca003c01d1bce006c09b801d0512007c03d800711aa3e2421580810099001e08f818b27f2001a026c11f0a862bfc5808af316062be4245804d09f21cfc32683ed00ae)) (q (ReplayFast.packedGroup 6 0x3340084085891602143dd807d003e00442128547013e2d2c29e8319049e15a4026c64911aa03b4026409f810a122c34c807d0ac21c945a44085804201f6008807d014a01f400887bf0836027203ec07d26ba021429e8bb3068210ac419894f00fa45bc9ae85610e4a2ec2042c42b1066253c03e91a30d164d740088c6d0b3611dc2438085013e029600b80a2813f005c0ca83fc813b3afc06d408589ea132c05283fd17162ecc38f841b07123a0c260852d247901f603e800d176901f62158f8911aa00440d3848b019a00342b0915d17761c945dc4033863214f409240118a8e04ec0048011003e18a401987b90f8e14f418c80a30ad2235446b8f8f0fa21f4c38286ff00fa0d1492a8e6701da07dc2ec8633009a17442b1867280fb007c0068c7b0ac63222019c0211682002406d83450a76007c2a3800d02ae2d2c5a3871927ce064a010c00d169900461bc801126ba2e5a008c379173a00360428011001a497c00d4011803200345ad802100fa00440068033013e309c0304033802200cc2b092c880430044010800d013a309c578409f9646194c5aa4021802205e40198009012201f4006802116a902760a0808480fb00cc0068b5080af05148ae8bf8802b14ec5aa4011801a006c042400d810a493c042855f002200cc3e0800d01221d5c00484a32012163428480c123c20cf4274400d810a01f400a800d002249c4188854300ae2cc44998b97013a309c5a3409d966224cc5cb85430a7a083c19a80d7110e39e427b8f8f08ee05a202bc08500fa0054006853d0622122c2b187e5094a2cac6138b20801b01f40429271002a00cc59a8bb30ca62e6c091808500fa00549388bb3166a194c5cd8543013a021403e801524e22ecc59a86531736122c1888261094a222c2908523104220241b7841b001a015c5b8409d984e2d2a03ec085249e02140088015013a01f40f5853d0a8605fc2b488e1101a027c1688b18813f158c1b182c3162502760f58543010a0044938801500fa2ecc245811f0ad22384406836305862c7200ac09d002202143e08014813b00cc042924f16fa004404280330122150c938805900fa02cc3f28b2680fb0dbc613855f03da027420d83570176029c874844d035602d40b5867b0cd20e8403e80ef013e03da059c03324e22e0202bc48b1d0e1a2c3648641089a02e402b405996ee158c5c040218a76008202bc0a9016604240724011802249c4042404f815202e4059804f01c900be37c85fa8023016401783190a7a092c019801103d6150c2708b7f010a04445cc8057090208a42b48149032104462af90e900662dfc14e810502222d24929811d054200f2088c3350706147c5d8844f0f79023e65a837917e100be02c808f16962edc0198b81058a07ac27c802f04522eca047c05900662e045db83352776223445a831103d611c40c38b8f0b02047a02cc059006602140478b7f166624cc5cc8111184e2d22088c03316fe24cc5cc853d066a50a42148bb10c82175a047c05909c204da042c03324850166042803317022edc1628363110e22347c788b5011e2d2c6138009023e4fe402c408f80662e045db82c5166a0d8c4438f8f010a0c4419a808f0012047c0958058811f023c066c01701b5023e0198b81176e0b141b1888d116a1f04047847108ee122c5c7841b17660e340c18812810b2c0c5db8033170210fc4428f8908560212030c01916be2c8c5ad806115e100ce6478032808b14f412e8569008a2cca063c1ad176502de00c8b2316aa1abc578403385120564019405f8a862ecc0a18bb08067017c6f380110146150c019801f168e2bbc5a5853d091615a40c888d51f124a349788b3a8067017c00880a30a86001c6f387c1006602940d3848b15e2158c18c8af91fc20a7405d86410ab64102052c53d16b60c64052403380be00440518de717662c0c97380331f12047c46a80bb08e206c2052caff0b3610ac636847702fe121c41784f5028e2e2a046d1b10e020da202fc159016e0d2c0b685a525e21c3c3bc80191bce046c02f8b2316be2bc45ad8b57011a2d3a02fc13523361a2c6f3805f16062bb457f8afb0632193c05285431fc202a42b1847702722be202fcde7019a017c0d38b3080bf0c643dc83410a8e04ec6f3834b038e0444327805f090a465449b893f10ba4d0489588090412031c0cb86c682372d1c5778b4b16762d0c590808d811a017a088cba102222db2066c341166a2e945b881c7062e046c6aa8110816f466c3458de7036a006406680b6836b1f0491b8008819b036c0c880cd09c22ec40d38b00816f007c59180b715e1033659a80b7160500de15381750c8202a4221844506ee3ba442a84871f122e2c10580cd0c3e0ea405f80370819037e2a180de80e7189424c83a3071214541f7840900e6002c741833126ed06168298185027d06ce2a1848709ee159205bc42b018a0d0405b4111827604420d8c373171d025e29e87b90a86025a0d6c4e1176106a65b08bbb09c22ee2033c11f16aa2e745cd80671731055e29d8b4d1692055c5a341a396b60f1c5af419f878e2db20cccb4909422ec203ac009174205ec2b18ba48043006403a81fd0041064e5bb8b3d004e2df20c8cb43169613845a4418f96862cf45a680bd1675062e5a18b3d169a133c5a44125a0a204949c04187866a04aa04dc4910135) (ReplayFast.packedGroup 6 0x5649f380cd09160064003805501560104033848b011e05d47748091160201f40aa8ed50115024624581751dd21a6404888d5091a11c45c64091891605d477484cb0ac203b4262808a811f2c6c34c8aea811705d4777406795da1a64599403ba486001c15c801b80820064004817f01b6006c5a8815915e21a64017d3e716b9006e017801b27ce2df200dc02f0012036c020806700360564006806500762dda00dc00901b60cbc3df80410032001c0458349235646f400d809281172bd497e8b6280cf0104033807f02b22ddc59382b1015e194446b885706ee2c3a03fc27f000d019e395802f8012036c0bf8041005e2ec45be869900af056457f402f8012036c0bf805702b22dfc017918522b900be5878b7f00fe00bc8de40578012036c0bf804100ce008402b8af916022bb446b853b00920c5c42b814a80431a645cc8b330a7619440578b1b0042215c1bb4067800e002406d8041009e089c57a404f800e0d1411380848083001c0068041160a025c02792f91769013e033800d009e2eec29e8041160a0064003808f03d6028c59b817d277e022a047c067091600340278bbb0a7a00645b08543011e15a2027c097001a01045828221001a001c04b8055166e019c00c8b61062e01045828353176a122c04880db01362dcc2dd888b1042013c27f80fd029a1be48de409b8122036c006800700824efc5824091812e0cbc0068bb50916019c00c8b61284a2ee4048847104022e42048c00d0121023e470880d011d025e0068041160a3f1c0068b9d0a76002406f84810ad20246470880d00322d84047c36305862c7a033c00d1f9201062b0814102c2151c020800d1776001c00d8b370fca019a020c1410ac2058402080cd001a0104a118bb5091600645b093e7177213e48ae88db11b220244038b1f22da14ac2fd4055844e130a020c00d173a14ec2a384810ad2238440688d710ae001c0208b370cba2e0c02a806784562ed202ac00d00322d84057865106ee2c7a020c1410ac2116a01dce65056100761888b228037089c003400b8aaa4bcc06a800a8023145400e4007800e004400d800d169a05640438b3d01b6062c0c78339237e029c5a58b210a7a4d54214818d12664fbc37c864109ee2d0423b857b167d007e2bb8041072a007a005c46b0922106c32d9167075e14e400584a9024d007e00181828023001c0ac8011019a007c02a853d01b2001c00d83190f8e004420d83430a8a138403382610b2e2214443842908ee121c7c28f8f0c8202d43f4803b088e1a2c0018b8b072a05ba033c41b0aba2df45bf8491013601cc9bd8003030602e407f4055802203340088007003e151400d8055062212842678261111a22d4238806704422edc034c073171d019e0cc8bb317160cbc1004055970208840b38b7d091a03ac5ba8055129d0046003801f0036019c29e8011014e08ba008c00901220d0c2a28011017a165c2408b66802300240488b7700222d8a033c0070036007c0348545237e047c0334069801202441a18545010a133c034853b173102165bb817316fd019e5c08067173501a65cc8b7f00cf12042cb4027802e2e9a00fc0070036019c18c8027003e0cd429e800d04c2223421488b50c82005c02080db03662e42033c007001a009c5dd87bf0036106c00f8167013a0c442468261010a2e4202ac8b508e1009e00680070036002406d8543173a14ec24085971f8d007e0a0800d1f91001e00f800715dd00462408118800f007c008802700ce01a404780cd00d2004400f8027000e019c047809700e6132c047853d068615143dd8af115da2bdc02a8319092211c424384d711ae36bc7b387a91f1e4f7c795824d2819025e1a1853d00922c02047caf9235e2bb2042c43908e101f627c8b0080d3004400f802700d203d4921406980ce2be405b8b0315da0ac40e380af062e034c46b406780ce3e6c57c82b111c22034107822d15e9019e7cd8b030afe07ac1a191bf271a019c5f1817317cd019e033853b17de133c5fc4067868615140248bf908ba023a013c01f00f900862a38114803f02140088027013e04dc00f85470d7a0084034842500ce01cc5a5853d06322cfc0798b2080cf132c0334069868a007c3258b411696009415840678322007a012c3190f76151c09d88d511ae3e1407680691f1e1fa43f380250fa21d143a0805b8c661c143104027826e0214008809f00ce10ac0628f8911aa11c4013915b0e6602cc03980c522b61ccc97e87bb08563e2446a8471110a20bc1bc8019068204ec5a98b2916ca2e3c18b90e727be025c5ba823909ea0b5c1a3805a816710ac4178f8f06f2003403b8b851736145427281890101009e006802700e62e42033c019010a10ac419894f0166505c5ae842b1066253c05994171f122354238882f1f1e00641bc8067016b2edc5c6853d063245ac02040b3803200340d4409f802208b49214067801a019a042c011237e027c0428137068a02cca118b4902e62d02059c4cb003e00340c5409f802215841bc809f07f605ea04fc011010a10ac419894f06f246fc9a9924328462e62042c0110ac20fec013c00d173a0de45a6401180222bfc04280cd004d02160138011010a2bbc265848b01d6170c4a78641116a15ac0208054810b004403ec00d1609009e0068011160a2bbc0138af88023006403e8b47010a))) (q (q (ReplayFast.packedGroup 6 0x8e0038b168043001c63a401d800e32ea00dc007190d00660038022802b118c26d4011800e0402007c5510a710036003806e8017152c25940098d56002a003c0070032010400a8011001a2d7c29e802916a20ce4004822916464fbc9aa84ed031a11dc24386f90c8213d495f8b528013010400a8019001a2d7c29e802916a2045c00886bd00122d5406d893300d9003600880150082001c00d800d003a14f40108229001e11dc012810f01450096020801b001a007429e800700220084114800f090e045c00c80bd004a00ba007c5450ad24fbc470800f16490086020800d003a14f4188801b00221af400381ff0012036c05e897516ce120415893b30de6235c3a287411f1e1f4402d87d2803b0034020801b002a2dc405e80870145003600a80210146006c00e8017001900960398b64801b1204006807705322dda00ec01d063214f4008801500821514003856911ae3e3c8d887d10df200940518009005a08ac5bf8af526b24e1c2ac8003020a042c804803d083e01c2016c0090a7a001c1a287350ad9009646a8f85003a14f400d80110d7a010400381ff001a4544032815915e60d140124029802208ac003401b802a010400d8029005a14f409884810066028c00b817a8067010400d8029005a14f408b8131090e120400886bd000e00d401992f900222c040398af68067010400d8029006600b201ac53d0672151400381ff13162cac873935509da312444287050dfe191c3a28f850ba219cc3f4402d80820ce400a8545166a439c442888d1f0a22d48c3801500820ac45cd80a5002a01041588b9b0022132c2388069005900a600880070456005401080a3001200440038035090e00a45ba403580362c9c4be80150042028c00e83190a7a004435e80410a8a001c0ff856902ee235c57a8f8f24ba46c43e880d101962dfc37c81d480430074008800709c200842408487006a08ac0088b7f00e62dd201ac22b16ed008600880070456006c00e84e10a7a01042a2856911ae3e3c010801100322c9c5bf807316ea2c3c090809502ea02246f240218022001c1158080803b004400a800704562e0200dc0070452004600a80410a8a001c0ff8011003a00dc01080bd056e07ac03a801b176626840214021833e2dc200ec0150082151401c8171003a01042a28015007205c4008802117662cc45b68163172e056457f92fd0149008601c8011002a01042a2800d0916008429e87e5008a15a459280a1067e028c92a873307b1008602080150022122c01080a50082004400a8545007205c400680348043151401080748073004401c81eb002201045be8b6d25fa015a01cc1eb00821514003800d091600e429e856911aa089c7c28064807307ac00a800d170200d60d282688043151408f856911aa3e148a88b710ac62d9a008c0150082004401a83390042006c5d9853d022e01449aa84ed176211dc24386f90c8215ec5c5401b8032010419c801b111a22d44428f851f1200541e3837d09ea005c06d80e908e22c0c5c782eb027a0dca01bc019034500862b0803506b2008201ac0150082151401a8171003a01042a28015006a05c40088007006e11dc24584871716056457f803b0072028a01dcbb3063214f408380c6806f01042a28015006a05c401b8bb313422cc429e814f00ad00de0208545002a00d40b88011006e056401d83df014500ee21280410a8a1eec01d853d06321f947f08569009a2bb201dc015166a0c8400c8185163a05d4774848d008e02546f240378082151400a803502e20c8400c8045176e2cd40c28b1d06d6054a01ac007044e1584010c0a702c1004600a80410a8a006408f817f0ad2235c7c78011026200d2008c015023e01042a2817f0ad2235c7c780370022033c5c0401180420b5c01b8015023e01042a2817f0ad2235c7c780490d0a047c2a2817f0ad223547c28009000e0d342b083450ada49b48d184e7190602fc399868b0336067412386b102a206bc00840378032001c01b822716a100de003801500821514113805916f9008600a811f008215140bf856911ae3e3c46a8f850012036c00c803b00be00dc02c802100930564061403b96be2d6c5aa812f16b900de00a800901b605fc08f80410a8a017c02c804f02b2023c5808b0300f6023201acb5f16b6189c5aa401d82b2018200dd0e7003a0d8200ac01b000e00541ac87f9080900be5ae80bd16dd0056020801b0012036c00a802f237e001c5cc853b09024fbc1148b32802b0ce400c84cf002a0122017c00901b6006c020801902fe00bc01a853b16aa02f45b340358672151400c92550e922db438c8b4e805f006c1ac823700fe006c1ac92428037006c01782210ac2006c1fd802f8036001c11591bf00822ddc15888d710ae002406d801916a2006c003808505de0b941148b27015e2c3c0ba81de8037006c0178b7d006a2db4020803b00ad00d60038055166200645ad80ab008200d40ac91ab054e0b5c57f8b190eba067401b82af0132444427f403580ae2ec413d800700aa2cc400c8b5b0f7e2c640ba806708ee121c5c5841b071a00d4243801916b62ec41638041068a001c0ff80db07fa505c39d804901c6252c8ad806b109a012a033c0410d32033201dd2fd019900be00d801900762d44017815915e100be00c841b005e010424587bf0d32027201dc01b0076) (ReplayFast.packedGroup 5 0x46f2005c02700162ecc017801916fa056c0d08afe808300643df802f001e00bc00c84af24b5002e00c802f0012009c073800a804f057c017400b804e002c57f402797662df43e08315005e006495388851f12106c04e92e7008603c45a3400b82b600ba004c0330106002459b8033003215442479331053a02ec33d8ff30b02014a004c00900162d32004c04103b208dc019801900822e0c18985510012040c0568ba6801701045c183130032002c013404182be00ca011c0031f4d00860af807b00fa0c64020822d02b20c84010813f06ce02a4011803d000e071c0ba80c503be015c42a934100650086116832100fa092c00c818502b201041158023007a001c0ba80c500de12641b5807f00e6008203fce5326ca01fa037c02300fa08b401e81750642092c0c2809500de379203fcee91bbe038409e8e2a80df01bc011407d801a00da03dc019284600b203bc5ef280101d6375811280e304a43f9402587ae0092037c089004901b61e8802480d70f3c0124069878a0092033c3bf004901961dc802480c70f74012400185fe0002029c053073212d42d64015802a0ed200ec01d0049017e1d9805f08dd018625384c680bf1794022405b9d76016c0318b7e80b70b241608b62803b00748e28df5078a3c62022c40d008a009200bc4cf002e036a02cc4ad2515015e3309388804b00940af8b75003200940ad805900c2015c5c78af70b8e1904327848f26622ca202cc05f00ae016435e83590465015e012805b00322e2c0ad805680c3016459f405fa48e006202cc059191e2e4202dcb9100b3016402f8af680b3016459480250672439c44283cd0031016602c805b171d016600c9289004a056c18a806100b2325c5f082290a9a12cc635406180be0c4402c8b8b15ee08a42a684b3167d016e00c80590b4e2e2a02cc01900b6491c03080591651018602f924717a20ce487388851f0a00940018551083610145ed93350139016619c80590049016e5c79381110a009402d805f82b6009202dc3cd15ed016631f90e680af1a3c24d86830aa6000c60285b7226101569d686710031014600b80a2809f169c00c404da5f208ba025c58b07fd008601b8023058e00a2007c41b001d007678d8f21077e37e200dc01b00420d0c00e401b86720cd400d404986564f6a00bc0170031011e13b823f05c1011602280fb04c60372022c0fb008a0f441dc8e0a808b380c1e28f3a80870cdc9709294808300ec115801080030c24000826e800f001c57e403d800e2cba01dc007168900e60038b7a806f001c5ac4035800e2daa019c007175d00be0038ba8805b001c5d64029800e2eaa012c0071711)) (q (ReplayFast.packedGroup 4 0x84647835101f23fe40b286ad00124a740868327008e00440c0863c8003009c005801b003e0004171805d012a015a000c019097612b400f800505c20004003401180220102002c019097612b425c823f005e001413b402f85fe001a016c05d00ad005602e82e30049003e03c8014800f003c0034029a4b6001a010c505000d007e28980068037144400340118aa6001a006c56f000d002e2b9800680131cbc03a4007804e006c00380110012013c0058033006a00e40068037017a014200dc0212231005e021802e8013002c01380090072003400d8029002e00da00dc0270032004497c801100aa00b401d801100aa029c01c800d18be006c1b08887110a3e142d983a5006600dc01e85490fd2157424881c70d16471c26c8641003d014e2e08046809b006402680530b020062029c0630032019405d829d0aba44c477a805280cb0064026c159009a08da031c0190922056c008402f805e3d0a023c04705c5015e02b8dfd1e5601a40318f23215a3cba012c02500ca01b40358dfa804b3c6c6fc80251e4d01966fa80631e39015e6fe8f1f00da3caa021c04300ca01a470340439c1e01b479e404180e21fc2017ce1700ce3d5a005c357005e4c1c005402f8d7a004400c8c270d7a009c247836f052d009e0af802180420042005c00b0082) (q (ReplayFast.packedGroup 3 0x16c11f800505f24a74086938f03e609ba002c23f1d5a46947bf4003809a001400d800b003e02540008015008a00840868009000617cc64e90df001e04b2001c0090036002c00f80010042003404a80451d5a00540019027253a0b84008822f069a0fd409984a7000e004a008c10d253a08fc0228049016200443978023247a14dc2318421007e017c015829321110046096806100f2057481740098036002c00f809500020054193810d253a0014170823f00420114756800d00ee17bc230800905660c148a98539008e485402c80188013012c14a83c921be00c40e8842e800b007c170801b001602540008015001a) (ReplayFast.packedGroup 2 0x190052009c00580010036025400b801f000a0b8c193810d0006006c2f483f120ca014a002c01f0036000c0058001012a001400e805d00b608fc94e810d064e03241374005803e006c001800b012a17a4316802d021a4e8a001c00b0002006c04a801f0042011400a8003004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31817 : (runProg 6 (evenMask 217) (s31817,get4 s31817 0) p31817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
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
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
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
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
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
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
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
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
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
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h64 h72 h76 h78 h80 h84 h88 h103 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s31817 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3327,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1160,(R Z4298 u84 84),Z1160,Z1160⟩,⟨Z1861,Z5301,Z1861,Z1861⟩,⟨Z2639,Z6840,Z2639,Z2639⟩⟩,⟨⟨Z139,Z3595,Z139,Z139⟩,⟨Z1370,Z4547,Z1370,Z1370⟩,⟨(R u8 Z2045 8),Z5575,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2782,Z7145,Z2782,Z2782⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u42 42),Z3816,(R (R (R Z485 u12 12) u14 14) u42 42),(R (R (R Z485 u12 12) u14 14) u42 42)⟩,⟨(R u93 Z1489 93),(R (R Z4934 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2267 u12 12),Z6008,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2959,Z7580,Z2959,Z2959⟩⟩,⟨⟨Z927,(R (R Z4079 u12 12) u76 76),Z927,Z927⟩,⟨(R Z1734 u42 42),(R (R Z5010 u12 12) u76 76),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2500 49),Z6536,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3060⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3395,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1186,Z4356,Z1186,Z1186⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5342 u84 84),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2665,(R (R Z6882 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z226 65),Z3644,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1402,Z4602,Z1402,Z1402⟩,⟨(R Z2107 u42 42),Z5650,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2818,Z7310,Z2818,Z2818⟩⟩,⟨⟨(R Z537 u12 12),Z3849,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R Z4952 u12 12) u76 76),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2300 45),Z6092,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2985,Z7697,Z2985,Z2985⟩⟩,⟨⟨Z982,(R (R Z4105 u12 12) u76 76),Z982,Z982⟩,⟨(R Z1788 u39 39),(R (R Z5043 u12 12) u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2519 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3088⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1286 93),Z4418,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1963,(R Z5387 u84 84),Z1963,Z1963⟩,⟨Z2734,(R (R Z7021 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z302 8),Z3724,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1422,Z4686,Z1422,Z1422⟩,⟨(R (R u106 Z2183 106) u110 110),Z5757,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z2843,Z7495,Z2843,Z2843⟩⟩,⟨⟨Z724,Z3878,Z724,Z724⟩,⟨(R u29 Z1567 29),(R (R Z4970 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2382,Z6216,Z2382,Z2382⟩,⟨Z3011,Z7743,Z3011,Z3011⟩⟩,⟨⟨(R Z1010 u24 24),Z4196,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1823,(R Z5198 u84 84),Z1823,Z1823⟩,⟨(R u113 Z2552 113),Z6660,(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3540,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1344,Z4479,Z1344,Z1344⟩,⟨(R u103 Z2015 103),Z5464,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2763,Z7096,Z2763,Z2763⟩⟩,⟨⟨(R u8 Z366 8),Z3764,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R Z1464 u76 76) u84 84),Z4720,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2224,Z5811,Z2224,Z2224⟩,⟨(R u88 Z2885 88),(R (R Z7530 u64 64) u128 128),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4062 u12 12) u76 76),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z4990 u12 12) u76 76),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2435,Z6420,Z2435,Z2435⟩,⟨Z3037,(R (R Z7796 u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨(R Z1117 u24 24),Z4240,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1839,Z5237,Z1839,Z1839⟩,⟨(R u49 Z2590 49),Z6796,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3335,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1170 u24 24),(R Z4310 u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1865,Z5306,Z1865,Z1865⟩,⟨Z2644,Z6848,Z2644,Z2644⟩⟩,⟨⟨(R u8 Z160 8),Z3616,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1381,Z4556,Z1381,Z1381⟩,⟨(R u8 Z2049 8),Z5583,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2786,(R (R Z7151 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u78 Z502 78),Z3823,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1495 93),(R (R (R Z4938 u12 12) u76 76) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u106 Z2271 106),Z6024,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2968,(R (R Z7604 u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4084 u12 12) u76 76),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u106 Z1749 106),(R (R Z5016 u12 12) u76 76),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2507 113),Z6552,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3067⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3427,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1231 88),Z4368,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1935,(R Z5360 u84 84),Z1935,Z1935⟩,⟨(R Z2676 u84 84),Z6946,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z247,Z3651,Z247,Z247⟩,⟨Z1407,Z4608,Z1407,Z1407⟩,⟨(R u109 Z2121 109),Z5671,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2822,(R (R Z7319 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨Z555,Z3859,Z555,Z555⟩,⟨(R u93 Z1533 93),(R (R Z4956 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2305 45),Z6140,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u106 Z2989 106),Z7710,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4110 u12 12) u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z1797 103),(R (R Z5047 u12 12) u76 76),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2524 49),Z6616,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3098⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1304,Z4435,Z1304,Z1304⟩,⟨(R Z1972 u110 110),(R Z5404 u84 84),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2745,Z7054,Z2745,Z2745⟩⟩,⟨⟨(R Z326 u39 39),Z3733,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1431,Z4692,Z1431,Z1431⟩,⟨(R (R u106 Z2188 106) u110 110),Z5775,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7513,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z3882,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z4976 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2394 45),Z6252,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3018,(R (R Z7762 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R u29 Z1057 29),Z4203,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1827,(R Z5205 u84 84),Z1827,Z1827⟩,⟨(R u113 Z2556 113),Z6676,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3175⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3572,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1350,Z4498,Z1350,Z1350⟩,⟨(R u103 Z2022 103),Z5496,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2770,Z7101,Z2770,Z2770⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3773,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u29 Z1470 29),Z4732,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2236,Z5859,Z2236,Z2236⟩,⟨Z2916,(R (R Z7545 u64 64) u128 128),Z2916,Z2916⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4066 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z4996 u12 12) u76 76),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6436,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3044,Z7803,Z3044,Z3044⟩⟩,⟨⟨(R u88 Z1122 88),Z4250,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1848,Z5252,Z1848,Z1848⟩,⟨(R u113 Z2604 113),Z6808,(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3351,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1177 88),Z4326,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1869,(R Z5321 u84 84),Z1869,Z1869⟩,⟨Z2648,Z6856,Z2648,Z2648⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3620,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1391,Z4576,Z1391,Z1391⟩,⟨(R u103 Z2059 103),Z5607,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2794,(R (R Z7169 u64 64) u128 128),Z2794,Z2794⟩⟩,⟨⟨Z512,Z3829,Z512,Z512⟩,⟨(R u29 Z1501 29),(R (R (R Z4942 u12 12) u76 76) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u106 Z2279 106),Z6052,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z2973,(R (R Z7626 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z941,(R (R Z4088 u12 12) u76 76),Z941,Z941⟩,⟨(R u106 Z1753 106),(R (R Z5020 u12 12) u76 76),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2511 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3075 u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3464,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),Z4378,(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z1943,(R Z5377 u84 84),Z1943,Z1943⟩,⟨(R Z2680 u84 84),Z6952,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u78 Z281 78),Z3672,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1411,Z4615,Z1411,Z1411⟩,⟨(R u106 Z2166 106),Z5701,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u103 Z2829 103),(R (R Z7352 u64 64) u128 128),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z559 u76 76),Z3864,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1553,(R (R Z4962 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u109 Z2320 109),Z6160,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2994,(R (R Z7726 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z993,(R (R Z4114 u12 12) u76 76),Z993,Z993⟩,⟨(R u103 Z1809 103),(R (R Z5051 u12 12) u76 76),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2528 49),(R (R Z6628 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3102⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1321,Z4456,Z1321,Z1321⟩,⟨(R u103 Z2004 103),(R Z5411 u84 84),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2750,Z7082,Z2750,Z2750⟩⟩,⟨⟨Z343,Z3741,Z343,Z343⟩,⟨(R Z1439 u12 12),Z4706,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2199,Z5785,Z2199,Z2199⟩,⟨Z2869,Z7518,Z2869,Z2869⟩⟩,⟨⟨(R u80 Z757 80),Z3886,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1592 93),(R (R Z4980 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6276,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3028,Z7770,Z3028,Z3028⟩⟩,⟨⟨(R u93 Z1077 93),Z4218,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,Z5212,Z1831,Z1831⟩,⟨(R u49 Z2576 49),(R (R Z6700 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3579,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1355,Z4516,Z1355,Z1355⟩,⟨(R u103 Z2027 103),Z5527,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2774,(R (R Z7106 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z434 65),Z3795,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1475 29),(R (R Z4924 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2240,Z5964,Z2240,Z2240⟩,⟨(R u113 Z2933 113),Z7552,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4071 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5000 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2470 80),Z6496,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3048,(R (R Z7816 u64 64) u128 128),Z3048,Z3048⟩⟩,⟨⟨(R u88 Z1132 88),(R Z4270 u84 84),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1852,Z5265,Z1852,Z1852⟩,⟨(R u113 Z2614 113),Z6815,(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3359,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1181 88),Z4347,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z1894 u39 39),(R Z5335 u84 84),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2652,(R (R Z6868 u64 64) u128 128),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z195 1),Z3637,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1395,Z4585,Z1395,Z1395⟩,⟨Z2068,Z5614,Z2068,Z2068⟩,⟨(R Z2812 u39 39),Z7209,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z530,Z3842,Z530,Z530⟩,⟨(R u29 Z1507 29),(R (R (R Z4948 u12 12) u76 76) u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2293 u76 76),Z6072,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2979,Z7688,Z2979,Z2979⟩⟩,⟨⟨Z962,(R (R Z4100 u12 12) u76 76),Z962,Z962⟩,⟨Z1761,(R (R Z5026 u12 12) u76 76),Z1761,Z1761⟩,⟨(R u113 Z2515 113),Z6584,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3081⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1254,Z4399,Z1254,Z1254⟩,⟨Z1950,(R Z5381 u84 84),Z1950,Z1950⟩,⟨(R u113 Z2713 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3697,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1415,Z4674,Z1415,Z1415⟩,⟨(R u106 Z2176 106),Z5742,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u103 Z2833 103),(R (R Z7382 u64 64) u128 128),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z563 u76 76),Z3874,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1557 29),(R (R Z4966 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z6200,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3003,Z7733,Z3003,Z3003⟩⟩,⟨⟨Z1003,(R (R Z4119 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1819,(R (R Z5055 u12 12) u76 76),Z1819,Z1819⟩,⟨(R u49 Z2532 49),Z6644,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3531,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1330,Z4468,Z1330,Z1330⟩,⟨(R u103 Z2010 103),Z5429,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2755,Z7087,Z2755,Z2755⟩⟩,⟨⟨(R Z347 u72 72),Z3760,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1452,Z4714,Z1452,Z1452⟩,⟨Z2211,Z5802,Z2211,Z2211⟩,⟨(R u88 Z2876 88),Z7524,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z4056 u12 12) u76 76),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1606,(R (R Z4986 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u109 Z2421 109),(R (R Z6400 u64 64) u128 128),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3032,(R (R Z7781 u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨Z1095,Z4232,Z1095,Z1095⟩,⟨Z1835,Z5223,Z1835,Z1835⟩,⟨(R u49 Z2586 49),(R (R Z6747 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3587,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1359,Z4531,Z1359,Z1359⟩,⟨Z2041,Z5557,Z2041,Z2041⟩,⟨Z2778,Z7129,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z447 65),Z3810,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1484 93),(R (R Z4928 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2248,Z5992,Z2248,Z2248⟩,⟨Z2946,(R (R Z7560 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z906,(R (R Z4075 u12 12) u76 76),Z906,Z906⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5006 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2492 49),Z6516,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3052,(R (R Z7839 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u88 Z1137 88),(R Z4278 u84 84),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1857,Z5282,Z1857,Z1857⟩,⟨Z2626,Z6831,Z2626,Z2626⟩,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3328,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1161,(R Z4300 u84 84),Z1161,Z1161⟩,⟨Z1862,Z5302,Z1862,Z1862⟩,⟨Z2640,Z6842,Z2640,Z2640⟩⟩,⟨⟨Z141,Z3613,Z141,Z141⟩,⟨Z1374,Z4548,Z1374,Z1374⟩,⟨(R u8 Z2046 8),Z5577,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2783,Z7146,Z2783,Z2783⟩⟩,⟨⟨(R u78 Z491 78),Z3818,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1490 93),(R (R Z4935 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2268 u12 12) u42 42),Z6012,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z2961,(R (R Z7587 u64 64) u128 128),Z2961,Z2961⟩⟩,⟨⟨Z929,(R (R Z4080 u12 12) u76 76),Z929,Z929⟩,⟨Z1735,(R (R Z5011 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u49 Z2502 49),Z6540,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3061⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3397,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1193,Z4362,Z1193,Z1193⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5353 u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2668,Z6887,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z232 65),Z3645,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1403,Z4603,Z1403,Z1403⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5666,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u103 Z2819 103),Z7311,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z550,Z3853,Z550,Z550⟩,⟨(R u93 Z1530 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2301 45),Z6096,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u106 Z2986 106),(R (R Z7704 u64 64) u128 128),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4106 u12 12) u76 76),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1789,(R (R Z5044 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u113 Z2521 113),Z6604,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3092⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1287 93),Z4430,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1966,(R Z5388 u84 84),Z1966,Z1966⟩,⟨Z2736,(R (R Z7030 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R u8 Z303 8),Z3725,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1424,Z4687,Z1424,Z1424⟩,⟨(R (R u106 Z2184 106) u110 110),Z5758,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z2846,Z7496,Z2846,Z2846⟩⟩,⟨⟨Z741,Z3879,Z741,Z741⟩,⟨(R u29 Z1568 29),(R (R Z4973 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2383 45),Z6228,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3012,(R (R Z7747 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨(R Z1014 u24 24),Z4198,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1824,(R Z5199 u84 84),Z1824,Z1824⟩,⟨(R u113 Z2553 113),Z6664,(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3542,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1347,Z4490,Z1347,Z1347⟩,⟨(R u103 Z2016 103),Z5472,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2764,Z7097,Z2764,Z2764⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3765,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R (R Z1465 u76 76) u84 84),Z4726,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2225,Z5853,Z2225,Z2225⟩,⟨(R Z2887 u128 128),Z7533,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4063 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z4991 u12 12) u76 76),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R Z2456 u64 64),Z6424,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3038,Z7797,Z3038,Z3038⟩⟩,⟨⟨(R Z1118 u24 24),Z4246,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1845,Z5238,Z1845,Z1845⟩,⟨(R u49 Z2591 49),Z6797,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3228⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3337,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1171 u24 24),(R Z4311 u84 84),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1866,Z5307,Z1866,Z1866⟩,⟨Z2645,Z6850,Z2645,Z2645⟩⟩,⟨⟨(R Z165 u12 12),Z3617,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1382,Z4565,Z1382,Z1382⟩,⟨(R u8 Z2050 8),Z5588,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2787,(R (R Z7157 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z3825,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨(R u93 Z1497 93),(R (R (R Z4939 u12 12) u76 76) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2273,(R (R Z6028 u64 64) u128 128),Z2273,Z2273⟩,⟨(R Z2969 u42 42),(R (R Z7611 u64 64) u128 128),(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4085 u12 12) u76 76),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1750,(R (R Z5017 u12 12) u76 76),Z1750,Z1750⟩,⟨(R u113 Z2508 113),Z6556,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3068⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3428,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1236 88),Z4371,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1936,(R Z5362 u84 84),Z1936,Z1936⟩,⟨(R Z2677 u84 84),Z6948,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u8 Z251 8),Z3656,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1408,Z4610,Z1408,Z1408⟩,⟨(R u109 Z2122 109),Z5675,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2823 103),Z7321,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z556,Z3860,Z556,Z556⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z4957 u12 12) u76 76),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2312 45),Z6144,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2990,(R (R Z7711 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨Z988,(R (R Z4111 u12 12) u76 76),Z988,Z988⟩,⟨(R u103 Z1798 103),(R (R Z5048 u12 12) u76 76),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2525 49),Z6620,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3099 u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1307,Z4448,Z1307,Z1307⟩,⟨(R Z1974 u110 110),(R Z5405 u84 84),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2746,Z7055,Z2746,Z2746⟩⟩,⟨⟨Z340,Z3735,Z340,Z340⟩,⟨(R Z1436 u12 12),Z4695,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨Z2189,Z5776,Z2189,Z2189⟩,⟨(R (R Z2865 u24 24) u64 64),Z7515,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z3883,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1583 93),(R (R Z4977 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2395 45),Z6264,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3021,(R (R Z7765 u64 64) u128 128),Z3021,Z3021⟩⟩,⟨⟨Z1065,Z4206,Z1065,Z1065⟩,⟨Z1828,(R Z5206 u84 84),Z1828,Z1828⟩,⟨(R u113 Z2557 113),Z6680,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3176⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3574,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1351,Z4499,Z1351,Z1351⟩,⟨(R u103 Z2024 103),Z5511,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2771,Z7103,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z408 1),Z3774,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1471 29),(R (R (R Z4921 u12 12) u76 76) u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2237,(R (R Z5950 u64 64) u128 128),Z2237,Z2237⟩,⟨(R u113 Z2921 113),Z7546,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4067 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R (R Z4997 u12 12) u76 76),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6440,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3045,Z7806,Z3045,Z3045⟩⟩,⟨⟨(R u88 Z1124 88),Z4252,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1849,Z5253,Z1849,Z1849⟩,⟨(R u113 Z2605 113),Z6809,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1178 88),Z4332,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1870,(R Z5327 u84 84),Z1870,Z1870⟩,⟨Z2649,Z6857,Z2649,Z2649⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3632,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1392,Z4580,Z1392,Z1392⟩,⟨(R u103 Z2061 103),Z5608,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2796,Z7204,Z2796,Z2796⟩⟩,⟨⟨Z524,Z3830,Z524,Z524⟩,⟨(R u29 Z1502 29),(R (R (R Z4943 u12 12) u76 76) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u106 Z2280 106),Z6060,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u106 Z2975 106),(R (R Z7629 u64 64) u128 128),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨Z945,(R (R Z4097 u12 12) u76 76),Z945,Z945⟩,⟨(R u106 Z1755 106),(R (R Z5023 u12 12) u76 76),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2512 113),Z6572,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3077 u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z4384,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1945,(R Z5378 u84 84),Z1945,Z1945⟩,⟨(R u49 Z2682 49),Z6953,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3675,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1412,Z4616,Z1412,Z1412⟩,⟨(R u106 Z2170 106),Z5715,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u103 Z2830 103),(R (R Z7361 u64 64) u128 128),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z560 u76 76),Z3866,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1554 29),(R (R Z4963 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2322 109),(R (R Z6168 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2999,(R (R Z7729 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z997,(R (R Z4115 u12 12) u76 76),Z997,Z997⟩,⟨(R u103 Z1810 103),(R (R Z5052 u12 12) u76 76),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2529 49),Z6632,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3103 u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3519,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1322,Z4458,Z1322,Z1322⟩,⟨(R u103 Z2006 103),(R Z5412 u84 84),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2751,Z7084,Z2751,Z2751⟩⟩,⟨⟨(R u103 Z344 103),Z3756,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1440,Z4709,Z1440,Z1440⟩,⟨Z2205,Z5786,Z2205,Z2205⟩,⟨(R u88 Z2870 88),Z7519,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u80 Z758 80),Z3958,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1593 93),(R (R Z4981 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2411 109),Z6284,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3029,Z7771,Z3029,Z3029⟩⟩,⟨⟨(R u93 Z1082 93),Z4220,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1832,Z5213,Z1832,Z1832⟩,⟨(R u49 Z2577 49),Z6704,(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3581,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1356,Z4518,Z1356,Z1356⟩,⟨(R u103 Z2028 103),Z5531,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2775,Z7120,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z440 65),Z3797,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1476 29),(R (R Z4925 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2241,Z5968,Z2241,Z2241⟩,⟨(R u113 Z2934 113),Z7554,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z883,(R (R Z4072 u12 12) u76 76),Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5001 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2479 80),Z6500,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3049,(R (R Z7826 u64 64) u128 128),Z3049,Z3049⟩⟩,⟨⟨(R u88 Z1133 88),(R Z4274 u84 84),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1853,Z5271,Z1853,Z1853⟩,⟨(R u113 Z2615 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3382,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1182 88),Z4348,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5337 u84 84),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2659,(R (R Z6873 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z206 1),Z3639,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1396,Z4587,Z1396,Z1396⟩,⟨Z2070,Z5615,Z2070,Z2070⟩,⟨Z2815,(R (R Z7214 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z531,Z3843,Z531,Z531⟩,⟨(R u29 Z1509 29),(R (R (R Z4949 u12 12) u76 76) u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2297 45),Z6076,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u106 Z2982 106),Z7689,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z979,(R (R Z4102 u12 12) u76 76),Z979,Z979⟩,⟨Z1765,(R (R Z5027 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u113 Z2516 113),Z6588,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3082⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1255 29),Z4402,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1953,(R Z5384 u84 84),Z1953,Z1953⟩,⟨(R u113 Z2719 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3716,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1417,Z4675,Z1417,Z1417⟩,⟨(R u106 Z2177 106),Z5746,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2835,Z7490,Z2835,Z2835⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3875,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1564 29),(R (R Z4967 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2331 45),Z6204,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3005,Z7735,Z3005,Z3005⟩⟩,⟨⟨Z1004,(R (R Z4120 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1820,(R (R Z5056 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u113 Z2549 113),Z6648,(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3534,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1335,Z4470,Z1335,Z1335⟩,⟨(R u103 Z2011 103),Z5430,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2757,Z7088,Z2757,Z2757⟩⟩,⟨⟨(R u8 Z354 8),Z3761,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R Z1460 u76 76) u84 84),Z4715,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2217,Z5803,Z2217,Z2217⟩,⟨Z2878,Z7525,Z2878,Z2878⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R (R Z4058 u12 12) u76 76) u84 84),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z4987 u12 12) u76 76),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6408,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3033,(R (R Z7786 u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨Z1102,Z4234,Z1102,Z1102⟩,⟨Z1836,Z5225,Z1836,Z1836⟩,⟨(R u49 Z2587 49),(R (R Z6778 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1360,Z4535,Z1360,Z1360⟩,⟨Z2042,Z5558,Z2042,Z2042⟩,⟨Z2779,(R (R Z7136 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R Z455 u77 77),Z3811,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1485 93),(R (R Z4931 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2250,Z5996,Z2250,Z2250⟩,⟨Z2947,(R (R Z7563 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨Z907,(R (R Z4076 u12 12) u76 76),Z907,Z907⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5007 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2496 49),Z6524,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3054,(R (R Z7847 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨Z1140,(R Z4280 u84 84),Z1140,Z1140⟩,⟨Z1858,Z5298,Z1858,Z1858⟩,⟨Z2628,Z6833,Z2628,Z2628⟩,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3331,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1167,(R Z4306 u84 84),Z1167,Z1167⟩,⟨Z1863,Z5303,Z1863,Z1863⟩,⟨Z2642,Z6845,Z2642,Z2642⟩⟩,⟨⟨(R u8 Z147 8),Z3614,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1376,Z4550,Z1376,Z1376⟩,⟨Z2047,Z5578,Z2047,Z2047⟩,⟨Z2784,Z7148,Z2784,Z2784⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z3820,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨(R u93 Z1492 93),(R (R Z4936 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u106 Z2269 106),Z6016,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2964,(R (R Z7596 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4082 u12 12) u76 76),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1736 u42 42),(R (R Z5012 u12 12) u76 76),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2505 49),Z6544,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3062⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3399,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1200,Z4364,Z1200,Z1200⟩,⟨Z1924,(R Z5357 u84 84),Z1924,Z1924⟩,⟨Z2671,Z6903,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z233 65),Z3647,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1404,Z4606,Z1404,Z1404⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5667,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2820,Z7314,Z2820,Z2820⟩⟩,⟨⟨Z551,Z3854,Z551,Z551⟩,⟨(R u93 Z1531 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2302 45),(R (R Z6100 u64 64) u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2987,Z7705,Z2987,Z2987⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4107 u12 12) u76 76),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1791 u39 39),(R (R Z5045 u12 12) u76 76),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2522,Z6608,Z2522,Z2522⟩,Z3093⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1292 93),Z4432,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1969,(R Z5389 u84 84),Z1969,Z1969⟩,⟨Z2742,(R (R Z7036 u64 64) u128 128),Z2742,Z2742⟩⟩,⟨⟨(R u8 Z308 8),Z3726,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1426,Z4690,Z1426,Z1426⟩,⟨(R (R u106 Z2185 106) u110 110),Z5759,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z2852,(R (R Z7500 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z742,Z3880,Z742,Z742⟩,⟨(R u29 Z1569 29),(R (R Z4974 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2385 45),(R (R Z6232 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3016,(R (R Z7753 u64 64) u128 128),Z3016,Z3016⟩⟩,⟨⟨Z1042,Z4199,Z1042,Z1042⟩,⟨Z1825,(R Z5203 u84 84),Z1825,Z1825⟩,⟨(R u113 Z2554 113),Z6668,(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3564,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1348,Z4494,Z1348,Z1348⟩,⟨(R u103 Z2019 103),Z5479,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2768,Z7099,Z2768,Z2768⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3767,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R u29 Z1468 29),Z4730,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2229,Z5856,Z2229,Z2229⟩,⟨Z2893,Z7534,Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4064 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z4992 u12 12) u76 76),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R Z2457 u16 16),Z6428,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3042,Z7801,Z3042,Z3042⟩⟩,⟨⟨(R Z1119 u24 24),Z4247,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1846,Z5242,Z1846,Z1846⟩,⟨(R u113 Z2602 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3339,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1172 u24 24),(R Z4312 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1867,Z5309,Z1867,Z1867⟩,⟨Z2646,Z6853,Z2646,Z2646⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3618,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1383,Z4566,Z1383,Z1383⟩,⟨(R u103 Z2057 103),Z5595,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2791,(R (R Z7162 u64 64) u128 128),Z2791,Z2791⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z3826,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R (R Z4940 u12 12) u76 76) u84 84),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2274,Z6032,Z2274,Z2274⟩,⟨(R Z2970 u42 42),(R (R Z7617 u64 64) u128 128),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨Z934,(R (R Z4086 u12 12) u76 76),Z934,Z934⟩,⟨Z1751,(R (R Z5018 u12 12) u76 76),Z1751,Z1751⟩,⟨(R u113 Z2509 113),Z6560,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3072⟩⟩,⟨⟨⟨Z35,Z3460,Z35,Z35⟩,⟨(R u88 Z1242 88),Z4374,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1937,(R Z5373 u84 84),Z1937,Z1937⟩,⟨(R Z2678 u84 84),Z6949,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u8 Z260 8),Z3661,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1409,Z4611,Z1409,Z1409⟩,⟨(R u106 Z2164 106),Z5695,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u103 Z2827 103),Z7324,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z557,Z3861,Z557,Z557⟩,⟨(R u93 Z1535 93),(R (R Z4960 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2318 109),Z6148,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u106 Z2991 106),(R (R Z7717 u64 64) u128 128),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z991,(R (R Z4112 u12 12) u76 76),Z991,Z991⟩,⟨Z1800,(R (R Z5049 u12 12) u76 76),Z1800,Z1800⟩,⟨(R u49 Z2526 49),Z6624,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3100 u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3510,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1311,Z4450,Z1311,Z1311⟩,⟨(R Z1975 u110 110),(R Z5407 u84 84),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2748,Z7060,Z2748,Z2748⟩⟩,⟨⟨(R u103 Z341 103),Z3737,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1437 u12 12),Z4698,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2197,Z5778,Z2197,Z2197⟩,⟨(R (R Z2866 u24 24) u64 64),Z7516,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z755 80),Z3884,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1590 93),(R (R Z4978 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2398 45),Z6268,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3023,(R (R Z7767 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R u93 Z1070 93),Z4210,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1829,(R Z5207 u84 84),Z1829,Z1829⟩,⟨(R u113 Z2558 113),(R (R Z6688 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1353,Z4506,Z1353,Z1353⟩,⟨(R u103 Z2025 103),Z5516,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2772,Z7104,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z420 1),Z3793,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1472 29),(R (R Z4922 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2238,Z5956,Z2238,Z2238⟩,⟨(R u113 Z2927 113),Z7547,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4068 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4998 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6444,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3046,(R (R Z7807 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨(R u88 Z1125 88),(R Z4256 u84 84),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1850,Z5255,Z1850,Z1850⟩,⟨(R u113 Z2612 113),Z6810,(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3355,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1179 88),Z4336,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1871,(R Z5328 u84 84),Z1871,Z1871⟩,⟨Z2650,Z6858,Z2650,Z2650⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3633,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1393,Z4582,Z1393,Z1393⟩,⟨(R u103 Z2062 103),Z5611,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2809,Z7205,Z2809,Z2809⟩⟩,⟨⟨Z525,Z3831,Z525,Z525⟩,⟨(R u29 Z1504 29),(R (R (R Z4946 u12 12) u76 76) u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u106 Z2282 106),Z6064,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z2976,(R (R Z7631 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z959,(R (R Z4098 u12 12) u76 76),Z959,Z959⟩,⟨(R u106 Z1756 106),(R (R Z5024 u12 12) u76 76),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2513 113),Z6576,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3078 u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3467,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),Z4386,(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z1947,(R Z5379 u84 84),Z1947,Z1947⟩,⟨(R u49 Z2694 49),Z6955,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z283,Z3677,Z283,Z283⟩,⟨Z1413,Z4618,Z1413,Z1413⟩,⟨(R u106 Z2171 106),Z5722,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2831,(R (R Z7369 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R Z561 u76 76),Z3868,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1555 29),(R (R Z4964 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2323 109),Z6184,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3000,(R (R Z7731 u64 64) u128 128),Z3000,Z3000⟩⟩,⟨⟨Z998,(R (R Z4116 u12 12) u76 76),Z998,Z998⟩,⟨Z1815,(R (R Z5053 u12 12) u76 76),Z1815,Z1815⟩,⟨(R u49 Z2530 49),Z6636,(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3104 u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3527,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1323,Z4460,Z1323,Z1323⟩,⟨(R u103 Z2007 103),(R Z5414 u84 84),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2752,Z7085,Z2752,Z2752⟩⟩,⟨⟨(R u103 Z345 103),Z3758,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1443,Z4710,Z1443,Z1443⟩,⟨Z2209,Z5787,Z2209,Z2209⟩,⟨Z2872,Z7520,Z2872,Z2872⟩⟩,⟨⟨(R u80 Z760 80),(R (R Z4054 u12 12) u76 76),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1594 93),(R (R Z4982 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6291 u64 64) u128 128),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3030,Z7772,Z3030,Z3030⟩⟩,⟨⟨(R u93 Z1083 93),Z4230,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1833,Z5217,Z1833,Z1833⟩,⟨(R u49 Z2578 49),(R (R Z6708 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3582,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1357,Z4520,Z1357,Z1357⟩,⟨(R u103 Z2029 103),Z5537,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2776,Z7125,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z441 65),Z3799,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1477 29),(R (R Z4926 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2242,Z5980,Z2242,Z2242⟩,⟨(R u113 Z2939 113),Z7555,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z894,(R (R Z4073 u12 12) u76 76),Z894,Z894⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5002 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2482 u110 110) u128 128),Z6508,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,⟨Z3050,(R (R Z7831 u64 64) u128 128),Z3050,Z3050⟩⟩,⟨⟨(R u88 Z1134 88),(R Z4276 u84 84),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1854,Z5276,Z1854,Z1854⟩,⟨(R u113 Z2616 113),Z6829,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3392,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1183 88),Z4354,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u109 Z1905 109),(R Z5338 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2660,(R (R Z6877 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z207 1),Z3641,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1400,Z4588,Z1400,Z1400⟩,⟨Z2073,Z5616,Z2073,Z2073⟩,⟨(R u103 Z2816 103),(R (R Z7247 u64 64) u128 128),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z533 u12 12),Z3845,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1527 93),(R (R (R Z4950 u12 12) u76 76) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2298 45),Z6080,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2983,Z7691,Z2983,Z2983⟩⟩,⟨⟨Z980,(R (R Z4103 u12 12) u76 76),Z980,Z980⟩,⟨(R Z1786 u39 39),(R (R Z5028 u12 12) u76 76),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2517 113),Z6592,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3086⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1267 29),Z4407,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1957,(R Z5385 u84 84),Z1957,Z1957⟩,⟨(R u113 Z2720 113),Z7011,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3719,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1418,Z4679,Z1418,Z1418⟩,⟨(R u106 Z2178 106),Z5751,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2840,Z7492,Z2840,Z2840⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z3876,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 Z1565 29),(R (R Z4968 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2332 45),Z6208,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3006,(R (R Z7740 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨Z1005,(R Z4190 u84 84),Z1005,Z1005⟩,⟨Z1821,(R Z5194 u84 84),Z1821,Z1821⟩,⟨(R u113 Z2550 113),(R (R Z6652 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3536,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1341,Z4474,Z1341,Z1341⟩,⟨(R u103 Z2012 103),Z5432,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2759,Z7089,Z2759,Z2759⟩⟩,⟨⟨(R u8 Z357 8),Z3762,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1462 u76 76),Z4716,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2220,Z5804,Z2220,Z2220⟩,⟨(R u88 Z2879 88),Z7526,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u80 Z813 80),(R (R (R Z4059 u12 12) u76 76) u84 84),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z4988 u12 12) u76 76),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6412,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3034,(R (R Z7790 u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨Z1114,Z4238,Z1114,Z1114⟩,⟨Z1837,Z5229,Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z6793,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3591,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1368,Z4538,Z1368,Z1368⟩,⟨(R u8 Z2043 8),Z5572,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2780,Z7137,Z2780,Z2780⟩⟩,⟨⟨Z459,Z3813,Z459,Z459⟩,⟨(R u93 Z1486 93),(R (R Z4932 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2259,Z6000,Z2259,Z2259⟩,⟨Z2950,(R (R Z7565 u64 64) u128 128),Z2950,Z2950⟩⟩,⟨⟨Z908,(R (R Z4077 u12 12) u76 76),Z908,Z908⟩,⟨Z1712,(R (R Z5008 u12 12) u76 76),Z1712,Z1712⟩,⟨(R u49 Z2497 49),Z6528,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3055,(R (R Z7848 u64 64) u128 128),Z3055,Z3055⟩⟩,⟨⟨Z1146,(R Z4290 u84 84),Z1146,Z1146⟩,⟨Z1859,Z5299,Z1859,Z1859⟩,⟨Z2633,(R (R Z6838 u64 64) u128 128),Z2633,Z2633⟩,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3333,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1169 u24 24),(R Z4308 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1864,Z5304,Z1864,Z1864⟩,⟨Z2643,(R (R Z6847 u64 64) u128 128),Z2643,Z2643⟩⟩,⟨⟨(R u8 Z148 8),Z3615,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1380,Z4555,Z1380,Z1380⟩,⟨(R u8 Z2048 8),Z5580,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2785,Z7150,Z2785,Z2785⟩⟩,⟨⟨(R u106 Z495 106),Z3821,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1493 93),(R (R (R Z4937 u12 12) u76 76) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u106 Z2270 106),Z6020,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z2967 u42 42),Z7597,(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4083 u12 12) u76 76),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1737 u42 42),(R (R Z5015 u12 12) u76 76),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2506 113),Z6548,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3066⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3417,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1229 88),Z4366,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1925,(R Z5358 u84 84),Z1925,Z1925⟩,⟨Z2675,Z6918,Z2675,Z2675⟩⟩,⟨⟨(R Z244 u77 77),Z3649,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1406,Z4607,Z1406,Z1406⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5670,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u103 Z2821 103),Z7315,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z554,Z3856,Z554,Z554⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z4955 u12 12) u76 76),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2303 45),Z6120,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u106 Z2988 106),Z7706,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4108 u12 12) u76 76),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z1796 103),(R (R Z5046 u12 12) u76 76),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2523 49),Z6612,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3094⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3503,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1293 93),Z4434,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1971 u110 110),(R Z5403 u84 84),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2743,Z7045,Z2743,Z2743⟩⟩,⟨⟨Z317,Z3729,Z317,Z317⟩,⟨Z1428,Z4691,Z1428,Z1428⟩,⟨(R (R u106 Z2187 106) u110 110),Z5760,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7512,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z745 u16 16),Z3881,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z4975 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2386 45),Z6244,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3017,(R (R Z7758 u64 64) u128 128),Z3017,Z3017⟩⟩,⟨⟨(R u29 Z1044 29),Z4202,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1826,(R Z5204 u84 84),Z1826,Z1826⟩,⟨(R u113 Z2555 113),(R (R Z6672 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3566,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1349,Z4496,Z1349,Z1349⟩,⟨(R u103 Z2021 103),Z5495,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2769,Z7100,Z2769,Z2769⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3769,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R u29 Z1469 29),Z4731,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2235,Z5858,Z2235,Z2235⟩,⟨(R u49 Z2895 49),(R (R Z7538 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4065 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z4993 u12 12) u76 76),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6432,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3043,(R (R Z7802 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨(R Z1121 u24 24),Z4248,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1847,Z5244,Z1847,Z1847⟩,⟨(R u113 Z2603 113),Z6807,(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3341,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1175 88),Z4322,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1868,(R Z5317 u84 84),Z1868,Z1868⟩,⟨Z2647,(R (R Z6855 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3619,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1388,Z4567,Z1388,Z1388⟩,⟨(R u103 Z2058 103),Z5606,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2792,(R (R Z7166 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u106 Z505 106),Z3827,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1500,(R (R (R Z4941 u12 12) u76 76) u84 84),Z1500,Z1500⟩,⟨Z2276,Z6036,Z2276,Z2276⟩,⟨(R Z2972 u42 42),(R (R Z7622 u64 64) u128 128),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨Z936,(R (R Z4087 u12 12) u76 76),Z936,Z936⟩,⟨(R u106 Z1752 106),(R (R Z5019 u12 12) u76 76),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2510 113),Z6564,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3074 u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3462,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z4375,(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1940,(R Z5376 u84 84),Z1940,Z1940⟩,⟨(R Z2679 u84 84),Z6950,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u8 Z263 8),Z3665,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1410,Z4614,Z1410,Z1410⟩,⟨(R u106 Z2165 106),Z5698,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2828,(R (R Z7331 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨Z558,Z3863,Z558,Z558⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z4961 u12 12) u76 76),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 Z2319 109),Z6152,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u106 Z2992 106),(R (R Z7722 u64 64) u128 128),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z992,(R (R Z4113 u12 12) u76 76),Z992,Z992⟩,⟨(R u103 Z1808 103),(R (R Z5050 u12 12) u76 76),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2527 49),(R (R Z6625 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z3101 u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3512,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1316,Z4454,Z1316,Z1316⟩,⟨(R Z1976 u110 110),(R Z5408 u84 84),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2749,(R (R Z7067 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R u103 Z342 103),Z3739,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1438 u12 12),Z4702,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨Z2198,Z5783,Z2198,Z2198⟩,⟨Z2867,Z7517,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z756 80),Z3885,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1591 93),(R (R Z4979 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),Z6272,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3026,Z7769,Z3026,Z3026⟩⟩,⟨⟨(R u93 Z1076 93),Z4216,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,Z5208,Z1830,Z1830⟩,⟨Z2575,Z6696,Z2575,Z2575⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3578,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1354,Z4510,Z1354,Z1354⟩,⟨(R u103 Z2026 103),Z5526,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2773,Z7105,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z421 1),Z3794,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1474 29),(R (R Z4923 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2239,Z5960,Z2239,Z2239⟩,⟨(R u113 Z2928 113),(R (R Z7551 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4070 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4999 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2468 80),(R (R Z6448 u64 64) u128 128),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3047,(R (R Z7811 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨Z1127,(R Z4258 u84 84),Z1127,Z1127⟩,⟨Z1851,Z5259,Z1851,Z1851⟩,⟨(R u113 Z2613 113),Z6812,(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3357,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1180 88),Z4346,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u45 Z1880 45),(R Z5330 u84 84),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2651,(R (R Z6862 u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3635,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1394,Z4584,Z1394,Z1394⟩,⟨(R u103 Z2064 103),Z5613,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2810 u39 39),Z7208,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z529,Z3835,Z529,Z529⟩,⟨(R u29 Z1505 29),(R (R (R Z4947 u12 12) u76 76) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2285,Z6068,Z2285,Z2285⟩,⟨(R u106 Z2978 106),(R (R Z7632 u64 64) u128 128),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z960,(R (R Z4099 u12 12) u76 76),Z960,Z960⟩,⟨(R u106 Z1758 106),(R (R Z5025 u12 12) u76 76),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2514 113),Z6580,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3080⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),Z4388,(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z1948,(R Z5380 u84 84),Z1948,Z1948⟩,⟨(R u113 Z2708 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3679,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1414,Z4620,Z1414,Z1414⟩,⟨(R u106 Z2172 106),Z5740,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u103 Z2832 103),(R (R Z7376 u64 64) u128 128),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z562 u76 76),Z3873,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1556 29),(R (R Z4965 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2325 109),Z6192,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3002,(R (R Z7732 u64 64) u128 128),Z3002,Z3002⟩⟩,⟨⟨Z999,(R (R Z4118 u12 12) u76 76),Z999,Z999⟩,⟨Z1818,(R (R Z5054 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u49 Z2531 49),Z6640,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3105⟩⟩,⟨⟨⟨Z88,Z3528,Z88,Z88⟩,⟨Z1327,Z4466,Z1327,Z1327⟩,⟨(R u103 Z2009 103),(R Z5416 u84 84),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2754,Z7086,Z2754,Z2754⟩⟩,⟨⟨(R u103 Z346 103),Z3759,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1446,Z4712,Z1446,Z1446⟩,⟨Z2210,Z5788,Z2210,Z2210⟩,⟨(R u88 Z2873 88),(R (R Z7521 u64 64) u128 128),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4055 u12 12) u76 76),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1595 93),(R (R Z4985 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2420 109),(R (R Z6292 u64 64) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3031,(R (R Z7775 u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨Z1091,Z4231,Z1091,Z1091⟩,⟨Z1834,Z5221,Z1834,Z1834⟩,⟨(R u49 Z2579 49),(R (R Z6712 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3585,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1358,Z4530,Z1358,Z1358⟩,⟨Z2030,Z5555,Z2030,Z2030⟩,⟨Z2777,(R (R Z7127 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z446 65),Z3800,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1483 29),(R (R Z4927 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2247,Z5988,Z2247,Z2247⟩,⟨Z2942,(R (R Z7556 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z897,(R (R Z4074 u12 12) u76 76),Z897,Z897⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5003 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2491 49),Z6512,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3051,(R (R Z7832 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨(R u88 Z1135 88),(R Z4277 u84 84),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1856,Z5279,Z1856,Z1856⟩,⟨(R u113 Z2617 113),Z6830,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3393,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1184 88),Z4355,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u109 Z1906 109),(R Z5339 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2662,(R (R Z6880 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z221 65),Z3642,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1401,Z4598,Z1401,Z1401⟩,⟨(R Z2082 u72 72),Z5622,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2817,Z7307,Z2817,Z2817⟩⟩,⟨⟨(R Z536 u12 12),Z3847,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1528 93),(R (R (R Z4951 u12 12) u76 76) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2299 45),Z6084,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u106 Z2984 106),(R (R Z7696 u64 64) u128 128),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨Z981,(R (R Z4104 u12 12) u76 76),Z981,Z981⟩,⟨(R Z1787 u39 39),(R (R Z5042 u12 12) u76 76),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2518 113),Z6596,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3087⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1281 93),Z4414,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1962,(R Z5386 u84 84),Z1962,Z1962⟩,⟨Z2731,(R (R Z7015 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨Z300,Z3722,Z300,Z300⟩,⟨Z1420,Z4680,Z1420,Z1420⟩,⟨(R u106 Z2182 106),Z5752,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2841,Z7494,Z2841,Z2841⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z3877,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u29 Z1566 29),(R (R Z4969 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2337 45),Z6212,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3009,Z7742,Z3009,Z3009⟩⟩,⟨⟨Z1009,Z4194,Z1009,Z1009⟩,⟨Z1822,(R Z5195 u84 84),Z1822,Z1822⟩,⟨(R u113 Z2551 113),Z6656,(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3538,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1343,Z4478,Z1343,Z1343⟩,⟨(R u103 Z2013 103),Z5441,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2762,(R (R Z7094 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u8 Z360 8),Z3763,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R (R Z1463 u76 76) u84 84),Z4718,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2223,Z5806,Z2223,Z2223⟩,⟨(R u88 Z2882 88),Z7527,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z4061 u12 12) u76 76),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4989 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2424 109),Z6416,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3035,(R (R Z7795 u64 64) u128 128),Z3035,Z3035⟩⟩,⟨⟨(R Z1116 u24 24),Z4239,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1838,Z5230,Z1838,Z1838⟩,⟨(R u49 Z2589 49),Z6795,(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R Z3209 u110 110)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3594,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1369,Z4546,Z1369,Z1369⟩,⟨Z2044,Z5574,Z2044,Z2044⟩,⟨Z2781,(R (R Z7144 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R (R (R Z482 u12 12) u14 14) u42 42),Z3814,(R (R (R Z482 u12 12) u14 14) u42 42),(R (R (R Z482 u12 12) u14 14) u42 42)⟩,⟨(R u93 Z1488 93),(R (R Z4933 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2266 u12 12) u42 42),Z6004,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z2953,(R (R Z7566 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨Z926,(R (R Z4078 u12 12) u76 76),Z926,Z926⟩,⟨(R Z1733 u42 42),(R (R Z5009 u12 12) u76 76),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2499 49),(R (R Z6532 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3056,(R (R Z7851 u64 64) u128 128),Z3056,Z3056⟩⟩,⟨⟨Z1148,(R Z4292 u84 84),Z1148,Z1148⟩,⟨Z1860,Z5300,Z1860,Z1860⟩,⟨Z2638,Z6839,Z2638,Z2638⟩,Z3325⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31817 ok31817)
