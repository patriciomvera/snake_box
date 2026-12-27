import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s39946 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445872513900345000124) (lf 6789140484234552836104) (lf 57349)) (node (lf 22542605918217) (lf 963859940924637212) (lf 1153051259327840312) (lf 22542605918217)) (node (lf 12953559197) (lf 9371765723749927010320) (lf 12953559197) (lf 12953559197)) (node (lf 8389369885) (lf 7527136373262611120182) (lf 8389369885) (lf 8389369885))) (node (node (lf 4899282953) (lf 3162407) (lf 1153002877862707212) (lf 4899282953)) (node (lf 91277957943850287122169894) (lf 864786790463569966) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1630279) (lf 9371729701549977747484) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 9298122895628379537484) (lf 7986798663) (lf 7986798663))) (node (node (lf 1140957193) (lf 3424597) (lf 8560181044298291658772) (lf 1140957193)) (node (lf 7717969971) (lf 963880282359513160) (lf 7717969971) (lf 7717969971)) (node (lf 130305886822541) (lf 900818886352863272) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574767) (lf 1130512368053829652) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1286173) (lf 3473791) (lf 8707691956389057855526) (lf 1286173)) (node (lf 9076653869361651925142) (lf 6715317483540607893520) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 1008900880974118956) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461493) (lf 1130531062973005892) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1335443) (lf 1153061709118554302) (lf 7231916385199915925512) (lf 1335443)) (node (lf 57727649128457) (lf 98966985670696) (lf 1153040265016705092) (lf 57727649128457)) (node (lf 12953575599) (lf 918813494458548240) (lf 12953575599) (lf 12953575599)) (node (lf 17248821465) (lf 8265105215404137693238) (lf 17248821465) (lf 17248821465))) (node (node (lf 42333143965709) (lf 3457327) (lf 1153018271025725452) (lf 42333143965709)) (node (lf 8781505959783715651750) (lf 900818886352986164) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12101532535098123534404) (lf 7896071240443822080028) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7047258153) (lf 9372081019704308629600) (lf 7047258153) (lf 7047258153))) (node (node (lf 10134659219) (lf 3473761) (lf 6493992586751244533782) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 1008918479804039244) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1843401) (lf 918844280247222312) (lf 1843401) (lf 1843401)) (node (lf 1974385) (lf 140754333909014) (lf 1974385) (lf 1974385))) (node (node (lf 237585) (lf 819744752043212816) (lf 1153055656166457382) (lf 237585)) (node (lf 4362543157) (lf 918813493921382416) (lf 4362543157) (lf 4362543157)) (node (lf 53332287348809) (lf 7527136368864564609070) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975031351) (lf 1130534362850115672) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 11074084997) (lf 1157564758318907584) (lf 1153022668803866632) (lf 11074084997)) (node (lf 90671650296583557193433100) (lf 138546786926627) (lf 9076843038133824847960) (lf 90671650296583557193433100)) (node (lf 141300197744817) (lf 9298167898639304491024) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990851) (lf 963875879145603136) (lf 1990851) (lf 1990851))) (node (node (lf 112710479093893) (lf 3473723) (lf 7969741115451901263886) (lf 112710479093893)) (node (lf 35737416605737) (lf 900827140072210486) (lf 35737416605737) (lf 35737416605737)) (node (lf 13490495625) (lf 9298077833243826683932) (lf 13490495625) (lf 13490495625)) (node (lf 15906726059) (lf 1130531058946473992) (lf 15906726059) (lf 15906726059))) (node (node (lf 85771907383428) (lf 3162479) (lf 6789194542823244169252) (lf 85771907383428)) (node (lf 134702859460773) (lf 138546787287107) (lf 134702859460773) (lf 134702859460773)) (node (lf 1080987069563076752) (lf 1080981565829988392) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 17248952559) (lf 1130512369261789222) (lf 17248952559) (lf 17248952559))) (node (node (lf 1400995) (lf 963877532305375248) (lf 8707836077074692112432) (lf 1400995)) (node (lf 499763) (lf 8855211853688846254096) (lf 499763) (lf 499763)) (node (lf 15034163414) (lf 8855446057362144362542) (lf 15034163414) (lf 15034163414)) (node (lf 7986815065) (lf 1130538762373087342) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 2617434119) (lf 3178765) (lf 8707908112678497615880) (lf 2617434119)) (node (lf 130303739076749) (lf 918841537910636588) (lf 9076897092324469669996) (lf 130303739076749)) (node (lf 1630403) (lf 6715389547731715719196) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 1008916274136907848) (lf 16443580645) (lf 16443580645))) (node (node (lf 11745239183) (lf 3293511) (lf 7969741118750436147220) (lf 11745239183)) (node (lf 132503030849709) (lf 1008911880586788928) (lf 132503030849709) (lf 132503030849709)) (node (lf 1679437) (lf 810742494416699432) (lf 1679437) (lf 1679437)) (node (lf 139104396091621) (lf 1130533258238197772) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 188425) (lf 3449251) (lf 9002983975657512042532) (lf 188425)) (node (lf 93696104730989123407855638) (lf 1135030264486920288) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400518164) (lf 7527091331768779194412) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577896691) (lf 1130538758212337712) (lf 16577896691) (lf 16577896691))) (node (node (lf 1368103) (lf 878296495806578716) (lf 7305793459875714990136) (lf 1368103)) (node (lf 2056371) (lf 7379508356586416799760) (lf 2056371) (lf 2056371)) (node (lf 1810635) (lf 918833285667848244) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 6493920521460625080328) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1106053) (lf 69826975227999) (lf 9002749773083725561864) (lf 1106053)) (node (lf 57727649128487) (lf 1008913529384468508) (lf 1153055657374416952) (lf 57727649128487)) (node (lf 16980091061) (lf 7896071233846752313360) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 8855301946572114755638) (lf 16980353229) (lf 16980353229))) (node (node (lf 900799099506311300) (lf 3309863) (lf 7969732107153134878732) (lf 900799099506311300)) (node (lf 97318524510375) (lf 918829992434565166) (lf 97318524510375) (lf 97318524510375)) (node (lf 8486466154191170060422) (lf 810733700471226396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 9371954907919625748556) (lf 16577798375) (lf 16577798375))) (node (node (lf 79724190736521) (lf 3408215) (lf 8707836061681529323540) (lf 79724190736521)) (node (lf 12282388627) (lf 1008916280780783688) (lf 12282388627) (lf 12282388627)) (node (lf 1663119) (lf 864791188308672552) (lf 1663119) (lf 1663119)) (node (lf 140203907735787) (lf 1130534358286712852) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 121506572181645) (lf 702640711203520528) (lf 8560172046994641551398) (lf 121506572181645)) (node (lf 1515577) (lf 702640712344371216) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 8855446056262632734764) (lf 135804116164759) (lf 135804116164759)) (node (lf 134706416615604) (lf 1130538759554515012) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 872488965) (lf 141304359002305) (lf 8707655911099364409352) (lf 872488965)) (node (lf 3154485291) (lf 109955994943523) (lf 1153051260133146692) (lf 3154485291)) (node (lf 1564855) (lf 9298077826646756917264) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 7527172407557188288576) (lf 1892581) (lf 1892581))) (node (node (lf 81000833945388945089052676) (lf 3375413) (lf 7969876222341210996748) (lf 81000833945388945089052676)) (node (lf 8781505959233624260750) (lf 107214463991860) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13490512069) (lf 9371810766343270563868) (lf 13490512069) (lf 13490512069)) (node (lf 108807456308923179341512744) (lf 1130484879457419272) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161207443) (lf 3195235) (lf 1153022669743390742) (lf 14161207443)) (node (lf 101716973740197) (lf 1135019267223158860) (lf 101716973740197) (lf 101716973740197)) (node (lf 1843345) (lf 1080973869248479272) (lf 1843345) (lf 1843345)) (node (lf 62129722695729) (lf 1130511269615927332) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6509797393) (lf 864770297789153296) (lf 8707691961886615994416) (lf 6509797393)) (node (lf 466997) (lf 1080943082922639376) (lf 466997) (lf 466997)) (node (lf 729175) (lf 8855301942174068244526) (lf 729175) (lf 729175)) (node (lf 140204310323415) (lf 1130533264412213352) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 13221601413) (lf 3326211) (lf 8707745983091911983112) (lf 13221601413)) (node (lf 97318390292645) (lf 139648916504616) (lf 1153051261475323992) (lf 97318390292645)) (node (lf 141300197695665) (lf 9372080975723843518480) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876069) (lf 1144019866924777536) (lf 1876069) (lf 1876069))) (node (node (lf 7527046280383705464964) (lf 3440961) (lf 8781623034677966864398) (lf 7527046280383705464964)) (node (lf 62126769446957) (lf 1008913531129298998) (lf 62126769446957) (lf 62126769446957)) (node (lf 15638143177) (lf 1134992876326518812) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 1130538755527983112) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 3408241) (lf 8560081973902582349860) (lf 1237015)) (node (lf 9002857885867424759956) (lf 1008923970718318659) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 1144037459110920232) (lf 16309215443) (lf 16309215443)) (node (lf 16175177961) (lf 1130534359494672422) (lf 16175177961) (lf 16175177961))) (node (node (lf 88255274414894044227608610) (lf 1080953530431176720) (lf 1153040263674527792) (lf 88255274414894044227608610)) (node (lf 516139) (lf 6715398548333900709904) (lf 516139) (lf 516139)) (node (lf 778333) (lf 7084369478396991160372) (lf 778333) (lf 778333)) (node (lf 7852597305) (lf 140754334695542) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 10134560903) (lf 3244303) (lf 9003074032256896827400) (lf 10134560903)) (node (lf 8707709976289488486540) (lf 1008913530458210348) (lf 1153056760912593012) (lf 8707709976289488486540)) (node (lf 46734412161093) (lf 774704903452196892) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 8855401035659521736776) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171595) (lf 3424585) (lf 9002803822876323872788) (lf 1171595)) (node (lf 106114751766673) (lf 1080969471201927232) (lf 106114751766673) (lf 106114751766673)) (node (lf 12249052438445024641036) (lf 1008900880973791272) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 132507057627309) (lf 140754333827084) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 172041) (lf 3219847) (lf 1153051257985663012) (lf 172041)) (node (lf 101717107957911) (lf 1135039058432458864) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254295) (lf 864785692092792876) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880243) (lf 1130522266074546232) (lf 16577880243) (lf 16577880243))) (node (node (lf 88859811120685952419553314) (lf 819744752848519196) (lf 1153030368606601272) (lf 88859811120685952419553314)) (node (lf 4362575925) (lf 8264952072126085890064) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 9371864822732938641460) (lf 2056395) (lf 2056395)) (node (lf 68727329366077) (lf 8559955857719852957704) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1597573) (lf 14093884496544902398014) (lf 7969741112153366380552) (lf 1597573)) (node (lf 31339370061861) (lf 1134992876326379548) (lf 8707755023276515573828) (lf 31339370061861)) (node (lf 1564735) (lf 9371810759746200797200) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 8855337975369133785142) (lf 6510338135) (lf 6510338135))) (node (node (lf 1006739467) (lf 3391789) (lf 8560036924712169029644) (lf 1006739467)) (node (lf 131403519221927) (lf 1008913530592428078) (lf 131403519221927) (lf 131403519221927)) (node (lf 40136939708425) (lf 7084369465202851627036) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 1135030259721961556) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956873) (lf 3539287) (lf 9003056024455457079316) (lf 9731956873)) (node (lf 1482805) (lf 1135017070347386952) (lf 1482805) (lf 1482805)) (node (lf 13624729743) (lf 1008906378532012072) (lf 13624729743) (lf 13624729743)) (node (lf 17114734831) (lf 1130500273559961622) (lf 17114734831) (lf 17114734831))) (node (node (lf 120958896808076) (lf 774708755769425936) (lf 1153040263003439142) (lf 120958896808076)) (node (lf 3825655861) (lf 9297861653864642740240) (lf 3825655861) (lf 3825655861)) (node (lf 1108004270019068054) (lf 8264952088618760306734) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8523800691) (lf 1130531063107223622) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 1409392645) (lf 141304224686305) (lf 1153018270757289992) (lf 1409392645)) (node (lf 15772000427) (lf 112163272884264) (lf 1153040265150922822) (lf 15772000427)) (node (lf 2089151) (lf 1080943082922999824) (lf 2089151) (lf 2089151)) (node (lf 1876131) (lf 9298059838636526469184) (lf 1876131) (lf 1876131))) (node (node (lf 95118293049483) (lf 3359031) (lf 9002983962463372509196) (lf 95118293049483)) (node (lf 26941189365777) (lf 1008913530995081268) (lf 26941189365777) (lf 26941189365777)) (node (lf 14564270279) (lf 8265042150715703230492) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110461640) (lf 1130500272620437512) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3557007381) (lf 3211625) (lf 1153051257046138902) (lf 3557007381)) (node (lf 134702322573477) (lf 1144026463994478659) (lf 134702322573477) (lf 134702322573477)) (node (lf 13758963857) (lf 1008918473160097832) (lf 13758963857) (lf 13758963857)) (node (lf 1657386792662138928) (lf 1130533259848810532) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 794689) (lf 918823943845543952) (lf 1153022671488221232) (lf 794689)) (node (lf 466985) (lf 6641602564839673528336) (lf 466985) (lf 466985)) (node (lf 5973385289) (lf 918829987132964910) (lf 5973385289) (lf 5973385289)) (node (lf 1144050111280365750) (lf 140754334580840) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1105927) (lf 3514795) (lf 8707754990291166740488) (lf 1105927)) (node (lf 130303739125925) (lf 810742501865848876) (lf 9003074085033454960744) (lf 130303739125925)) (node (lf 1153027620231151792) (lf 900805692213231644) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258149) (lf 9371909865326282195008) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 3178821) (lf 7969669061156398088212) (lf 1171471)) (node (lf 62125695639569) (lf 900827140743299136) (lf 62125695639569) (lf 62125695639569)) (node (lf 8560262138234951729288) (lf 9371909845535072895004) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930637) (lf 1130493675819008012) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12282159239) (lf 3506545) (lf 1153018272636338212) (lf 12282159239)) (node (lf 1499191) (lf 1135024762163740739) (lf 1499191) (lf 1499191)) (node (lf 64327403610181) (lf 8855220876281263800364) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175177905) (lf 1130504673351368752) (lf 16175177905) (lf 16175177905))) (node (node (lf 99517413499013) (lf 1134986279256612880) (lf 9003074054247129382960) (lf 99517413499013)) (node (lf 1564861) (lf 783705505637187600) (lf 1564861) (lf 1564861)) (node (lf 778323) (lf 864790090139303988) (lf 778323) (lf 778323)) (node (lf 1693418338057388088) (lf 7969624018563054534664) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 11208351879) (lf 3473693) (lf 7969633027961332547596) (lf 11208351879)) (node (lf 26941189316623) (lf 1135001675037114412) (lf 26941189316623) (lf 26941189316623)) (node (lf 97926681079912863791333380) (lf 9297933718055750565916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 9371954905720602493000) (lf 15369543845) (lf 15369543845))) (node (node (lf 1433743) (lf 3375437) (lf 7969822183543728963604) (lf 1433743)) (node (lf 864788446912544912) (lf 1144019866924613667) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12249124504285601103884) (lf 819750793317302312) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 9298240007368016167116) (lf 1130531059349127182) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5972860937) (lf 3441021) (lf 8560081975002093977638) (lf 5972860937)) (node (lf 135802102669479) (lf 1144046259834699888) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 9371810775139363586092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852679253) (lf 1130537659237564472) (lf 7852679253) (lf 7852679253))) (node (node (lf 100617059360903) (lf 878307490923020316) (lf 9076770962947600744504) (lf 100617059360903)) (node (lf 4094074925) (lf 7084369458605781860368) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 8265105214304626065460) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050138345532) (lf 6789077433839769534472) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1597575) (lf 141304358887615) (lf 9002758780282980319240) (lf 1597575)) (node (lf 57728185999397) (lf 94568939094056) (lf 8560262135479863541828) (lf 57728185999397)) (node (lf 4228309039) (lf 8265042144118633463824) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348696) (lf 8265060179407863906358) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11476787339) (lf 3522861) (lf 7969786150348663422988) (lf 11476787339)) (node (lf 131403384971407) (lf 1135002771931029550) (lf 131403384971407) (lf 131403384971407)) (node (lf 57730333745221) (lf 8855256896282189807644) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 9298167937122211463254) (lf 15503777959) (lf 15503777959))) (node (node (lf 11879456909) (lf 3318163) (lf 1153051256911921172) (lf 11879456909)) (node (lf 31339638464533) (lf 112155823800387) (lf 31339638464533) (lf 31339638464533)) (node (lf 1679561) (lf 1008911876090232872) (lf 1679561) (lf 1679561)) (node (lf 17114718439) (lf 1130531059885998102) (lf 17114718439) (lf 17114718439))) (node (node (lf 1228942) (lf 783705504496336912) (lf 1153049059096592422) (lf 1228942)) (node (lf 3825655849) (lf 810727101253877776) (lf 3825655849) (lf 3825655849)) (node (lf 53332287348821) (lf 7527091332868290822190) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800631) (lf 1130538759688732742) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4630683653) (lf 1157564759124345056) (lf 8560117987306438590472) (lf 4630683653)) (node (lf 26941055082509) (lf 123156241842216) (lf 1153051260267364422) (lf 26941055082509)) (node (lf 4362543153) (lf 8855401004873196158992) (lf 4362543153) (lf 4362543153)) (node (lf 1892515) (lf 8265060184905422045248) (lf 1892515) (lf 1892515))) (node (node (lf 95118293082253) (lf 3506487) (lf 1153051256375050252) (lf 95118293082253)) (node (lf 62125695688745) (lf 864791194952532022) (lf 62125695688745) (lf 62125695688745)) (node (lf 119310502125705) (lf 918820091528314908) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449976939) (lf 891787497707888648) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801187861) (lf 3391851) (lf 8560036937906308562980) (lf 46732801187861)) (node (lf 101716973625493) (lf 123158389325908) (lf 101716973625493) (lf 101716973625493)) (node (lf 16175079625) (lf 131948912214056) (lf 16175079625) (lf 16175079625)) (node (lf 16175194349) (lf 140754334023716) (lf 16175194349) (lf 16175194349))) (node (node (lf 352291) (lf 79170474893328) (lf 7969885249331675054128) (lf 352291)) (node (lf 12416630964) (lf 7527046280379342618640) (lf 12416630964) (lf 12416630964)) (node (lf 794713) (lf 1080959575597416494) (lf 794713) (lf 794713)) (node (lf 9372058511608756486326) (lf 1108015258960576620) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4764803079) (lf 3211529) (lf 8781623031379431981064) (lf 4764803079)) (node (lf 130304007577765) (lf 878307491996762156) (lf 1153055660595642472) (lf 130304007577765)) (node (lf 581699) (lf 1008892084880736284) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 9372026958916594040896) (lf 7852564549) (lf 7852564549))) (node (node (lf 1215997189231337478) (lf 3342661) (lf 7969732111551181389844) (lf 1215997189231337478)) (node (lf 91882494649641645491159056) (lf 105564055699520) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1679563) (lf 9298239962830412316700) (lf 1679563) (lf 1679563)) (node (lf 110016382146554406048989228) (lf 1130511268005314572) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 963870385950048390) (lf 3252619) (lf 9002839860469435924516) (lf 963870385950048390)) (node (lf 65424633258023) (lf 1080987063388209219) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762974726248130400632900) (lf 810742496564248620) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248952497) (lf 1130531061630828592) (lf 17248952497) (lf 17248952497))) (node (node (lf 1026919682631049378) (lf 1144021517400522768) (lf 1153052358302613552) (lf 1026919682631049378)) (node (lf 1564851) (lf 9297942718657935556624) (lf 1564851) (lf 1564851)) (node (lf 1007691) (lf 9371810779537410097204) (lf 1007691) (lf 1007691)) (node (lf 1040507) (lf 7969633025762309292040) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1122313) (lf 3195173) (lf 7231790286609372577804) (lf 1122313)) (node (lf 61026049810471) (lf 1144008871808360492) (lf 61026049810471) (lf 61026049810471)) (node (lf 918844288368394372) (lf 7527055294175667142684) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274567) (lf 1008918473160163404) (lf 7047274567) (lf 7047274567))) (node (node (lf 26939175854093) (lf 3490125) (lf 7305793440084505690132) (lf 26939175854093)) (node (lf 1080969475564880016) (lf 918844280247222339) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15906480325) (lf 1008901980485435432) (lf 15906480325) (lf 15906480325)) (node (lf 9298226494919463764140) (lf 1130493676355878932) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5973155849) (lf 3359103) (lf 1153018272770555942) (lf 5973155849)) (node (lf 105015642742935) (lf 702640709391581200) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748167) (lf 8265060173910305767468) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852433461) (lf 891820483057057819) (lf 7852433461) (lf 7852433461))) (node (node (lf 1035927981061849222) (lf 918820090991370268) (lf 9076843020541638803512) (lf 1035927981061849222)) (node (lf 8389107757) (lf 7896026197850478526480) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 9371954894725486215220) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719037) (lf 8707538817509052563464) (lf 141304224719037) (lf 141304224719037)))))) (node (node (node (node (node (lf 90117) (lf 9445872513899808129212) (lf 7969732104954111623176) (lf 90117)) (node (lf 57727112241189) (lf 963856087936163868) (lf 9003083065844430651448) (lf 57727112241189)) (node (lf 16980123837) (lf 7379562399781945344016) (lf 16980123837) (lf 16980123837)) (node (lf 15101305037) (lf 864791189650931766) (lf 15101305037) (lf 15101305037))) (node (node (lf 79791760605864921497911300) (lf 3211559) (lf 6125057699778824273932) (lf 79791760605864921497911300)) (node (lf 91277957880799342247591950) (lf 878307492130979886) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12027736542807803314182) (lf 7084360458003596869660) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798631) (lf 9371909871923351961676) (lf 7986798631) (lf 7986798631))) (node (node (lf 26939175837705) (lf 3473749) (lf 9002902902068126203924) (lf 26939175837705)) (node (lf 12282405043) (lf 963880277192015939) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 98961684070440) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438324271) (lf 1130522263658627092) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1946329101) (lf 3506559) (lf 9002839861568947552294) (lf 1946329101)) (node (lf 9076626847213796245654) (lf 7084252365015470014480) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 1080958476085788716) (lf 135804250415255) (lf 135804250415255)) (node (lf 138554908754148) (lf 1130533261996294212) (lf 138554908754148) (lf 138554908754148)))) (node (node (node (lf 1597587) (lf 1148555360443678910) (lf 7305703361494888349704) (lf 1597587)) (node (lf 57728185999369) (lf 100066497314856) (lf 8707908145663846449220) (lf 57728185999369)) (node (lf 1581247) (lf 7896125277042280857616) (lf 1581247) (lf 1581247)) (node (lf 140752589652184) (lf 8855446061760190873654) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 42334217707533) (lf 3178801) (lf 8707691942095406694412) (lf 42334217707533)) (node (lf 8781442908838841073806) (lf 918833290969448500) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12101460469257547055112) (lf 8265006121918684200988) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7584161865) (lf 138004279394331) (lf 7584161865) (lf 7584161865))) (node (node (lf 12013707411) (lf 3490145) (lf 1153018271696814102) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 1080976071694614604) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1974473) (lf 109956800512040) (lf 1974473) (lf 1974473)) (node (lf 62129856946281) (lf 1130494776941264932) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 532509) (lf 819734301515366416) (lf 7305739412282139934768) (lf 532509)) (node (lf 4362543157) (lf 79170474672144) (lf 4362543157) (lf 4362543157)) (node (lf 6510288983) (lf 864786791604420654) (lf 6510288983) (lf 6510288983)) (node (lf 65427854778423) (lf 1130537661385048152) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 13221568645) (lf 1157563658807279808) (lf 7305793433487435923464) (lf 13221568645)) (node (lf 90673421238059478307651620) (lf 138549404860456) (lf 1153049062452035672) (lf 90673421238059478307651620)) (node (lf 106115557171377) (lf 9371954874934276915216) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990819) (lf 1008911876090396736) (lf 1990819) (lf 1990819))) (node (node (lf 112711552966797) (lf 3350935) (lf 7969786151448175050766) (lf 112711552966797)) (node (lf 26941055115281) (lf 100061195821110) (lf 26941055115281) (lf 26941055115281)) (node (lf 128107668906181) (lf 9371864809538799108124) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943787) (lf 1130533257969762312) (lf 16040943787) (lf 16040943787))) (node (node (lf 98966516703378) (lf 3211631) (lf 7231916400593078714404) (lf 98966516703378)) (node (lf 134702322458773) (lf 138551552344148) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 1144031961552699432) (lf 1728595) (lf 1728595)) (node (lf 141303419363505) (lf 1130522264866586662) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1466531) (lf 1008895936393117712) (lf 8781623053369664536624) (lf 1466531)) (node (lf 499755) (lf 9297933711458680799248) (lf 499755) (lf 499755)) (node (lf 14564376776) (lf 9298167915131978907694) (lf 14564376776) (lf 14564376776)) (node (lf 7986815033) (lf 140754334629998) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4764917767) (lf 3195149) (lf 9003056017858387312648) (lf 4764917767)) (node (lf 6936768500368374268044) (lf 963864884029186092) (lf 1153055660864077932) (lf 6936768500368374268044)) (node (lf 1663171) (lf 7084324429206577840156) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1080973869248577608) (lf 15638241477) (lf 15638241477))) (node (node (lf 1187983) (lf 3342663) (lf 6789194534027151147028) (lf 1187983)) (node (lf 106114751783057) (lf 1008911876090257472) (lf 106114751783057) (lf 106114751783057)) (node (lf 59928551710789) (lf 864785690750451752) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823917) (lf 1130534357749841932) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 466967) (lf 3506553) (lf 9003056033251550101540) (lf 466967)) (node (lf 93696104703966975552176150) (lf 1144037461594194016) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 8264961094718503436332) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 140754334122032) (lf 16443662547) (lf 16443662547))) (node (node (lf 30239724216359) (lf 783715955829489692) (lf 8560172056890246201400) (lf 30239724216359)) (node (lf 2056363) (lf 7527082309176361648144) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 8265060178308352278580) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 6789068426640514777096) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1138821) (lf 69826975227967) (lf 1153011673687425032) (lf 1138821)) (node (lf 31338833174537) (lf 1080953531236483100) (lf 1153056756886061112) (lf 31338833174537)) (node (lf 12684992669) (lf 8265006115321614434320) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 9371810780636921724982) (lf 14832738461) (lf 14832738461))) (node (node (lf 109960357789828) (lf 3326247) (lf 9002749775282748817420) (lf 109960357789828)) (node (lf 97318524510351) (lf 107214061338670) (lf 97318524510351) (lf 97318524510351)) (node (lf 1646665) (lf 8264952078723155656732) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 9372081008709192351820) (lf 15638257863) (lf 15638257863))) (node (node (lf 97316511015053) (lf 3424599) (lf 9002983966861419020308) (lf 97316511015053)) (node (lf 16308953267) (lf 1080973869248479299) (lf 16308953267) (lf 16308953267)) (node (lf 1958087) (lf 900819985864507432) (lf 1958087) (lf 1958087)) (node (lf 132507192090799) (lf 1130537656821645332) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 103364630315148) (lf 878287698908119056) (lf 8560262118987189125158) (lf 103364630315148)) (node (lf 35737953558581) (lf 7895909104260166680592) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 9298167914032467279916) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980596) (lf 140754334285892) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1409359877) (lf 141304358904033) (lf 8781442887394336833544) (lf 1409359877)) (node (lf 7181033515) (lf 109962102112296) (lf 1153055658179723332) (lf 7181033515)) (node (lf 17114325175) (lf 9371864802941729341456) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 7896107289032050409536) (lf 1925349) (lf 1925349))) (node (node (lf 81000834017446539126980612) (lf 3391797) (lf 7969885229540465754124) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 963869282075697204) (lf 1450033) (lf 1450033)) (node (lf 119310502125765) (lf 7527172387765978988572) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789404873) (lf 1130485978969063432) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 945853788350218387) (lf 3309923) (lf 8560262110191096102934) (lf 945853788350218387)) (node (lf 101716973740181) (lf 1135019264605519939) (lf 101716973740181) (lf 101716973740181)) (node (lf 1974417) (lf 1135017065582231592) (lf 1974417) (lf 1974417)) (node (lf 1657386792662171752) (lf 1130512369127571492) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 6510092317) (lf 878307490117713936) (lf 8781478938181588418608) (lf 6510092317)) (node (lf 4362543145) (lf 1134986279256391696) (lf 4362543145) (lf 4362543145)) (node (lf 53332287332425) (lf 9371810776238875213870) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310323383) (lf 1130534363923857512) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 1153029265873731592) (lf 11074183301)) (node (lf 97318390292621) (lf 139651063988264) (lf 9076897081329353392216) (lf 97318390292621)) (node (lf 869299194305118384) (lf 774704900767809564) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315726437) (lf 8265105220901695832128) (lf 7315726437) (lf 7315726437))) (node (node (lf 7527046286980976582794) (lf 3473729) (lf 9076770939857856561166) (lf 7527046286980976582794)) (node (lf 62125695672337) (lf 1080963977066709046) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564270217) (lf 8265105201110486532124) (lf 14564270217) (lf 14564270217)) (node (lf 62129722712141) (lf 140754333794312) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5838921751) (lf 3441009) (lf 8707655926492527198244) (lf 5838921751)) (node (lf 9002839869819446395028) (lf 1008923977362178134) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 1135039055815114792) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 1130537658029604902) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88255274378863047984037892) (lf 1080943082922860560) (lf 8707908134668730171440) (lf 88255274378863047984037892)) (node (lf 516123) (lf 7084333429808762830864) (lf 516123) (lf 516123)) (node (lf 761939) (lf 8264961099116549947444) (lf 761939) (lf 761939)) (node (lf 7852466233) (lf 6124949611188743929864) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 11208302727) (lf 3391763) (lf 9076861008551869251592) (lf 11208302727)) (node (lf 8707709974640019669132) (lf 1080958479508570156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 55531042086981) (lf 7895981168451274506268) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676901) (lf 9371909869724328706120) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745222795) (lf 3457353) (lf 9076590799171296296980) (lf 11745222795)) (node (lf 132504104607917) (lf 1135012670153392192) (lf 132504104607917) (lf 132504104607917)) (node (lf 12249124496039062568972) (lf 1080958476085461032) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139104127590605) (lf 1130494775464869902) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 466965) (lf 3375485) (lf 1153055656032239652) (lf 466965)) (node (lf 105015777091751) (lf 1135039055815114819) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 7896071249239915102252) (lf 65426780905495) (lf 65426780905495)) (node (lf 16309182643) (lf 1130531062167699512) (lf 16309182643) (lf 16309182643))) (node (node (lf 88859811084653856798556166) (lf 819740898585133084) (lf 8560262128882793775160) (lf 88859811084653856798556166)) (node (lf 4362575917) (lf 8855247882485865283600) (lf 4362575917) (lf 4362575917)) (node (lf 137453719142602) (lf 1008905279020630068) (lf 137453719142602) (lf 137453719142602)) (node (lf 14020088513050675347548) (lf 8707529810309797806088) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1138823) (lf 14093884496544365527102) (lf 8560036922513145774088) (lf 1138823)) (node (lf 26940786647049) (lf 1135014318951071772) (lf 9002902928456405270596) (lf 26940786647049)) (node (lf 4362592311) (lf 7527172381168909221904) (lf 4362592311) (lf 4362592311)) (node (lf 8523620447) (lf 9298059833138968330294) (lf 8523620447) (lf 8523620447))) (node (node (lf 9597722763) (lf 3440941) (lf 8707610877302113878028) (lf 9597722763)) (node (lf 131404458762415) (lf 1080959579020197934) (lf 131404458762415) (lf 131404458762415)) (node (lf 57730333745223) (lf 7379517370382741323804) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 1144037459110920276) (lf 16040911015) (lf 16040911015))) (node (node (lf 11879456911) (lf 3359067) (lf 1153049057888632852) (lf 11879456911)) (node (lf 31339638579237) (lf 1144024264971190339) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040681615) (lf 900825483422728232) (lf 16040681615) (lf 16040681615)) (node (lf 140203907735727) (lf 1130504671606538262) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 990895282651824268) (lf 774698305241579536) (lf 8707908129171172032550) (lf 990895282651824268)) (node (lf 35737953558569) (lf 9371648630159615164432) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108004270018969750) (lf 8855247898978539700270) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 7986896983) (lf 1130533262130511942) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 2483134469) (lf 141304224686273) (lf 7231952413996934955016) (lf 2483134469)) (node (lf 11745452171) (lf 10939433000) (lf 8707908146763358076998) (lf 11745452171)) (node (lf 1581121) (lf 1134986279256752144) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 9371846814931498893376) (lf 1925351) (lf 1925351))) (node (node (lf 112710479093899) (lf 3408183) (lf 8781713105571002810380) (lf 112710479093899)) (node (lf 62125695688749) (lf 1080962877555081268) (lf 62125695688749) (lf 62125695688749)) (node (lf 15638012103) (lf 8855337961075482624028) (lf 15638012103) (lf 15638012103)) (node (lf 128108541542600) (lf 1130504670667014152) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5704491029) (lf 3309929) (lf 6494001601647080685604) (lf 5704491029)) (node (lf 134702322573461) (lf 117653516222531) (lf 134702322573461) (lf 134702322573461)) (node (lf 16175079629) (lf 1135019264605519912) (lf 16175079629) (lf 16175079629)) (node (lf 1657386792527921200) (lf 1130534359360454692) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 6510092305) (lf 918813493921603600) (lf 7305793455477668479024) (lf 6510092305)) (node (lf 106115288719541) (lf 6715389541134645952528) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973385289) (lf 8265060175009817395246) (lf 5973385289) (lf 5973385289)) (node (lf 1144050111280234678) (lf 1130534364192292972) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 1153030365385375752) (lf 1006706695)) (node (lf 130303739125901) (lf 819749701120606252) (lf 9076861061328427384936) (lf 130303739125901)) (node (lf 1153027620231119024) (lf 918820090991149084) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852630117) (lf 8855446067257749012544) (lf 7852630117) (lf 7852630117))) (node (node (lf 9961448974183116652550) (lf 3195205) (lf 8707538824106122330132) (lf 9961448974183116652550)) (node (lf 62126769446929) (lf 918839888039215168) (lf 62126769446929) (lf 62126769446929)) (node (lf 1663051) (lf 8855446047466539712540) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 1130494775330652172) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14429642887) (lf 3539313) (lf 7969822192339821985828) (lf 14429642887)) (node (lf 31339772698647) (lf 1135024766928781398) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972254741) (lf 9371729710346070769708) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248952553) (lf 1130511270421233712) (lf 17248952553) (lf 17248952553))) (node (node (lf 125906229502117) (lf 1135014318145765392) (lf 9076861030542101807152) (lf 125906229502117)) (node (lf 1548467) (lf 7895990169053459496976) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 8265006135112823734324) (lf 778315) (lf 778315)) (node (lf 1693417238545760312) (lf 8559919828922833928200) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 11208417415) (lf 3490077) (lf 8707502790911056789516) (lf 11208417415)) (node (lf 61026184060967) (lf 1135001672419401772) (lf 61026184060967) (lf 61026184060967)) (node (lf 97926681115941660810297348) (lf 9371720694350722990108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 9298239987019668127816) (lf 1892455) (lf 1892455))) (node (node (lf 1187857) (lf 3391821) (lf 8707691946493453205524) (lf 1187857)) (node (lf 1080969475564880044) (lf 1144019869408149568) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 13758980293) (lf 864786790262095912) (lf 13758980293) (lf 13758980293)) (node (lf 9298240007368016167084) (lf 1130534357884059662) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 466953) (lf 3473789) (lf 8707655927592038826022) (lf 466953)) (node (lf 135802102669463) (lf 1144052854756982908) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511405016791359471638) (lf 8265042159511796252716) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 68727329415253) (lf 1107986671322202139) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 819750800901554310) (lf 900805692213452828) (lf 1153040264211398712) (lf 819750800901554310)) (node (lf 4094074909) (lf 7379517363785671557136) (lf 4094074909) (lf 4094074909)) (node (lf 8389402717) (lf 8855401024664405458996) (lf 8389402717) (lf 8389402717)) (node (lf 114852565098911132447113276) (lf 7231799291609604079624) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1204363) (lf 1153061709118619886) (lf 9076545756577952743432) (lf 1204363)) (node (lf 57727112224777) (lf 107213926793256) (lf 8707836088069808390212) (lf 57727112224777)) (node (lf 8523341879) (lf 8855337954478412857360) (lf 8523341879) (lf 8523341879)) (node (lf 15101305049) (lf 9298077847537477845046) (lf 15101305049) (lf 15101305049))) (node (node (lf 909820592747806859) (lf 3359023) (lf 8707655913298387664908) (lf 909820592747806859)) (node (lf 131404458746023) (lf 1144009973803499566) (lf 131404458746023) (lf 131404458746023)) (node (lf 48933166948361) (lf 7379562406379015110684) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 9371954913417183887446) (lf 1908841) (lf 1908841))) (node (node (lf 11879456905) (lf 3375457) (lf 1153052356423565332) (lf 11879456905)) (node (lf 64325255864357) (lf 963882476215304259) (lf 64325255864357) (lf 64325255864357)) (node (lf 1843405) (lf 1080969471201902632) (lf 1843405) (lf 1843405)) (node (lf 16040911023) (lf 1130533258909286422) (lf 16040911023) (lf 16040911023))) (node (node (lf 1556630) (lf 878297594512916496) (lf 9076861025044543668262) (lf 1556630)) (node (lf 3825655849) (lf 819734300642836496) (lf 3825655849) (lf 3825655849)) (node (lf 48934106603593) (lf 8264961095818015064110) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986798679) (lf 140754334302278) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 4630814725) (lf 1157564759124345024) (lf 8707691939896383438856) (lf 4630814725)) (node (lf 59926672416805) (lf 123158389325864) (lf 1153056757825585222) (lf 59926672416805)) (node (lf 11806208975238779568176) (lf 9298122862643030704144) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990891) (lf 8855355995265201438784) (lf 1990891) (lf 1990891))) (node (node (lf 112710479126669) (lf 3522871) (lf 1153055654421626892) (lf 112710479126669)) (node (lf 35737416622097) (lf 864791188510081078) (lf 35737416622097) (lf 35737416622097)) (node (lf 128106595147913) (lf 7896125283639350624284) (lf 128106595147913) (lf 128106595147913)) (node (lf 109412288176133265261412394) (lf 1130512367248523272) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 99516339626131) (lf 3457387) (lf 8781397866791225835556) (lf 99516339626131)) (node (lf 134702591025317) (lf 131952334995540) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101141137) (lf 138546787287080) (lf 15101141137) (lf 15101141137)) (node (lf 141303419363561) (lf 1130500274633703462) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 417827) (lf 107212048072720) (lf 8560181059691454447664) (lf 417827)) (node (lf 12886417590) (lf 774698306382430224) (lf 12886417590) (lf 12886417590)) (node (lf 729161) (lf 1144009971320127534) (lf 729161) (lf 729161)) (node (lf 7986913385) (lf 1130538762238869612) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1543626759) (lf 3227913) (lf 9002983960264349253640) (lf 1543626759)) (node (lf 103915728511117) (lf 900827139401121836) (lf 1153056760107286632) (lf 103915728511117)) (node (lf 614467) (lf 1080949679992406044) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 9372081002112122585152) (lf 7852564517) (lf 7852564517))) (node (node (lf 9731956875) (lf 3162439) (lf 8707601874500905631764) (lf 9731956875)) (node (lf 91882494649641645356941328) (lf 105558753960000) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1925323) (lf 9372026939125384740892) (lf 1925323) (lf 1925323)) (node (lf 139104396091627) (lf 1130512367516958732) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 188437) (lf 3375481) (lf 1153022670682914852) (lf 188437)) (node (lf 65424633159703) (lf 1080987068958376032) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762089264516544363790356) (lf 8264952087519248678956) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818464107210014896) (lf 1130533260654116912) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1026915284114751620) (lf 89620666974236) (lf 9076897059339120836656) (lf 1026915284114751620)) (node (lf 1564843) (lf 9371729694952907980816) (lf 1564843) (lf 1564843)) (node (lf 614427) (lf 900818887158333492) (lf 614427) (lf 614427)) (node (lf 1007723) (lf 5534689829625983565832) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2751602697) (lf 3227941) (lf 7305577262904345001996) (lf 2751602697)) (node (lf 34637770711055) (lf 810743601377476654) (lf 34637770711055) (lf 34637770711055)) (node (lf 8412634141899923931268) (lf 7895990175650529263644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 1135019264605585484) (lf 7047274535) (lf 7047274535))) (node (node (lf 1140973577) (lf 3539277) (lf 7969876226739257507860) (lf 1140973577)) (node (lf 1080969475564863632) (lf 918844288233209928) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 13758931085) (lf 1080959575597105192) (lf 13758931085) (lf 13758931085)) (node (lf 9298240007367613317292) (lf 1130494775867523092) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10330573028832359645192) (lf 3383707) (lf 7231952430489609371686) (lf 10330573028832359645192)) (node (lf 135801968320663) (lf 6346382602065745772560) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415315) (lf 8855355984270085161004) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329169461) (lf 1130512371275055172) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8486322024707295297670) (lf 918841536836894748) (lf 1153049060304551992) (lf 8486322024707295297670)) (node (lf 8389107741) (lf 8264961079325340647440) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 9298239976024551850036) (lf 6241820701) (lf 6241820701)) (node (lf 141304224653533) (lf 1153003977105915912) (lf 141304224653533) (lf 141304224653533)))))) (node (node (node (node (node (lf 90119) (lf 9335178535360133824700) (lf 8560027915313891016712) (lf 90119)) (node (lf 31339370061863) (lf 1008895937198424092) (lf 9076870042139403075640) (lf 31339370061863)) (node (lf 12685058221) (lf 7527136352371890192400) (lf 12685058221) (lf 12685058221)) (node (lf 16980386013) (lf 7896071254737473241142) (lf 16980386013) (lf 16980386013))) (node (node (lf 79174032212100) (lf 3227943) (lf 6493992581253686394892) (lf 79174032212100)) (node (lf 91277957943850287122169870) (lf 900815587818102830) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 98531217821732469624815622) (lf 7379508363183486566428) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 8855446073854818779212) (lf 6912794663) (lf 6912794663))) (node (node (lf 3288473613) (lf 3539285) (lf 9076689878363098628116) (lf 3288473613)) (node (lf 12148170899) (lf 963880284506996808) (lf 12148170899) (lf 12148170899)) (node (lf 1663175) (lf 1008905279020367912) (lf 1663175) (lf 1663175)) (node (lf 69826438291503) (lf 1130531059751780372) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 85837127663780156267462668) (lf 3539327) (lf 9076626837863919976486) (lf 85837127663780156267462668)) (node (lf 9076653869361651826838) (lf 7379400270195359711248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 1135001672419541036) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041812513980596) (lf 1130534361507938372) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 7158066364012550996100) (lf 141304359002353) (lf 7969786148149640167432) (lf 7158066364012550996100)) (node (lf 89462576903014139050622984) (lf 105564055535656) (lf 1153049061109858372) (lf 89462576903014139050622984)) (node (lf 17114341567) (lf 8265060158517142978576) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 9298167919530025418806) (lf 843877) (lf 843877))) (node (node (lf 42334217805837) (lf 3211569) (lf 9002839847275296391180) (lf 42334217805837)) (node (lf 8781505959783715651726) (lf 98966985932852) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12101532526851584983048) (lf 8855301932278463594524) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7584161833) (lf 1130480481410842632) (lf 7584161833) (lf 7584161833))) (node (node (lf 14161191059) (lf 3514795) (lf 7969822184643240591382) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 1080976068271767619) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1646737) (lf 963880277192015912) (lf 1646737) (lf 1646737)) (node (lf 62129856946225) (lf 1130500274499485732) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 794653) (lf 878301992559493136) (lf 7969822198936891752496) (lf 794653)) (node (lf 3825639465) (lf 963849490866176016) (lf 3825639465) (lf 3825639465)) (node (lf 6510288983) (lf 7896071250339426730030) (lf 6510288983) (lf 6510288983)) (node (lf 140204310421719) (lf 1130538760896692312) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 7969876220142187741192) (lf 10000375941)) (node (lf 90673421238059478307651596) (lf 138551552344104) (lf 9003074076237361938520) (lf 90673421238059478307651596)) (node (lf 141300197728441) (lf 9298239956233342550032) (lf 141300197728441) (lf 141300197728441)) (node (lf 1597603) (lf 1080969471202066496) (lf 1597603) (lf 1597603))) (node (node (lf 6346382602072256233604) (lf 3375425) (lf 8707655914397899292686) (lf 6346382602072256233604)) (node (lf 62125695672361) (lf 1008906383028650038) (lf 62125695672361) (lf 62125695672361)) (node (lf 119310502109321) (lf 1008892084881096732) (lf 119310502109321) (lf 119310502109321)) (node (lf 15772246187) (lf 1130534357481406472) (lf 15772246187) (lf 15772246187))) (node (node (lf 98966046916740) (lf 3285391) (lf 7305703376888051138596) (lf 98966046916740)) (node (lf 6936804533563976614036) (lf 139646433132611) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 1080987063388209192) (lf 5839167571) (lf 5839167571)) (node (lf 16175194289) (lf 1130531060959739942) (lf 16175194289) (lf 16175194289))) (node (node (lf 1351717) (lf 1008885487811190800) (lf 9002983982254581809200) (lf 1351717)) (node (lf 499739) (lf 9371720687753653223440) (lf 499739) (lf 499739)) (node (lf 123159866687688) (lf 9371954891426951331886) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986683961) (lf 1130538762775740532) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 4765048839) (lf 3244301) (lf 9076842994153359736840) (lf 4765048839)) (node (lf 8707709976289488486564) (lf 1008900885470511148) (lf 1153056760375722092) (lf 8707709976289488486564)) (node (lf 1728707) (lf 7379472334386467536924) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 1135017065582329928) (lf 15638241445) (lf 15638241445))) (node (node (lf 11745239183) (lf 3375433) (lf 7969786154746709934100) (lf 11745239183)) (node (lf 132504104607919) (lf 1008913531800387648) (lf 132504104607919) (lf 132504104607919)) (node (lf 59928551661581) (lf 900814488306286632) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091597) (lf 1130537656284774412) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 729111) (lf 3539321) (lf 1153049058962374692) (lf 729111)) (node (lf 93696104730989123407757334) (lf 1144037459110920259) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426915254343) (lf 7379562415175108132908) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662515) (lf 1130511270958104632) (lf 16443662515) (lf 16443662515))) (node (node (lf 56628540203047) (lf 783712101566103580) (lf 1153029269094957112) (lf 56628540203047)) (node (lf 1126004373065187498) (lf 810727103401459728) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1728715) (lf 8855355988668131672116) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 7305577260705321746440) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1204357) (lf 14093884496544902529118) (lf 6494001586253917896712) (lf 1204357)) (node (lf 57728185999399) (lf 1080949679992627228) (lf 7969885260326791331908) (lf 57728185999399)) (node (lf 16980091053) (lf 8855301925681393827856) (lf 16980091053) (lf 16980091053)) (node (lf 16980353181) (lf 7896107283534492270646) (lf 16980353181) (lf 16980353181))) (node (node (lf 109960827576454) (lf 3457321) (lf 1153011673955860492) (lf 109960827576454)) (node (lf 105015240155303) (lf 1008901984982138926) (lf 105015240155303) (lf 105015240155303)) (node (lf 48933166964805) (lf 8855247889082935050268) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 1008923970718318676) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956877) (lf 3473751) (lf 9076770943156391444500) (lf 9731956877)) (node (lf 16308920467) (lf 1080973874818842696) (lf 16308920467) (lf 16308920467)) (node (lf 1630351) (lf 918834384642424872) (lf 1630351) (lf 1630351)) (node (lf 140203907735783) (lf 140754333892628) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 120956816359564) (lf 89619861667856) (lf 8781623047872106397734) (lf 120956816359564)) (node (lf 31339772813353) (lf 8264843985735028801552) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108004270019068102) (lf 9371954890327439704108) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 138554908639412) (lf 972886377069330459) (lf 138554908639412) (lf 138554908639412)))) (node (node (node (lf 2483101701) (lf 141304358904001) (lf 9002803816279254106120) (lf 2483101701)) (node (lf 11745468587) (lf 109964249595944) (lf 8560262136579375169606) (lf 11745468587)) (node (lf 1564847) (lf 963849490866536464) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 8265042170506912530496) (lf 1990885) (lf 1990885))) (node (node (lf 86321394720907) (lf 3424565) (lf 8560262104693537964044) (lf 86321394720907)) (node (lf 26941189365801) (lf 1008905283517022260) (lf 26941189365801) (lf 26941189365801)) (node (lf 128106595147973) (lf 900805693018800156) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461640) (lf 1130493675550572552) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1220629) (lf 3342691) (lf 9076770944255903072278) (lf 1220629)) (node (lf 134702591025331) (lf 1135019269370642508) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101173961) (lf 1144024264971190312) (lf 15101173961) (lf 15101173961)) (node (lf 13577312605488510992432) (lf 1130522264732368932) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 532497) (lf 900799095143686160) (lf 9002839867066505691184) (lf 532497)) (node (lf 4362543145) (lf 1143993478645350416) (lf 4362543145) (lf 4362543145)) (node (lf 6510288981) (lf 8265042160611307880494) (lf 6510288981) (lf 6510288981)) (node (lf 140204310192311) (lf 1130537662458789992) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 7969885227341442498568) (lf 13221666949)) (node (lf 130304007577771) (lf 783720904101576748) (lf 1153055659521900632) (lf 130304007577771)) (node (lf 9445602264933595545776) (lf 810733698323644444) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852597349) (lf 8855401031261475225664) (lf 7852597349) (lf 7852597349))) (node (node (lf 7527046286980775231620) (lf 3522881) (lf 9076861011850404134926) (lf 7527046286980775231620)) (node (lf 35737416572945) (lf 1135007169977540662) (lf 35737416572945) (lf 35737416572945)) (node (lf 15638012041) (lf 8855401011470265925660) (lf 15638012041) (lf 15638012041)) (node (lf 68726792478765) (lf 1130484879725854732) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12282159251) (lf 3457393) (lf 9002803831672416895012) (lf 12282159251)) (node (lf 9002857884217955877012) (lf 1080981565829988419) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309182611) (lf 7084333445201925619756) (lf 16309182611) (lf 16309182611)) (node (lf 17248952557) (lf 1130538757541249062) (lf 17248952557) (lf 17248952557))) (node (node (lf 88255274414891845003001860) (lf 1080971122617221136) (lf 9003056039848619868208) (lf 88255274414891845003001860)) (node (lf 417835) (lf 7379481334988652527632) (lf 417835) (lf 417835)) (node (lf 761931) (lf 8855256909476329340980) (lf 761931) (lf 761931)) (node (lf 7047159865) (lf 6493884492663606050824) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 13355786375) (lf 3424537) (lf 1153051256106614792) (lf 13355786375)) (node (lf 8707709976289488437388) (lf 1080958476085649452) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 46734412128261) (lf 8264916049926136627228) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547845) (lf 8855446071655795523656) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745222791) (lf 3490121) (lf 1153018271562596372) (lf 11745222791)) (node (lf 132503030833297) (lf 1135012667535679552) (lf 132503030833297) (lf 132503030833297)) (node (lf 12249124504285601153036) (lf 1135001672419213352) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127590573) (lf 1130512367651176462) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 729109) (lf 3391869) (lf 6789194543922755797030) (lf 729109)) (node (lf 105015777091735) (lf 1135039060579942512) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151174) (lf 8265006130714777223212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9224480056519836713138) (lf 1130533261190987832) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88859811120682653817520134) (lf 864780749122306076) (lf 8707836081472738623544) (lf 88859811120682653817520134)) (node (lf 4362575901) (lf 9297969740255699828752) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 1080962874132299828) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347516) (lf 9002677715489687502856) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1204359) (lf 115457101795695841518534718) (lf 8707610875103090622472) (lf 1204359)) (node (lf 57727649128485) (lf 1144003926019784732) (lf 9076689904751377694788) (lf 57727649128485)) (node (lf 4362592303) (lf 900799095949033488) (lf 4362592303) (lf 4362592303)) (node (lf 8523604055) (lf 9371846809433940754486) (lf 8523604055) (lf 8523604055))) (node (node (lf 11476770955) (lf 3457325) (lf 9076545758776975998988) (lf 11476770955)) (node (lf 131403519221903) (lf 1080959575597277230) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933166964745) (lf 7527091322972686172188) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 1144046255204073556) (lf 16577781959) (lf 16577781959))) (node (node (lf 97316510998665) (lf 3391835) (lf 9003074038853966594068) (lf 97316510998665)) (node (lf 31339638579221) (lf 1144024269602144328) (lf 31339638579221) (lf 31339638579221)) (node (lf 16040648847) (lf 918839882200645672) (lf 16040648847) (lf 16040648847)) (node (lf 16175194287) (lf 1130512368188047382) (lf 16175194287) (lf 16175194287))) (node (node (lf 12819030159) (lf 878296495001272336) (lf 8781695105466144456742) (lf 12819030159)) (node (lf 4362543159) (lf 774698303698042896) (lf 4362543159) (lf 4362543159)) (node (lf 1108003719927611542) (lf 9371756733043346669614) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986896951) (lf 1130534361642156102) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 4630618117) (lf 141304224555201) (lf 7305739390291907379208) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 13086916648) (lf 1153049061244076102) (lf 8633859947400709554314)) (node (lf 4362592313) (lf 1143993478645710864) (lf 4362592313) (lf 4362592313)) (node (lf 1990887) (lf 918839882737614912) (lf 1990887) (lf 1990887))) (node (node (lf 86321394720901) (lf 3424567) (lf 9003074034455920082956) (lf 86321394720901)) (node (lf 35737416622121) (lf 1135006073083625524) (lf 35737416622121) (lf 35737416622121)) (node (lf 13490512009) (lf 9298059818845317169180) (lf 13490512009) (lf 13490512009)) (node (lf 131957033582792) (lf 882780298318929928) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 5704687637) (lf 3342697) (lf 6789149506826970382372) (lf 5704687637)) (node (lf 103916265447589) (lf 117660831105108) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101173905) (lf 117653516222504) (lf 15101173905) (lf 15101173905)) (node (lf 132507192107241) (lf 1130537657895387172) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 303139) (lf 918841536031588368) (lf 7969876242132420296752) (lf 303139)) (node (lf 105565532897460) (lf 7084324422609508073488) (lf 105565532897460) (lf 105565532897460)) (node (lf 729173) (lf 9298077843139431333934) (lf 729173) (lf 729173)) (node (lf 1112522164304265398) (lf 1130537662727225452) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1543577607) (lf 3383707) (lf 8560262102494514708488) (lf 1543577607)) (node (lf 103915728511141) (lf 864785697394393132) (lf 1153051262549065832) (lf 103915728511141)) (node (lf 1153027620096901296) (lf 85767544438812) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7315693637) (lf 9298167925027583557696) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961448974183116652550) (lf 3227973) (lf 1153003977911222292) (lf 9961448974183116652550)) (node (lf 91882494649641645491191848) (lf 918839882200670272) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 7181279307) (lf 9298167905236374257692) (lf 7181279307) (lf 7181279307)) (node (lf 62129722466349) (lf 1130500272888872972) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14429905047) (lf 3178869) (lf 8560118002699601379364) (lf 14429905047)) (node (lf 65424767508519) (lf 1144031961552699459) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327403610133) (lf 7084360466799689891884) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419314353) (lf 1130512369932877872) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 125906229436549) (lf 1144003925214478352) (lf 1153051258790969392) (lf 125906229436549)) (node (lf 1548459) (lf 8264925050528321617936) (lf 1548459) (lf 1548459)) (node (lf 778267) (lf 8855301945472603127860) (lf 778267) (lf 778267)) (node (lf 2056315) (lf 8707493781512778776584) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13355901063) (lf 3522845) (lf 6124985642184786214924) (lf 13355901063)) (node (lf 61026184060943) (lf 1135014320024813612) (lf 61026184060943) (lf 61026184060943)) (node (lf 97926681115943859833552900) (lf 7084333436405832597532) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 9372081006510169096264) (lf 7449944167) (lf 7449944167))) (node (node (lf 9346855575561) (lf 3440973) (lf 9002839851673342902292) (lf 9346855575561)) (node (lf 1080961229026328720) (lf 1144019866924638272) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15906480331) (lf 900815587817930792) (lf 15906480331) (lf 15906480331)) (node (lf 8855504637150434525356) (lf 1130537656418992142) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 729097) (lf 3506557) (lf 9002803832771928522790) (lf 729097)) (node (lf 100617327796375) (lf 1144052852273938499) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215052822) (lf 8855337969871575646252) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389566549) (lf 1130538758749208632) (lf 8389566549) (lf 8389566549))) (node (node (lf 1035927981531652258) (lf 900827138327379996) (lf 8707908139066776682552) (lf 1035927981531652258)) (node (lf 8389107765) (lf 7527091316375616405520) (lf 8389107765) (lf 8389107765)) (node (lf 6510321693) (lf 8855446060660679245876) (lf 6510321693) (lf 6510321693)) (node (lf 141304224719085) (lf 7969669054559328321544) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1335435) (lf 9445881521099734106302) (lf 1153012773199069192) (lf 1335435)) (node (lf 31339370061833) (lf 95668450738216) (lf 9002983993249698086980) (lf 31339370061833)) (node (lf 8523341871) (lf 9298059812248247402512) (lf 8523341871) (lf 8523341871)) (node (lf 141302345474265) (lf 9371864823832450269238) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1155085) (lf 3408175) (lf 9002803818478277361676) (lf 1155085)) (node (lf 131403384938639) (lf 1144009971319988270) (lf 131403384938639) (lf 131403384938639)) (node (lf 57729259970569) (lf 7527136358968959959068) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161895) (lf 9298240000213807661152) (lf 7584161895) (lf 7584161895))) (node (node (lf 792713258540826760) (lf 3408225) (lf 1153055654958497812) (lf 792713258540826760)) (node (lf 64325255864341) (lf 1008918477656555596) (lf 64325255864341) (lf 64325255864341)) (node (lf 1974477) (lf 1135012667535654952) (lf 1974477) (lf 1974477)) (node (lf 17114718383) (lf 1130534358420930582) (lf 17114718383) (lf 17114718383))) (node (node (lf 1556622) (lf 810737552788455440) (lf 1153051258119880742) (lf 1556622)) (node (lf 466999) (lf 864770297587630096) (lf 466999) (lf 466999)) (node (lf 5973401685) (lf 9371765740242601426990) (lf 5973401685) (lf 5973401685)) (node (lf 7986667575) (lf 1130531064315183192) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 9463472261) (lf 1157564759124213952) (lf 9002839845076273135624) (lf 9463472261)) (node (lf 59926672416781) (lf 131952334995496) (lf 8707908156658962727000) (lf 59926672416781)) (node (lf 106115691389105) (lf 9371909838938003128336) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925315) (lf 9298077853035035983936) (lf 1925315) (lf 1925315))) (node (node (lf 112711552868493) (lf 3359035) (lf 6493992582353198022670) (lf 112711552868493)) (node (lf 62126769446959) (lf 878307492667850806) (lf 62126769446959) (lf 62126769446959)) (node (lf 14564270277) (lf 8265060165114212745244) (lf 14564270277) (lf 14564270277)) (node (lf 16040960235) (lf 972852292208517128) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626117) (lf 3244397) (lf 9002758795676143108132) (lf 99516339626117)) (node (lf 134702591025301) (lf 131948912214083) (lf 134702591025301) (lf 134702591025301)) (node (lf 16174882961) (lf 139646433132584) (lf 16174882961) (lf 16174882961)) (node (lf 16175194345) (lf 1130504672680280102) (lf 16175194345) (lf 16175194345))) (node (node (lf 1351843) (lf 963849490866135056) (lf 1153030368069730352) (lf 1351843)) (node (lf 12886417588) (lf 7895981161854204739600) (lf 12886417588) (lf 12886417588)) (node (lf 123709622509769) (lf 8265105211006091182126) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986913369) (lf 140754334613612) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 2617368583) (lf 3293449) (lf 9076770936559321677832) (lf 2617368583)) (node (lf 130304007577741) (lf 918828892922937388) (lf 9076870070726705397868) (lf 130304007577741)) (node (lf 680003) (lf 6420241642551826022428) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 8265060189303468556360) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731956875) (lf 3211591) (lf 9002749779680795328532) (lf 9731956875)) (node (lf 106114751783085) (lf 963875879145463872) (lf 106114751783085) (lf 106114751783085)) (node (lf 1663115) (lf 9372080982320913285148) (lf 1663115) (lf 1663115)) (node (lf 132507057873069) (lf 1130522263121756172) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1543675913) (lf 3408249) (lf 8560262117887677497380) (lf 1543675913)) (node (lf 93694038668630720082395158) (lf 1135030262339436640) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400632852) (lf 8855247897879028072492) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913395) (lf 1130534360165761072) (lf 7986913395) (lf 7986913395))) (node (node (lf 1026919682161262724) (lf 774708756574732316) (lf 1153055656837546032) (lf 1026919682161262724)) (node (lf 2056383) (lf 6715425569931664982032) (lf 2056383) (lf 2056383)) (node (lf 104576584825608356753915930) (lf 8265042163909842763828) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2072827) (lf 6051198663690790535176) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4899086345) (lf 3309861) (lf 7969660049559096819724) (lf 4899086345)) (node (lf 61026049777679) (lf 819750800632234030) (lf 61026049777679) (lf 61026049777679)) (node (lf 1026930679425286276) (lf 8264925057125391384604) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927751) (lf 1144026463994544204) (lf 7449927751) (lf 7449927751))) (node (node (lf 26939175854089) (lf 3375445) (lf 8560172037099036901396) (lf 26939175854089)) (node (lf 1466419) (lf 109956800512067) (lf 1466419) (lf 1466419)) (node (lf 15906611405) (lf 819754091852234792) (lf 15906611405) (lf 15906611405)) (node (lf 1957999) (lf 1130500273425743892) (lf 1957999) (lf 1957999))) (node (node (lf 237595) (lf 3408255) (lf 7969822193439333613606) (lf 237595)) (node (lf 7010591510958326464662) (lf 6420169578360718196752) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 9298077842039919706156) (lf 119311441748119) (lf 119311441748119)) (node (lf 112434676543674628493180980) (lf 972885277557686299) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 26940786663461) (lf 89620667334684) (lf 9003074058645175894072) (lf 26940786663461)) (node (lf 12953559221) (lf 8855256889685120040976) (lf 12953559221) (lf 12953559221)) (node (lf 8389369933) (lf 9372026952319524274228) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345131228) (lf 6125057697579801018376) (lf 9445872513900345131228) (lf 9445872513900345131228)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 2089087) (lf 8781388844198808289288) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 1008892084880957468) (lf 9076897063737167347768) (lf 26940786663433)) (node (lf 12685058205) (lf 864770298930003984) (lf 12685058205) (lf 12685058205)) (node (lf 15101304989) (lf 8265006136212335362102) (lf 15101304989) (lf 15101304989))) (node (node (lf 900799099506311300) (lf 3260711) (lf 6789140486433576091660) (lf 900799099506311300)) (node (lf 91277957943850287122137102) (lf 900827139535339566) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430052551) (lf 7527082315773431414812) (lf 14430052551) (lf 14430052551)) (node (lf 16040927463) (lf 9298167931624653324364) (lf 16040927463) (lf 16040927463))) (node (node (lf 3288473609) (lf 3359063) (lf 8560262109091584475156) (lf 3288473609)) (node (lf 16308936883) (lf 1008916274136809539) (lf 16308936883) (lf 16308936883)) (node (lf 1958091) (lf 1135006070465789992) (lf 1958091) (lf 1958091)) (node (lf 13503521126143666995246) (lf 1130533258775068692) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 103914386137229) (lf 734172510832263184) (lf 1153022670817132582) (lf 103914386137229)) (node (lf 9076653868811560468630) (lf 7526974222785304559632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 8265105209906579554348) (lf 118211661586583) (lf 118211661586583)) (node (lf 138554908754100) (lf 1130537660042870852) (lf 138554908754100) (lf 138554908754100)))) (node (node (node (lf 1089541) (lf 141304359002337) (lf 8560081958509419560968) (lf 1089541)) (node (lf 1400875) (lf 107215269134376) (lf 9076861041537218084932) (lf 1400875)) (node (lf 12819292335) (lf 8855355968876922372112) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 9371954895824997842998) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 80999653353768227677749252) (lf 3244337) (lf 1153022669072302092) (lf 80999653353768227677749252)) (node (lf 8781505959783715618958) (lf 98961684193332) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12101532535098123517960) (lf 9298023790048298139676) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7047028777) (lf 1130481580922486792) (lf 7047028777) (lf 7047028777))) (node (node (lf 12013723795) (lf 3162467) (lf 9076626829067826954262) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 1080976073842098252) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1974497) (lf 1008916274136809512) (lf 1974497) (lf 1974497)) (node (lf 62129856913457) (lf 1130504672546062372) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 4362313745) (lf 864780748316999696) (lf 8560118009296671146032) (lf 4362313745)) (node (lf 3825639465) (lf 1008885487810969616) (lf 3825639465) (lf 3825639465)) (node (lf 5973401673) (lf 8265006131814288850990) (lf 5973401673) (lf 5973401673)) (node (lf 140204310421687) (lf 140754334449752) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 11074117765) (lf 3293443) (lf 8560172030501967134728) (lf 11074117765)) (node (lf 90673421238059478307602444) (lf 139646432772131) (lf 9076861052532334362712) (lf 90673421238059478307602444)) (node (lf 141300197728433) (lf 9372026932528314974224) (lf 141300197728433) (lf 141300197728433)) (node (lf 8929278100447367282850) (lf 1135012667535818816) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7526974222789667537028) (lf 3408193) (lf 1153018271159943182) (lf 7526974222789667537028)) (node (lf 35737416605713) (lf 1008906378532118582) (lf 35737416605713) (lf 35737416605713)) (node (lf 128106595131529) (lf 1080949679992766492) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 1130537656016338952) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 98966516703364) (lf 3375473) (lf 7969786163542802956324) (lf 98966516703364)) (node (lf 9002857885867424759972) (lf 139651063988308) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7718232147) (lf 1135030259721961512) (lf 7718232147) (lf 7718232147)) (node (lf 141303419347177) (lf 1130533259983028262) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 29140078370853) (lf 1008913528579162128) (lf 9076770958549554233392) (lf 29140078370853)) (node (lf 516147) (lf 6641611572038928285712) (lf 516147) (lf 516147)) (node (lf 15034163400) (lf 9372080992216517935150) (lf 15034163400) (lf 15034163400)) (node (lf 7852597337) (lf 140754334679156) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 9597689991) (lf 3162383) (lf 1153049057083326472) (lf 9597689991)) (node (lf 8707655931444491223180) (lf 1008900880973979692) (lf 1153055660998295662) (lf 8707655931444491223180)) (node (lf 1613893) (lf 7527046286976412385308) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 8265105225299742343240) (lf 16443613413) (lf 16443613413))) (node (node (lf 11745222795) (lf 3408201) (lf 8707655917696434176020) (lf 11745222795)) (node (lf 132503030849681) (lf 1080969474624847936) (lf 132503030849681) (lf 132503030849681)) (node (lf 12249124504285601153092) (lf 918828887084204072) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104396091565) (lf 1130538755796418572) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3825393673) (lf 3187075) (lf 9076861023945032040484) (lf 3825393673)) (node (lf 101717107957927) (lf 1144037463741677664) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 7527136367765052981292) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880275) (lf 1130512370469748792) (lf 16577880275) (lf 16577880275))) (node (node (lf 88858040197222780681601030) (lf 810737553593761820) (lf 8560181064089500958776) (lf 88858040197222780681601030)) (node (lf 1548349) (lf 7896017190651223769104) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 9298077846437966217268) (lf 2056403) (lf 2056403)) (node (lf 68727329366109) (lf 7969660047360073564168) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 1335429) (lf 14093884496544902529086) (lf 6789149491433807593480) (lf 1335429)) (node (lf 57727112241161) (lf 1134996726765027356) (lf 8560181070686570725444) (lf 57727112241161)) (node (lf 16980091037) (lf 9298023783451228373008) (lf 16980091037) (lf 16980091037)) (node (lf 1135030266232406172) (lf 8265042165009354391606) (lf 1135030266232406172) (lf 1135030266232406172))) (node (node (lf 109960827576452) (lf 3375405) (lf 6494001588452941152268) (lf 109960827576452)) (node (lf 97318524477583) (lf 1008901980485607470) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729259987013) (lf 9297969746852769595420) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 1080987063388209236) (lf 16577847527) (lf 16577847527))) (node (node (lf 97316511015049) (lf 3490135) (lf 1153040261795479572) (lf 97316511015049)) (node (lf 8929043885775664726162) (lf 1135017065582231619) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1958031) (lf 963870381587218472) (lf 1958031) (lf 1958031)) (node (lf 132507192058031) (lf 1130494776001740822) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 120958896808084) (lf 107212047712272) (lf 9002983976757023670310) (lf 120958896808084)) (node (lf 3825655861) (lf 8855139796094808195088) (lf 3825655861) (lf 3825655861)) (node (lf 972895731106496662) (lf 7084360467899201519662) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2023543) (lf 1130522267014070342) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630585349) (lf 141304358772929) (lf 9076590792574226530312) (lf 4630585349)) (node (lf 11611234443) (lf 112161125400616) (lf 8707836089169320017990) (lf 11611234443)) (node (lf 17114325167) (lf 1008885487811330064) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 8855337980866691924032) (lf 1876163) (lf 1876163))) (node (node (lf 95117487743115) (lf 3522869) (lf 8707836057283482812428) (lf 95117487743115)) (node (lf 35737416622125) (lf 1008905279020490804) (lf 35737416622125) (lf 35737416622125)) (node (lf 110514274869385) (lf 7896107269240841109532) (lf 110514274869385) (lf 110514274869385)) (node (lf 131957033582820) (lf 1130494775062216712) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 29139004465171) (lf 3178857) (lf 9076861016248450646038) (lf 29139004465171)) (node (lf 99517816152213) (lf 1144026466477916236) (lf 99517816152213) (lf 99517816152213)) (node (lf 16174915785) (lf 112155823800360) (lf 16174915785) (lf 16174915785)) (node (lf 1657386792662171696) (lf 1130531060825522212) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 794641) (lf 900827137522073616) (lf 9076626843361478115376) (lf 794641)) (node (lf 532537) (lf 6420241635954756255760) (lf 532537) (lf 532537)) (node (lf 6510288981) (lf 9298059828740921819182) (lf 6510288981) (lf 6510288981)) (node (lf 1144050111280365782) (lf 1130538761970434152) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 8560181037701221892104) (lf 13221798021)) (node (lf 95119232770189) (lf 783720897659125804) (lf 1153056759033544792) (lf 95119232770189)) (node (lf 1153027620231151800) (lf 864776894657396764) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 9298122889031309770816) (lf 7047258181) (lf 7047258181))) (node (node (lf 7527046286980976582788) (lf 3547567) (lf 1153051256509267982) (lf 7527046286980976582788)) (node (lf 62126769446953) (lf 900825483422752832) (lf 62126769446953) (lf 62126769446953)) (node (lf 128107668906121) (lf 9298122869240100470812) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129722662989) (lf 1130485979237498892) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 14429642899) (lf 3482023) (lf 9076590807967389319204) (lf 14429642899)) (node (lf 9002857885867424645268) (lf 1080981571400237142) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1089988771729391762) (lf 8264925065921484406828) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303419347121) (lf 140754334040102) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 88255274414894044026257412) (lf 1134996725959720976) (lf 1153049059767681072) (lf 88255274414894044026257412)) (node (lf 94905178124558540946620442) (lf 7527055287578597376016) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761883) (lf 7527136372163099492404) (lf 761883) (lf 761883)) (node (lf 1693418338862694456) (lf 6789032397843495747592) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 10134610055) (lf 3375389) (lf 9076897037348888281096) (lf 10134610055)) (node (lf 1433647) (lf 1080971124496269356) (lf 1433647) (lf 1433647)) (node (lf 97926090784102505085681668) (lf 8855211860285916020764) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547813) (lf 9298167929425630068808) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171591) (lf 3539273) (lf 7231952420594004721684) (lf 1171591)) (node (lf 132504104607889) (lf 1135014321366990912) (lf 132504104607889) (lf 132504104607889)) (node (lf 100344827939107644646129676) (lf 1144008871808172072) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127393965) (lf 1130522263255973902) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3825377289) (lf 3416479) (lf 7969786164642314584102) (lf 3825377289)) (node (lf 101717107859607) (lf 1144046255204073539) (lf 101717107859607) (lf 101717107859607)) (node (lf 103366625961301253300994070) (lf 8855301941074556616748) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007157) (lf 1130534360702631992) (lf 2007157) (lf 2007157))) (node (node (lf 88859811120685952352403462) (lf 864776894858919964) (lf 9002983986652628320312) (lf 88859811120685952352403462)) (node (lf 8389140541) (lf 9371756716550672252944) (lf 8389140541) (lf 8389140541)) (node (lf 6510321749) (lf 1135006070466052148) (lf 6510321749) (lf 6510321749)) (node (lf 14020088513050675216444) (lf 1153002877594271752) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1335431) (lf 141304358953199) (lf 8781397851398063046664) (lf 1335431)) (node (lf 31338833158153) (lf 1144000075715338268) (lf 1153030369411907652) (lf 31338833158153)) (node (lf 8523358271) (lf 7896107262643771342864) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 7896125297933001785398) (lf 1843297) (lf 1843297))) (node (node (lf 13624254603) (lf 3506477) (lf 6789194529629104635916) (lf 13624254603)) (node (lf 131403384971431) (lf 1135002774548742190) (lf 131403384971431) (lf 131403384971431)) (node (lf 57729259986953) (lf 8264961085922410414108) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 8855446079352376918102) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731940489) (lf 3440987) (lf 9076861015148939018260) (lf 9731940489)) (node (lf 64324987412517) (lf 112155823800355) (lf 64324987412517) (lf 64324987412517)) (node (lf 130855441318030) (lf 105558753935400) (lf 130855441318030) (lf 130855441318030)) (node (lf 17114718443) (lf 1130522263792844822) (lf 17114718443) (lf 17114718443))) (node (node (lf 12751913102) (lf 783715955024183312) (lf 9003056034351061729318) (lf 12751913102)) (node (lf 4362543159) (lf 783705503087001616) (lf 4362543159) (lf 4362543159)) (node (lf 1777753) (lf 7084369475098456277038) (lf 1777753) (lf 1777753)) (node (lf 8523800663) (lf 1130537660177088582) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 2483200005) (lf 141303419248833) (lf 7969822176946659196936) (lf 2483200005)) (node (lf 1417261) (lf 123151745089571) (lf 9076861042636729712710) (lf 1417261)) (node (lf 4362575921) (lf 8265105194513416765456) (lf 4362575921) (lf 4362575921)) (node (lf 1892547) (lf 7896125303430559924288) (lf 1892547) (lf 1892547))) (node (node (lf 95117487743109) (lf 3473719) (lf 9076861010750892507148) (lf 95117487743109)) (node (lf 26941189333009) (lf 1135014320561684532) (lf 26941189333009) (lf 26941189333009)) (node (lf 128107668906183) (lf 9371846795140289593372) (lf 128107668906183) (lf 128107668906183)) (node (lf 131957033566408) (lf 1130511267736879112) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 29139004465157) (lf 3359083) (lf 7969741127546529169444) (lf 29139004465157)) (node (lf 103916265447573) (lf 123151745450051) (lf 103916265447573) (lf 103916265447573)) (node (lf 16174915729) (lf 123151745450024) (lf 16174915729) (lf 16174915729)) (node (lf 141303419363565) (lf 1130538757407031332) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 319523) (lf 89619862028304) (lf 1153029268558086192) (lf 319523)) (node (lf 105565532897460) (lf 7379472327789397770256) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510288969) (lf 1008901980485746734) (lf 6510288969) (lf 6510288969)) (node (lf 1144050110474928310) (lf 1108015258624950299) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 2617319431) (lf 3178761) (lf 8707836055084459556872) (lf 2617319431)) (node (lf 97318390243469) (lf 864785690951942188) (lf 9076897090125446414440) (lf 97318390243469)) (node (lf 565315) (lf 963856087935942684) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 9371954901322555981888) (lf 7315693605) (lf 7315693605))) (node (node (lf 1215997189231337482) (lf 3293509) (lf 6493992585651732906004) (lf 1215997189231337482)) (node (lf 91882494582086001678942224) (lf 918841539252813888) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5167996939) (lf 9371954881531346681884) (lf 5167996939) (lf 5167996939)) (node (lf 68726792233005) (lf 1130504670935449612) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782145159) (lf 3277173) (lf 8707691955289546227748) (lf 118209782145159)) (node (lf 65424767508503) (lf 1080987066810892384) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 7527082324569524437036) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175145137) (lf 1130522265537675312) (lf 16175145137) (lf 16175145137))) (node (node (lf 810742502000967812) (lf 1143993478645571600) (lf 9076870037741356564528) (lf 810742502000967812)) (node (lf 2056381) (lf 8855220860888101011472) (lf 2056381) (lf 2056381)) (node (lf 680011) (lf 9298023803242437673012) (lf 680011) (lf 680011)) (node (lf 1024123) (lf 6789041405042750504968) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13356032135) (lf 3178789) (lf 6493920523659648335884) (lf 13356032135)) (node (lf 25841409253391) (lf 1144008874291871788) (lf 25841409253391) (lf 25841409253391)) (node (lf 1026932878649893058) (lf 7379481341585722294300) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7986815079) (lf 963882476215369804) (lf 7986815079) (lf 7986815079))) (node (node (lf 1140973581) (lf 3457357) (lf 1153022669609173012) (lf 1140973581)) (node (lf 8855301943827497320592) (lf 1144021520621748288) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 13758980237) (lf 963865983540641832) (lf 13758980237) (lf 13758980237)) (node (lf 9298240007368015970476) (lf 140754333843470) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 729145) (lf 3539325) (lf 9076590809066900946982) (lf 729145)) (node (lf 135801968418967) (lf 1144052856904466556) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038389123694614) (lf 9298059827641410191404) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389566517) (lf 140754334187576) (lf 8389566517) (lf 8389566517))) (node (node (lf 1035923583015338118) (lf 918823944650850332) (lf 9003056044246666379320) (lf 1035923583015338118)) (node (lf 4094009373) (lf 819734302656217104) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 9298167918430513791028) (lf 6241820749) (lf 6241820749)) (node (lf 141304224719069) (lf 8559964864919107715080) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1597579) (lf 1153061709118619838) (lf 6789194527430081380360) (lf 1597579)) (node (lf 57728186064937) (lf 107214061027368) (lf 9076770969544670511172) (lf 57728186064937)) (node (lf 12953575607) (lf 9371846788543219826704) (lf 12953575607) (lf 12953575607)) (node (lf 17248821469) (lf 1008906378532257846) (lf 17248821469) (lf 17248821469))) (node (node (lf 24740957921293) (lf 3440943) (lf 9076590794773249785868) (lf 24740957921293)) (node (lf 7010555477762724118670) (lf 864790088998453300) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 57730333745161) (lf 864776895999770652) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584161893) (lf 9372026976508780085344) (lf 7584161893) (lf 7584161893))) (node (node (lf 82814444134824463330082835) (lf 3440993) (lf 1153056754470141972) (lf 82814444134824463330082835)) (node (lf 64324987297813) (lf 1008918473160097859) (lf 64324987297813) (lf 64324987297813)) (node (lf 1679505) (lf 1144019866924613672) (lf 1679505) (lf 1679505)) (node (lf 9372026984762366017710) (lf 1130537656955863062) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12751913102) (lf 810727102260609040) (lf 1153052357631524902) (lf 12751913102)) (node (lf 35737953542185) (lf 900799095143464976) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973401685) (lf 7379562416274619760686) (lf 5973401685) (lf 5973401685)) (node (lf 69826975260759) (lf 1130533263338471512) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 10000343173) (lf 9482770506746634698944) (lf 9076626821371245559816) (lf 10000343173)) (node (lf 59926403915789) (lf 131954482479144) (lf 9003056061838852423768) (lf 59926403915789)) (node (lf 141300197744825) (lf 8855446040869469945872) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925283) (lf 9371864829330008408128) (lf 1925283) (lf 1925283))) (node (node (lf 95118293049477) (lf 3391803) (lf 6789140487533087719438) (lf 95118293049477)) (node (lf 62125695688721) (lf 900819985864613942) (lf 62125695688721) (lf 62125695688721)) (node (lf 15638012101) (lf 8855355975473992138780) (lf 15638012101) (lf 15638012101)) (node (lf 15906726091) (lf 1130522262853320712) (lf 15906726091) (lf 15906726091))) (node (node (lf 810733704834072708) (lf 3309933) (lf 1153012775078117412) (lf 810733704834072708)) (node (lf 103915996881045) (lf 138549404860500) (lf 103915996881045) (lf 103915996881045)) (node (lf 16175079569) (lf 1008923970718318632) (lf 16175079569) (lf 16175079569)) (node (lf 132507192074417) (lf 1130511269750145062) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1368227) (lf 963849490866397200) (lf 8560262124484747264048) (lf 1368227)) (node (lf 516157) (lf 8264916043329066860560) (lf 516157) (lf 516157)) (node (lf 123159866687688) (lf 8855401021365870575662) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986913337) (lf 1130537662861443182) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 4764852231) (lf 3326217) (lf 1153040260990173192) (lf 4764852231)) (node (lf 103915460010125) (lf 918828887084392492) (lf 1153052362329145452) (lf 103915460010125)) (node (lf 1614019) (lf 6641602571436743295004) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 963880277192114248) (lf 15906709733) (lf 15906709733))) (node (node (lf 9731956871) (lf 3227975) (lf 6789149498030877360148) (lf 9731956871)) (node (lf 97318524526737) (lf 963877535526600768) (lf 97318524526737) (lf 97318524526737)) (node (lf 15772246155) (lf 783720896249823272) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639757) (lf 1130531059214909452) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5972877333) (lf 3424633) (lf 8707836070477622345764) (lf 5972877333)) (node (lf 93696104730989123407855654) (lf 1135030259721961539) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974708232082422267924) (lf 9297969755648862617644) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986896979) (lf 1130537658700693552) (lf 7986896979) (lf 7986896979))) (node (node (lf 8412526040113556504708) (lf 774704902311346204) (lf 1153056756349190192) (lf 8412526040113556504708)) (node (lf 1466539) (lf 7084360451406527102992) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 9298059832039456702516) (lf 1810643) (lf 1810643)) (node (lf 2089211) (lf 6124985639985762959368) (lf 2089211) (lf 2089211)))) (node (node (node (lf 40134926016521) (lf 3326245) (lf 8707529812508821061644) (lf 40134926016521)) (node (lf 91276186993368266130636814) (lf 864786796906020910) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1026932878448541828) (lf 8855220867485170778140) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927719) (lf 8265105227498765598796) (lf 7449927719) (lf 7449927719))) (node (node (lf 3288473615) (lf 3391829) (lf 7969885233938512265236) (lf 3288473615)) (node (lf 3691421747) (lf 109964249694280) (lf 3691421747) (lf 3691421747)) (node (lf 15906480269) (lf 864790088797028392) (lf 15906480269) (lf 15906480269)) (node (lf 62129856929839) (lf 1130504671472320532) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 221203) (lf 3441023) (lf 8560118003799113007142) (lf 221203)) (node (lf 9076653869361651925158) (lf 6641530507245635469328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 9371864818334892130348) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664576181) (lf 1130522266879852612) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31338833174565) (lf 85767544659996) (lf 9076861034940148318264) (lf 31338833174565)) (node (lf 12953559213) (lf 9297978747454954586128) (lf 12953559213) (lf 12953559213)) (node (lf 6241755165) (lf 7379562420672666271798) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345131196) (lf 6493992579054663139336) (lf 9445872513900345131196) (lf 9445872513900345131196)))))))
set_option maxRecDepth 524288 in
private def p39946 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e0a9edc4570cb21544239536188c212bc9b053d98ec219b432353d78aa611ca9b1c66d26c54f5622f928aa7a71a042b5848490bb246442e53d180d2022a1c2c69500da12221c1c38307b20e129e7c03d02124e7a9e6c6610d654f2e0ac800d01c6021a9e4c1b704e207ac069c0d3110a4f1e4ac8868a78b1604244434f899e02321a5c34f07a60d2a974c07725d14bde21792f6a78712fc33186ac9aab4f0c6eb83f91aa94f0e1f783e907d6357a9e0c5e30856207a9dfc1bd008e075a3c6c121027d1e1e3c6862d0f0d1bee00d80b325211bde37d862b0ded4ef63eb85fd0146173436b93bb848a4ee64b98895929e22529dbc7770ef2391a44cc8cf11314ed6114828492db19c40ef489d850a25b44b7889ca767024c06253b18ec21e129d7c7610cda1e129d6c3d103394eae0748024a7530534093834d076d4e9e213837ca74b18a49d1c62b0e3d4a0e14287d9250524d64618934908b211449741cb836a00cc11f81caa74304840a2539f812603223dbc7df0fba20f23d9c7b30c6a1eda9cec1a1035e334a956d2ad0bd507ee34b81faa7370d849ccc97f116b258445a53978d1e205c3d8539588be19b423f52f9885a4be29c9c7b10f5e0dec2c7539186e6163a9c7c4210e3d4cce0d79332a71b024c063538b8a2617aa9c4c1c1045e00929b8c05926e14e1e1aa81eca70b108422548db80b200b49b84845908a236c241524b802e191a40cc68509071164241447788be11da149c29310321c7a903d2070f921f1c8f85207a40e1f34925495788b201942424945928a255a9c1c30307c94e063df87bd23d54dfe0268140a6fb06fc3498646a6f74a2442b5379a6f22fb43ba8be4a6f31ddc3bc8c32a6ef25a442c48a792b2229a9bac6a903d64dce944892e9147259c451537188b2120c9b7c08311b6259c42b497992f225ec47e501b8412088480d536d845a0a7a9b5cf7106323c2a9b4c7751a054d9e2ac936592e224064b08900a6c7117c2629361808611f29afc6470fc21d9c2f5535d8d0e1aba9adc39d075e37fa0e7c1b525ba073a9acc41508754d5e4b8895f8f9e2136426895ea6ab0fbc3f653538be61faa238c45708e14d4643b934f92ce236a9a4d349269b06bc9a5c1a118f94d265ea81a516f94d1e1aa8d0aa68b06d40e547ed8fae1fb29a1c069010d1fae3eb87eaa6831f5c1fa87ec8ec71f843b1533f8cce1e0a99ec24d07c91d8e3b185eaa67704840a040cf88622082065c0cb0016033a99cc7df0f5a207a401c7d90f2e20322e6c3f90dae1fc2278c7df084a20bc40f868f0806181440186bd028d13ae27585cd09e149e62fe86d124f14cde3ef882f266b10944105333834206b465144db8c12200a22ac4db0fc61c5c41083db0d8d051e3ee880110061d8433386468287050c006814688a706f4020866f06760772047c45507a2114a046c08f00120232998c06901194cbe0268478a65b49cc48d52bf85ba4afa436c96110d94cae2178822a653198c23b53278cca1ac2992c65103954c8e0df932290971184425532386de07e2990c42b103912ce3ab84b30d694c7e2bf8488a63b06fc34681f6a637198435753198ec20dcc3da531786160f9298ac30306fd4c4e0268144a62304840ac48238fbe208a987c45f08fe146423e494192ce2502986c5050b0e17aa985cef30bd5235e338804f08f521fe48c88d690f325a443c484b8b0212c4244428d909621fa144c28d05120f92984c0a1014631ba983c50d0a160a92982c7df03f61a4c34b8822a6071a5c0fc5301837e07ea97fc60710e54bf607882a4a5f718ec3c252f981e2067297bc7df0e3a208297ac1bf0d3207ea979c40108a121964ac8864a5e3100c22852ef8c0a181c66048af8ec21e0a429c853115d4bb63ee8802a5d725a446952e98d3207e249ec93d12b22352483c97b120d22464b78890a5cf241c4bd896a921f249448752e5909a242a971c90f124a22e2970c60b25bf10040c852dd91ae246443e52db8c12140a96cc3ff253149ae305926aa5ab183496a481d8fbe207296bc8d312d224c296ac40f03214b4e3bb83f50fdd4b4635e86f2929b253439752cf915a25844b852cd909a22d41b052cb845a0a82964c6890d591ade31487b08d6b1ad431486b6a58f21444ba52c58d1e1ec2961c731129b25e44bd8946909f213c4a652a187ee4a82960d27312d54afe1ff844aa5670fcc95952bd87be0aa295dc0c103214ae60e081c307c94a6611682689aeb4a6460d82c71ae94ade3ee840d0dde201295ac6a50e614a363eb928c90ab21544588360a5671f5c30087770fdd4a3e209928ea5634a5421d52af87de0fac6bb52ad8252066a455c96f11554aae23184650bd54aa62ce85450ab94a9e2a28570a54b49dc39952a38da60912950c6010da61fc294fc30325354a761f783ed19694a6e116840507c94a6616482d3176d4a5e3eb83a30eee10ec3f69295a4ea231a2a1c5430bd54a4e0d181ad17094a460c8818d080e0512947c2ff06c14a3630087eea51719b423e528992ce2202943c985250b10ec466c8531199249e42289270c4d4a0e93f8812a5030a1493fc9811143253c450527d850a251c44dc97b113549ee0908024a4f31cbc3f89277929249d64b7896ca4e725ec4bc527187fa112a937c40504c949b64bc897b118949ae061887388160642428c85110e5) (ReplayFast.packedGroup 6 0x7aaa40d3e327f5017e02f9480a8a3514440c54878cd211eaa42c42706fd520e0568024a9032064342827128a151ee41b808ea8cb04849ec54598c0e0632a28c8e3111607aaa1dd43b2292081489c543b841a087c89953f38d2607da9f8c43103394f660ac93d7885206729e9c65f0d594f2e34c8488a78b1a2c24453a982424ea29ded2ab28c94e4e34b9392a70301cca40537580ba4f22992c06f279549e63eb9278a60b19ec9ba52d38c96514295dc67d27e14a8e1fc93bca54306fc982528f87f24a8a4bdc45f290525be033947a92d3014ca2c49618e4a4f124a7c05727e524ee22f93d8927311649e9493780ca50ea496c7bb27010a4e3a18292925706d499245cd8fae1732278c4f1266d200e30a8802924b182c95d47f38fae1fca0e4c1b5039107360da81cc830b05f40c2446f88ae11ba23ac45708e9248e1c5928e83df06dc0f741e7836e079a242c459090907ae0db81ea83d306dc0f4480f8fb2203a40ac7d9102920463ec8810901b1f6440649198fae4a8248ac7d725a51fbe3eb87ee8fe31f5c3f848138fb2204a467c49927ad22ee46788ba90eb233c43a48f9924a248a476c92511f1230e49288ec9093230c424485f9186217a003c919000d238648c88e09227253c48948f7929e23da475c94f11d522364a7888c91d3258447448ad92c222b2460c96f118121ae4b7886a908f25bc423411f92de047a479c96f11e51aee4bd86ba8bbb25ec2ee48b192f622c2431c96910c51aee49b86ba922724ec35d48c192721aea313c92d0c4d22fe49586268bbb244c2ee486b922a17721e7c8c1079d211e45f83ce823f21ac08f4007908e001a424c849000d506602f9418a7f701949fd5415892a50524b6c1bd12d9072e32b81ca9033019440c44db8fba136a997c45f265d4afe21092bea66b1f7c99a532988be4ca2991c0732645212e03a884aa64f1a3499352ef8c064bba3b6c7e10ed908d60e0823490371f7c40d481f8fbe207a410c7df104107de0df81f683eb06fc0fa41df837a077a0eec1bd03b907660de81d883b706f40ed41f3837e07ca23cc45f08f111fe22f847e8d8f1f8c36348018fba20023ffc7dd0ffd1ff63ee87fc89131184244430f83860c3a2a7c4650a9d075e0de81d6900b1f74402528d87f64a3223dc45f08f54c0e039930292b31a544ac53f980e64fe2a0bc1c1282d508e0389422a67310ac99c40cf8fbe033a97ac07725e9235e22f88d6a56f182495b548389f611eaa40c1bf02aa07caa3fc0250c6e07daa3ec10f266109b603581bf051e07da133c26707aa09b29b0c66d26c151ee0878084a8f3043c04653d780724f5a9bac20926e90e1625c84610afe0e12a0ec669283951de17c929b05f54a7e213929ea8eb0c440a2547380d65012445c8c3111551c622483bca8a3087ca28542d841a50b2a37c5df0b19518e3479462a6eb06dc139872726e94dce9b986a8a8db010c26293d0908b19e44225303837e0dec981546b8bca1652a34c1bf06e21a5c0fa41f9837e07e40fb836705111bee30586faa80b06fca0254678b02170a47fc96f11fd4f5e22b864f27ad517622c945ca8cb1d8c2f581290a9d11ce22b847283db06dc0f6542d836e19eca1654178d82505a9f8c1b7283209f49f85463902e1ebaa30c0f5010507ee03981bf06f607eaa2fc6790905000e0018082a8b706fca2d40eb81d60092a2ec56709094f7e0db93dea5d306fc1b892e8922f15b4485c5dd1216258448b545b86de4ba2a2cc67b27e5515e32786750e4e1aa2a2ac06f0339501634b9404926b217c49a86a8a8a71c7499554518e521aa2a27c88b0c4e230c49644b780ea12da4acc46100ea162c2444869910a256443480d8a89b13642f549678086022a433c96710cd4f1611e865509ca4f12a25c88105ad0b660db82d8a89300fc04553f58cc64fd223ec45f009211f2a23c0db004922f64bd88bd079d5116245808aa88710944168450a88310141a653f3836e081c9f9543f8ec21eba06ac0d5283150f62118196a8770d4c9fd5439807e021a9f7c06527de4feaa1bc1bf25d150d601f8084a7df4fbc445543387fe098aa18c42303394f1e22f847c91bf00f404540d581aa4f1c46f540d8d121aba469c4010315228e469896900ca503216cc1eb05b222064518880a7ff131c9ff542f86e60562a16c35303d950ae2f2858ca83b117c024941ca8530a2c1f25427867a0ef2a12c26f0e0d0cde1de83bb08520cae19b832b07c94e1e0db9386a78b1ae436c44b78d16118425b93c4a8470a3c98e54218a2615f2a0fc36907c94f8e9f188e0a83b140423d45858b0a17aaa0dc58302b14c7e2308689096e4c7aa0cc67d0905505e145824d013208d2a0ac05927d9504e3b283e4925325a44948626a8231a2c25693fea81f0cf43c4540d91ba2062a05c65f0d5d50260db8057270f1a0c9c354078d7a1bd2a02c37103f1500e22b802f08e54fd622f93f4a8031d1c35753dda7ba1bc29ffc6630d654dde9bb88d2a7fb00bc9ed53f5809a4fd29fdc1b70d0a07b29fcc68d26454fde0df81f8a7eb130c23e53f384e207aa9f8c8e127c607aa9f7c8c311c620629f6c4590d02159424253eb85224c729f4c43103354a2e00480192515096e12d824b07c94f9e97588dca7cb0cf40a253e3923222229f0c63b0e3d15f62be85eaa7bf09cc0f553dd8c76)) (q (ReplayFast.packedGroup 6 0x54c4929820f0446088424b919b23fe474ca949236aa6312cc8b38665091600c4835953123a6081c8cd868d0d6554c6245952f8eae1ad2259c03120d6086c100821324a6466c8e9868d2a5e12cc91b552f806241ac24892270eae4f0a0fcc03120d607e4929836d2a5b459c1008217233647fc9fc952b82c244ba1b6c03120d63eec33281dd03b61014a95912f2a5a466c105820723fe474c124836caa5b01cca87436daa5644bc7dd832907ca10f41b683baaa5700c4835816702ba47fc19c911683f300c4835807b00523eec10782230442086c8cd91ff23a6459c0fc801500ee01cc0389237225e43340ae80912832445c46e833910c6075c09f82370302029a0fcd52703f218a40ee81db0652092414483e506d607caa94c0770d3207e4a93c255066a075aa92c69903ed548e0ee81db066a548612483e4aa3f00c4835848b092225eaa8cc03120d654648b382012336084c8e9821b24a6085c8ff93f928460662a8dc03102c241aaa8cc03120d6547c8ff95192336083c103951aaa3f00c4835821d0446546e8e9925304ae5362a8ccfbb04be54648e9425f84be095c0ed93bf0c5218ac19481f90512004c0fa823506d60f92a8cc03120d60884929866527f2077489783392a2f057488b425f866a097aa89c03d2a2500c693280310c42132c2e3551588e24b5c354550980ba5422a89c109010d00ce019823926890186030835303d9542604880f9279121ee33781dc806321ec25a887b00da00c48b394db8082022a43dc03122ce010443d924702ca4f4489754d98cca076a43dd2370062459c02094db248e122ca898111022e133486690b724a6024443d81db0cde536243dc679244e42dc01a803122ce0104a6d80f3248e08dc43d81dd0cde49849ed88d111aa4d3c432945d014e44bc0c081830f1a445a43dc03122ce491c43d83392a11544e26392530062459c92387c724c21f3422991fe8063536c088803092cf21e449886a8806300c4260810f225e01a44b354efa8b647fa018c031225e05949234031a44e536c0188117216d21ee0bb91fe806300c48e995172a2600ec32e94db01e6491c11c934510ee21ec43e886710ca21fca77951d222e4cec0c08111014e024486654efa9b603cc923803123a61234a779237219a142c92e827501ad544e923803f2a1305b488b54dba48e00c48e994db2a2648dca8c951b22ce54240138043007e00f49139117216e12342a982392a2954762a98472a95b52b443b551b80825422a8cc03123a6545c8b3804129f5545e10a81fd0422494c8cd93f923fd544e923803123a654240138043008200fc01e922722ce445c85b85530472023401891d3091612eca8a821524a55426a7d94da84bf097c0eb54dba9b654224bdd2270cc625eaa84c10f225d536ea6d90b7007a538aa6dd2472a124334a6d9512aa2b19749a292dd08e5544e033809d0062474c04480430082489c8b38267047253bca88c105176d536ea6d84b5246d536e923912f2a2212042b38593174a1334929803123a6087c10a94daaa2300c408291d2aa1f1a34332950da7ee07dc0ee929f03b5542e33881dcaa1303440cc550787fe112ca82c3db04d152f6a5e912eaa071334a80c7570d6100c6018911729ee05b492354ff808611e2a7ec25703b553ee0348084a9f3112493254f789960a32a7ac1cd22cd53c602081d6851b046c0464031807e00c4897806902360212018c031021f05240cc403180ce043c146810f00ce0214a78919b28f2122c0188027008200fc8b391170cba080c92984cf0976491c91b8553114611caa78d4f123fe019c14781f306de0dac0cd54f1806253c48b38067021e53ce0208084a9e308640ff92532846466aa77c48d29c900c601894ed821e53ae265808c8063043c033924729da445c01892532846466ca7592270072154c4b7804122ce1974046848b097611cc4519236a9d7010c26380888063491c087806729d647fc018828da44e09b602184c1011100c6a76911729c242dc018826d021e12642a9864f119e25bca4788d900821c84146926522ce4d14224823705f553b6087806728690e0e1c4838306a6343a136c6730cf609b48cd54eb8f9a491aa74c7c924c1539e27d8478a9cb143491b54e380ce0212a70c06729bf0424a6ec03d010951d601d94750399536e8b391ff08a653663e39260a9af19ec10781eaa9ab22cc1b054d3908620e421f8822a9a31a14032827328a10a7614e86932601511e0909446a7e70a749f954cf8852066aa66c14d0049532e2148380a8bb018ca2e54c987ca094c36094bea98f107c22643cf912a0f3aa62c3030689036634b81f681af036400280d6a98718cc37854c18d8652fe04a8234a97b016c06c54bb8f9a450249bc205126d52e62118450a96f1f1c8a654b58d0e197c39a86aea9671cfc9ae54b188560f923a1c4490e860be2a57c36902b150b6030942ca95b4d3c40c54ab8cb211caa54c27103d5529e021866308f552961818346a9471a2435954a1832e10a421681f2a93f10040c7549d860a04aaa4dc03d011152660358088a92f1a24a1f543ba876455489a820922814f9e9f38484a913010c0369488a92b1d5435a53c580da4f12a49c429033d524679585eaa91f522c327803912624bac239548d80ba09c433d81eaa917193c3545489891218a49e3486990d2) (q (ReplayFast.packedGroup 6 0x215c8ff934f28b654aa46dc8db12f6539a46dc03120d6014c02c9532897b546c897803120d653bc018906b01aa0b5c85b80d31266217425e485b8ca219d43938967006512ce018906b24ba035402b80d305ae42dc25990cd01ae494c12a91670ca2044c01486750d521c8493294e710b2215c43c92891256073411b885a897b00a4a72434181ae494ca8d912f01a60b5c85b925d01aa00c4835828910ae4d3ca0c92370f9a1a644259246851300a4029946084ab546c89780d3006241ac16b90b70052497406b92531f76547c42c92eb11b61c9c8e984bd244e193c2399543233601cc1a0804b222e155c930866f2a6a07643c482550c6a1d9414481f6aa6b012c88b803120d60cec1bcc16f23fd0d06a9a92610cde54d493080d724a6497446d872723a6550c8cd951b225e01cc7dd81dd06820cc414481f303b60de4a905543a4ba547c06982d7216e0354018906b00ae12cc4bd90ccaa6b035c92984bd244e193c069803120d60b5c85b80292a3e216497584732a3644bc2ab87c9222e47fc9efc1210672051225ed3df248e19c425e48dba7be491ca8f885d1266236a9efd3df2a3d54aea0c9236aa3f546c897803120d6539ca77c05700b2466c91b8699006241ac4259544a9cf034c018906b05ae42dc01480d529cb040404153dfa9ca4f7c91354e590b24bac069803120d60b5c85b802901ae494c327951d27b6445c930947180960d0c43d53df81ae494c338804f0f9a1f1c8ff92610676077246dc0d324ba035c929867501aa1aa4a458649244e12f625e88da92f7215c9a780d324ba035c92986750a1a120c91b4935926a020a069c0d32a7925b633888db809e4f1a069c2d7216e035c929803120d6125c91b849f248e54d492e884b0d3214348cd90cd00ae09f404880d329d1229e28288678af217aa16bc0d724a600c483582d709161274913804929cd216e92e80d724a619d406a803120d6535c0f6826f07220bdc22491fe85af035c92982d722ce19444bd925d0cea0354433885b10b2217443c8933039a1aa418887270752474c932947123fd219e4339237006241ac02a8057225e466c0b994ee90b725ec06a803120d6020c433954285af236c16b90cd10ce539216bc04712f60b5c9ef91d285af00c4835805324ba035c929867501aa1c9c13a80fd0106216c42e88a712660b5ca4586a9046e489c326896d068649829efc03120d6014c4bd80d527be543e07d8082a7bf00c48358053008e035c929925d10ae4a249ef919b29d309f4a6b497b90ce48dc018906b005a00bc8b392270ce225eaa5ec24f07c925ee254847c90cf219c02288da90cf00c4835925d01ae494c33a80d512f6433443380fb26e14f7e06b92531f76095c0ed825f0cde53a48ff497ba4ba00c4835805901ae494c33a8483012600c4835805901aa238c42f88670106041c0b9816102d206b40d7817523a647fc8979117248e01bc09092650c4211245708ae50049219e018906b005a00bc8b392270ce213ec23f40d7806241acaa391d3020e035a25fc663097e11f206bc03120d6219c91b80d7092a1244923922727ea236e88b803102d241aa06bd25d10ce48dcaa391d301aa035ca68919a81af25ec913925d10ce48dc33e803120d6035c06a8fbb00e24f7c46d9166a7bf013ca8753c9809a4f524bdd25d10ce48dc33e803120d60354017937090cf143406b44ad895a4f1a430c5110bd512de33f93de81af551c8e9925d006241ac866827501fa035c8ff84b72512219caa8919b27f252f225bc0d723fe5554018906b2a8e474c07e805301aa497442b8861010625ec85b8091096e445ca94815d246e44bc33e93f92792466a25bc97b216e122c018906b2a3e489c248849b096e48daa8fd5550cc60134aa9847b22ce138411c80aa92f7122ca8f92372a52445c022897b2a3e48dc018906b093612de92384b72a555556018906b004e00b40159167222e554e33295198672077206bc03120d6035c017802b244e445c9fa9518aaa319fc4a7465b8636196aaa7c6610d59035eaa391d324ba035413a803120d603f4029954f10ae219c06b554f806241ac041817902ce05bc923912f222e12dc9fa92370922489aaa6c65d08e112ce33f802901ea12ca32dc65b0399552e1818380aa6754cc91b55498242066aaa3c757006241aca9b954582ea491aaa1d543246d547e018906b2a3e12440249226aa8700c4835850d01f64332261c66309861acaaa0c3531a1554c68ff952d806205cc835537b8cc6489a259c27d010607e69bd81ea81ab4974018906b03f212cc929953101aa42dc023952caa7f47fc9fc953daa3644baa9dc1190eae0beaa9cc6650d6503562599253006241ac06a91d3040e0874109919b23fe459c9fc804b2a2f545c89740d58966494c004803120d603548cd820122ce012c0b49116aa6f132435a55358062040483555338a1a4332a94c03120d605740b8912f096e491a06ac03120d6508c98e90cd04de014c04880f501aa48dc018906b2a5600c483593f9096e47fca8cc179248d12ce004803120d6083c11182210436466c8ff91d322ce013c0258047244e445c85b849d096648dc02c9519225e0dbc0f9826f051e433404880f501a95466018815d20d512ce018906b044647fc107919b28b6057489741f9a4ba00c48358fbb2a3242dc0fc84b322ce) (ReplayFast.packedGroup 6 0x188aaacc2ff2a6b0fd4a9a54ef8c0a53baaabc69303e95556303818eaaa724a446e55438816550aaa8c7150541551e100917090eb21d448254ef906253baaa2c7971021550e303906aaa7f25ac48a553d8cd60772a9ac325115a54ce4b887eeaa631a941688732aa5b4a943f5552b884a0ffc41484512a534b54306825d25d949961ff82dd24c9549e05c92d4aa471de43e7551f83c60d7aa8dc0b9031539963bc8e64aa2f01c4012550f8e02521a4b4c62d12d153e63ba87771bb553d645088b6a9df1b9c97654e792ea23e430c54e5a46e1dd44be927526a552ce1ce8799246e1dd42da937aa95717e448a5487929a204aa3ac7751829518647984eca7eb4ee412151ff885a47fa967d2cf06494fce4be927512294fae212882f08a14f562fc87750fdd4f163ba928ca7871b5c66c537b8f9e4dc6426897ea4f70b8c932c42108a14986096925d8c0e527a929c7a11021491e0a58360a46f106c3cc8810a44f0fc42fb80a5027206128ffc0e10339474e07082a4a3371a340fa5167909a25c2897c90f1305445e4768974a19b19bc0ec50b792e221343e950a38eea4912835c0b903213eee1318fb984621bc27dbc04d290d25a631d86f091b7107c1d992708f1b012c0eb4765a14642bc3e590b48e7f19940ec46258c0e4b7a25ec1d903ae18a400481f68967181c0c844a98cba00ca1bcc66506db01040ed42d789764f1214ec06f24f509ee34281ea84ef048c187425f86820f92069c071053900c6069850f0061079e39e86b081ab155ca5540a980e24fca018c03120d603548cd8379015208041b6804b22cd02a6a98825f006241ac86680530152489c01784bd0106215c94480d52336079ca5481ed23a60d4413b92530c9e09eca7c83b684f754c412f803120d6433402980a9244e00bc25e808310b221e41bc8311067253d213bc0d5233600c483590cd00a6097c0549227005e12f404188572512079c0f683512a62216443c83790536459c1dc865d062207320f3d53104be00c483590cd00a602a4913802f097a020c42c887906f203548cd86250cf6494c14d9167039a0c441dc803120d602a4913802f04be433402984bd0106216443c80d5233619ec929867310ae4a24069835103ce09bc13891d30e7e12cc357425f81a600c483580a9244e124412f40a986f203548cd803120d643340298fb71f72013405490b706da0b5c92393f524a612a48b3802d04ee1d94041848b09f64cba13bc651005a19ec029885910ae21e4944892b039a25a4a6b81ed05fe0fc413b827b095b22f44478244895302a485b84fb06d50db61bc80d5233600c483582010416083c8b391ff2aa6494a16bc03102ea41aa054c36d24a60de402684a927aa498432680d5233600c4835820f219a03d4048802900a6034c9e384790ce213848b380a910b20b5c04140a9806241ac014886310f202a40e681810622050a254c0d5233600c4835836d24a619ec866820f091603d401484a90f190db6866803120d603d40148379009a03548cd93f5248e12b491b8685092a4dc4100836d22cd12b61bc8663009a12b23c6d371246d1d0e22083e486f30de488b44bd8eca43321bcc03120d6433407d837924a603548cd867b006241ac107874311b612f21bcc03120d600ac06a919b219a014c069868706f2459c1009529246e1a143c691d301fa52a4444885d01061244913894f8e7a4f0a3c6c03120d605c492380d30e7e54da1bcc0d30cca0de4a5991d28ecb00c407d906a86f319940698687006241ac01580d523364334029820701fa54a491b8685129e1acc444848b10ba020a14dc04b2aa5035606a92532a5a54fa14bc00903b90a263b2830e81ab00c483580d30d26035488b828926460de2144c03120d6545c06ac743006241ac06a91d30442433407e80d30d26014c7dd953d00e604840fb93f705360a5c1ba83e50f1a459c01686510512020c42c887928ea0734913831126251e36025833f03ae102c3c64743806241ac24b84bd8e8648da144c03120d60884022804d216e489c25e849d10fa2174144497b809211e246dc02b26e11d0e28580d2897b1944019436b8ce2013c23f43678cf2125c01686511269095611a83e481ab034c349803120d63eec14880d503ee07d4009800904aa1cfc9298223043647fc8b3836b06ce549c1f2824906831b0c11a425581a60a4434981f5006241ac12a862b0e3e10ac40f834124a619948b3821723fe1d0c29286b48683034c148869303ee00240fa803120d63eec111821b23fe459c1b384492a4e5484179425581a60a4434981f7001207d4018906b1f7609549298223043647fc8b3836b06ce548a12ad35d01a5035606982910d26433406a925327d61cfc03b81f5246e0d0412a885910f24d74259c0d30e7e00c483586490c561994330871f22ce4984215802d268a073418d881f046e47fc22482f2868300c4835848b09224dec35840d581a64334018906b01aa095416bc49704bf142c91b4255806241ac0298289216e09548b3802d2a1d095606982910d2600c48358fbb008e07dc12f807323fe059c89740d5806241ac866805301a9035e31d862b0f110356018906b10ae4d3c06982910d2607dc03b9237092e517a069c03120d6497406a80d724a60b5c85b80d32a3644bc12a916710b6474c25e84b32336236c86682890682)))) (q (q (ReplayFast.packedGroup 6 0x592e203818e8e1f101417081d3045a0992385c70b0e1e191aae1c41d2b850d962478364a7c71a149f156458cf659129b7c49526dd565e2f79596a9cb184ca7246fb80161bea9e3c66d278d55b620e956cac77108cb4252a78c224a9aafdc2bb2c7554a602c964aaa3b0fd4afd4323874e0c8aa74c40d2a51216e10a885a86cf086c1b354af80ae53a2a54c0392a39244e09394ae8fb70174a5446bb8fb61aea460c7db122505fe3ed88c0823f05fc08f52538836494ab36c06d2cdd553601d954cacb31a3cb2c427b80ca09eab0ec66f2c39574620195d0a7fb126c9fe40d580720352ac9c3f92b2541ae205906aaab71814aad548d8412523249cc06312714a5e1f79296abef1ae43835207a40e1eec3e187c123dd0cce1999670ab9719b4b3654a78806572a9e5c60d2bed131e26394a68dd701dc9e546df8fba103c40286eb0dbe17ac2a48646ad230644b0a80c8a4a7185492953c788ee182c9e3568f885a03c40cf568d905a4cd2b45cedd0bd5524e0aa9492ad1349cc409880f0baa0d6445e5687857a4d62b42c2e908a15a0e41992f0ad03038c0ce52a78b324a9aa43c4170e020af4a43567f8862207ab3ec711019d545e15082a50126545ab3dc3ef27a959e63058190acef1bbc26d5675885e1c4c40e56738862067a1b2c679005e193c2da85a927ce11ca1b1c365078e0d8ab38c1230511535e02b94d6acdf12d446f566d809a11fab35c06926214f8ea2e93e300c14f7633393dcacd31fd4b33c62110714dce9b981eaaccb193c24c9304a5bb197496e40bd817a1bc2a28c06528a14b7601d92dca577019495d5663807619749a2524b8032492a96ec47125ba4d12a28c68528a1598609a813316fd597e33480490a0211fab2ec4e12cb7193c23856598d7a205c39b871eacaf13e446b5651808e5942a00c65f28015956224883aaca7146435a53d38cd211da3a5c74b0d1a4f4ab28c66b04c2076ab27c68927fd54063329500ac9b2ec40528be2ac97124424156498eae54dab23c07306de07cab22c64b041e1aa2b21c60107f61fc2a92c0772a49590644a88caa89709cca2584b6ac7f0d4c67844c1917a246a23dc6690086130423d55fb826a57ea5c2cc13170a02945db563d899e1acab1cd6392c762ed41598c0cac770abc15e8bc0ac732ebc5eb82c9179558de34686aea6df01649b79414ac6b27042cc89baac6702945d7436780b20d9ab18c065260958be02c8484a6fb1af49be562d88be1184268447b89f211eab15c7492a6d58a61aa8cfc8157024407c80aa926b0164394864b0442125c33c8934ac4f139424e8470927f24fc43f8470914b21e445256258afe0e02a3fc1bf28fd588e2308516a61709cc985562183fa28624b3c21512ce24aab0fc065091e4c12b0ec33b03b1586e23284610b1d586645a88c8ac2f07040df829eac2b4b5402294e6ac27053c0a98024ac23171c2c9560f84660a92b06c6e10db6191a3bfc77f0f02191ab05c42902aa066ab04c6110c263942b03c6350c521e22b02d2d50c1a103c0c7804508fe4e543708804ac0710a40a88196a78f19b49e493c72c0303040c9546ba8d6145aaffc42308622102afec9ed0352269aa03c739280d57ee2fc877b0fe64d9495455f7881e20022bdc57b0bd556463069590abd7231c21d54e78c1a57aa97dc3eb055e57da153c66725f61bca151c2a707b60a8a2e6c5f129ce1732afcc2ad2bef08a412255f5905657be38995eeabe71e3c1bf552390224dc41d19522abe31e5cac355ef885e2082af6c0bb25a957ae207818eabd3103c96a84ff09b50c8e3bb83f90da61fb44b88973115a2254191526d887649b440855e7813a04b4a2c55e581760632ae5c6052b95578e44795e1913609faaefc69703e9577604e818a9ccb1ddc73252a384520ac495155db8ef60c92095c54b0255576620192ecabaf01c40f955d5856608a436a80a50489574e4ac93cb06fd4e9e9d38970aba31094414844e864f0fc40e383a7064d573e26e809aab9b19ac0ed55cb906a4bb29f0c63527c157262fe87f0ab8f04943b3854eab8b1a948e555c38566543aae0c7972b7f4d5c94655bd8f9e4dc440855ad813a56b2addc07303e556e68a891d52b6f19ac0ec55b583c609fa963d593258e0612ad9c4ed0ba61862191c2c5038e090c1e68322ab3f1a94acf55b1a4ee1cb2ad7c4012b5b04b40c555ab8e02203aad4c22912d625cc44d8895109e0a0412182030e59569e44b8851030956962f785ad0c31568e337866b1009568605d92e0ab3f01ec833559d88420b94228559b8b6a1f3a123c24711260c9aaccc6a5237d565e2d6855cab2b08a41598244ab271b5c2fe87f2ab23103c976558f8bfa1732449c8ad1125563621d958b878e0c92ac4c12d0ab5561e2a2859d0ae156163c39208a74f24042ae40dd89ba03720f8c1f1274d560e3c3924cab03105caa2c6152a8955fe20b8810aafb039414f557b8eee5562abcd12f0ae15186a43872f0ba651844a455778d4a1ccaabac70124f155ce3099236aae30baca2149798a8a16743cb855d12f22042a77c40d29dd55ae05b956aaadf0e7c167843aaadb1c04409556b815e009206ec0dd013555a61818348aacf1e1c8f75565a5621fbaab1c2ff0ef654d28b3c5f90f9e459c3f755618da2557e21d92950fe1445e88b84e6aabb1a943e8555b904e) (q (ReplayFast.packedGroup 6 0x5ff63cc879d1d355fee41492f6ae5f5fbcb9780c8aff31e649bd57f78ca20732bfac3eb04895fce0048140afe30d240258346afdf004c00480c8afdb007c00880c4a93300f4a4c57eba7e210b42288295019d5ede3c197b6afd35f5c0208344afcf16ec2da8e60afcb1a949ea85b50eea42dabaac6d71d09514e2e585708e3b03c4b47871d28a65d5428c8958afc701ec6a244ff89fe1bdab55d6ab1ada0b2c72957e18c7618cc3da57dfae9244ca0f8c15103e15f7645d8964afb70b0c68c57d9838206fc15057d7868a5ee40ed57d58cd61bca40ac7a110295f4e0a894ccafa35a3c38d8073053d5af63f096bcaf9f5f3c67482cb1a895f3e16182d11b111c6e38d82a4af1f5e3c9e5434181320d02be6c19b00d25372be5c5b51d195c0630695912e021af406756b3ad66021ab00c60b080e5802be4c7610d6e1e0abe3c5a91c95491e3ce9246af8b44bc2b657058a9617aab65d2ab2e091bee203860b124a1becb6557c38c561e0ab65d6cb2c952c7658e8b2100495f0630a87a12f7f494c2cf8545029655e2bded2ab0c162c82bddc79922cd5ee61a2866f06915ede203813d0696011c0c557ab8e025eac9d291d8af571b4c38091d525a24762b4bc3032d2d5b1eb6397ab1b4d5ed609694e68fe717f436887f2af670ec48b357b18bf21faabd7c5590bae139abd6c22927715ea630497a8af570aec1588d6caf531b9440257a790665df2b44c41d11365a2213cc41924e622c413c88bcadff1094b7f57a584520902bd1c833089d4a06380841d250255b2bd0c41d0e020a12bcfc6a30e654ee61fc9593277259ba938c42324e15e7634a87b0af37106420e8e26af331a5c3d85797843245c2bcacd8b013e3352bc9d00f1ffa086480956ff905a5bfabc8c5d111fe1572ba7c6872e9d5e3e19e94e6a8c30afc20e870128c15de638b9778aeff1014a73833d2f1d551e30694e7067a2012899d1332292551c8135133aefe083c10d9132af1f183496a825d10095e366cd8dc51b6e16d4bc2578b84ae0d1238dc71b27ee0a7abc4c40504ce0d0c0c957018fba59fc067868f2e015e1e1d783b11a315e163cc87cead6b5ad468c82b71b4d56ae20c95aaaf0701ecbb35781a06245e41009150aeff3ffc101900cae4710140e89722ae6b10140e89734aefb108c227577b8d261c7abbcc7190efd5dde20287810dda1ffabbac2310e3d5dce00981f2aee30adc1688dc0aedf02c404d576d843a0884103917eaed70d7c0cc57698f2e3882b59c0692d655d9e15b81e320195156a2a819aaecb101409e80bf03155d8e04294dd007e062abb0c96b24e6494abafc35f032d5d769b287eaaeb75d5c759821f1d815d662f08516aeaf3ac47a882231eb15d5626c8516aea70afc15b8d44a0571c048155751a6ba1abcba7c68910455d363ba9174ae375c6c80e574b9eee3ec410c8f38903b1abc9ae868910395d2634487b0ae8f133435a57038dfa5c0aba2c41d2a895d0e38097118da249e439783c3128e067444d9710865f0cbc1f25741860a0f92b9fc40503a204f41a2573d83c60e64807573b8da238e2b9cc06902b14f8634793e10f615cde45a8362ae6b00f4131573383a61abab98c425089d5cbe0068158ae5b426481280f5218501fe03f8ecaae5736cc0f18e18ae531854ab6572785c25c9611692fc8e1f1b8c38752fd885a4bf2b91c0bf04c55c860a4819aae3f51a4aab92f503e6575ca35c07328d55c7600481f2ae37402c1019066901f1e64407571982961e841b157179162226c0ce819b01a2052413f83cd06b95c56b898158adcb10c4b725713860a04841a256f9adf23892b88c0d105095c3e1f787eeae1b1eb4411570b8e22208ab84c5d510214bf638a92fcae0f0f64182970586be0672ad5c7992b5509e613c880ead271014b498344ae071e3c411519b83c6466ab80d2ab028d466e8b6919b234d5bfe3888820adfb034413f56fb8dca136ab7ccd4703c6370ab7bc1c32d992b161c98ac4ad9f1c74b6742318fc608c41f256f591da13aab44d68905014eae033808886bf03bc9d54279879a09e41af56f3808e4e7a94dc305253503ae07680eaa2cf1dd42da9166ac0304f4b0056f198fa078c62c56ef8f060d1ab76c07303ed24f63c183488db324f436c56eb827604f401256e98cde1e0ab73d61303355b9695096e380e20672b70c42b10455b7e15d82d31b815b760f1839322d95b6e1ef83d5068d588e2319622adb3066c9568158860f0c1c3b656d794ca29a432356d596ae2d6c32356d38da635e2b68c5fd0c0232f2b67c42f2d460aa611680f12d1e4c0c15456cd860a0092acdc7752b355a763d5969cad9704ec01256c9859a0b1c67456c3831e5b0c0c856c785760b1c6a756c5808e5362b5fc4152d7d5b0e02280c8ad8306440c78045273d5afe2098d9aad7b0c1c1f256bb8c5a18a43da56b9ad260d32b53c4052d4d548620283292a415ade00d8158ad6b0b3415d8cf8ad67019cb3956b180d607cab57c3cd05015ab604c8234ad570b4c1638d88ad53074413356a784ca5a9619483e4ad4710c441156a18da61fc2b4fc33904cd5a763d38646acdf1b5cb37569b86e6066ab4cc0d103395a5e21483e4a9fb011ca7e56958eea3a4a952c6d1254a572636895c8ad270f7c1355685865e09aab38c26704d608b417c566f81460912a65c3032995) (ReplayFast.packedGroup 6 0x198432f87fe862b049c18a436999aa069c72a43158ed20c3a129d2f705e9091e1298369062a091c0d6985f1cad091e1b4831504a63a7c6c682cb25aa0274a73812d2b221b249e5876f081e06b472b977d07125e3c6a482471bf10da61298369035a395a1b4c2531d423a7c18a836924d63a242fe86d12d2a35243f592772a610da697c9743062b094c0d08cd684a706b426d83152b72564496a825301621b24a7393cb06d210345708ae50fba2534703833307ca10b4bd5494dac2a10a4be9819a89b70da472983151ada56e420784db2d56381c4a692f91b4d5aae1b496ab01e6582cbe385c123925a6697c82f6abb7071c68c55b986d24cca26dc6c90daa136c71c557583c60e6cb57951ea6971e64688494d857e25321b4c3152d32617cb4c9265062a55d4adc934b083a0afcaed83150806108c22895752d3249949a587012b721f741d99717223609341f283690335446e1d9842324ca100c3ff819b0286604cb0383692eea446a123c1c7048d5d0e07996deadcf0bd422856df85ea612ab4cd2f9062a100c211845101e60bd2abad575062956e6201977caaeb100c21181a1089e114466983892f1e0aac9e5959129d2539c96a8df50ede1b246c4812d013a5e54123c3f1048d54fec11953e90df4a1c9294315862a21bc0d68e5490df0c54aba969910de0afc97c974290df0c5499995b924d65b9c97c86d10bfa5d0c43787012ea55a66aba8315266656e493596e708524be4ba196df2d315d0e0d68da6ad335a64ba156e7835a38e2adcd2f9062a5aac07981ad2ea955d618a81ad1ca54a5694a9358862b0c54adc92652f9a55d46e182bf24ca370c20e87010712108c6a398511c4a5be4c318dc3079a5b9c1405863883a5f3ac28c3892c163a64bc6c5a92e521e5c35297e2aea7518493c872f01ee0f0c93e5575862a5f34adc926507fe108c22882ab2aea5d4c935886f0712614467c8db30da236dca9887752f1a21344a5585188460e24ba18e191a6239e42da87990d4a6086ad597e3a6e21f42ba9c86f2bb7108c1c495db26965d4c38081e32f9e0f3414088a1130256aabe7c19b033a0524068835d29eb53d4141557588460e24b0583b32fc649acaba8d911bc61074ba1557587ea55d4be798631b655f3e380841d2e8639fc3bb97ceafc75c5c9a587010eee068466597cf8b5218543cb9850af9b56e41ff977ca4ff49fc141557599f255d469856e791422604c10489d84522272adcc31501e6619c21180f32b725c5c1fe986508a156e6ba996e72f9e03cc18898652b715d4e0d08c58ae2f068464556e7834231b2aedc1a1192d0c5618a92651b825d4c1ff8d451d3a108c0d08451089e334c1c495db1bea0ecc7478e2303c61e64b8b895b2b35576e74e926b1d0a17f41c484232fc6370420e975307fe351407983f530d2388c0f182ff2e2e22a4b73818b025a576c74756e796b62d5c05f80b12f9a5b9c6e08d451c46078c0cd819d28aa575c4898eaf04b561a674e960b1d2e604448a431581e60684c338cd2862705f418983150309619ec259865a5f20bd2c31c6a525496186a558e8eb0bf53a4c2558298846066a40ac41b1029604e0989828ae2f1074b8b57959a8a071c6c455b9838e56e4c0986d32f29617686695b70ffd616e04e92d48fdb1b4c3f6585984fa45e2192c3e90649615e3699296ae130554b47544f836e513c0f4425d84ba0bda13cd2730fb25c2413c585587de1fc2b07c40f0c1a10b496a96152d224e7cb07585380924e7ac11c3f50bab49ccc1185d5246d408e81290270926408a9afc69526bd61463e793711019613e09a92a8b09b08a41f88846b0971004a5c47ed8eee1fb2c24c4cb2871611ea7482f6b08b0e3c19258438016006c0a257ab9ca6369cb6f894d8e022534ad54317a9ce58540a242439122211c18b8242aeab35b472a8e531cae369c17b97aaada75b4c7438d8b0daa3a72b69d7550da25b4abaad7551b11610695c860b124a136495696caacef1034b3b583f881a0f92c1ec50f27e160ee38896a2b07319ac37858378a1e5a8ac1ac38f06c160ce3bc8e90aee31dd46f5476b8ed6152c187476d881a1bbcbb892b6879f1db41e78dd28edb0e8c1c88e0686170c2c1bf454d8a9a1db29cdc41b102a1e840a5939aac2f10b40789616b063006c00680c6b05f006c063582d8ef617e409a9534b05720e493248158c2a2052c11c2ff304560a609a8cc4b04f0fd4ae456dfadbe0afc7295825807a031a09bc14b026d608e3ec879904f160867508dc31c4a56ac74e581f8826105c713581d8ec21ec2b86c42b2e19606e3458646b0330ebc6e9579b904a59f21e7c3971b950c5618c8315079e0902189c3f106255a6620a841d1cad21c63b096070f610a163809699050921bebcd8d9b083637121a0c29505ed0a6614c8340862721bc43888bd112a0c4a424c9710752257a189c3cd0626090209bc41b0f424e6c929412f825e04dc42442878cd60a1ac0bc265008e605633281dcb02742849df9150850f01040ee4283850e0f241415811a5825512c07c66504cd603617f897d12fe22ac45a884d064a0d840af87ceb01700fc09f550b809e542ac04c6610f09601e0068015010960163009534aee309a4132887b808e21eaba9d7532ee233e2c01c04b26756006023804506895ffe204978f089d5da6bfe97691c4d))) (q (ReplayFast.packedGroup 6 0x5bac0c745b78b6e34b299cd76d30310d0e3ac8342a0b361b4b8f933912da4162916d8832432124491643438056185c8aa883d0dce1edc07480ef30d6101430694e7100a4aacb75834331230704132588db1064114826c48f2099620e24b849d241961e62f885ef1c69614633586f8b047608c63182bb18b9608e16382b118e900ae3ac802a8c1f06bc307402b8a3a00ac8aa98510c2e608ac38c8d708ee4cbc336834ab0a3102441991c330d5608e938883ca387183496a80932d213b763308665068d00ae0158449310500ae29191550e42623441983b3005614743a687530a1a470c0d78edcae3f614481291bf22de083cc3851c38c2e171c1d9971f0ac6623c2dc982323855c7e078971eb04741640839339172a2eb45d58ba12c3f184c2e65339840e08848c55059a022416482690452c3e41528e1d1b930a2470c81291bf2382016433e848511c24be4077893303e659148b74edd834a61e2307c1a516f100aec4683b3087e20cc30b85230b8e16e428e874d0ea6143428493390c1e032c077819b2db24c447818f571f1e3b7475f8f9f1f3a00acc11533981d203bc99c819ab11f620423c588d8c2e455441e986b08124b54b0a94e7273e622e19e97a8a2fb32a471f80a11821449689291f106b645f2b5cc04f2d71622642687d0b10f28641638a24b10b582c1dd587997262e445c48b8716f661e45c0588381e20bc2c40c407027a01240c5587fa28e45bc1009024aedb5db4c3f8209043e403ac3fd76d2026081481c587d8bea17bc5c4587bb0f640440fe9002b0f7084c1039136b0f31b5ca725877907a1edc30685ea83f707ec2c658758c6218fc37c436d8cd60db2c39d873173a06a46275873836606ac5bc5871973e06a4628586fb0de61c416682b71b3d61c660182b5179961be5cf8cf50576344a8aac28522a9587e327961eaf2701b4b52c041011152c602093aa866b0cd4b5252878fbe0c0ca585155a50e20b4c355139a27261bc8aa820304365e4ac37d13904460834bc95155a002083c89a5139a27245540ff82172f2545568bf8201207144e68aa913904164012c36d86d30de080c10d9010b0df400c1079136b0db457482a8201231561ae30b81b1266606945c158698cda1e0ab5cc40500920134b5c586787be0f541a65819b03245b48b8822320196066c0c9027041a407ac0cc20f0416469aa8fc94d033539062d185ad1c8118d624486350a9d4636a8f918caf6f17cc2f88e3cad9b101c9d1d2b92d9a0f928c6d18d27466064671518d9a9a33cc1618bca84eb09d4138918caa3f5edca8f586384fa470ac2fc6350c521e0ab77c1bd03865bbab3cc0bb2cf15bbe32186312ddd426684c823f228d61468df9025092e46e2c19c20904f5608e0818934a3d7101c31d96ad2d79454e8be91eb0406083c8a98041206d606615682b1173960162f985f10bde39eabe7c52b0a46021a2f2c5e50a2d0eae1d5839517355f361a487611279547ea8f8baf05822e5abdbc2c705760b3466f57ab8b721f42b9fc3eb07de2f0ab5bc3ef22cd24f6bdc893cab630e745f8553d80265ada943c1b1250d547e15782b517294a1e4168825250e10c40cd87112d461e3c142951f035e2fc2a8fc39d0292547c1e0953d077e0d82a9ec8b112b606bc607959b180d547e0d78c0f22ce301aa74c6410c6e1ed29d1c2b7055a2ed299ec3f922cd4ce620381592e5e04ec0c552878862066c9f880e928aa4be438896a3080e1f7c95c828506061e9c1b9814d07ca06c494382352e7e0d7c979c1af13554a1e31e862b2f6e533240ec417250e55121c6c4292d010a1607193f085030a1497b97712d5e0a02191d45312290a061238ba7187e2f5415c8be9084a207c3c793350dfa1f7c1918bfb071a0bfc20c81e32a3e22dc45082810506089c11480d1177e0ffcb9d819e8647109440f878f2672091c5d38be9074e30fc3528c37171a04c42d4881d1882136c0a185c1220d0a1612382852ee22fa2142c247050a5dc46214285850a1004123953d06464bcc9d1926517f60bfc5d3838d08362f5438082b903c6108cbe752f3aee2619c1424323850a107c191933d05d24bca99ec41f050a10042288247174e0c8ca9e828505ba2f5438082ab048e49aca748c2518821b442fe86a50eee56c43f54323aa7a0a14bb88401048e2e9c5df832330ca3104c2e933caa7b091cbb88c3ea74702e4174818b25e60f6c1318269009654f2142d77105094cf60e382c522a10c8e5f48ba706462efa142c247174e2fa41d2828525f2091c61f8c4317aa1c045d382b90d4a47648e7911ba6ba1a1c9d14285848e310c14292f9048e2fa45fd82ff08360aac2118ba7187e2f5438081e32f9d0a1697c82470556108c61f8be918860bd45ea83ff0e020a1462087dd2c1651540cd844f12264cf488d4285848e2f5420e8be9171a04c42118c3f0c021ddc959953512d60f3444d8284af2b55b496095c8aeeb1ddcc02577188465a02449d3bf0f1a062a190c89306415d563378784aea75d4cc198df6aea71ddcbb8573b862a0f92184ce532e76395212fc01b0612097a123c2472e8760f4067570188621f7c20792b92e015ce61b983b6862b0ddc18a571787526062b57d67f08025df4218819b2d570dcc1dc5695940a069c57055b99412069c572494db00e5ce240ec7772b7d136e2128403103a) (q (ReplayFast.packedGroup 6 0x378458b805b0eba04bc313591d8c521224337808b1d7e3b1c2bf87bb1d91646e0de8665303533c61398cf0b1bf14341ee819cb19b3dac3f083dd0fba0f84b12837d319a1f843ef869531bd5896a1b96250dd564663a08f9ab1db63b47b887c71ed141c63f187e108c241c2130c7e30fba5f54378826109c23a9401a965ab22f1f147ce59158c42644e22587b6b223160cc85590f8fc21f74b74590d8fc21f7c34b837b0f71642e3f087df0d2e1eba9efc04b27bd64263f087df3205641e3dd8f4aaf3b1f843ef979cb20b123c06a59038d2a15fc3d759019f0e1f1c7bf58fd9f2e5d563e38f8ea9a33e5c3dd8f98a6eb1eec7e0464d8cf63d4c02f8f5f0c9a24c497580d51dfa012c19c814502420584788405f8fc21f7402f464d8fba1f7c32687c70d523d5c39096671ec53bc60ba8f5686771f843ee8f990f763e5c02fc33b2ea9000e02b805f1f22142c2868fab1de219fc25b80fd11124dd442e800280bf534402f98fd1f5563fe392944ab1fb143c77858fb8fc21f7c3d787b10ac60d44a4058db8916636ac7cc7971f9163de3a98f9aa90352044ab58f58ea63b2ac0dc7e30fc21184c0d58f3808e095c085939eb1c71d44c7158f18fc617a42f18f891ef663be230935eb1db1f343e48fa2b1d71f84c74c7dd0f05639e3478ec4ac4f1f743ef9667318d00a6014864b2c4d63962728470b1c71f8c3ee82592fa963862858ec4928b11843f187e10fbe06f4323866f31c225143dc857f0fc21f7c2f387b10b2163860b38f18b1bf15fc3dc58dd892e12747bd58db92da62dac6ccf9d092e3afac6bcf8b09223b2ac6ac44b1075634ec698ebf1f1e12447bf58d3b1a63adc24a8f7ab1a7123424d8ebaae931f843ef9748b1a33da42498f66928b1f247e24887928a221ac5ecf770f863f227bacf75317a3da2c67d8cf091e124c7bf58cf9f1e12647bd58cd9f5e1efcc65d6e91f5963263e68f8eb18f1f0c3e08f68b1831f8c1f183dd0fbe630479e8f650cf6515ca458f6f0e421a44983871eb18311843f185e90fc2178c0de98c126be191c34898c70f863e22c63d457318b1f0c7e058c39f66515c7c158c18cd619bcc60867b0f923d2ac60d2d30f923ed2c5fc6790cf63d027bac7cd0f823dd2c5ec7c31f4962ee23d8f9eb17362e47768eeb2c623bcac5cd34f251252347a494191e8162de7c88f8109223b02c50c64f0c9a3e1ab52c4033141422611d9088914b01acb5242dba68a229416d48678c36219ac5ad8b5188a1b5c61358b58daa1b4c61458b386724efa9b9c67b26e562c61ff82eb08a162be017865508e5073e32e81ceb15b132c46f487b867621ea9f1c1ff27c562a6034944891032204c549052910b1f6c0558865110962ae18c831b223962a690b849b24612206440905f09224882440c48d092a412a16ac06504e612dc44082d4958b28e45628ae0b14f07fc8bc56c580ae081c041496184ae5b124abc68512ad24fe2728035127e2582c52c4e5047e355a924d24924c511d69d58516839f073c23a57f3802a5fca924d2490aa248a2676c6d519d9628e20187feb14320d4400589f85fe04dac4ec403106a1142b87d3572e1d138e2d687750bfa1f5c2a286112b4a246c48e88ff24ea15643f787eb078a138c2ee589b859210eac4cc40310665beac4bc38b087562464878962a74f582c5c0531da9561dec9d3407180e24c72c3fc7970ae90a5e0fa81f30c520a5a154c42d055159a63a6966886cb01641b25499822a5262b68c4012ef958ee2f996d08a9b0ffcb1d430d861a153236fc60d0dbd56a615c95a8aa2f5f64a8b49798c2a25e21c1c1490705511e0379446a99b01bca6655d380ea574aa91c4172a4561ee20396eb2dee0d32c39c41b1b2d61bec3d987eb0c71dd48c1572d8b0249c2864c417082a104c6ce50c19dba1aca582c34727920d1213ac2752182432413990c284eb09d4c31916e8b570fe43f745a18b422c142cc8afe8b4316842d58b34805714ac01556b9a4e65d12938c075091141c634c864681f35cb407c8fd9020641c28f3d3030b1900ae3a0802aa06b40cc2479034a3c7478c24891e6a36b5ae423c4a278fe249d420b95ea8057185c29185c7005650c4291851d24e26244c388a270eb21d4cb9285b9236a61bcbc4d22d2099289e3ac802b0ea6148cc48978925f261cc5135789a4e2185c8aa883d0dce1014bad802b2c461834c4997890162066403a971ea09b41148269054b12300acc484fd18c52122207cc0f901fa3f42938c74d005649c4a189895a5f20bc2c49c409100961ce97a94930dd549c6c3992710ea6148c28e98730c2e171cc3892f9231a16e48dad1bf234a40948da8223093a2e7c0d98d12b1230674c41c429077561ce015943130d600ac8aa8617080e0674aa384231079606600d800d01915db60928140aeb706f4c485757835e06c44d554bd8c1a2012015c74100554e160d7898c8c1f183cbab521f87fa4e12513d33930e5263e0d2898a8c1f5d6c10e82211ed50d0e5138a1f0576263a015c51d068600ac175852322aa1d343a9850d11b6101407880e90846112c0cd95d70b72183a82cc4650c8218dc3d8858c8c1f185c2e3921f20b2183a90fc6170b8e1014bb2988f297a61b413281c1035e263c5d08ba3175a2e6c5cf961308d21e643d9921ea97b101419483392c96062c2f194bcae3f) (ReplayFast.packedGroup 6 0x3c5c2b58d2504423d5c3ac8fa68f873dfc1a1872102e23e740b7846f1d7e25b43e1820f1e864c8c3148b4e8f8712043c785e70b1a1a043ef948b1a5a349449787a125124fec685836f1e851d7e7cf94fd31a505be0b8816f318e3e72260d90f1f4505be0b887c3068605bc3a08fb082df1f0c0b8834314822294aa98ee71d823c4c4b68fab1eb23ec43a68fa90caa546440486b90c423dac75187d50fba1f7c2918a2902de1a0422c879f117e2384a94416f9a56349c2f98619123a23fc51486b90caa1a0422c962f11ba4bac49484c128061d7c0b7855caaa73dac3c7848107ba0f842f38f190b2a0e04a9cc56b06ae343aa8cc7df1a5a14f42658bad020e3b02789c7591f6122960b88a8b0eb22292545c3dd0c1e291e773819a914b05c47d847c394820d0c0b88a470f861f9c327896d0e9a1d643a08f6d1ea2183c7b7893f2c62132c76b8f3d022e2292523c7210d0225b4a45892f269e24e43e18f131dce54a47594a4182e228de0ea8f809017132c08d88a489831ae43ae8929037206ec5238a371482202c260434395160d0ca8c4b718f761aac5b8551987ba0674c8f86210a1e3e829a3c37f04164d1a237c45308dd0a463f187df05225dea9aecec331c63ac2773c04109964f42545c1710fce3ec251acecb041e3d3a3f3c78f0e7a017cc5e4343868618a45458b4f146a1f9a753cfc71f1664147864d3d809654625b8c05f1f452d3e3dd98eb1f452a2e0b88a8b1f390d0e0b883430fce28d4545c6ab1f6128d602f88d98f1e589cc5e47e782e21f9a42fc4cb01151fa63558fbc8fcf1aac39ecfb10f763f1a355c7dd0fbe599a260c7e70fd2130430c43438f1e05c424085e71f3a16341a1866f08df1eec7d143438fc61f843ef81bd0c8e11bc7cf98e31eae1c9c1a1446f8e460d0e5b88797169d05c6a9c85252a721324753866512da05c41a198eb0e7a11bc7bf8fa30d563c0c14d87bf1ed11aae34080590fbe155c06a88d1269e24e42428f170d561e5c69e446f86861ef475383432a7213243c7866531d61f14a0a88dd25d625b47c38f7108de0a6c2a98f0a88df00bcc57846f26ba1384c95473d9eae1ef47af46ab840e08747a193f91ed10d0e0b8953909923a9c332848112da06f4c7586ab005e0d0c39e8f6100623e947e296510e924ff4773963711b2040c7a6885f2d891cf63f183e30fc20f743ef85e70d121ec43d793930c8e1abcb0d87490e7a1d4c1b98f9f1f6a0a8451a46ab89021f843ef85e71ea63e24344939315163cfa1a1d5390992179c33298eb02e23a9c240896d0fc60f8c3f083d707ba1f7c0de86ab0d121ec43d793930c8e1abcb0d873d0ea60dcc150844d068628d47a58f5f1517081cc7d43439eae3d0c1038342946b15444dd8a3515161f2c15b91b08d571b24a9c84c90cca63ac7538f611f4a3f142a895530d0e1aac392992caaa71abc3a98fc88d571aac3468d39040e3d320b8d53909921994c7187570d5e1a24c75817126bb3ed47cf86538f7a00c20b8d53909921994c758ea731c61d5c9ae86af0d1264b4339963708b21ae40b88f871efe3cfc7c48653036e50543ae955282e31ae433287570d5e1a24339963708b21f743ef865502e23e8c7d28fa71e861d7441d81b71252112444194091ed105c633287570d5e1a243399637325e3f147a58171282a0a6c4718f71111650261059408b25f4ff4468934f2a5105c60b88f0ab25b25b47c28fa11f663f040178655282a237497593db29523efca388f08b253274c36889b4b1eb3c1ca388fb4b1a71394b4555399d4e634ca9795390d69636e6968d290e0233d2a9cc66503ce25b43f183e30fc20f740de87532a7228b43238f630d1a0a84b298f4eaa731d4ca9c868d1e9e081c7b158d39d4e19940f38f85005e634c02c896d037a636c7ae98e30eae54047d986730caa4be424182f511ba095c97598e51dc5636e3f187e1020e2e7c4d782070c8e1a347a458d387ba5a02b29c27319e93a9e3328ea732561d24b294ea79d4e199424085e9099a0de40f394db2962145aa6dc3e307ae536a753c66531ea3a9c76386b50d5e13243448ebf0f7a3b22753c66531d525b624598df1d4e636c4b688d731a664a4c9098d6b2571f8c3ee87490de164a6753848b12da235cc6f98db31a66496c908f9a92db122c4b698db1d4e637c1eb83dd31a62584c92992908a264863109920b2531f743ef8f9b324f1d4c41d5925b1b63a9cc6f98d3324a14cca9b59259d4e636cc9098d683cf1a1c0f359239d763e547aa8f9300ae1c941038107289525862f485e331c6258428159218fba1f7c3a98838b1b7648475398df31b5648675398df091625b4c6ed8dd1d76123c75b591f8fba1f7c41c591d8e9a1142c81d33330d6302c0d18b8ca9b7045c08d82689d4f0f7475394d380ce01a40cf4ea78916536a244c7dd09123ec258bc96d03dd1226310875929a507be3f087df1efe0754c818f8883ab1f0c3dd8f6500be3e1a097c7bb1f7d02463dd8ec680b719bc335864f08ae143402d805100ea01dc0368eab1d5e3afc7618ec71d4e19ec2858ec50d7209f404899091d9102460db875d06b6189c44581ee80b718a4286866f0cd6193c22b84670bd20f5c2f184890a166474020804b008e075475f8ec31d8e3a9c7628ea903263a94281972d0afe19d435c855709ca02447558ec91972))))) (q (q (q (ReplayFast.packedGroup 6 0x4d7cc608fc100be04ba405c46112da1f8c2f485e3037a3d747ad86750cd6522c9af87211ec223647b187c116e109864b6893125d609847ad96511daa00d4b2d84e108de1d347b14261925e4a240de82611f6619ac8388f49291a1434779426192624bac327896d0e4e202c69484b1096a228c335846f04c21384017847091473e7c46787c731e9202e49792891016217e1f183dd10334c1ca92480b87c60f5c1ee82a110161d341348f472cda09cca6b8ec2901725b47a7827329ae33d425a8eca89031f8c3ee985088df1f8c3ee983886cb1dd46954171806a6392014d90f101600a42cb99010052165c405846f02e212044b683651032217c69184d1008205bc3e386790fba1f7c78588cf291e2344390934f1f8e20e4a2e853b29f63c7a42fc5510aa63b1c0b78f0a9033206440548098f8e2022405c46f0052165c0b8848112da179c7c0990f1f5a154469184d11016228c42f858f1e32159c69a48a39ed63eb41eb83e11e0a0d2418e8d0288df05c449a8f810052165c240846f09a225b43ee990f1f5a39943e585510f7a376c7b58faf0672228a49ac46f0052165c24087e10fbe179c3e387c1321e3b1c7e2820f27263d2a237d90f005205c42378fad10161f2c7b5485f80d201041eb85e329e64cec422c1170321202e0b78f051016057c78c480b80820f74a7d84c182220672237c029008225b41f183dd0cf262842608f871016517478f881908de53ec7a5811b04123d7a40cc4c1101200a2405c96d11ba4baca548f0b02de20263e68f7082df34f419c816f0cd6536c3c644c18f8e00a2237c06b29f60dbc088811b0e365ac2014c46f098200a440487c91ed1202601484c108de2024237862107ae0f743ee87df10721edc3ac844a90131f247bb4029805205c47d78f9d0fc20f743ef88090c521ebc2c1819a901300a40b88faf08de3dac7ce84c10fc61f84404804b10161a5cc88924b1e32217c0b38ec090173dac4b683dd07c23d140b98ec109963b9ca7b8f1906fa2a2caa048099ed63e043b787e30fc20f5c1f081bd06923c140ee831d0aae00440208d030c8e3b0434b820b1e8913060b887e10fba1304c6546818eb21aaa260c7df0982193c32598a11efe3e0cb348f8a89830f74340892f269e1304c878f871012291c76348098cf254a23afc5e90bc6179cc71875e8d03130433c846f0fc21f74b74896d1ee22114111820d043e3b1c7a5880b1ebd11be014817112da11bc02f86811f5a3f1433c98a10f863d2c404892f1032211635487210d563f1a40cc20f04123b1ca7b8f5e90131f0c7a580650cf21f843ef9289269e12142b187af0f661a3c1a88fbf27f658c4a0c820f1ebe3bd4a768ec68d0311bc01481710d023ebc7c487d51d9200bc7e486ab0eb21d347b0884500611f561ee8a468d0311bc0b8896d12721f0c3408f4510323c1469e83390f1a1f54314866b10121d64c7d8ec1040e3d6240cc8191f011a063e1872100be12044b6867931421a0479f89351df6155c06a948f11a23d3c3a687590e823d1c79d8f49127e0884c5c8ed31d5e0434a7549358d021f0c79f8d3d06721e343ea866b10121d647a38eaf1e7600bc42247c38fc21f7c34b83710f611a0602f98a10e4225b4340874d0eb21d0449a87c3041258c4c7d8f850c52641469e8f088f8725b47a999051dfa34f419c878d0c5220243e18eb0926b0f743ef88d1269e255c452c5632d361eca340c1e100be628433c896d0fbe1f5445289570ac61ecc1a8893527f6083c1048a35146e641497589310d02132c2e14a379d6e53dc7a94a359d5253dc77e493988de05c44b687e10fbe1aac3ea88a30cf228d43d787b10ac6160c1b889391e7e3bec78780d500c64f9a51ac46f0d561a5c7a7846f12da05c435587d5114624e6237805f0d5601944b6945f114b229446e4935910622969758ea691473e04782881981aa23449a788a30d2e20647a248a38fc21f7c3d787b10ac60dc44ab8f448fab05c44b687e10fbe34f419c878d0c9218a433583b90f5e0dc42b188090faa3e047608fa91e8a00bcc7d8957040e23747ac92eb04ae11c42728ede9013132ca6d808c8fab3b2c7a787c3841e63ea340ca350d5111be014848112da1f843ef85e71efe3e9402f8fa308de3c0c69e86290f5e4e443d8446f89021f842f387df27263d0c45180d4868734ac691877b1a0105be020833900b3601c0a2402982e212040b787c300523e7423784d080531f0c0b7817100be132c01480911d8100a61a1816f0f86290402f85390d0205c44b6802f00b234f419c878d0c9219ac40487d5126224bc975934f12724f7c78d80291d9e095c7888845820e24d2404c78f0902179c40485950b81202602f8fad1a7a18a419c878d264622947a288d1077a0ee494482eb06a23d6410393fa80b30d0c0b787c31482017c29c868102e225b402c8fad1e0a0354468934f2c5e158c2e0405980b2017c340896d0c9e21143ea47c382de0d0c0b887c3146e017c34081710fce3b9c404864f0f763b1c3ea892f269e2d3a3eac72112da1aa411087d4969f1a04a94480982e21f9c773805f0d0225b47d68ec1114a23449a7962f0ac6202469185bf00f614fc60a48098aae2022452c96d01aa20269ef8f048fcf0f740cd47d58f761f9c3ac8f5e8f8705bc1a1878f02e212044b685e71f3a16342378ebf0f86) (q (ReplayFast.packedGroup 6 0x3e5c7c784d10aa2646473140ab80523e5403c869b12da3d9c11180ab09a2646469440ab9f2a029ec8c86ab1f35020e01487211f36020c7b381790d563e3a041c02900be1aacc7e4053800200144b6805300be142c7df80830e423f0c35587c71f41020e3ee80831e92083cb2287c712623e8497584b106ca62ba041d43706e24dd202dc20f00ae4dca029c00100b6142c258869b12da0f741f08f6f0446014c425962506fa3c7468583571289016e000850b1f421f347b740538d2a6312000c0050c961a6c4b686b90cea0004029808300b6029c7a98eb11ea2183c22b80ab02ce3c4407e81791ead03f63ef84b10b0234b451489591a4a24a43cf8f60814f000402d808300a619d400287230c9625b43ee80a701564bac07e816f0b2e12c409782231a5634a43ac8b17005e05c4b2d86d719ca095c774416f800a192c014896d037a05bc11186a9125e4a240ea8f870cde41c4c7894091e7d07564b6802f2cb605e47d1866f0ebd05be7b28f691ee2233ca388efe81fb0014000808300b6014c05380ab25d603f43e48f6527fa3da207ec00100b603f2097c0050c9625b41ee8f65005e05c4b2d8ed709c263cc0ce40fd8f921a047bb40ab8cea1c8c35c864b12da24c44a186a92c8a088c0978f3c814f3acc3e4990f1d8d016e04180530cea001439186b90c9625b402d8931125e4bac94489410156017c09780a71d6e3b1c0b880d51d4a03f4754412fa84a5492053c05f25d60014325896d014e52bc79f8f4b02e203547698efb01fb095cc5940a7800a19d435c80a7036e083c02b81ed06a24bac002864b12da03f402f979d1f123f1422b98af0ee224a2055c96d1d62217c79d820f0c99016e002896d00b63ac442f96451e75016e02f8461000a25b43f185e90bc606f407e812f0f8e02ac9af99090f863d0cb22805b03dd04be7638fc52c8a1f0c7a540fd80be1a6c39e87c10eb22dc2055cfa50d023f22041c053000a1c8c325802912da3dec7aa8ebb010602ac97589312c8a3d043e1833a815725b40b88edb04ae21ec9df8f9706720354780408382e63d9a029c029004e3d5408d803509963e3c02987cd1ecd014e01484530f8e3e5a01ac0410dfa17a423a402787ba0752000c02704c2009c1558675000a1c8c325896d07c60f740008eb704421aa44979289006a206479f403584e6535a000c027000a192c4b6893f006a014c752887b1d8e0004975893128ae075c3dd87c31d9100064b680d51d5234f402d93db0f760004764930525d23aba02dcebf0962016a029c96d0c9624fc15587230dfa1b24017822128ae24c449992eb10ba02ac0298107010502ae4b683e307ae09a4b0e8ee501aa3b3419c878c806b00144b6864b127e009c155869b0c1e515c4978941006a02ac13782732a4a3b4a055c675000a1c8cafb403592da0aac34d860f28ae24bc4a080270cea001439186b9006a1c1c13782732a4a3aba01ac96d000a1c8ca2b802f0dfa009c499885d00a6020c07e892f128219d435c8034814f1434775403585560f8c1ee87070a1a4c1c139803481072ea42918b9e80a70aac1f183dd01e60434b628083054a014c01ad5251dd5009e00286fd0c9600a44b68f7b127e3b6c0139457126224bc49992eb10ba00d475d802f0156029c079810d0106014c77640ab92da21ec7cb80d51e024f7c0b08f14814f0aac1eb83dd1ece112c21c8107173900d60148f7b000a192c4b68035014e62b47c780ab119e51c478040ab9f1e3d9c7bd82ab07ae0f747cb844b0aa210e468b40a780ce01acc5c403580523dec4b684531f2e03540b78f00804f00a410f820904423d9c7a080a71d750016014812f1ef63e4cb2898e31db63d5401a81f91f22001475d8027043e08247b38f41014f51cc22994d080ab1eec7cb4027aca23b6c01a81f91f22638c7aa80271f2a25b4a2b893125d6596c270846f0e9a3e6a013c0051d760db411b96511db600d40fc8f9131c63d544b687dd0fbe1ce423784e12cb6235443280ab1dda0444a58852d10723e6a002d6511db600d40fc8f9131c63d54335896d0fc20884081800528ae3e5439c846f004e13847a0965b26ee5b12013d37d0a3228b2002c64f2ca23b6c01a896d126224cc975886310ba009c2398083046e001402a80a71e2a060409998031e0107e6c718f552ca23b6c335896d0fc61f74c95874909c25f5411b97471d7607e47a08519264d07e6081820700ae5b1442c885710c64a2405584b71dda143c7ca412f92da1f8c3f081bd08c2646c0978f811f52594433598e31dbe41c43238f59006a3d1433986911f5609cc0fc84819d820986020806d096a022a0fcc2070206015c0fc96c4825f142c09798e304c2638c3408fbc84c33e7c3e3990f1f6904be1f183dd025e20641ee81d71e76083c0ea935c83af0f7410482211d5e075625a84c12f2504be0ea812f03ae3d6c40592d7004d075e4b687e30fba075c7d996512faa0db42408ee31d8a14bc29b8103173d075e4b6945712624bac01381d7005e00d4761966d1dc1075e013864f12da11cc13081db03ae18a43378fb501aa4f6c7838f9f067212c44258f6d00b6059c78d426192da0f5c2f1804b008e228c7838193096204cc628402792da573424080272cb9075601481bd1f0619ac0ea98f0825f11844b687e30bd2178c0de82611016630ca2b866b20e2) (ReplayFast.packedGroup 6 0x506a49cc60b2bc924d681a8497093a478246cc77510f523564208246919f0e6c0f191849147453489e8207201121ee1f7956490cb0fd495894aa90c71f7430692aa90bb1dd459c46598eea19621a4c30307660d2242cc3030766212e20f837c819b18f43178011003e218c42588590306217406686f92172069442bcb610dae29a2425c8630c7a18bc42b8a09142606bc4c5884b0df2278436b911890af21740d2885690c72c840d289fa909721742a6884b141121760d281a10346271c2a68ae490b328240d781b113165dc44f8485794d2004400f8b21019a0294840484b836227c2423c6a52f5521160998b388aa3154495546598eee2aa22a8c7dd0fbe18dc32086590aa21ebc7e4877516ee1e5c5a945518cb2154442285bd07ae00041f080230022117c7c585571e1a05141a387dd0fbe18dc320877516c2211c3d883b303622bba423c7dd07ae00041f083471e72118423285951f921cf49fc84cf1e9e3b2c1008a44908b008c008845f1f16155c78681410fba21143ba8b108cb3117c7c5865900020f5c1f080230022211c554834d068e050442588570916211242bc56308be3e2c0008f3908c23e6c31b846501fa23449a789571e9e1f0c991859490971f7c5a386370c822cd43d798f8908b11847cd845f07ae006400898d7108a021a423c0011e72008c0088311063e0514786455188be3e2c0138fa70aa216e459c480b88c611947e385ea90134cb430c40278a4e009c31b862f0d5d1f563ea8101020e426a3ead029020a3f523c5c50f266d12c616e92d888df00047988fa91f663b8442d8f5a83db18143ee92aa804f14a4290802709f226bc0d68ad0804f13e431b862f003200440f6802728f60bac17282ef03b607dc29c8a2d011244e2013c1ed0c5e008c0088641004e023c28d943108465b44089938d0c46113c30284b107fe0ff40a0878b08de2db459689d3142629d405086d50ec911be317801103be1e7c22f924922d24804c558aa8804f146c237883503da1484013479f8f3e2c9c36b8a6e8f3f1b443698a60804f18f431786f109f22c345888afb0da23e7c0138fa883db07b4224879f0a4203cc27c80110a4e2c34a1886230c0a181c30184b116224e344fa8afb0da2028485c479f89f2148429489ae83db14840f644fd842a07f48c541ed89f218dc00c864109fa14a44d78a2d00f607b41fe88db27d64fdc5608b150f621e64832901b205d07b627c8a2d00f618bc00881dd03da13e42da8afe89fb00640088529010d12c631e862f09fa12c23b8c42126d91d7e30386228ebb0ffcab844f980220064a2284f88db308e4857467184761c9453744f988be118427c864d091618dc31786ad08be118427c864d0ea62202326d22d092a127c24d920e89f313e436c87530c9a19c236cc45f08c22202326c46108be1934348c48d0926411a0e7c03b039d19ce5a18779156d19c6230845f209919be31e86370c5e1904b6a8b210da22d8227cc62f0c6e122c27c845f08c26234356905489f318bc31b848b08c219bc24684f88cdf117c230848b0c6e18bc821904509261ab4823464da086183e24c904e89f31264356904e89cb27344e986d3132912c630286f089135fe491b44818c5e19043c14475885a0672239c6b90db111be23184650c3e17aa229c6370c5e1ab20dcc1b90376211a1bcc601222e590a1b8c3fd08a10db63ef92aa86cb1c9ca254357899a54ba19dc11729b90a6e31486330de907a61aa827303d1098609a813118a9087e6818133189907e6035944883df194435441eda0aa400c10a902483cf079c08380ff1fb1079e86180fb2049075e1fc86d30be61fc20eac23d31fd05c627c866708ed05be0b78d450d46349a0b7c6a50d4e39b2097c2b92a1d03f601d847281ab1814b524083847608449a2405f8d2a24ea029c5671e41013e7bb87cd1f610006000804f0ce24c3a01ac7c910123e8a014cf9f004f1f347b64005b17a3ec2000c029000a1b240008027006a12047c840358cca646c75d84cd06f2079ca6d80351f29009e0008005005225b40138f7b1f22115c32a866500a60a6c02f8f011f2e035446880831f3603d63a986ae810719cc34386890d1a3e547cc8f410d721d740db892680a700a47b399251f1e014c34487c51f31014e01480531ece199400287e30fc21f740de864701062914c7b8a3f0da214645184083837a1f843f186650c8e0044a6c8023003e492c0148f7b043a082c7aa8f4112c2508ca7e947f1dda3b6c16f84e501ea26d2029cf670cca25b43f187e1037a014ca8086471eaa087451640539ece0f741f086890d1a3e649a38f40804f0004c8d8083004e3dac10580531e89009e013991b00023ec4055c7dd0fbe029e3ac96548107009c2858001323600144b6808300be029cc848488814f3eb47c087dd0fbe3e742a88d231a763ec43ac84491a7220fc368852d1a5d020ec8d8f6b010605e47ce4083b23625b41ee87df07c212c4c668d2d0b02256469295d31f5e1e8468540539ed61a640bc8f9d0962212cc664027b23600044b683e307ba009c40c8f5900063d12013d91b1eb2081c42f8f44800300a400080271ef6142c7c240278002014c0148083004e3aec7b387d53191020e0418027804e6382041c05f00523aec7cb87d52ea9014e000869b005225b403c80531f2a020c055805f014e))) (q (ReplayFast.packedGroup 6 0x117c52c85e30d92140cbf683d700322aa4a1c818e9553117c52c87dd08c228dc52d8b110da614745864a5994761f7431e862f08c2004422f86f914b22a0c5548ab1157a148c9d58ab6957b1f74230845f022214f455bca3715f6296c36b8b1095630f5c1ee87530eae1142554c46f0ea63ef2237c45f1f0611847c980cd1f52123c23787591f792a0e008801f021a032252cc63d0fba18bc37c879f0fd128ee06696229427022451b49f1804e18844f849fb87c628ea4f8c0270c3607b431786410f061542405c5f90a8a04d498e45518aa2202a4d5c21303fa08548094961884662c2066c9fb019a149c1a44715a26a450410390008b4745b410191a683bb108c3178011141208b413296a703b91686177846588465a0a066c9fb108a03342328af70a5606cc4ec44658c26033454189fb0e821ce423288450dfa11842d0960b0b46204c4c188f90c32165c82c45a3882e106c55e45a18c26033454189fb0e821ce423287150c32168c0d996350a7a16822d1c5a315bd1c564fd86fd123649cc38a40cd819a0ff4554466f87fa2582232c66f2b221192066c9fb0e721d045418845019a06c40d289ab2b2227c24d5c1af036216e40d28ad715ee26ac57789f10c26284c2e68a58819b27ec3a287411506023c06683b8955327ec3a287412971033630b80230022107cb418451080204fc06649c1a2a24594104913e936b26ec4e989c109c626d2548c2c3038e421253ad04b14ea414a545c64f00760854a8a4a838a3a27ea38ac813082e107438a8a828e37038438d467390524bc232cc6590ce529d624790668f3f1e7c5b68a750daa2cb24c5c98b034a0d22534c2b92569262e4c58a61835e0d22523c3ff27d528ee0008264946f6374c5b4a318d5e58b2504c00107c60f5c16e826493f760f431e863725f21c7a240c01f137626ac20084810c1a54acb484481804e0d242d689cd0c7a18bc378848113a664a4851498f835e263a4fac4010895278607093f0938f0fbcae448578916215a422c1b11089215e2e384f8908b14ac388968d25e519be2f985f11659191630592aa8a630ecc22744658bea17c44fd434988ca2b942988a090802008c00c8011003e19145b0866f167217e43ba89c72cf20bbc58e8349122a1fac55886c910ae02e44fa818a8693119457285311412271c33782ef0c8a2d8459c87750b6a17e4422882d16ce0d244b5897124e622b4480855d0ba248dc56488db14762ac4509832714d1271e3228b6116721dd42da85f908ca2b94422866f105a2d9c1a489c712d625c49398901255215745a585d12c1648dc56449c788ca2b944e3864516c22ce43ba85f909022114337882d16ce18f431b862f0032004432089150b562ac4b6b82eb11b62b243d88a3b010a1e6403d906e8cdf11945728645108a20e42128b610a62282431e862f0c820db49f8860b03361bc43378b390f0616d43ba92450b82160cc1b464588ca2b942988a090c8a008c00887dd0c1a108cb65484588ca2b942988a090c5e190451894e725aa27849e5884505de503c0474a3188ca2b9400c8011146228dc17789c71476021403d863708ca2b942988a090802567400c81f700220bac31781db14761d5cb8d4a3788ca2b94298984b141128c62328ae50a622824200863d0c5e091c4e396790de219bc5ad86370c5e28ec35786a524a92176000950c88cb10cc518846510c62172232ca310866119442ed5b9050a271a232cb6107de28c41b685ed10ba1fbc4b8884d12020d24230846516724aa45a5960b075e2b240d6959b0826271c3c7887b0b1a291c29e85c6946328c40d689c694632d9c20b885d146e2ac4219862f00460064008864108be007c5188b61107a0fbc0d18a09080e59e459c8783163a59ec915897708d223341d78b09087614f45234941acf2549c4a0485d90ba28c45b04a47946e2ac42039679055618f431b862f0c822d6c37882c9057a5b5c54880b92531290623491b6946f2ce45188b610ef617e41a483a32cf654d44b882ff12022b24954960b169528c64318a30946b4f2c3a788049463068c5044a2d8bf61de49544a29881a1b9c3ff4935926a478c81c4a138046004420580b9028a062a4fad69f2a0d27861239591138e18f431795a12a4e1bd24b6c833128b1b9caec4531aee227821a4c96d128a04b4a738b6102d214c431e86370c5e00640088641003e101cb25818b16721e0c305877513ea271c06481ad15ca0d2451d808527ee1a9480c96d504120bac81649f5825a592c2f197bd29ce2d8459c87750c1619043178783080e062c0b4863d0172215c37c89f520d114c64b6853113eb04b459c81351562101c00c833b0315250637a95908a6314c451d48458022007cc4c8833108a0322298c9410a61211637395908a6314c44f08a09138e01ec0968011003e2ac420381ad29ce592c0c58ae50c162114211819b01922ce45b086370c5e19042e087830eea582c2c19063159241bc35787992ae22d9a4f0c1a1138d2116096862f0c82117c59c8845141205b4a7390450aae1e0c82d45318c6e18bc230845f0a6213e458484d10a7a1aba298c1690a61265620781928a6326542e385310a7a2784bda896c93c318f431786f10cde41824cac62f0c6e1494359496d908a28224b0c3b3298d25165588941826a2ce249fc3fd069124ee011801906e6) (q (ReplayFast.packedGroup 6 0x19e40008f390ca23ddc0448f6304221f7413693631f1600ec24781cd10fa21e443f893108e21aa496984e10e424f747de426d9f623ddc3e48fc683273ddc7d3826d03263d3c1c1808907c60f7498380d887071f843ef85e707064e4c2c643839f4e1f9c7bb990d04d907a600881bf0fc61f84249848d1f623e2c34686630c8d064e7d380011e723ddc0448f630422064c79081e91f3624dc9f1888310f21d2a0f4c3dd07c207841be979d1e4207847d380011e723ddc7b182110bce3f242c885690705064e7d38f770326256413641939eee02247b18fa70326220c43c81e100023ce410883d707ba11341f18f9b0a0607a47e182a104e61d2c21c8d9e8e97000479c8493091a3ec47c584bf08f63ba40e58fbc8a073e9c7bb826d8f8a3f220f4c0011e723d8c108868f31f61a3c249848d1f62253c7c5419380023ce410881931f361a1403287db096e3bdc2878fc28327000479c821112b23f2434181e90fb63f0c28a8ef681130f74a69826d02363ddc0008f3907ae178c1f088df01123ba401f8f0d068a064c18c8183189909b608d8f7700023ce41f185e907ae178c1f081f92e9607fc78683451e9e0c64a4c806b0e963ba41368fbd04d6140cc528f8a908b00fc9a147e98c521eba3b2c68f31f507e60008f390eca3ddc10b81ff03f11d960008f390eca3d8c1468ecb043608047d8879f9e9e4fe43f3476580023ce410981fd03f33b2c0fc8f4e8e93000479c9649051a3ec410d8eca8e4b3994a7c8dde8df30494956867187a2063a337c0112c2a584a32cc7dd07c9191621288228c830fec05292c68c7b004405a948284c30ea41d78cfe843f098410f46379c825f1a317c0110cd64df2185c761061515461f4956e89031e5ca91446f8eea498a230c6f510090db6ac494e68693240447a4011802227c41a440198eea17e44bc401180320044bab41ed8f1e4a9a0eec56b1f9103363689262804f10b48e9401980320d240f6852b0c5e00641a480270c821e0c0664027804e004430e836d10750336013861b0aa1006630b8857002214940d88ad080235dc400889f10692218c4c740118c6e108c237801913e20d2421980cd033600444ec96a3131e26d42c18480802311bc31b80190c7a18bc378801113362734c9489f1019a201c230401180220ffc0ee4637802227c41a4926b131d13e615f841d2a1d11be4f88a6088c320e4380925e83bb0b740ee92be805f107c017445f87664c52151c6132ad9076e863985923b1046621082dd2595008e05c8262803314ac00c89f12c16148c1a485c509f226ba00cc9f10692211423080230032108c0cd81590a46171c82c410d901255ca072c82926690046bb8801113e2262a017c3b32a95007e21189f48023218c00f852b0021007e4f888570692004429189ae802300bc322811913e21504008801f01921e7c072862f0c821e0c1a4863d0de6100431b802308de234c0a2810d2da220e422081db0b72540c26591ed247a1f2492241db819a007c20088230022008c06488d3028a27c41a484330c7a066c97c85b9046a4a1ca74858309021d940809056821b27c4008801f01921e7c1a4863d0c5e1bcc0668449076625bc99a906d21720404086411981ca5684292811881cb27c41a4863d0c5e1bcc20086370032004432c95a10f3e039441c927b054619bc8ea9301233a076c22f81fd22d1039632c80e5293e118406695a111a62a0cbac40e58cb210944fa802f019a18f431b80230032004400f814511b60cac9fb80e5046919664f880cd0846612c4fa883906da5a8c305819b0a8224ec37c42a38c5e19043c1863d0de6033400881df0cb2499c8ee916b0ce2498a08cc9f1019a11842a0811302320a8a37cc6370c5e006400880851461168eb8d852f8402086c8cc44e592260f92239d43b08e6084410a81fd22fd11ce2d181ff2f2d11be0668461003e5d64b61410d89ca0432231c2cb0e65117e51f8a1b148a292c50f84538da6184cae142a3aeb24b7a072c0e5054504364ec89d3137653944d2403988420b94225402f8fba1f7c4f88039005e13e41a4810d0a32296c5888b15161a184c36995c325f22a1a086c7dd0fbe27c401c863d0c5e1bcc3cf810c8073148c28e802f09f21f745888a5b147600e431e862f0df22a0c57d86d708dd00e601c87dd13e218f43178ab10de6114c28c879e88a71f743ef810d90723ef201cc02f09f2000452d84530ea61d5c3a48f391f7a08ec7b1402f8bc618dc01784c932422ac4aa78550805f0f5c1ee87dd0c7a18bc3f4802f323a1bca017c7e914b2138451d85e308c20064008846308be140c0868aa9005e122c509402f89c20004066845f005e3e147a98f291f021c8c11d8a6f0a5e296a017c001019a118401c802f1f2a3cac7aa87230cea2a2a01cc65500023eac7978f590e4a553411d8472805f195400080cd003219e40178f251eba00ec3919515043662b4758402f8caa00043948a8b005e545411098ad1d5900be000802f00723ab4c248ef895530004066846108be3d6c7c98fb31e623e0c7d48727042a19f401d865d091e54523f4ca591476178c3ee846308be044c3f48ab70a062aa4bf64ab78c7a18bc3a886f295530f5c2f189f10692118400c845f031e50e451b89af835e26ba3f4caa914b21f7431e862f0a5e1bcc3f44aa994b2146451d811308c6) (ReplayFast.packedGroup 6 0x14c7d8804f1f3600149fc8f4f0f324fec44188790b863e9c24a874b1d9501fe0298fb1009e3e6c2b180631f9215942e18fa680c71f843ef86890f5d01863ef80630ac601847a7990b31f234b2030c01100a63ec403f8fc30d0e018c2b1804f1f36000479c87e30fc21f743ef8a2b1a5634b49e686471f8e19243318f8b00c2220c9fd83510f421ee47e4407f80a63ec40278f9b00fe064ca28407f8dfa07841f183dd1ec60a84b29406380a63ec40278f9b000a349403f8fc30cfa018c471888b00ee3d3c03281eb096e3d8c0c9c26f0fbe1d5cc6d40778bce01da031c957090a3d3c03193f91e4101fe0088d2500a63ec40278f9b000a000479c87e30fc21f742f38687145634ac9e686471f8e19243318f8b00c223744ab8f4f00ef4fe43e1859480c300ec975887901fa1dec0e6405380c23e9c03b800500023ce4029820304363d3ca398eca80a7013c7cd80611f4e124c00287df0f863d3cc7d862900fe1ecc1a8837300a6520203fc04f1f3601fc7e180611f4e124c95d8ef700023ce432896311ec6044c33c85e70ac6163c4ab9331032600b4765407f809e3e6c0308fa70fc21f7c2f3807f1e9e4e4c03080771f4d01fe03b80011e72080c249876480c3013c7cd80011e72194434d800507c61f841eb87dd0fbe018403f87c31e9e06d47658217091e3e2c9b1828d08f63f1c7b18fbd04ca1ca411d826d258a0d449fd888310f207243bb87791b0909b60008f391ec63ef411d83e307ae09947a783dd1f860a843ad82731aa1085e0da8ecb000a01fc3e18f4f00c2000479c8651009e3e6cc7d868f1f8658c495d8f6328f23bda0dac00500fe1f0c7a78061009e3e6c33c80011e720f743ef802d092e63ec314868f1f86064c452962e8327000479c87e30fba23744708879126624ac0f782370e421c8c3798fbc80ff01840278f9b0bce3f2403f8ecb092e064c79085950ad634920c9c04f1f3601fc765849700023ce40168fc900c219e4328869b08b206d43ee87df03263d3c39e826d06a2085c9fd94811f7a220c44587970f2621e43138e750d9a24aa136c04f1f36125c0008f39005a19e432887df04da0b5c3ce82a72c5e4d449a242d7a9021e5c70a42a7846e1a6c39e849700023ce401686790ca211640da87dd0f3a1e54b1788dd11c221e44948933039a1b340f783111f7a1c84153426d8fba1f7c73a87991c25085e3f087dd267d064e0278f9b000a1f7c1b7849702af34b43cc8d0a80ff3f24030800507c60f7403f8069051a055c0bcc36f011a1c6cb584157809e3e6c7a7806900c2000479c8f6302f2055c7c588df1dd252b425441578d36055a0bcc04f1f361a6c24781571f1501fe7e4804f1f360f741f085e71e4216542b5807f01173d3c1c3835b1a1d01fe0278f9b00d63494045848f00863e2a030c0011e720f7410a821b1ec63b2ca3c819c809f00140008f390bce013c030807f1f6208541018f631e9e1baca2d87490b2101fe03081f91e1a013c7e480011e720f5c1f0868b279a3f1c1a6831f02f23e2c2ab8ddb0f7a3e9c35a852b069e01fc5f2417980223c340008f391f8e0c7c1f083d7069a1f8c3f086630986191c7d385551549055e9b1873c80c30f74030819a811319b4838406180c2519c7d34061809e3f241ee83e10bce165c0308f8b01123c842c885690dd63d3c1c3835b1c1a126424d8fb105ae3b2a044c0611f16013c7e4800500ea1f047d893f91e9e1a0c044849b1d961434146833b1dee3d8ca848ee8811300440278fc90f823ec434587e30fc202245158646811319843de8fc680ef1f047e44061809e3f24a0887c11f61013e4ac87e6800b00147bb804f2e923f243df826d1f8d013e7bb87dd0fbe3ec43e498bd2f923f1a002c07701123e6c37580051f62013cc5e857f1f4d001603b81bf01123e6c838869900c23ddc0008f39000a3b2c10b802d07ba0f8433086631f8e3e2c32d887d10fe4ff47d3931f2e5a0e02044c01100ee06fc3f187e102ae3ec434680890c8d055e7bb80051d960e0c03b837b317901de1a88f7700023ce40028ecb042e00b41ee87df07c23d3c1bf837d12b23e6c9fd888310f2196c0bc8fc71f4e064c2c181cd292e19447d840619eee000479c80051d96085c01683dd0fbe0f84030835100ee0e147a7837d02ae01d47cd93fb110621e432d8fc7292e064cbfb8fb0870b0f74b7140899eee000479c80051d96085c1eb83e10cc2198c76e8fc731ae0c6c680407787ba0f841bf8073070101867bb80011e72001476582170bce018403b80731f363c840448fc90b2a54e2044c7e10fbe5e62030c0891f920184bce8f9a80c33d3c34280891f923ddc0008f39000a3b2c10b802d0fc21f7c0bc8fa7070a3f1c32d8877251209ec0308f2100de160c77b87b904fa1a3c7e143858fba1f7cbe440899e9e01447bb80011e7200147658217005a0d549c3888310f2196c7e3838500ea3e6c04493ee870b3ddc0028ecb0707059c7904089a516635a002cf7700023ce41f183dd07c202247b18211000a019c03580691dee0a7c7a78f2106fa09c4b1f40059eee00141c180011e7202247b1821107ae1f741f0826d1f8e0d1c9b48d0684db1f843ee826c8707000479c87e10fba0c4418d98091f8d09b63308782800b3ddc002819380023ce43ee831106361e1c7e340059f62064c00283851f36)))) (q (q (ReplayFast.packedGroup 6 0x10cc16c400380023d1479782130a161d047c886ab1f3a12540014033800a1f743ef80ab00aa055c019806300f21d0441c8529020e2e7a03cc15705560f8c1ee82a119ea024468981072ee22e7a031c079055600041f183d7092e127408886ab0c421c843a0874d0f6e099421981031e82018cc91410382ae642408181791e99040e33d81930a1a040a0c9c057020e0b62088c497093e055c155800107c60f747968f431f1e015c083850b05423e84393827306ca33ec11d874d1f3d024615583d7055e0af46728d290e9a27ea019d8df0065022e2f485e30bce5a2c24c8ed8806f13ec9cf4033800a00dc01980ab00aa055c15581e90326124c0ea805301221aac31087210e9a1edc21981111d5e3b1404582d4822314ac046409185560f8c1ee82a10926055cc6c8f43022202447d041d58fc21f7c2f387410d563e94962939128c5064e3f087df0bce3e640c98741258a518c35593908327018c7a082ab07c60f741508f95012309cc66f4037800a02ac155803303d20154c5f815700020f8c1ee87df0122064c01b8f2b0ca2018c0ea87410e9a0a847ca8f930d7209cc6a98a4f0f321e44a2741d58d561f047c7406380023cac3ee823b04723e4c76d874d09fd00de3c780ab000a179c249803700c604460008f2d0476075201bc493000a02ac02a8193055607a4c5f81570002044479687bb006d044600280ab00aa064c15581e902ae000435586210e421d043db811108660b5479941e987ae27ec03f874d0d56633a031c6ab0c421d342e280630b2a01a446f41d5b176633a088c48f092600140558055032662fc0ab86a30f7600dc35586210e821edc21982d51f7e06d47c240378bd20f5c2f185e7319e3e8c021866d279211e423e818f1e061384b458037110a04140c18eef02222dea0c9cf41091e05e679f81b5320d00ce055805502ae0aac002800107c60f5c1ee803302f207a40c98f2303360674034811111be098c0ea8ed283d30aac00083e307ae0f74795819b033a01a408888df04c63b6c0eac2392a21064e032878f00aa62fc0558157000a00043ef85e703261e643ce89571cd6238c470858d111624cc35584b70e421d040f78f32832702ac02a81570fbe52043cb8d2c82f31f7c7578ebb1a5a1e5c3cc94808067055c00080331d5e3ab47648ebb0ca263ecb1898e68067055c0008179032600cc328864f0c963ca423d8f30832700043f083dd1e46066c034837311be4e5c769885b1e9100ce00085e90bc6179c019949131f658c43478f3280671f841ee8033033601a41b988df272e3b6c42d8f9480670f74c7d96310d1e066c0ce80692a263b8ca56803282f300041ee8f4d1e6e3e640328651033a4c142878fc082af000410a82091e450156055817907ba064c0ea87c307ba50dc0ab810700aa06745cf80e12bad015624b98dd1f3206d402a4157a86e07543e18ec902ae0246c6e81b50121055e3ef815683ab000410a82211d5905e615583dd033601ac1f183dd02f102ae00283e307ba02ac0f48f3b03aa3ac40358179011a01ac08894a083ab1f0c7b0867703aa0f8c1ee81f90d5618843908217092e20647aa421784360f740cd81ef125e17149a785630b0258bc7aa41f99ec21f047ab41e983ba3ac477881d503ba3ac410186ab0c421c840f48f5507ba17142c0819a83d3125c1b381af1a4d07761ee819d02220232055c0ab0009075600087dd0fbe029c79241c98002083c10d8f22836b1f843ee986883270dbc0cd415f842a07f47a241038bd2178c2f382712615022e0008ead04763b0a031c0010116018c798408b847608e4770407f80020f8c1eb8263283a27ea03bc7290caa00ec11d896680c708f4768406180023cec79282011d61014e002804f8ea61ad2002c0011e72013c7cd80531f6201840fc8f0d00fe3e2c32e808b1f4e1234a5488d1269e00147a7806512ae4fb42b180631f910016002804f1f36014c7d8806101163e9c0fc8f0d00023ce403f8f8b0cba1234a5488d1269e040c765855327f201dca398f2103ba397a081c0011e720804a0a8f4f0f863f22045c06100a63ec400280011e72022c76582010f3d022e0298fb1000a018402780011e720a347b181fd1e9e01dc2e1407f80c2014c7d880011e7201fc261868d1e9e07f4b248f6280ff00440278f9b00a63ec4030866329463f240fc8f0d00023ce43f187e10bce3e9c2c6856500fe2c04323868d1e9e0804765804327a2057c790407f9f4e014c7d88061009e3e6c0008f39092a07a47658f4f03fa0d5c7b1406180c2014c7d8804f1f361f7c2f3807f0206022c7d384951d96131cb2786b50b6e14cc2c685a71d35022e0298fb1009e3e6c03081030cc61f7c2f384c329461a347e48f4f01163c842ca856b1a85040e0008f3907c60f5c3ef8f8b091a3e9cb24962b1ec609947de823b19dd01fe03080531f62013c7cd800500023ce42f3807f0d121f0cba480631e9e0d441b993fb0b1e220c43c94a30986197cc6b8fbd069e072c08b8ee880ff01840298fb1009e3e6c00283dd0bce01fc03b858d0b2a3d3c04598d709820d3a045c065098651b43438ecb1f865924b1584bf1ec63ef4774810303a901fe0278f9b00a63ec4030807f1f92064c0458fa707ba0f8435a87991a1e0e1c34684c331ae0d3c29f85c481173c847e483dd07c207a4045419380c2) (q (ReplayFast.packedGroup 6 0x10b418f437d86be382429481ad17f90dee157935886cf1de44bc405b80b6207a1afcacb06ca0d7c71143658802181c2598355031d0d7e0d7977117f90d5e3d487a500510d56c1482a72861030e26c840f0dde4adc0618519278e4b6a1a9c42330810d3e116829f253218bc13143438a1e033a19dc82f084a207a18fc19d0022066a18ec8270633102440042db8c0a207c02d882085b31ddc1d1970e85af1c6438b802885ab081c25b42a781260114008429d833a0f440c8429180ce0424a1c42718c0a103c0c784b32c2a06740cd80930021016e34792ed0d7a016a07ec65d0aa603f2136c5450c2215ba10bc7b5250e1eba108c0492cbe11fc33688048023004414e41f980225c7a0f7c01130f507a600896f683c300449d141dd80225b320eac0112dd5073600897d2836b0044bb5419380225de20bcc0110df505c6008975e82cf0044b83416380220d7a075c01101d5051e008969c82230044a8b410380221b7a053c0110e150246008961281170044b06408980221dfa041c0112ad501fe008944680f30044a66407780224e2202fc01109e1016e008814680530044323402580220092002c839048d000e00280290d02000a01dd2931806068464d4003800a00a4310800307ae0f74c894033b02259ea016c5f9263900a601980030fc600a40df802d1eea63b402f8076806b03641c081f2805b00b401481bf0066000c0028001006a3cb47b48f7f043201dc838803b12623dd44ac8f1702ce3afc1468f5728ae142c7d0403b80023cb401d8f69043219443ee92eb10f25534b3181cd0206199c7cf823b0daa1b5c02d8f56806b00a40198003006a01de3f087df0bce4e4c7ba405b8eb239ca01ac0330006000401a87cd1e4d00d6014802d0066000c0028035037e41c414687cd1eca3acc10d87590076016c32487dd1ce60a447b786750f8e522ca8a8f711262199c43c8f6d0dae598a02dc72105223dbc39187c71eda199c7b8403590be00a2016c003006600a4016876f31d900b60df802d1ed263447b8849920e219b47b2402d8f9a00d401681bf00023cb47d186510432016cc678f7f0d3241c4285803b0cce3e847cf86750e461ae403b894310f2072c041808b29323d5a03bc06b0e0e09bc0fb405b802206fc3f187e10cda191c34b8f74806b06fc24f8497093a3e8c7c780891efd00b60df8ebf1d8e124c24c8ebb01123ada014c033000600041f183d707c204440b18029006a016c01680791d5a3afc76384991d6e19b49e4817108fa0d147548ec31d4a09ac03b407980020f8c2f483d70bc60f842f3849f093a3cb47d18f7f0cda4f240b8847d068a3c0c7cf826b2d1601de18c823f19c1016e7b4849f1d6500d6757849f1e8500b600083e107ae1dbc1a3811107ba00b47568ebf0636124c0538ebb12b20df4755835319f900b600083e107ae1dbc1a38111093e125c7968f8f005a040c32d807f10ee2564944942d1e2d00a601a8033000600040b187df0fba00141eb83dd07c23dd4c76805b0052635202dd3c9068a4eba014c7210002016c3e68f571e5a3d0c7bf867b00ee1d34014405b9eea00047b48f271ea23acc79e8f650ca2016c33d80572cca01dc1378f6f2cb200a201ac0050eb200143ee87df107200cc001800102c6044469480790fba34ac3f183d707c2146c69086d100521bc47db8667068e00d404840798066000c0008079022300040bc81111e4d05e60008219041a3c8a03cc3d707c20d14680817900f1058e001800107ae1f741f081630fce62a41a2878682f31f743c34163800663b401941118432080c79e41039ed20c6c7d1407f87c20f741bf8f691e8601fc7d240ab8156040c6ab86d11ab9040e36b86d31bc902ae6f38d5f0daa37ea053cec900023ab475983dd07c23abc1bf807f83fe58a2019c033000a525403f40918fba3dc41a18f691eca126c759407f800a000c01983dd07ae112c3ee87df324d01e600080791e4e3cd418e8ef880f34dac18d831f1dfd018e32f80558e8e1bca019c003000a00cc03180011e5e3dac7ac821107ba01547c080790122340418c807f1e090246031800107ae0f741f0834500ff62a40cd405580023cbc7b58f5904220f5c1f0807f160a015203fc0011e5e0c6c18c8fad27923c1203cc0791f220f5c1ee848d322a3e72031c0011e5e3dac7ac821107ae0f84760802d01220d1c7d6831b0cb6340443b928900c6015442f8a3680ab3d640008f2f00fe338411d823900a9018e76080011e5e3dac10887e30fbe3d1402b9387096e3ebc7d580630d1e3e4413d874104de1c7a048c07900023cbc7b58f5904220f5c1ee8091089610e4689407987ba0f8403c885f00c60dfa03ccf6b286e018c7a28faf06aa01e2048c1b5146d01e60008f2f1ed63d6410883e307ba078403c87411f560a8467840799ed61aacc8b40638fc20f743ef83e112b21a541be87b08067000c7b5803302e63b02029c093033900ce1ee803328fa0672019c0031e32058c7b54003800a014c019800303ba3b02001c7dd0fbe000c0538f5880070004797802d0556084c00187c31f5e217c7c880631f3a1aac31087210e9a1edc0838fa9086608ec32b82da80c700047978213005a041c9b740559dbe50747d440039e8a015c15580011e5e084c1f183dd020e000c1508fab04e619fc67a85bb1f3a1aac31087210f6e) (ReplayFast.packedGroup 6 0x190c08b87df0fba0f5c02a878502be09cc22888390e421554001848b0fba18fc0df81bd1e6a3d2c7af823904763b947da987500c613842808fad1f0e19ec5454273822e0f5c228815f00aa18c408b87dd0c7e20dc37982730a361b1a139c6310c861f743c285551f69057e0de80550c62190c08b87dd0f0a15fc79a8f5f037e58847a54055822e0f5c225831b022e0ecc0af811700aa1f7c53b81bf0382193c16182ad13aa55f454d40558c861f7c31c87b10c621abc0df81bd0c9e01547a781fd1e7101563ee863f0c6206fc0e081bd0e76015415086871e663c8c79b82730f3229f2343c1bf03fa3d347a387990476294a327c6390c621abc0df864f00c1057e1d9815e8637045c0ab88db02bf0f5c3ee96ef07120c6a0abc1bf037a055c7ac8f2504063cea0abc1bf037a055c0af8f2e8a071b1c5388a6b0da2297218dc7dd0fbe290c5198a491432288c09fc3f92f75045e0e081c3022e100c1f241178c62190c18d8503027e4ae41fe84010f0a003c0de801d0aaa154c08b80c48c9f003c00b97ce88e306a4327413f8382070c09f83fd07c904fe09f81c103860f942228631037e190c0de87850afe47748d0962122d504fe31c8631089604fc23886af07fa2944538840113ba1a1c238c1bf037a11c2343c1bf0382070c047947b105a1cec53292b314ee0a844b58613149a49cc20e9573102257cc529413f889610041fe81bf0c8606f4343847330121beca3d86ab038e06f41d3813f0d52456237dc1bd037e11cc36fc6390c621aba363c6c716d21b5459446c78dae1b4c59146878636100452186d3147a51ec36f413f801e008409f81a50d0e0ea409890f48aa7154c11f823d2299154e845823b2139140e18d85030d8e154a366c1bf037a423c7e6820121091b1e1fe86c70d991b7e36f8a388d9b18c40df8643037a1e1433e8a1923ba08ec8b546c7837e06f42bf856b2f0208ec35ed00b040e44fa2a9c4510a070c6c0e081c307ca11141fe81bf0c8606f42818473301206f40df85550cf914d63bb85528a07111420089db148628643698a3d28f6069451c431ba572140c18d85348d330824802467d914619f48ba8201205914d620083fd0c62190c3c2853513ce277435486bd13b514d634c83fd0c6218e429a86c70d6614e435746c7837e06f436389ab226514d65108a43143214d44c646c787fa18c4321878500421004007813f037a1b1c5108a4302621ddc86e46c787fa18c43218785037e06f445197710d051a66321863107fa1e14200869907fa1b1c36f86cd2ee22672366c6cd0d791b7e0d289da8d7b06fc0de86bc8d9b069435446c7837e06f4556868714721af60e388a28d571aac4f346998d7a277218dd2b907fa1004281831b088a5dc434c46bd834a299235cd1370412457229ac1310c021ddc3208535145d1ab60df81bd13811aae0d28aac8d3326444ce86310c8606f43c2898d038e1a0c8b5431b8636023c34c863f0c6206fc0de847300aa455c8c081fd23511a66047863f0c6206fc0e086431442290c3c28777230646b48fe86f30e6e0a84901827314390c6e0df81bd063611cc1d48a208637023c31f86310c860154c0486390c62003c01081bd027e05ac18d869913ce133c0d286ad28f62ab234cc17722111a2e38a901f040245b218dd0f3222a0c6c86d4503a5721004007801d01e603140df81bd0d161a643ea909b229645cc07b90c50d56140c8e546ab801e13349d546998c7e18c435545038406140a345d2b907fa1004345800f003a03cc062863f0c621a64355c6f30a3a61d234cc0ff020a41cc28781bf020a424c0e082a1216609cc54681a913c51a2e007801d01e6031431886430f0a1a6435c86ab020a42d4293868a8d7318fc31885270de51aae34c86310c861e14007801d01e6031484d91d10d1615fc051809f0a6627da34cc6310c861e14007801d01e6031431f87210de61a6484d91d10afe027c4f386a98eee283a34cc63f0c621c8437986430f0a0414165857f21691a360e081c307fe0f92345cab30eee2da2343caad0eee2d72341c9cf0eee2672340c42308064ae233ec21303fa406233cc67902da05d40bb8fe28cf319e481b816b1fcd19e60b9816921e119de33b867902c205a486846798cee3f9c0ad8ff48cef05b40ba81651fb50f264b98977112a2334bfa83c9087519d64d381a3130d19761eb818e8cb706b40d089ec8caf18fc318926b08161bc4bad4655837e070ca424651885a0bda327ca0f0da62772325c1bf0386212a324c7a109fd191e007801d29de5bec064462f93ba028c4fb45c58fba103c95c45b78c62190cc748631001e070400b81c3003a07741f2840f2761164642092ec8aab15542a98ab48aab1ddc2aa457f94a21ddc538456b94421ddc5214569882a4a5a2aac779167d154e3ba8aa48a07286404f89da89ff0bfcc1a44f18db620841e883db25da178436344c7828e4c82261c7a9103513063898822897f310c3cc8bfa896f12dc8f687bd23f912de3df87c5248912a6c5a8bb917821b445e1447d8d22410a23dc2a52fb203aa238c4731431044600083e313f6098c39b81108027004c00480c6889b108ca2a982928621f7420194a7106a6274227941709c90df63eb85f910d50d7e1be8e2306be06c4704438581c606621c1c42d01c2065a1c0c43127e2058c26c92ac86ff))) (q (ReplayFast.packedGroup 6 0xe7c0e39087035602944e189b110621b9233ac7dd25720a4c32389a70cb22634216815f0852265c4d081e31342275431c81bf0c860eb43d88799230919660e081c30cea100c21e86588ceb09742938293134e1e5433a89868f2b097400e879529ce509c3b24941885a140249dd43723cd24de304880492671e5caa285a92fc504e62fd81390ab924c62f9877726ae2452497c3a90eee42dc3f6492b881e52f2494c00d001205622ccc61530fd09b62cc826c8c8317fc3204691827228b22e2c4950d210b561c7989e80af015c16a44f1904a13c2260c03f29f509c62e28270885f10bc260445f883e117a471c35f1931237e1eb89fa91bb000479848a580023cca451c0011d5922160008f2e9107000479c424387e2090a189c3f7062521fe1c8980c90fb5154b6c4879883255d2431c7d92d11217ea9e972e90334f4c8da41f9880e07e23f6c3f10fd91ff616498568f930e74923479387f259ba3bfc0012a410cd6000833482cf070c0b3477186ae207a32bc403084a016e414805b01c914560cd807f27e10b6e41382da818f0aac40c80c702331edc42f40c78a2a20640df81c10556046406383d107fe102caa8877082231c4c4d340c7801e070401081bd0556098c06380b90cae1dfc08892648eff265c0d78a8d106e612a32bc2ab038206f413180c70172195c53f81ad132d1ba632787c9134d195e15581c125f9031ebad86e9038206f4131800f003a031c2a682a10ee115360e081bd04c6003c00e975b0dd2031c010854d24f6044621081110f251536bad81c1037a098c007801d0dd2031c079854d1439046628a88190556195c3bf80bd0ffa0464549899705a2287208cc65702311ff6b0b87708eff0aac32b83ff0ee20aacb0b47718e2629fa28ac819038206f4155826f0ee21454011877f0ffa0aac42f87128eff0aac0de81c11032145401187710efe218c15a885690c70aac40c87b70a2a1dc43bf8ae115d6216c0de81c1004627b4bad815f0d922bccb21896b24e655cc1c68ab88f6f10343db477f903214fc28ac77110c61dc428a85270c9d1456137851515ce1dfc4d34863934e0adc51247fd95ce0ae43fe485f8382070c37d850090b70f44b404857944a276c0d58a388ee30aac1ff975b0ee2108c155991c8ee30ffc1558647017a1dc44e482b913191dc615f82b714791c6e0e081c30fbe10941f2451585760af44e445018fba60fa08cc26f037e003c0e081bd02321e4c1ff87711412000c131938d0916138428085150e3606fc0de885728a23c8c96e8f3e90af3cac96e8f7a909710bc1f240238816008a40cc2ab00aa295450c8715056a26441508a4c8fcf18fc31c8425271d02f631f8631038206f413180bd2eb51bee3f3825d08620a8437d8a1d0c7e18e438f86390c8628f4524870108521ec4511879923ad1ff65128a3d057a28723f3c25d0c8e1bec5128a3d057a1f8e1508a1c8fb71abc356c1bf0d5a1f6c8bc8203239d1f6e0fe821523311bee37d864731051a3634680548f9b097431f8631128119d60d589c284bb0a4c323825d0ce91a061cb881c84bb191c14989a725aa103c2e289c90c7e18e4321842d085210c44cb89a10e3e275415e87010f620e5c3cc91d7240a097434047c3a4d626c2149c6470f860a4c3e4c1af15c11f0e14980f30c9d09e69ac88c50f3209e23dcc38b05fe0c923dbc6e72eb51e7eb4a80f3036657f23cac8333132100c30689452d851e4e210868c8eff0b4c15f8a7e8ecb103c3068a348e2b621c16682c314a90a4e0d682928d03551c1db4293852620d44138af310622b9c34085c501e618fc31c8643085210b455c87b114fe1c7c3858799073a0afc90291d7076e5dfc17b42938d02103c079871505264b5238ac6810e2a191c2e280f3085a611a3adc33d076d1c5634093cb001e008438a925d27ca023a38ac681081e03cc38a82930b8a00843ad83172f1e018c512475b95ce0afc2168a7e8e2b4b54340462f8e2a18ba372c6050c62190c37287890ff91d2e05192fa8e771024b4b470b95ce29fc3808af28d03196c323c7dd0d010a4e4188646822b18fc31c829308820f440e081bd05be1cec13581150c7218c40df81bd085210c43858a7f144a2b9c55c8af303c61c0489d901704361abc8ca470b8c7218c40df8643037a1abc3d883bb227228f450e8a4914460e5c3cc870a8e93278c505870114291cee21884290d920b7c220841105561cec3a485290e961d943ad8a1503562d8a3b2ca0b03562d5a3adc701290e1cbc3098953140a2b1446683ed08751d2e4f181ab15191d2653f8a2515ce2bcc294812f0c262b8239dc63f0c62549c93586f08e470eb440e454d8c7207040e183ff0e36265c21182e90a9a0f940abd75b2802055a38dc3ff037e046416e84212eb61a34a5a81568e2f104495c4715813e028452e471383461a1a366c09f0d991c2e38092048d0f10cc50783ef075e1a1c50a870b1402207432d898723fe278c15a89da8e171a1c50a8a0f075e0fbc4fe91670f32582c4f44687886610c432d86868e0f20acb3e46c781c64f62355c2031d5d1a1eb4089868cf717e43ba859d2e1d193e0d681b11385155617f982c863716a43ce87ce854306fc0e0842d2af909ce3ec82290e025a2211cc8272795057e3ef84312571045e306899480c706fc0de9151314e46c202ac4230c62) (q (ReplayFast.packedGroup 6 0x28843c2856b0746140e1de91ac86272864512805d0e2a0abc3f1898c852b06cc0e18a250e2612cc04e8a43023228641f5805d052a0a84b3c8a1d145e08a4189429583860a545124119838628940d9805d02321c4caa18295835a26320e1c1b300ba18fc31c8055046e0ffc5238a4908461a342288837018e585c51e871f143a1c047ae41b39472070c14a8a250366038c4c6429594725dc49c241c3838650c4512427d80ba07040de943300a907860f195e08237101cb3c41158b6e579c1e4411184525e8202ec05d0a36078408d811110ae02ee05d860b01c60a7202ec11102360a5408a852d01e618fc31c8631037e07040de80e325f20a14b40871f07a21f34378805d0a0602e4135405da33a433c92f805d0cfe09f4434452d83c2046c088852910ad0786bb88110822b0444bb8811482370a54088863f0c6206fc08d852d0a6a191c174844708821bcc28f850303c24ae229ac11b022b0a5408a452d82360a54224811582224be4b40811505e5046e14a81110c7218c40df81bd02361494358815e88e34be4bb882f283ff07fc8cc446fa3f6461c101915a86271b5c9dd958e852b14ac08841c3836228e20d5c3f92b1e1b5c9fa415f8b465c6c89f820f22c904460af8759022206bc0af81c305d618fc31c86310c8606ac29396d68357070c211815f0356100414a41ab838604440af96ff0356068450a41ab82be070c175800f003a03140d5811105ca06f423783fd062628744f18a7b013e071c846446f88460a56293829514710c4e17582ab0c62190c0de844307fa0c4c50289db13ce146c3c281c70d5218bc84543138452027c2378313156a2ab428d853527722a8a189c229083a1f6418990a688df18042938b5c887b0eb446c41c383861ba221ac405250d09763ac875e8387149c0afc11102be070c0d68ae68387057c08881c30342282a0e1c15f022206ac2008a3d16762da4318800f002e190c042842300f64ae43c187751d8d057e0af81ab038604440d68aea838761940d5815f03862dcc52183ff05ba2a5c211843d0fcd070e0af81ab0222070c5ae871b080206a450741c382be04440d581c30342283a0e1c15f0802189412e842305ea06ac54b871b16e6290c0e1843504b509762008607003a108416e92b92d8614b4001415f88de15fc2388111035609740d386870816057c41d425d8afe11c408881ab0c7e18c497c8a7f0c9e102c93586f115a6097436885fd013a51840af8af28c9f11c432d811088df11c408881ab055611bc3cf871313da0fec97c86550dfa193a32ac0cf0e16193e93c851b15a511be0d5811108e215fc93586310c7e1bc40d68ad30da218c43218ad90f0611ba325c97112ee22b4466958c8b6f0e8c1f7929726820f1c967457f85f611c608881ab0b6e111c97c974307fe003c00e8401018a0ff4318863f0de615fc23882468aff18c4321851b0f0a18bc85d90b90da615fa238c63f0c721c7c31886f308e2497c0d487488b6f108c95c80030c7e18e497c871b0e3e06ac318864b14922874380864f0b6e3eca327c6d10a3228ba325d2f908464ae438d80030c7e18e438f81ab037e10f433a864b03c21b4428c8b2f0e022a22325c63f0c6216de28c86f0887b112414a44358fce112421a41e191ba3d1c0ff8f6c8223078408889a7087a110c2248295131910d631c8631037e3d3c44182030d5e3ec214ac1bf001e4ae47a7888303360804a7d8eca822307841c4864f03560aac0888413082a105c4d0899713aa4fc49f4829506e64caa088c9c9139e0fbc219843b118e49d408889cf07de57244d8926b13221b4c3ca985483c3193c4e481ab0556078421a96ef0222269c3188643133a1e1434185b707463dc438b45b7933a273c37287fd0bfa1f0c4c844358c9e27240d589cf03c2269c155863f0c62003c0e08017003a0f441eb864b0de6264417b86d3022207744ce84351342104c94b4435933a269c4e78655252e10d42db868323f9192e0d581e1081604420f0c64f139206ac32c8447088207844ce898d0c960b744cb87e70e3627523f3c63f0c7206fc403871f0e024ae433ac8a51ede07fc7a4464b9392273c31f86310de6264436981c711ba4ae20f0c441088e27240d589cf0c7e18c40df800f0382005c00e864b0de6264436981e111ba3db47a381ff1319192e2208447139218fc31c800f0382005c00e82dd132e1c6c4ea871f0e02192c7b781e08c97265c4c681c3037a0d144e4863f0c72201c380871f0cea078c0ff820b1342401c260864a8ceb06fc00781c1002e00747a481e08cb3193c4e481bf0cb20ff422787e7083e109421089a113aa265c380919f03c6263232cc98d133a193c4e486390c621abc35283a723f5193e0d5864f05d626344c886590cea26740e3899d0c62190c0de87850d060e9c8ac46758cb226340df800f002e06f433a8755010a44e233ac64f07fa5df432cc64f05d626444c682e5132e06fc21e8443089219640e3899d076626840f18f4f2571196644192b88c9f0aac0d58675132e26344d3864f134e273cafa89d5082e19643cac5f9136d1b964e7899d0d060e8c43d4675835604444d3841504de273c155898d05e249ac4d885fd0cb3273c1d6887b0eea26da12ec1c1037a102c13541ab8cb20a4c4c6800f037a007412e8647134e19d42068409081e2644062899d130e) (ReplayFast.packedGroup 6 0x6f620592ff0162063c05f81bc8d1b1814358466f88ae1174a55877b26cd18fe33781ad0d72190c31f865b0a7e1aa231fc6870ebe1ae4321883116de18fc3468b4c8cdf190c33746b98b6a14842dd8afc8d6716c458546b19062188a343c6870c861ac42938b6e8d631ac4b3e85970c8620ac413865a8947115c22c807d09451ac62cb86430686196a356c777074617f443d46a9937214b44e846878b2e190c343868d167a06b429f89b88d1b190c270866f0d1a1a542198457035a14b41d7960b13a220c4a73960527961d6c8f24695835a272a346c6430cde17dc20b845708ba550c29f865b14da0ebca7383eb025a47fc2ad8a95120a0abc942466f835a19bc29f81a314191a1e2cb86430c7e1a0e2938b4c8cff4ac4ac7467588f211dc0048fd08cdf068c4c4465b967a14b45b5458580da021a285c6c90ede24aa02dc40f0fba181c290845708b208e441384c7278e564490b850b10361a543b087b500b6161232ac4e706921562321c6430346148432a89f30686285c97c89e5057a1c043518731128e49ccad5972913d6582c5014659a58656aa1a1c34327e11956321845704e24b54218842d013a195454e865914f2550c0d689d68cab190c96a809d04e210b4302872109c210cc290865b0caa0af4294961529ce4b5420787dd08ae116417b97ef30320a9cb6180c728ca13742f58587042246ca32ac457150a1954527465b8c8609c421684e12a86196c0d689988cb74b54058954304e210a4218961529ce18142908701057a115c22c865b157e268c351807d0e62129446189508cb7115c22c865b02760464c4780c702a601d43d987992429196e38082bd072e56ac4c08985109e233439896870d460fa455046598daa0facaca96f5112d195e431888e8c87190c0d18a110cb2195c2fb8b408cb3190c0d18a110c0e23c447d92731132196453986d507d6196c14e92f901c62a643a589d08cb729cc04e959525f22a6232cc60708164bfc058818f017e06f40da8a99086210a45ba95ab1599195e22b845b09ce13a436a809d25fe29ca32ac6d5059213acbcf88ed12a10d0e413834286f31b4422b845b06f1193e303840b25fe191e0ea818e8c870fbc2fe86388c7f105c31ec45d08b21e5caa286152f8918e622b845b0da2445cae4436586ca24242b746319636564c531462fab1e1b5c4b988f709dd172e48488ff0ab5168e300845708ba4f143ba93668aff20dcc584577834227ba2b6c9a90046275a2b5c40f0325157e22e84590f2e15da2a6c6010bfa27e229ac6d12c8514b622b845d0eea17e49b3967a8a2b2b544d495ed13dd13f622b80d50ede1214096925d13f2626450644cf8eea17e42ac44c78856064a25dc3fd270512162af85cb0ac111ce27e86b8887f020c0cf43818702489424892348703127424b921686ff1b9c412959084ff10640f182b704fd0d9622d845d10d50d5e2e585c90f2e15b21aac045305e05021a9c0eb03350cde1f5989a863f17cc9f9957286271364305808905b60f741eb819b0022063a16dc6f90bd50b5e2008352854f103c8e1400f884a100c304800e852740c4105917884fb0f6495e4213842604c409a8cac842732140998dda80b7199c35f8020801f003c02d41f9801e195a0f7c00f0ee1076e007851483ab003c15341cd801e131a0e1c00f05ad07060078356837f003c1c041bd801e0dfa0dac00f063d064e00782da82f3003c1aa4171801e0d920b1c00f0cdd055e007863c8023003c0084147801e606a08cc00f03f1040e00781ee81fb003c0ea40f5801e63ba075c00f0399031e00781b4817b003c0c940a7801e05e2048c00f02e1022e00796ca8113003c0b14083801e03aa03fc00f028d01e6007810280c7003c0534061801e024202fc00f01150176007808880ab003c0414029801e01fa012c00f00f1008e007805e8043003c014401d801e009200bd4131001003e00e81bd002e070400781bf00ba04640108063004602f406380f5010a44cc03086df077a1ba4214883103ba18e408c802100c606f406381bf00ba003c00b80f5010a44cca0081c100460ef4937871300a903d61c680bc818f018c0118336817b018c01183ba80c7046402e81bf037a11cc31c863101ea008202ac00f003a031408c805d14aa269c4f682c30d99008e010811900ba18e402a83ff02ae008402e843f0d190086010811900ba18e431887da8043017401187b700aa008414989a714aa046403182ad0385018e010805d00461edc02a80bd239216d456c40218232017401187b700aa003c01080c700c603f41de833d2796050205ec05d023202f435686390c6258f2063c1190582031a05ec05d023206fc0de9781023206fc05e81fd0426407205ec119037e06f435e402380ba0c4c02a83ff2eb608dc13e8119037e003c0e08017037a031c3569781010a008c05e81090a9a1cd40ed431386260cde08c805d018e0b0416182ad0386269a189c31302320174031431381fa01740e08f63066d03f602e90ed023206fc02e81bd2f02018c356917922a218e4318801700421acc9ff848b099e12ec8db91c9237a03f4032868511a24d3ca2e848527da448c2b1942f23bd0a8620e9282852b210c8ea41c3854229fa0d9d1552cf904660d9805d02320a4c4c6853f0df65a0208cc1c3144a1c4c08c831300ba18c43218295080e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13ac2b6c9d72ee22bd22afc15b0ab513ae2f7861108b24fa40a4826d25ca247c30c44e7812601bc49f892902060daca6f9044894b0a144e243e780b614b457143cb83c60d8a1bcc05b16ca0d5e9f492d529ce07549f8405b8d720de41ab805b09d60f2c50b86070c4a527c04e812d0abe115c22e845b09490de61ab83790797142c02d437980b65dc40d089d686af13ac1bc835702fa17ec02d84eb305205242cf83e686af146c1ab805b0b4616c41e5817113f10f2e1ab83790c2a016c1e588f1120e05c402d84eb0a42117422c89f30b3615b21e5c3cb00b6115c22d84e709d21b4436486d7013a189450689df07fe0baca8298b08b63195402d45a386f20f2c30285a30b2e188a2d1c05b01aa1dbc30a84eb08ae117422c855911fa241c2b6c56d0add0d5e1bc805b09d6115c22c85ed0bee17e42d1851b13f22caca4f80d5025a1dbc24288fd120e0d5a2d1c4eb0bf217dc1e585210b362c3c4f995e915f10de61bc85a30d2a280a2d1c4eb0bf60de42908b0300b6115c22e85b10b462d4406a876f0ab2240c47586b10d050f2e02d84eb06f2148441a8695079618fc58143cb8d2a187402d883509d6148431e89f31422166c2fc83ca8c7b1a5430e84eb0bf618f230ec05b105e20d427583790a422d545898b75142e1acc2cd93c50c3a1ac234ac17100b519560b88a108c7b16741e5c463079618f231fca030b462d4228ad77113ad13f628a8aec80b7016c1bc8add09fa27bc0be84eb0bf604cc22b8521159e166c22e855b11fa177457a81a10c730a144d445dd88ba116c3ec86150bb913f6275837900b62b742908acf0b36115c22e81810c7213f4484890d11fe23ac2ad85f70bf22bb4251851489fb0de402d8add0c7e2bd430a84eb0a422b3c2cd845d08b215bc0a4814b09f918fe31c84eb06f2016c56e8521159e166c22b845d08b210c49f493f104e205243278aed14ae17e41fc855b11fa240448389710ae61e3cb8596a115d118e630384eb00b604b409a964b153d187693a88e689d7016c2758ada8abf146c59844eb89d62d14285d3370a1e50c2275c4eb0c3a142c1bc982902e20524501855f25ca25fc97c974513c9187602d8ada8aef0ea43e7450b86f218540b88a0289fb533c55d44eb80b62b6c2758615030205f41bc85213052052427e855f0c02243497288eb12fe142c2cb844d161e15dc25189d08aef47fcba28a988a17146c285456d829260a227ec7d908ba116c30a890b0abd13ae1bc8b3288c71f6422e845908b618543cb891687cf1f6430a836486f30f9cbb8837908c626e4275813303020f9c22b84593052582c2c08583029e268c19d89d70f3248549bf910489d70f9cbb8846307ce05c44c444a58bee13a41a4855a88c70f9c1bc859708ae118c25284eb1632128c47388ff099e2cac27e92ef01aa27e4a4f876f025a1212275c4a507ce0de42cb845708b615b425188e711e615dc4ff8625013a13a427585fd0d92529c5a0457788ae116c05085ff09d115b61f383790b2e115c22e856d0bee15dc481855b025a497427e84cf142115de25283790b2e23ac25144a588c60f9c1bc85970a42115c22d8af915fa17dc2b68b0f0342133c4f98903094a18922b6c5f707ce0de42cb845708ba116ca5380d50d921dbc32a446388c60f9c0d0817113fd118e0d0846289fb17ec1bc859708ae1174099855a88c715b427083e706f2165c29089f30946239c47488ff1296133c5088835294e13f4b3b86c90d46118c4ef44cf88ae1174267456d82e20f9e02d83792c162aec1f385810b0615b457a87df2cfe4fc4b51861d284115b622c87990c4248ea1f3c3790b2e016c56d8521159e115c0cc819b070a03bc07483d11352068425189ef11ce181c0c788ff023204b42428779153d0de61bc817107cd1286461896287cf016c34a852700b6146c56a8521159e0de457492f915020afc1f38aed29ce04b42508ada87cf016c97c8a810c0e17f431c92a30ada0f9c52b8a9f0966063cbb280b102760184063456d87ea18e2252c8f7013a13a21bcc05b06f215dc1bc81a106f2146c285852113e627e42938a0d094a1b2436894a714211296351845708b2116c27388f511e623a44a484a5020e5e7a1bcc51b0c7e1aa4294805b136626242b6837913a11ace41b882f16dd18fe31f86a98a4e14a44e545a38b62168a31fc05b0c7e1a5629489a88d0f181441a86228c7f5dc429089ad2c164be44d189990d4656ac3cc85bb073a5f8a2a6c9892ee227ba285c5ed0c46016c285883513de17fc56a450b8a9a28442ff8b2a86cb117422c836480b7016c28d868680b71aa431f851b00b61afc595405b8c7e146c34a86a929ce04b402d954313660b4c58c84a18d46115c22c85b10942239c47488ff12961214285873280b718fc28d805b16621a543548a5f29ce04b420b86a308ae117422c8b190b62128447288e711de49cc47f88cd0ab6121419b85c90f7e204234ac6950d521af431f8b19035a02ec4dc46958d6614cc5b595ed0d291ace31f85271649016e31f851b0d661b3402d8b2a8d9b146c31f86a90d7f2c6435ec5b10a591ace28d863f13f20a140d389b28d0f18fc34346b18d46115c22c84a08d53148431f851b15f11a1e0d189f88cb701840cc4643800617aa31fc6430a4e2cf4290863f0d0e1accaad865a8c7f18fc32185271679) (ReplayFast.packedGroup 6 0x1ce415786d723a90dd61ba812709d113f615184e689e3108c3ee82d7054e0672277c8252e0113a6039815889cf4be45e944b98a36308a257c82f25ed12963cc8bf888b710ac3d6854c80db19b423b405b80da0694036805b08b6068c571445b80b6116c036448588561e9c411445d8e1213c222dd771034227121a4c843048d01b61a4805b00da16d459b43e780c2067a1bcc0b3018200720edc43103b50db649281f903390d262dc806c8627182c97081d5293d07e6074831280db01b41a481f907ce0de41b644578816546a1bcc37908ae184c0d79771084650c40cd89b9029e12144cf845b027a022222dc42328aa26e4242899f014e26cc2f984b888af0de42bb8485036206bc54f89a9080e1314b3c8ad508ae06440c585e1027a166a22bc5f3013a02e42528a5686f3184c2578b1b166617cc22b845b08ba186448e88f311fe13a42968378895f12bcad0845c895f06bc4df445d83622b721b6c34906da145422e44a38ede24fa22ec36d09ce0f9a1b6c3e70abe0f9c0d883e70692117456a836d15b5117627083e7035e13f21f3c1f9069201b402d8b4900b6115c22d845d16be0f9c5718401095e299ca18842303362cdc2fc9771138a13bc0c788d30c1602742518b1e89df17e402d845708b604b40ea837925c2240c58f88f70dae028c27744af80b60f9c571845d16be016ca18842303362cdc0a7926b095e016c3378559155d0f9e02d845d16be06b41f389c523fe2a3c2b78a67081602e48358b37031617842428aaf02765d942cdc0df0956067403083db013515be1f7841700b60abc21d88c724ea563c05d8b1e88bb016c28a8ae3035a133c4e243e780b60e54b058ac686f3115c22e85f90ab507e61a4806d00b60f9c0fc837916bd07e6036834907ce07e4273855f83622bb2296c09d2b5d139e0d784e683f30d240fc852c8a2b50c421192d529ce07540cd41f98c1a07e40d785148a5b06c41a4835715e9133e30680e303320a74b0a80ad00c1116630681f887cf016c1f38b4916aa17cc22c8add084a515459984cf0eea19bc4808aab12e2029c9a9863116361b443ae8b4c88b314b459943e787ce11642af81af13ad157ebb88af50a5a2d1222cc3e70abe0a142f9845708b64fa49f88459013a024c03080c1017e26cc317899288b34fc49f4814f2c1602242f9845911a6062c203856f0aef06c456d456f8a5a19bc54f44598fca115c22c812d009a04f43c3856f0eea48742c092128adf2b0c553856d875255ea2afc1af07cd1566bb280888a9b207c411871110850f9e02d8b650a9a0f9a217c42f1085153602d854d2dfe2d622a6c05b0a9a17e459b454d80b62cdc02d84cf0eea24044b885ab0fd6299c368926b163d13aeac782af252913162a5814f027652721b6c5f108ae116c1b6985b09d10db622b845d11ea24041b643498692016c0d88a068693016c1a48a068973115c22d86190b9a24744c988f30816577427443e787ce2cda257c05b0be617f458f44ab81be0662252c45708b618ba251c6d709de23d448084ce81bf037c06d801c887f10b421f44858bf219ba23fc7dd05ad118e06f9602869306bc2a6406d80da0d240d781b115b65dc44dc43658f2e15da1a4c06d00b62cda136c83f048d01b602d845d08b212943ec861504da281c036847f16be17e41a489c508c606b45718423033605242b78365121a12ac47584a3160d0d2602d8485163e11fc5af85f90692178c257866f155d12be1b5845708ba101cc40988f272a12bc47e855b025a0d340c583d907be02b4a2a81dc895f185422e8459120e17742b7816109550d262fc805b08ae117422d906b14ce1b5ca8e8aaf080e592c0c8812d013a156c1a484ee890b016c23f8b5f0c1612144e29679080e202c557448580b611fc5af85f90c2a115c22e8459035a2b8ca4f8423025a156c47e89072e4215ba23fc05b08ae1f74306840f0422063c96a812d2cbe24dc3b7848511fa49cc9298ac708526102108c40f0c1a084408b804d2b9611fc334892a80db016c1368a07094a158c22b8459095e12e4262920d208a01b427585f70bf22c7c5af840f2cf25d8a275c6150fb2115c22e85dd06ca23f42af44c58ac613aa25cc05b08ae11647be8f791d6a12e42df44af80b609b450384a5095e17dc2fc8b1f16be1f7402d95ed138a06b416b8ae2895f1854231c45708ba11640b081690b9615ba136c4a50ac6016c22b845908c612bc7be8f790b7e12e41368eb4895f1294231856300b6116425785bf1f1a52241368ebc895f12942318459095609b62f7845708ba11640b081690b9609b2255c4ab1f1a131475c44ab895612bc75e44638bde118a275c05b0b81139ebb889d0894b016c25284e716ca06bc0d8856c89cf016c27384eb140e06c44f744eba7d2052422c845d2cfe1e3c2b9890924ea23fc02d84572e0213acb3e8ae316be091c5ac85f907de27142ad95c9163e04b449c44eb835e06c431c44e7a7d2052422c845d2cfe1e3c2b9890911fe158c02d845709d606bc2f7855b0ab204b40b4876f0b361704273459b850a2622273d3f127d201bcb5788d3014e139a275c05b140e5c042cd44a580b613ac5b28a0727d24fc403784a5105220b42d18b5f16b224042fc866f0eea25c455787eb014e1b4458f44a580b62b8c0d684a48b47016c414859b899e2d7a275c1af0362)) (q (ReplayFast.packedGroup 6 0x21423d8056848749d43eb985504864d5223dc1ad1c95090e2e78242854b134c03a851680c70b84116840b085a1c3cb5e972300c60a9423d80ed01ce12e494d44e9835a393a273c4dd2edd12e62f18118894b4a6c94f815885af4be463d408580ae045474c80852dfe3a5c16b8d870342332c9358e8d1cfe17e43ba86d10fd625cc42795311a7d0db609a910a85af015c3ef81a119964be402b8dbd25460b5c73f4085822a3a6c97c81151d32108c02b8dbd083a129420080851d2e1c0415f836d1b0e49acb888e7e810b045474c8dbd094a108c02b84b905d6066ca2a819d1d1a17042da8775010a37c43c38135238a442c08281d5216102166de80572eca236c69f80851c4207ccbc144b98802108c6c3836da5460db473f44a580ae10460d08cca868716e4193c3a91261085eb5e821682f751540534115835e015a088c77b2771015e0888057187a0d0c61b8057187a04440d281b1171611646044057822204542268c0902f653bc61c840d00ae0aac0d18b8b04e215dc2168bf917a61c04ad58981109e1cc429086a3182d05ee08a8111089a302402b81a3171615fc3288270822b30dc0bd8115186e015c15582eb05ba30e45d28bd306271a9438092c3054504560888c37036230240d284f117150446088811518120c4c61b8327187a4fa49f8864f03462e2a193c1151812105c61d83ef00ae0aac5d283ad0876231c93a967b18590c4e0bd8115822a05c45c5811100ae0bac61d8ba518721a941d88c2d0b6a1dd485b93c4822b30dc1898114839f45fcba786af0cbe198433186652302460c8bd91350da21ddc3ba81ce8627044402b8ba505d630e461b86a5187617cc155926b184630b436882538eea54b208ac1a51715044661d805702225a646048bbd02f630dc08a882b187a105c1fc80570556068c1d78b8b094a13a208acbbd07f2015c15581a3171614cc3a28c23064e033c5f38c3d0742105c33f4111977a30ec08a8c3904a650c40b880d1171624644b5889b022230f441783128223015c155811109cd0c4e5de8c3902e22e2c48c896b24e60c4c5f387770262190425c43139872108c02b83fd089e0bd41d997eb17f217bc61e425398762ef461b81151872075c4b5927309fa30f49f893e90b7206945c585c1062630ec5de811518721b4c0eb8c2d0eea015c129844912e2240461186f723da17340b585d12b2d094e61d8bbd022a30e40eb896b24e613f461e825300ad045629381151876015c20884490e9e30dc5d28bbd0b7206941d88b8b0b823da48f686d705ae308a208cc3b186e2e945de83f9034a0ec45c584012da210445f388930eee071c3c3916a88230ecc2e54297a30e0a5c8ad4279abae07cc039943c822b5bfc61e408fa4ba181c3ef93370676141cae385ea80af023c60485dd17ce0fa408a805703460e845c58271082210c4214842d187a2fe45e982ff0afe30e415e82788bdf56ac27345dd822a015c204808f1812068c1d78b8b04e215dc218842d17f230f43d98bd30f3215fc61c82bd077646ba2bfc68d0a72170a08acc3b011e302402b81a31716181c2bf843127d24fc4a2a864f177a04545fc87072a7a104c1ca8c3902320b24274cbe710ca30b208ac057011e30240d18b8b0afe4fc49f4864f177a10c41f7857709d2101c61c83af17ce0b2436987ed0eee04522bfc08f1812068c5c583ef00ae30f420b83af094a2f9c3bb857f17f20bfc3cc887f246e1724a9a816d05b115fe02b808f18120fbc0d18b8b187a0ebc2528be7085206740cd864f177a139c3bb808f1812105c02b82af10f617f425c45778c0e12cc0c7804500a5129630384072c9612cc616813d22ce014c2524327880e12cc303964b027a014cb60885f0331014e214805306a5023e02b832727d60ff45f3882f011e291c5de85771716008c61d933706761a3c21281310eee50c4c14945526320dccb5d89292622149c96881df2766154c88a432780ae05c402b844d171630ec2bf8bbd0bba2f9c09892b30eee25c44568327174917765de8b8b0846015ca2a9829187a0ff446d845117f224a4a9e9311174a20dc0628c390f660b143cc90eb0306427a2bfc057171650c40688423187a15fc1ff8c3908960e242ee8be702624accbba896b079a226c5d292f917a60ae4bd045dd9716108c1ff844b071230f41fd88db0b972fe43cc91671859015e61b805702f51196a7381d525a9015e02b84250b7e30ec2328b8b080227d4a218c390712100421287df186e4fc49f49455185a244c1f285cb177a0a641fc96a30f1e459a2e5c7750be649ac61186d10fd625c4426959b0f1e60da2dfc4250ce511960d28c3680af139c61b805702f706c46044057986e30f402b8c390546260c47c86132b4a30b202bc05b186e06945c5841d0c2626f42328bbd24d6308c2f885b1187616fc5f38777122a0c7c4b5897117f249cc436884d083e204c40889f50b721c14381879107121f4c5d286a10c4e066c61687870b82222c0a4836f026a463c8e2805702f516fe30988db17f230b42d6877509120e6c5d245b18c1a25b2232c1a5171616c45f385bf08ca30ea2dfc5f30eee24544b888ad174a0c9c09a8c2c8b6316c461d88332f1e023a2d8c3f911b62fe461685a3a7aa166e96095728aef10049f5456f881a064a2afc131064d13a641595f50a6620845e98c230e8a) (q (ReplayFast.packedGroup 6 0x3a40b1c16330d523469f888409187039c17841fba5ea07ec2c748998f322f22410c41b11310a4eaeb8820843b481c91f4205840a46c48c3820720810816149821d040914c620f8530917f212ca92946906de1652410d4932ee62082452cbeb122a311244cc41d179107ee97a81fa8d7b1af489445498a92164a447c6670699220e21187c284cb0b7411683ff04c90cd619a826290f31f7c2f5486dae9e1abc32fc65f301d21ae211960b0772112a35bc62d0d6d2086a49971d07cd1ec61ce83a919f91bc69d094e68a9315243d8426984d2208437847c38336053c044426589621f0c132447388e6451c8b78203237d11bec0b8268843345e48e7820322a107fe23781ff041a086489f41ff83fe4592434c6292985215e7dd82668d3301ec34c484ba5ea575caab81f32bbe51aa34cd13313561a647fe42099fa608247e5482baf16062a102c20520392086134866b04c51dae2f3876b07c91d0e00083ff04921d0a3d2c2ff02626112261c71909850c3e0a7830e8387033cb3f87a50385206e7018e0108d237fa40cc2b517b51f363e6967e8fcf074c0e147e388ee19b440c42bb85a60aec1668cfa8257018409547db857631fa3e9c22d12811f362c193e88f87011c9c647bfac1632423dbc77916fd1e7e24b92428f2b59845c4813117c91e4e3ef822d10951e461d795b08f0b09a4133804b00ed1dc61ab88428ecf102c0c7474b81ae24aa371c3af0dc51d26b0583b68e7302a41c346e3873a0ea46e446dda76e375c3ba8dd083df10c436e86e3038207bc39b96a28e6b0e7468447318b5e30d21e2c3df2d090e1e181838686fb0f141be43318662140238fc7750ab90cbe000832e8e37105c20e98728e1f02c43874717a62600fc2684715a3ca410424891e887030e0453a47138e9a099a387c0bf00c117862f0809a8e1700fc08b47058016051408b46b381621aca381c6ed0f111bee20585df0a9621cc0c780bf02891be69e5892b0dce2102372c3db28aa01da36fc42d033a066c0a780828b5b1e6443c456da7aa2e222acc1e306b90c7e18f8b8089cf4f848d54489ae9e5002189c5ad0be21dd4368935312e225cc4ba890111ee23e430c85d30ba213b4ad6959685c31dd41ce848884ef55cc3cc839126f5039eb058313081649ac273842d045a06740cd80e708ca018405f9765031621cc02585e304c609ac1f282e112d209da273c31309ce06bca1885152c161b7c2b68bff18920e742ac96e517b22ffc3c3937907721b92379c26304ce197c7dc46e5a306078c5d5456d8a2a1b7c211819b029e49acc0294312c1615649358089017e234c09686e50eba15b437986e88adb2fdc2b68be48de71bcc36887750fd625c44ba890111f2565c2e895a48de72ff42aa8bea8dcb30d4600855517dd1b7e40385152c16185c36f86e507711ba65fa855517c51b962ac94308dbf108cb6889f505d620e2273c1af062606c4b058bf109ce1b7c6088357181e301c2aa855917bd1b7e273960b17e215642dc839d0f3255cc5ef897f180e1de44af44e7ac162fc40ce819907b6301c27380612c2a5d946078bdf0aab0e3c2aa4683898a5d94063808902a6018403b84e68ab313142ac4313a5f261acb05943108460344aeb819b02920c4c3ae81af034a108c5be8b7917022e3c1d881e30b720ae4341967f0b064642341cb79171e1a944148b910d0611248b8974f0d5e2e24330974c8d072de45c786a522fe5d3c3578b890cc2618a189c3ff035e0c4c175844b071206945be841196f22e045c987992ae6078c3324313834a2df45bc8b8117262e3c0f182b90e0249fc15141a9a5f211ec274883500ae19cc2088833105206a43418cd1199a31ec1898c568d9b01fcb3a46bf802a00240a246bd82ba43da12ac6fd0bc9016601f80588247006c09182548ce713a4306847b0fba108ca4f9615011515fe2dc97ca81175524045447b80ae15fc274847b0ce64b5428d82a730325fbc9ec81988ce7015c339857f835a15fa339c4e908f6103402b83570aee06b4a7786b90ce639347288da51c0a1c04ad58981109e1cc435185211c551ae621682708d6702fc00e46b1a5f2369223dc47b00ad1aa63b381290a9d1a862dc85c1239111ee0d7847a864b1de409a83248d2b39443cc8e048d071a0c67b82d11b7d1a0e15f82b71a8119fe041819c8ce719cc6d282d31b7d19ce15d82bf1c9919be41b89608ccb5cdc4bf4655872e5a1a328c37925c106fe30587df037d016e218878f0a99001e003805a8c7b0ffc175844a874f1a941d387d289d318f402b84e90c7a021402b81a102e2333a31fc08d227118f616b81ad00ad18e63f09316837b181c0de463180fe59fa02dc05b117d189e02d86268c5f016c493400780b6001a2e5c0d1021d12e6205857685af12e416b85ca8c3b10841ff822d283e4afa16bc05703420b5a09cc5b502710b5e0428527010a0b5c28d808485af333402b8cbb2862034430e8cd105ae17be38085ee8c3b50c40689337105e1bf42f792f718f517be36882bf24f21cbc1e183bf24f9177615882290f25173e1dd973c8b9712e402b857f8342328227ec97b265e516225cd2f9010a149c25c44d3880e15da25cc08502e2369402b81711c9a12e46b592a30a3638da25cc1710c0e102c9358873031e38dc04e80b1017e17f436881b528c210c47284085822a) (ReplayFast.packedGroup 6 0x169430c891b24e60a8c92981188d631ac430985f10c2e0a8c4c188f90c6e18623a5c35f1c9a494c3d0814b12fe4b94ac38e448e27108c05c88d328aa1bc6988819a87071e5c4234119a5f2365a056d2d52c2a046405680eb07051b6e0cc966b023919b62e0924e8cd31e5c193459b821a5dc4b0481a5195204340d28ca10b3617d697c8c748b3716942f888092e8914b60a5912c890f1e7499e4123ac2a1bc208cd2d5015a539c207860d0852118c0ab811902461b6c3a5445985de108c4fa984b0172234c0cd93df0e25109e1f583ed18cd10860d281af170d043697c810c862f19a433698a2860f5c1418b4261884e4e0a0b1c3b104c104be1d98420821b058c086812f11fa201c0d281af179e2e1cb7f8306825f04340b188fd0b36100422c96ff025e06bc150cbd917ae0c4c5e8412f82c6043447e859b08b2039cb7f86f72c161094a2a92a1080206bc2548731054231145ff82b3025e2eaa150c163021a23f4073859b08021164b7f81af0e6216e425484250336053ca1883f92b1e25cc427852d056617d4150979f06261ccc37e809d182a1a6c41188d3090e1f0c2c1813d0e2d14b6ac7897311ee25c4480852d18611cc65e18bc106262eea2cdc59b082116be212819b28621f7c20188290b7e039440f82990f520f9418a81c105e9166ea1880d1084a066c0a4960b01ce1f7c0d281af17022dec20c839d0b36100c41485bf01ca207c15586fd05321e3c9da83e5113e0bf4966459b81ce2dec5c886d72b1e25cc42796ff171e2de415c95768543166c44b9594825f078c1cc9181233a11248b9410d825e04340b181a5035e330c61585150956582c7458de91c3a155473e412f821a058c47e960b0c2606940d78b8717ea14546148c210b5e0b82086c163021a04bc0d281af19022f6c28a84ab2c16371c6ca8d9d0aaa36ea097c10d02c623f40738613035e10445d7851517b223b45e8410d82c60434150812f2862582c28a8423035e5dc40738c4911a21cc42548c35180225d42cd8555013a2fbc46e87c2825f184c28a81af2ee2039c2548903025e570c5ca490381ce184c6228c31178223b62d785cc8b3717c447c88ed2b650a860868163034a06bca1880d12ee2039c5c78b7b17261c0411482b30c260a82086c163021a166c28a85a10821166e08688fd01ce06bc5ed8baf17b2582c36b8bc929ca2f42208c1a5035e2df20f0cbc317662ec42aa8bba821b058c08684031066108c28a85a10336582c2278149071206940d78410821b058ca1880d12c16243448181a5035e5dc42cd984b055616e40868c01178a23445d68419045207844b5490d82c6243448181af2c16108ca18890b0b72043461a8c49180215545f7802b0f864f3c46e410d8be2245c0868bfe922f184c2e68bbb05c22eca485c40105de242a296c7750dae17c42e685d30ba213b42969596921b240c0b181a5035e582cbb8859b97262e045bd859b1721242e255886a901b184c404880c9207039c47ed77102c523ee36a93c28dd30e641e54307860e309c615822905661094374845918511ba618381d712e62254947809d28623084b0587c311a604f437448d19892563c5e246938d265bb2385c70b010d1ec63d880a1014631723d8d63316f90c961d7832482731de409c474191a203cc3a047a587e61e9219fc3b10f610cbe19f832e878b10141e242d78fca0b5a278d77109e112ee20f84ba9017167c40546498836192247ac7e509d1108616e921e866b4afc116842105ba0ffc19a43c987d60f22097c41d025d237e46f96a68c93052c324431b873a0c6a373c40d0dce2012183c0e717710706412845d081211b402e85df0ffe1b8402f81c1060d166e2cd958e91cb1bdc254963923a911b6204805d100111ae472986a800f11b4235800691e30e5427548ef88121e043ff48eb82663742397c6d50e5d23a602e87fe82c706c40b148e780c2066a1bdc3eb06f513ae1f784ea8beb0fe415992788957131425580b5015a037c32d44ab898a2374255806101be17820b1d60b02c617d447381a511ca23a47058e5b01c65a041c283d1029e054c0ab818b0bc203f472485551bb123a6142816291cf17d40b181a5099e23961428ca891bb101c09e818a8e5f0acc39745f582c623742fa85f12f6e133c64e48dd900e185c472883d034a133c46e48e5834a23740719681070a133c1e883db029e054c0ab95cf031603f437186dd076e561246ecc910b7204320b1c163035e2fc460285b90be20434ba18c10821b184c08648d191a236a41658d4c91a30afc1588d6e918706c46028c0f1822587c5da45e1833a0f6c2f0829c8e830b4cafd82c71aa1161638585848e2303f408b416382c6148c388861701ce210c153986a8e23058c30b852311a1077e0ef804b008e045a0b1c8dd0c2e058c3889155005620f40cc80ef010e61ac385c03d0e151c46388816311ba185c9f4883d0a1a1d34b088871125661aa388c19902c7237430b871101d21d048aa816310791d06388819501d2230c37183b702c6039c30b883d11ca1532388c15311ba185c3889155005620f40438845007a045cc35471191ba185c46180e70e2220f43a088e90a2e5d6447348e98c2e161c282987730d5239e26e986b081e5b0a388c3b70dc6039c3888431104623962c1918d0b72469246ec6172bfe066c30b884311a2)))) (q (q (ReplayFast.packedGroup 6 0x170400385b9035e184c27288db0f6618e45fa8c2105c230a231cc8db00a247fc31c925302961e844bf88b525ca561c6d886e91a5d18e66868d611b321e5c15691c689cb0bac1778bb918522e8461083f90f2e5eca22cc6731c6e3a0473b82ef05c2236c70b4367835e001c31c83671b9e379c5f1842305de11643cb89f51aae0e241fc91671bc10d9e2d281af000e0b5433683670cd2386a1b3c00709ca1ac46da8e7b083a04d41b346b18b4a19a2336c5a50cd230a231cc10d0ce65dc471b461d8362001c0d284212ee232722f8d77109d10a9606787092bde59fc21887df0ec21da451483e5046a5ab4152425f839a1c3412f805f0c72530438282348b9b0ab4bd2455b82961e84ac344e581c24f5a271d2e32b0d0a9e207860d0fba108c2d096d12ffe0a9cb6192d5077250f404a941e894b052c3ce84fe88d711a487d4051881602e4176805111ba062c09d80df0db50d8e1ca836286fb1d04b1c430d88ba209436686e125d900a620580b900510aa615e8c6e800f06c400342a5aa7a59ca0f6c3b32989040e1ff81d307665292003c1af000e185c08181ed054a0d5c18642a5820607b4003810d054a18442d2837d05510c36142990283db001c9f4814927e20434150830d0b4a11ac20096ff2ee21cc430885f10c32173448d850f1866241c0f696a288d70c342d28611021a001c15081a52ee22e442e68b7a886b0a642cd430d821a5dc402b42a5850a015a150c43128aa4fa49f887df08060394ae8829909c9040e00385f1021a0a8421a82a52eca3904235847b180e184421893f127d251541ab8149181e06cc60686d10c32246c48e890724ea4a9c3f5878f0ede022407496a3061a1f9c081446b800e0a94bb284050172076c0c544358542001c08682a506fa11ec5ef8357181e202c603437d850a001a152c1a5100e11aa150c0070fbe043430b842505420a941be97652a5616e42e0871300ae4fa4a2a953d094a077495080fd03d2234c12d824f129a61bc5d584e317450df6152875d084a1f7cbb880570b7218449f49455094a0df2152c5f1086a54ac38980570c22169430c891f109a0a949bc831a886b0ffc21281a50be25dc402b8b7f170218442d2814b05fe4fa4a2a861902b2246c09388b10f26104408c8b788543001c3ae8425021a0a8446d83b3025e0ba4ae884e90b7218441be9765086a08bc296437d834a17c42088b8f16f20df430c42a1800e1d741ff84250fbe17c4086866d2a565dc402b86110b4a4fa430e8619054224742ad927509c622941be8ba28cdb06942f8810d2ee2015c5bf86110b4a186448e88ff09e22e22014d3e927e224a4014818a8233106408c402188621014b3f80cf2fc25aec3478021042e1d8412496da8b375f84b5141d38fbe1014b4b822f08560c0c11881d303a201fc07596a30e7259ca2adcbd9188a2eac1bec3b106f914b607593e889e31de4c27437d923e2134490884f0d4a29a4b8197aa84c308cc130408b878222c43e440518172102cbb288730316118c2f1813b00ee5a5a003c1b1000e01440458327835e3042154cbb50b9a303a045c1af0116001c028832717be01440038407021a11ec15485a50c2e17043cb837d0fba183496a96c3012a5a5c3d98bf110be14b21bec10d000e014423d82a90b4a230a193c00700a2043423d832701150aa60d7808b0be20434003805108f61694b0486170f2e0df44208c0d101a1bf43808bcb055219b21bec797064e2f7c0318bcb180e5d144bf92e52b0e05240a5819b08522fc2193c7970b4a0b541938bf1181e0c4e21485588117001cc358051800e01440d7808b178a043408a86730c2216942e684f11891022e0d78423021a0454200837d188e156c5f79765186a0c4c62487dd0c1a022a2adc6730c2216942f88619123a49d42118915189215663ee860d2c2a022e04594e686fb06bc08681150ce616c462484e3186904661cc8558822b06bc0d28b9280a3001c0288515022a4be408c42a597ba2ffc4058bf68233043433985a5035e184c2f881190c3104560868673035e169430985f10c2e04541be861930560a9226bc7a12af10a96200891b123a49cc47f9253054a236c1d983032da220ac3a1812d068e1dbc9548bd1054630c21bec1af021a19cc08a85a50c2617c430c92f9123649cc1be8bd9054631121bec91d24ea246c939837d17ae609c5e3437d85460d7e5f5880b18610a961af82a317910456211810d0ce6184c17589f50712045403188db104255144bf88b525ca21343cb82a52b36561c0a58bfe854b2fdc5e88ba303c65c6208ac10d0ce6108c17589f507124be42d2837d022a25fc42682a486fb16943cb8327054a2f1cb5c895a854b1e5c9bc87ce823f03a40754119923a49d448d9273022a563cba28bae80a3001c02885a50c2617c430c891b25f249ccba28410822b5d145ec4051821a0452003c5f1021a14ac2cd81192ee258247288e590b4a186448e892111e6213c07192f9070a36ac0038d710daa17343978e5b0dfa4b54a73809d28ca0a942764007ac1239441c281492d020f441c68e0b01c617c430c891d24ea23fc48d890715e2549c05c837d1cb6062c72485d709aa135c36895c90fd604b4a3292a70ab60f043b980510f46047c003437da4ea549c72d8e492b9215141be41198b3614ac2f8810d0c265dc41c6874b0d62) (q (ReplayFast.packedGroup 6 0x4f4c135470d8f6a374c1c6870d194604c4703838f076e0a14420814321ed1ed6412870d0f69209614d838d1056549c40f83b707420fa40a1981321ee20940d1880d198a335c17f83250baa22a2415c70d071a0e841db8143302643dc42096e521be068cb78880c903f068c63e45adab560ae42d6470daa4e0a6a2adc1a3082e332c3cb85a92a8a0ebc9bd42a58c2a156a03fc82500be1024067807f0e1a0a9214dc52b0535205607e94e68c9318bc4aa877c89c7185432487a10296138a2d2c3f10b4a0dea406c1a3192d2026a73961527420e123fac1a318b11f9e16082af19f11ed60d18c8a895b038c0cb425f904a097a14dc29b095a5dc472944e78f32139a256d77109591abe443877c89cf139c8d7465787660c0c76e86af2c6e1a2422f44ada5f20a6c6d384ad1ba60e3470382851cae1f9c72584ab0f6a35b465183f70e0208a415986570f511f9e1c281491cae369c38086150f4220544bf92e52b0e390a256d2f905360e3470382ff071e35b41f882851cae106c6d387012736392c25687b58a3e38e2256cd6d04520acc3ec86d5099e35b4651870502fa12b23d4c3f72ba91e9e025803f227234623d1cdc51c4e078c6a4477387621dc635289328ec316a422e474b878221522bfc5a90afd0a6e3a5829b1d0a57b43b0474b8a3e1d2c14d81a3197916462048590850709cc141476988764d6420b8dc48e970a6c207874b2cf235e23a5c40f2cf20d5c16483eb05363a2420b838d1c320e5419b88c523fe09cc6d9474189ba0f9a14dc433071a5e1c14d8e230e82210474f87990ee21d823a0c769053710cc1c697870536358c3a088411b1a1e643a58771a796133ca7387b30eb6482a3a0c29b06ae1d2a14dc433071a5e1c1f586d505920a14c0f843b1196213c14d81a32f3e1494658429b850a10cc42084e1071a56449e5829b303a4f2c2199787099e539c2e0875b241647cc2d487408ed30d5c3b0c1a319a518761f5861c8e97068c6364741affa38820efc40f0c1a568c0ef445d8f2e4decba241c182164fc203fc8250986070202fc45d104a01fc9e087ab00bd0e2e1f7838b048657aa141c8c50ca9043e458889b0e02078c4318283079a0344087835c8e63105c437472f80aa0472391c701057a476238fc5fd2abd1a4e21593152a961a4c411471387465a1a37fc2cf057a33e206ec22f01b91aee1a587f52d2508ae26a86ff0d9608ac35d47059ada02946514507ae9e141c35744f98fba181427c86868dc30e44a9f46dbb0520524366c6150f2e561c97393d48b5b1c042d64691aeba4aa2336c69110ea489a335c5450e3d00ce20b80328cd30ad43914661aec2563a2e5c3fb0c2a5e521e1c3972b5626144668981114225fc45a87992d0e0f0c1e097a10b960d8231cd5e707911876aca964106f518462048192854316bc15040f78bfa1b442f780f728c116b64c088a112fe22d42d645f191aa1dc4123423387aa08ccb6145a58baa2312028c4ab00a116863cb861509ca5d122bdc62309f314242be436b89f21724a30426b86d609aa283c40d0dda1984402447daf12193423e42a7883a0a9a047c82f06764cdc3ef8607011e1d7c283857a861b215c1ef888e84bf5644370837f0c1a117420787df085601fc186825e886b227c45a86e8854b59fc15287b481cb116407283570c39108621080e58c2e04342d080850c22039422c8007035e4fa45fa8c291842052421a45a181ca1164003810d03620694bb88c9d1c7a38dc70080290f3a0e7471a933d1acd10d63ce839d2b0e6244acd4235886a08d2296c61d0a5a0d5c22c452d821a14b430e86730b4a039400381af17ea2f8c614839d0b4116c6b0c89228b431e74498452d850a1162072c4590fbe001c30e81b1035e4fc42d0840706065a5c2368099180a14b41d980e48b43116430e8357035e001c0868617071a02145f18c2910163082236d3e908c64fc40a68157039b237406f40e5b002237203fc82508ba11b431481cc80bf1e9c03f805f11dd01763ef84092d2e20a407283b32cfe1b0c3d5807f00ba23bc33596da89af121c64381351971121e09881331bc1073638681cc88b3001c0568459036238fa22cc007015a06bcbb88c2a815b001c086861308b202b40d88e371c0216941b385451c6902b60038459015a06c40d28313193911660568421800e1454210438387620e0a056c613000e04340d881af015a38dc602838d1c02494c0a587a112fe4b94ac38e34815b06bc0038613021a02b42f8977117ea494c0a587a112fe4b94ac38c20815b06bc00380ad2ee230a2056c0ad000e10840d784592ee24be42118613179e55b44be927503ae2ee4a18819b184203a4012880b2eca2f8a22cc10d0be102b600380ad035e5dc46134421aee21082153c7012b5102b6056861d08b206c4153987888b360140564367a4a6052c26b40ad800e0d9c05681b1035e38fc2d08c2a815b0d9c30e8007021a184c0d881af08b20a9c6028e35015a1e5cbdf8e00815b1f74a9380ac854f20cc2d882a688b319cc2d08e3686cf06c430e8007021a0d9c7418e3f1d16100422c8de9035e30ac73e842305de014446d844b1afe38741c4848688b304340038e83101639f21b3c61d08b20d9a272c97f25ca561a22cc61d035e184c003810d0b7211642728e3d180a38d4170838d1c01139630e810d0c2e) (ReplayFast.packedGroup 6 0xdf403c986b0c2e0d5c42186a080f361ac0d984310fbe185c08684c52c02136430580910bd6162403c854c81871e5c34a40b38f3a3002015c02b0a3e1162015c1a5036202cc01580f90186092207cc02b01660394c4c861301f206bc5c785b90546260c47c827481f300ac05980c388fe0392059c02b0c2e03940618c111952147442080f905ee0df405986a0818700acc35861701ca16e412685c10c2e1474061884105ee0df48e4424d8c2e039430480e704b214741268590852f0e74bc2425981ce039428e837d016509363648613181a570c5da402b80560934c35861304b206bc60785b92c16301c1708bf084b30394305841d09d206bc607964b180e04b400c424d80560c9a0bdc42313ea0ff4a18819b28aa03a407e88d331e65314b8a408584a20432015c42301ca0964126808502f600ac073829a805713a414b82eb0846236ca8f802a852f06bc5c88b7b07f25d144be92750ad9021607283fd04a2093412c89610c2e0a5c042829b835e2e445bd83f91712168c9d3429787fa108c0d787972e8a25fc45a844f03362de41d981490dd22e02126c25901ca185c41c824d052e039c274974512fe21340d78b8f07062de214bc1af171e2e442298b7a84eb18640d7987c84b30394211817b04910946305949f02f20642126d26b2dbd09260d78b92844304cc61a40bd872e02f20f4c43128aa4fa449481e927e2101c8f582211279090e15782a8846b10c4a49970d0f5a055439c40f98c121bbc2c840bd8f3a19ea03cc37d05ee185c262810d0a3216e4b0084d90b8e022411a949310825b9413a80bd0e3201e2059c51d05ee580430b84c50a3208d404485b90b8e57fc42083e72d6602cc07c4235821a185c28c85c70b72472428e82f6844b0ad41c9873084431f7c489823507c9086e3ef8431019e59fc9f8821b27d1086617f8419309a5352104c7770f9e256c4ae890724ea0c8a103c209040e0884848420d90720a02039c51f00e507fe214835282bb21946c040e1841a40248b1820f227901cebb880731a0a0a1401081ff00e60aac07082df2da633a46a38d191a623524b8b83f10431038601081ff00e60aac070410f8486231a039d77103fe0a1415580212e2e01cc6fb8de31ba637e41f785fd049a289a039c1ff2e2e057414282ab004201cc16f96d31b1635e46c68d6d07ea0862039c1ff2e2e0a14010883f05560bcc03981c504b2043c184838d076a0a5c112972a821f5c5c010883f077a4802039c1ff2e2e0a14155802100e60c241f48769118a0e34c0f82251b663a1470c810f1d110896c0f83e90ed2231c93a88c5004208947508e9d1b86043c7124073ae2e008441f83bd24020ef4010886900e50896368986082bb07fc14282ab004208dc37b96d302ba0b8c11282491bee378c6c88df51bf20fe4153958e8493008411b96d30dee071c41c9168844b53c425e82810e7e1124105415d804208dcb6986f7107e5c5c90083b502ba45a40e38df71bc6374c6fc8d55043317f4513415d8f1a1cfca78911924aa41b40ae820f22620dbc8ce41ff85da0bbc17381ff004209241c683ce83ff0b9c17782ed055600840ff8d5b04a235b20ffc2e705de0bb401082192e2e07fa10cc38d00420aac17682ef05ce0864142839f07e21da446392750536071c14f82251c32078c3ac8296844b071c1f8802104320e7c3b488c724ea0a6c20a88cb111a2314458958f1c4a5be417f835d02c20892128cd4f082a094214fc38d07690a6e6e1958f1b6509466c586ad1af108666b681c71ada086471c42499a8e33a468c8d3109d633e2111d03b02d243ca089c11327e1086e14c973a841b0834101821b203108368cb820120c5082e128820b041a088c80a420ba326082c83040e184920382128d1f52076083c8c0424d9bee1b446fa42499a8e34c43688d448433369c72a8229035507fe6fb8d5b1bc636442758dd281c3351c68c8d051a6233e420a83ef07421c7a039c6c9108601ccb8b940b22b647ec0ff821b03ee01ac82040739a8e3464682856919f10156ba99208804f04849bf4021853610343ee870d004208b416f802701c210b4b5e834f053e4a6c05b805500e610fa010d77100410706808816921c100862958020828302dcb54402182825e1c14d95270dfe07041dd8021101a0924182918725ea577c0f996b100e6165400490412eda1af2010c70d05365ddc0e180210b8215fc8d241c18e1a050414d97772a4e10341818429046218c40e0960b0ede5e1c3da85c10afe08648f98133067a443a10cce430ab63a4a0e0c14105361c34bbb8303081a10a43ee9697045e1bfcbc395270ffe093412891b1069a0cc40e0836f0959070621482192f02503401f81c086631fd468c41418a560502182c7b32ffa17042bf91f082835e1c14d95270dfe21040a0838d07765b948b68249903e20340f196f1034634620e0c0eb070d050642081c1071a5b941dd93e92bfe0a6ca93870d02821fdc283830504920cc2182c6bb26761e9c01f8824828321049f495ff0e1a0a6c0a081d10492140418280df27e1050642095ff0536549c386840d2e260d1c1a58141007e02dc1e287fb0a0e1e9c412d1390fe9207e40f8da6901b203470346ff904a1bfc6e082b51a8920966d38e5305723462386d7710e191ed66698c7d19ae3164bc68cca8e1b4be4295870c84d7))) (q (ReplayFast.packedGroup 6 0x1a8cc1045d5800e14a472a45c58c9e4fa21d5c3ab07322fc22dcc2b9056a3032162c0cb05ea2e5c5e78bd7175e1ec4162909a8b6f442c8818493222116c61e895048b57001c64b81a71c0d0da600383688b4b001c66b81a71cad168e303964a855f0fac6e68d931bfa0abc34043c987460b243f686d30822060c1e4447f88fe31aa2c8d0b5020241a210ec591043a481c8fb87c524ad16463b7892d240e49043e591f88ae3001c6b68e551c724a8c6d3415d800e356c0ae8d8a8adb001cb644055800e1e1c02a4537800e35b4aed8dd2896f12dc00396c68a5b001c6b697db1815141e0039716896f001c6058bbf055e2f52237c46f1a761ddc681446f8eea1de4683420d800e08321e1c007269635221cfc74708dd0e4e0038be918822fec2178c2e8363001c5f481b118810e0e8e2810720b50d26003834886ff1b4c1e495e707250b1e16386d701460f24ac7405b9086016a1aec5b106b90d9615e83c2864f0abc398431f8b3a4d942294313aec21fba171c007185d0b860038e428547001c6f542818332066c1e896c084ef0e442ea4243820e41ba0d8d4ab185d06be00385f081671e5c05941a5800e5da208ac5450b3a00b2072c0070501016e0038247181500ae00394ef06fe395a003c1b1034a0394003824325f25dc402d839f022a00ac0d787e504ee582c35884e88487001c2fa852d01ca001c1718c8300b632a430985f3194a4fccab64007a5f2090c283800701ca06bc15186732c160e0a151c2a30d620392151c05b064d09de5bf805b04ee2e4a072c1af0a5a0392121c05b05c1039e1b2895b12ba49cc455958b102103962b6824301ca5dc497c8b8f16fa001c1518701130222841898b8105aa015c073943101a20c7a189cb8f16fa0a8c4be88ff000e0e7cc3e960b0a6e015a072c56d048603945c1424380b60b841218507181d090e28a84b705c62f7c18980572c16090a189c4b705c62f7c16a831317e115b60d7805b0b2215b42b8859180b62e4c1708c108adb396c2b68cdc8ae3016c25b9771195114de5c487b7309d116611682dd0ed90c1e3ee83068487016c30b8c0f17e221049e585b9048510861d4876085c3021422c405b80b60b821c1cc070aaa2fc202dc28500b60e0cc35405b86ae016a1a1c34318620b1c6c1434385a60b245dd40e58a3e039202dc4210706185c02d8342884306bc0d880e506220e0c30b8c0f27d20ea429b87870dba210cb3f973924110e0e97c8383001e03921c1d771035e15c42f98007073e1084b7f81a527e203440428383068616444b5878f09d2226cb5180e72c161bf418f459190162e222b8c421034a02145c8456dab4203922b4d3091af5158615f82cb05a2337a2add3bf0f1a06322a6c53111d515263cb879d1c1514c60988135193d14b628e80e48a0f02ec07244b785c62022256c71b1b561064705448587de5582240c6b524310d4e2fc835286131e84184447f8b3a1202048c5a90121030e40380c284d725ec135447d87fa195a22ac3a30b49114e2fc866a86cf18541b3442f8bf2558a208c7770b6d0d761f4835c836710640d943e78c2a57c21efc3e90e250f3e2dc97e6878b001c6c8439f8622001a06ec0af01b9051638b8144802f1f8400b439387d2192a1c1c91516fd00c625b8030862f6264419831708ed08f61c19099047a42221c1d15f0db247021aec413312d0d4e3bd94ab26ca15821a7c0a517650d36c44894a86974be45be4331ac1619ca191d60b08f50c7e5c78b7b16fa2e041598419276909de18f8b9084871dbc13b402584860092184c66524a50c163cc87d085c70c44170d2f9000d0b7e3ba82a9a6ae16aa153c6a517450a86217967e853f20043a68804841f45d4816820f23990a6e99d956884eb5e2423e864d0b8a183a12cc42d2fa109461638cea849b0f7c1ea97f084931e3cadf41e98a92163a0ebc0fd0315073e1fe853083831a940e741bf85624ed20d9c229055a56d2056c40908aa23a201ac03510b1009662e82c918fd001e0d88025015a001cbb88d8e800f06ccbb8800683675dc40d940ad815a009421080850821001e0038da08367046c0d28c7482f71ecc92740ad804a06c40d78bca804b009414280ac804b02b4bb880250362116405680bb034a320a0b3c0a1013e355a08cc88b0c4d02b6012802b015a00940d881af17be14b42008925037d02b601280ad005504363ba8c88815b00940d8810d035e2fbc04280ac821b06bc5ef408588020942015c1a5035e2dfa012c02b050a009203cc3cd023100960158079004a021206cc79d07360f2cbee87d0804b4fc4074843128aa4fa407381b307fa185c0d785b9034a04345bc83b102ce0ecc01286930cae170406c915282cf2de49f493f12dca24a44a68b810022078c2e081c0821b10c43ef984101c903e61cd955c8123052c3ce8570810b00ac03c81af0542021404881a517210246150808527e24fa4074810d034a4fc406881b316f62e3c07c8b8107f20acc4b58419073a226c9da86fd2d461e3c048410d87fa1f7c18183b309760094bf882992d5a1214be14085a7e203a4218945507fa1f7c042984101fa05ec1d981e881f32dec0eb8b8e8123459c5c440798056185c03c80e730d64fc4074843128aa4fa420287df06ae5d9407e854d02ce02240ee802503165aecbe6824f115e4ea203cc1b305ee) (q (ReplayFast.packedGroup 6 0x4be4481424f900e049c2008011010a03cca1896c10bbe007c1c485ed0846066c28a960b02e224ec12786990ed1093e49d869907861ffc3fa82438b6a0b7a11fc2433095049e40380110846066c0a794550a2a05c4200870f031608fcc2581270f0908fe08880110a2a582c0b882dd125a251c48185550d060f12088c807002250c4211851502e21f0c088823f0096093c1758004849f108c008819b0e1e14540b8984b04ce049e3a688388223108c00894310f8600f428a960b02e20444423882b101a15544468127056e1ffa125c555111900f601f803d11a5044600881710562049c21194310f86145408889670f0e40b40b4810121d2011484e42438a2a05c441c4111802205c41588127048608a4200808501e6108c137819b0a2a1124088938105ea224c3aa913884870044b0583b92da1044639c87f50ed2044440441278802004404280f328625b042ef84230f8609bc403817111ba62049e7804700b21144b6888bf048e1d5c286852302be0e0438d4059884650c40b880e928aa03f428a8059000a148c2e383cf21ca05a48124059a86203a4211945501fa14540b884490cf2171c291800480235dc402c98292a7a00441c18401010a217c267818a8023016421182432ee219cc97c805902e2049c13c98292a7a25341258149129e252c39883992e7a078c184866b02d24fc400890de8497133c11fc1710496234a093c423033610042118059047e02c4bb8867325f205c4a1881d500de527c12586b31226178c09382e304b6093c2cf82792ec61cc42e0986e8707016421182439252066a11fd4550a9d054612191da80b3108c0cd814d02a24f640a681510ca205c4232805911a61acc9e7823e8447088c0b9816b1fd508fe2e0857f0cf20ecc4b3878720b605a4885420d928a1c64368893080b30544232814d02e20164074808901fa00fc07286331071016610681d508ca5dc42118171080217042bf838308a2073cb6887570ea2224c02c89670f0e0dbcc3691612162491411f87fe87075dc40a881710afe170423287590ea6007c46d836f27be50d44b3878708e60e0c398420d83aa05440a6842308020834c5887590e9a1e12106d77102a250d4319846502e203a407e820c8c67054423281710b8215fc074850f01fa5a8c4b3878706e6416c0b991ee8a9f1bc40c544cf884650c4008819a849702c421180bf11ce60a4075943128aa0564093824b049e612c267882d0b8215fc0d287b3221a05a482e85232649133e090943129ce007c0a68423000a143c41196bb115e619c1dc412788461004a18819b024e00441f285e3293d0e1e9359902858f17e43d342af9256103ca6492d483ef1f7420496970852131c302863b0c661b0436287af312617ac9de854f070e00540fb415790de055c6fd82af09f23752157c2c71be6055c6fd886f034606b46468beb0d72103c1ab95270aee0abc6ae42c782ae37ec0d181ad191a133c5f5415792da37cc4378969191a05c46ea83ef075e37b42fc80bd0eea4f540198dcd12e237f4214857712024fa4a2a840b255205346ae812d28b2055c1bc8de5058e2faa4b6cded12da1f944b78c8d028604cc3c38775223925beb05896d0fca21bc0b887870dc60edc3ba920892db21bc4b6882f1baa0fbc1d78ded27aa25dc46681a3191a4fc42e28d5d035a0dec5f591ff1b2525b63f2886f12d232340b8883a92d306845f581a32ee23752003c00730251bfe00386fe8fcf001c3f347a3800e1e8a039c00700e5008600380208e0b001c382426d800e09b2002c007000912fe00384be91ab001c46a416f800e05ba123c007048d259e003975292c7001cb69495f800e5ad24abc0072f0d254e00396be92a3001c710494f800e2fea4a5c00717a925260038d4e928f001c6e14945800e30fa4a1c0071d3925060038e869273001c66a4937800e302a498c007184924b60038d9a924f001c64b4925800e372a491c0071c1d24860038e06923f001c712491d800e389a48dc0071cc1245e0038e78921b001c70f4903800e36da47ec0071d2123e60038e9291df001c73348ed800e332a475c0071cfd23a60038e4a91a3001c74b48c3800e3a62452c0071ca9227e0038e38912f001c716488f800e394a446c0071ab5222e0038de2910f001c5f44875800e374a437c0071be921960038df690af001c6fc4855800e2efa423c0071ac520ae0038d8a904b001c6bc481f800e35b2408c0071b1120360038d809013001c6824805800e33e23ffc00719d11fee0038d108fef001c68c47f5800e351a3f0c00718d91f2e0038ca28f8b001c66b47b7800e32c23dac00719791ec60038c8a8f4f001c662478d800e2e323b6c0071a911da60038d368e8f001c62c4739800e34c2398c007174d1c6e0038d268e33001c6204717800e36ca389c00718f91c360038dc08ddf001c6d346dd800e3a1236cc00719a51af60038e8e8d77001c71146b1800e39ba356c0071cad1a860038e9e8d2b001c7444681800e3a82335c007188519960038dc48caf001c6c6464d800e39b2325c0071ce1189e0038e5c8c33001c60c4617800e3772309c0071b59183e0038d728c131adc96444f9889a60a427c94308beb001c3ef883f188230bc5f4877b1f8d17ce31084d082134de40a187952239033660e93791826033460d409381260424c1245f18f32) (ReplayFast.packedGroup 6 0xaac5fe8ba903c653d4374438b928a0e2c2858c0c871725140d18b8f0707101c25985a327e207549f44335866a207c15e894883b7012c0ed436d914a0af44a34345914a068c49c433f857a068c389433585660b24377432da0460cb48dc849f23750cb624a8497237d030e06185491ca10546294815086430e540d18c9282a3054497c861285bb1b4c1fc841305920c820a8c0210d620e34491841905ba1edc0a88897057a0cb430782290da60e2c30b811b11e2189a196c0210d620b743db8151112e0fbc15e838d12461064835926b0bda189c3688321872a557a16ed7710346225a14cc6a30d4a3492127c39d0be1090e1ce8298841315141b341159056008442a40d38c2a1e5c2d48208804b1f8408a802518c61a1c63881f70eee0c4463481430f0e16d41b6402584860b7463781f707420fa40698c73082e47fc62e802506ca207412742dd81a631cc20b811503ee1f84346853318e2319c2fe891512d649ccaa28c6b035a582c5bd8c6123fe1b8462e42a988360d9208acc69055207dc0698c730fc204d408a8c6f106e20c46318c71074210bc019824f98c2582c635411583ee31a4154859701a631cc3f081152c1616f46308c65072217c41278c5d18c647fc12142a983ee0c440698c7318d20454b058c6102861e643bc8135223e21c488e411598d207dc09a80d318e631ac30a81f70fc211fc08a8c63089a31c20fbc21725f20c845bd982303ee31c463485f905b907de62e82a901a631cc10b8c63082e317c3f087dd081220c4637836518c210a4b05969703ee5ab40ce43218a521f8216fc7750bf25c3a154c7e1055214a45bd42a981e6085c62f87e105be0aa4638860508122004976878118de318c0698c730fc2146c97c940718ba0bdc39142a985be31bc0698c730fc2146c97c82a918cd0b7e29387e085bb085c63180d318e6105c019877518d621ec1cb960b18c10aa607b8c5c84971854272957e842f1f8462f821701a631cc6358615305205243cb82dd18c2073c41b8c6f0552034c639956d04950b7662f821701a631cc63587970c2a60a40a49253055325fc972958718d1085e634821718ca1f84b058c61305205241fe84232862034c63985b3049e0dc42278389053231c43ee80d5294e0cb4a0b83e485331e6420d8775052e096e8b3874b12b5093e2d980d318e61f8441b8c6f073a17c4125d2f918b9085e29087e081a71f843ef8431049660a441793370676008ca18868f18e20a64634824f0eea317c0e783fd18c2034cbf583e5042e113c62585b518ba0cb42c181e3231d093e3f0824b18d2008c638833b0f1e0fd41d491668497318c1428243835a2dea120d12f07cd08ee0d0820d80221d1a0e5d2f90395082e1fb95a7048907f6bf282e281070a2cba0808283975dc40c5c011269104fe0fe823b039621dc944827b027e0afc312856882f3319c3698cc082e331bc47d8cbe828b12a4a53893110aa1b544a240858d46514201ec3e100020d1200fc3f104520ab40e38321048100460b880112c16021428a803d003e0514b7f815112621c6417188550bfa253c25f839d048505460a2890b002105162119681007a05c400885150e32007c42a83f9128a0b8cb05894f0e620e64bf2401f807a0044042842303361454b05817108021c3c0c885ed2ee2253c38c82e30e620e6400f8945041a16d43ba86a500b342dc3f5401f8802108c008819b0e1e06442f1818b28aa50c4175801f02a221aa01ec42328aa1004079976300220164b7f8171007a0444200842303361c3c0c580f3029e0214a1885152c161f0c341804b12ce1e1c2a0850d0a1e19142c181450de6112419f903d0202429202cc171007a1004211801103361c3c0c885e303160164079945528621454b05891d0d0223e42aa885702a25d8c3b6807b066a09e4b9e866482232584123403d80b20044a1880d10a2a0214b05842302e2100401e824708a25bfcace82ab0d2a247432b86810cca1e8c20c82292bc6177201ec08500b214540b88111049e5bfc4b186f7027e00442119455286214540b880e90f8600f4105817901fa092a127c6950cae4a8c340424b92ce1e1c2c8420b84461124093413f857e0ac44084127a1ce05a4814411180b20214a18851502e203c438b894712921994ac786d72dfe25cc386884f2a62201202cc0112862016401e888280b30444008808508465154a1885152c1605c4200812700b204fc227825b0416258c37b822301d203f4078823f928e24b42aa83c484170b943aa874f0e2e251c4a48279100a1b5c105413f87121124123959d125a251c481813f129101662008011010a03cca1881272d82178c08888070846515428a960b02e2007cc25823f04b6093c02c81790e9a05444b387870faa154c423824b1055054607e8099065501662118011033603cc093801f049e01642c185970222612c12d880708020214a1896c1047e17b4a2a85152c1605c4469939f0092054415482dd0eea1fd216ec07b05860852154c775105508567f08557204105461c4815130be4fdc10a87530d3108561e187ff05521fd20a8c151078601ec33e902d20124fe410a9062849f108c0cd9431010a4f7cb7988d280b3049c12784230336007c9fc811104b605c402c87ff0b6a61ba02cc0110802612c403943110d604440b880f1100a0b0c02c425b82e2))))) (q (q (q (ReplayFast.packedGroup 6 0x19aca1892f92c16066c068894b129e05240fb8719097e0a1c42a82832d060952143c1b30e6107de4a780110f1a19ac21181f70506215439884bf036710d40d9428385d6095639885ad01a507de1fd83fd08960e2425f8189a2ce0b8a0c1d2f912ae060c0fb866b129624dcc81960b098a04f4341894f018e022403084b710aa067426e85e107d608a41bd83dd031223142f588630b0e09520fbc18311aa4cccb0580bb098a04f425b80c7011201840ce84dd0bc20f740c481ad0afa17ac35682e11242161c2c485e50b6a1e643a291c68307060c0fb84072665060e0c182738b6a0b8a0c1d60b0306101cc814183830607de99994e7031e02ec30581ad0ae1060e17184bf126e255c0d182df0f1a539c38c4141a0f241f4246850d20f5047649b894b129e19ac42a8455110d015641e8054821f257c49b894b056a1cc205bc93701c6524c49080210baa043c25580b6821f24dc4ab80210baa1f2c1fd80df0d5a038ca4989210f32459c17040df81be24dc03c852b111d037e99980dd850a24dcb05892106ae229497c81af0a3a15c405d80b7816e21d205dc683266502de2aa82e081371c8403c8937035e640a03cd77100f202dc40f809b017603743e5811b09560e34142889f11d2248433086ac81bb02dcbb880bb00f2207c1fc92f90dde0cd448c896b050a0e343568273124102de0d180bb0e4201e4bb892f9066a026c06e8415071a037c05b8927050a0a0c3e240b7813602ec08d80b70bf217f448b40b7813602ec39080792ee24be419a80dd082a0e3406f86d3016e0fbc3f882dd12d625449399729050a247206fc3ef062200840fb88470236258c41283950e3d037605d809b00f24be44a481a30e26046c38b85fd05ba0e3449640b7817602dc04d84ab0346582c49382c705b902de04d831100f212ac0d181f68137147c04d40af882a08a4087837a813701e4bb880210e424be419a89630dee01cc010829480f301e428f80bb08e658ecbb8816f25f210f444f88750f9614d41fa813112ea21440c29681013a038c1e883db023a098c14385b080f301e406e80e302de5a041c283db029e054c03097350e5d01e6bb880bb25f2147c1428473013601e405780b7070a03ac4a9833f03460db4238409b8dde227c35688e90b961f2a03cc4732ee21c84142851f25f20e142028021107e05bc0a480df0282026c0a686ff214243b40c180790f950506202816f02820744186826281bf1014010812101360024363409b82de037c04d811d00d20072239c0b908ae05bc07183850a4a62a408e4471ac760fbcaaf86d103461ed221ec1a30879076e0ed8456887b0fbcb1d87130f6a1ec415e84150da20e84aaf436d872a249a05dd2f900421134bb880210e4211c41b68807107e251c38091d9274a0d1401080bb0a4a23f423b8941148210f2141c3eb050511c60b7872108e102a698180a910451136142868081b316a406c443d82a21932176c3af0e69080e101986c85d31054134416f8a520ba41c683bb050a0bb4010883f0a4a05ba03cc957068a10040d183ef0db21c4c3e2892726b21c0446288b100f2218a0b7c6b512ae05bc8fd420382da05d47ef8fe904063f72200c7f703461d1a134c5f9087908be1af8e68813708bc057809b09be09a21fbccc719b2336c1f3c5b504850e2e1c58e3b07460e2c71d8011034232fa1d1d77101a50e2e1c581ad01a50e2e29486dc84830904aa2435f81e6068c148432f82ae04d4663429181a60e341484327a25e1662148c0d3065e0a444718cc7072a034c14291ff2a8636e474a8d8307d60c9a10ccf7304310cbe35e829188660a44294802112ae210c35089432cfe1e3c33d42918b3e1e5c12582090292533c47142118042250a069c94501a6311461881f90a8a08446238291171e103c2bb8bfd0b3a0d9a148c1f90422311c30a894501a631142b1844d181a105c61883ed0f2e55144bf92e52b0e05240cd842d17ae19a45d4421181a631144a288272e022e3c0fc8563089a0cba0fcc94501a631140fc84f9181907e602b960b17fa25140698c450c0a30c43ee84330b6a068c5c786b92c2a0d5c96a8c470f3207e4030870f012e0df417b857d0bd616248e341f981a631144a2860500ae582c0d18b8f29ce4b541ab9615075e10cc3ee819903f21484044821118360a4416d813b0a9614441db85950c1224d2069c38b02ae1ddc0698c0d07460d7c3f28c310f0e17e4b3d920912e224041db984f07e10e2e1af8c3101a63034b3d8971109a1dd41f78945075e068c2da9167171e1e3c269967f17fa5e14623435f86be2ff41c581570aaa30c21c5c0d30fca0e2c41d435fac16015c4a283e7171e134c1af43e781a60cbe0d18c0c81a72514c14801102922e3c300832f02ae04c41d4877707ce20bcaac8c4717fa034c1f8d60b00ad0f9e19781570eee0ea40088b8f026218041f3955917f90f9e19781570eee0ea40088b8f0262108c4a298292c16015c2d495c1188e0cec1b9844f07fe2f0432083e6865f30c41e18c473052052419785b504862ff2197c3c3188e0ff4211943130520c0c1d9960b00ae0fc43b795692fe20d1c0758099065d0fc63cb85a900222e3cadf83b117510f9e28d8c2687c30ea4069431d8c0a0c7218cc60506310f0e4a2833b0f1e20bc99a86fd07fa60a4a1897eb02924fac0e780d117ae) (q (ReplayFast.packedGroup 6 0x6740cd80e905460a1c29092f9002e0c3c29386f7062e1124158838b058e1884162808d009e158419642b1805a146cb40819d033603a41518287002e0c3c29386f70a420ac4162c02d0a4e5a040a280d3033a066c18b844901d20a8cb0592f907ca142431085eb0ed60ca4195808d1096013c162812704060acc5ca43178af600b2158c02d2d0206740cd80e90546149c06592f90342009405086f711f642e4224909b05620b2c63f430f805a5a0497c844f089620dc17a4243998232e464a824319850c3660e8bf3182a090c60f42c79826068465542a38c0e193cb614287805a06740cd8295002e149c2848289050e00b40cd819d0a120a2429398850a425a041f2851b062a61c404686b504ea00ea14fc48f21f50a5601696a3019e1624284861f10f10a1e41d82868513186c2be4287a8de188a084c7870211005e97c802d0a4e1484b4080172d2e09c40c984f90ac609de01d81f783ee1e441d7839d047f068464841f783ee07e40d081ad194907de2dd81f7035a085c0d08ca90be2324210bc1a118e907de0fb81fd9796068c5be41f78b7607a60f48c110be22fc20f4c5bb037e17c40d18b80837f068c5c94017805a0f9428d8017037d070e06581430dc60edc87190970f2a028426b41bf805a1814b05819b0a4e053c0df82890c5a18ec2304017805a181400b819b02aa0c543b586210b19005e40092ed002e1c0a0dfc155061d06ce1ca83a1124902b643a88a505c21554490405580aa1bbc20e86ac80ab105c20a8664805b003c0088957005a02b402a81b308b60d244b38787076e148c2e383cf23dd06ce02a8357001d0156016800f00222354291800f00aa1834207802d0022235414f83cf0b8e003c02a801112ae00b407980ad2c0e06ccb05887123e206fc0a981c300fa1c2c81b41c38c961e6449141bf801e00444ab802d01e65a3c0f4858525ea40dc892807d124506ce056800f00221d2202ac00f0022255c05683bd00a902ee41e89672b05003eb05800f027200b405d85550505047611f8902817706843d3400f805a047449c80bb0f6a147405687b101e6640c97c960b001e06ca0c5c1330545028605080a3004902ee01680bb0272582c12a818b01e206fc999802c837f00b412388290367108c0d08283269a09fc0cd86d908321e640a495ab273213fa0c5c0bb005a50c49f888d482fb1c0427340bb805a02b405d81a10f6104e605687b1023b068401640bb805a068405d87cb1272100c419811d05d652e208ed60b005a009405184e101e6032c0568927039620cc1378403041a212c088d85d03c6071c84140bb835a00b60168079017614ac10840bb805a038c056852b292601e40ab80b78d76155435e402d816e02b44438719017624dc08880d3005a24c44e38977119a4be41ef894a805b04440568887017624dc05b871903461e3426c860b05c61e1c09a85b5005a17d42a14111822214744984111815a221c05d8937016e1c641d083f50bfa24544bb88cd25f2037e4a5810f26b102ee05b871900221e3405688870262582c4a782ff071e5dd205bc0ad0042221c05b878d022202ec41488330cd6034c17185b50ef2037c4c28965120a0a5c09c894f0ba25c24ab6894a8223008405b9902817702b40728021016e1e3405688870262050c29180ba81bf214c3d2960b129d02ee01082e30b6a626449886190b8e0c5c23540b78042004449b83570cd6105c0568887074202dc0a48155129e12fc17f8361116622ac19282e2816f0084008893706ae19ac056888707d20e84b47894b2c1604744a786f904ee1dbc454895b2f0a05b43dc40ad816e02ec05680210862037c0d681a30ab21e32056c0bb004202b405b97fb0b5d02ee05680b7046a0c44088801101760a0c12a943125f203449a681a10832085c3d383f9073a4f548b3896b0f1e226c32286fd037d02ee05b81112ee2004405d80ad046a0f0c3c6894f0e3221540be83fb0fae0e7448c896b12e225cc44d884d112a062c498871d12960b8c20c82290566566c45e83592dfa50c20c5c7a903074be44a54111817602b405b823501be06b4142894f01a61c6442a82dd0bf20b8a05dc0ad016e5e6cc1d96ff0a561e3c06f81ad12ae1c64b9f8188815b02dc0c180ad2f3660ecb7f878f01be02ec4ab871907de0622056c183016e070c07480ef0222062c05681b3098a1acc38841b381be068c3c641118222070c05b82352d9e5b942188683036607dc9a682830476078c15b81a100f61b6480686a529c221b48b841f7816e1a0c0fb41b38d06060cc8141118d06060c05b8111320602b641481b3098602b20c5c0b7017620a41234111830602dc11a96cf2dca08dc2189903031607f40888283047611240f183b104aa07049ce4255834224e20fec0b703ef060c11a894f01a61e3438c873107f60e640fe41c3a7e202da0d9c8290dda070a0c1c285016f060cbb880f3016e12ac03c81b303461b620d9c52b03070c440c18423002207dca1892f92c16066c068814904fe0a0c9a682550476068410b8799036509560c1801103ee4be49a6960b0506095411d42838342249a12ac1f70306582c97c8423109650c43e1819b02920344008827f0846095213fc1a10f8909561d881e3056e0ff43cc85ad079622dc450827f044e5af412a82eb273909560e891772e6a5f7a0fbc1830846) (ReplayFast.packedGroup 6 0x215409980a5055609e439882290416078c3649075067a628a04cc0990422037204cc09901d602da0afc02d08f5026607586bb02ae0264069821102be223c1ca81a30db2046c255838b032a2784014870d09d620420cac15702be223c0d186d90132034c25588d10d7a167c07586bb04121a820afc099074503ae1c680dd81a602660d081ad0db20044447408b85aa248202dc4292d2e066c0a686e4809724dc999893700b61ab401682e10c16178c45288e90c6e0824405892110ea101c02584292d2e5d940ce80990335016e170860b00b6229449b80dd11d2202c43a840700964fa49f889572eca018c377808b12424a1c04cc09901d5022e3ba879d063610648b3808b12b5054e3bc8cc8828305847f5413f8c5a1fa2095c3a907622022093c603289903be077812719da34ca093c6d30da2339a077c38b19d61b5c6a540e3835a1c62025d2f90ae101060208931014a1e32020c0a3013e1ed200bc5290041002e016851b002e0f44020800b00865d6429481990096149c2908517085210c4211842d01c650ac35b8609007611dc077827502da211410e40e3805a146c00b83d10082002c02197590a52066402585270a4210a42188423085a165c07180ef842e1e4406981e903f9038e211803a809712cc38796c28087005c2148431084610b41e8802d032a1484021804b005a165c07185270c3618840c7803b042e1e441dd912902b643da074c16902c24352066cfef02b63fea043cc910f3232a2025c043005a005c290819501c610a42188423085a0f442c785270bbe063c01d818f0ac607da021c02d002e14840ca80e3008210a4218842307a200fc02680450966010c2c985270076182413a4043805a005c1e88041008a12cc025804d007e148407184290862108c21683db0a36149c01d86210c3612cc021879107021c54b24875b04c6200447240438b2e085a020c01707b2021c0218040810f145c26e865a8087005c1ee802d0112010c303850905b5010e00b81950112152c2ca8431085200b42c780ef0a42146c99780e3010e108c31080428157301c038c1a31711010e35b852725920e0401d4017802e1f0c00b87410a2d0106074812b011100c62a685311905005eb40960b25f2005c1ea83d3005a146c293803109f21024207850106fa0bdc0e14031ac164be4016801707ae066c0ce85090512149c0a482950a425a0428d80310082010c41d875e808700b429096810075010600883fd07fe050c10986f702be032c0a28b8520fd00c6b05800925f200c4980802d002e0f5c0cd819d0a120a240a482950a425a0428d804100220ff41ff814300e2235c994804304060a1c10f829280e3149c3c386b5024d0106b05800925f200b40cd819d0a4e0a5429096810ac60104422949b28b209da020c02d002e0f5c0cd819d0a120a24290851b008200b40cd819d0a4e0a5441d404191024ca4026821520be093c8294031805a005c1eb819b033a14241448149052a1484b40960b25f2158c15180cd0bd60c5c2c4851b0a4e4be401884f9081e09da018c62908ee4be4434883b00220ff41ff8447088a050c06586790082054c0938071027e16ec018823d015604c4012413f819605042dd803121ca436487f90e1027e12a20a9c21302be081c1ce8bf2819b148428d862908ee149c2b185df0c0e181430f858d10d21a2413b83fd07fe049c0af80cc824f032c0a1821d024e054c05085bb090e090a151c02d002e0f5c0cd819d0a120a2414a960b0546177c30297c90b190a8e00b83d70336067418b87f930bd0a7e0ab8131065d087610e90f92202126487f421d843a441c24690fc843b124c14f4017843a005a149cfe7049e3f92143c07d0f2a0a1c24a8497220d0a1e0ba90fe849f05b42498fe8843b066c14a819c842b0854918849f2469085624a879e82bf06840af8c76840f307460a8bf3085e2f820afc1a1196a0a1c65580f7196d054e3ca93790b6d049e0a0816d215a42a424790aa802f00b429385210a52066c0a78155002e0f8c28d808d0d6a054c1dd83b92862004427c92f904f2034404485090512049c0e8815f0fc609d20afc6b5058e080c19e80e102be51d460e415f8d3211240af412781a21ad4b5680cb05ea18ec31584770f0609d41638127040e04145c241278dee44cc107804b024e12a403d81a1042a32b20a9c02d0a42149c35a8529011a066c00b83e30a36054c97c819d05ea03a428482a30896093c144918d0659054e016819b02a6053c00b83e30a3608b403b8155052600b429085270d6a14a4046819d01a2142432782890cf2013402582750c7e093c5cf82f909f20872127c44b0075085e0d681a1042e3294654824f19210a1e1fb88e284d71e446148c0505be30820fdc2bf05a6368a00bc017005a14840014017805a146c00b9681033a066c29080e9052a0a8c14381fb056108761628d2c83f700b4337819d0f86066cb40960b25f20f94284828903f60c5c2f585890ed609ac0e8808d10961ad413a830f0cf20ccc10e430f88920cac13188df040602743648d2d173e34a467a836b1a4107ee337819d01a2066cb0583e50bbe187c2c681fb04d61144227831526621dfc19586b504ea080c163cd2d173e0b166948d2b19ea17bc69042b1805a146cb40819d033603a4151828725f20ac430f85272dcd0ac6016851b2d02))) (q (ReplayFast.packedGroup 6 0x1eec88942118c9608440fb81a10a52307a108c64b1cd608340088c1f1c66054429f835e841b06b40088e32840f103c2bb41fd9c5e0544601418b96fe0284643416782ce5932003c00703161ec20fbc7b703ee32d40fe84f9007507f63db81510a7e32ca0fbc1f719361edca18820703fa32bc0fb8c9b041a32142d483fd2862108cc1480030422084c0418c77195a1dd422e421383ee326c21187b7041a32140fe8caf04220ff422888db106e070c6288cb308361dc2041c08305165a5c494421187623142106c1fd195e202c656420b8f1e0cea104c39d0eea096c3e741fd8f6e07dc64d943103fa081e3c58cb683fb582c0e18cad03ee326cc14814907cd07de219803b03ee0e340e141f7850a32dc1a883210fca4a743cc91671959070e0e1892302a214fc70841c397e6070c6ff80110342324a0e1c1ad17e5010e30287dd0d06070c18386fb10c2144c02141ed8b6a3082053c5b51829006e00d8407014e60640eb4189adfe02620c1c011008100d6181841f006903960d4801f0e42091a05bc4032f4502260fe866a8083640c01cc4230112010401c863d10a900e63c68039110e039430089150eee25c445680b681cb0104044871908065e9a020c039110e0224211878d00825a0c38c8601122a1ddc4b5897124e622b405b88550eba19ac0fe8182816f157c39840418f1a00e444383f30112072c17584490886215410d87310cd6071c0fe897d112249d42e692b30082626438c403981121c843c68039016e5a3441687092cfe1cc43c780e5129e007c1cd83fb031103961fe830307665ee431840b7811202dc17288db0f1a0224390801f0cd6077c4a7923712fa49d49e282e2816f19ac4a581fd12fe22d407283890766253c39881e32e3202da072c66b129607f44be927500720ff404484230f1a113c419871903ee18041fd84a30fdd00e61fe842303da113c0f680e5025a00e404441fdae8a02da01cc8330e3219ac1fe8039129610740fb960b00ae006417141f78e62252c4a784bf04f2233c0f9c02d0f6507b6072866b03be022439083b3129e007ca5982e281cb5bfc044c78d03e6039404488292cfe0b8c09981ed2fe6574441480990672501439884db286a1a948b2852f20cd07b641480990e62136c352911281b30ff40f640898f1a022409982e281131c6497c894b01ca07cc04c93e9029202241d9894f0e621a9406c80b6811307cc9f893e901ca0ff43c681f7129e08d4943814d00ae16a4044824d0ede4a344b8890108a60b8a0fbc1f30f1a03940fb96a30f1e0fec1ce818883ef0ff4211844b05564fc4068894b01321bf40fb894f2dca0e7420c81fd0e62078c0e041fd913a24620fbc3fd089e205c34940e58f1a07cc04c888702620ea407287190c024acc3bb89712ab221349f4894f02aa015c2d481fc81cb07cc41480e483e70b8c0f9894f0cd6077c04c81f712fa55b40e541fd874e1cc20fbc78d026617ec47f9275278a1c640fb888709e20fc20fbc78d0bf607dc3b792a9016d07de1d98303080624fcbf883472fe64cec42c94cb0d2e00b409f885c83e702dc04c866b08360e743b8873083d3181ca2c818f2936019c9d641dd8e0a227a0d2c92703c61c4a0bdc0c70fca12ac028857f0b82077441e81a502f5077620384ab0fbe4fa4218819513c224a4a9e81dd03ae52fc361859a834f0fbc1fc881e818f031c49b894f08260e541f7843b118e49d4b3d82e2818f640c20387e50a3a06b4490804b05c20644b25813d0276031c35981950d5a00b416b8637041106569f4806f27e1031e02581912d825fbc063802d28c904463a382b70e2503b63d381a705c1038e49387990f8900ae0798110803f026400f80e300560084c818021126e253c20983950c1a13bc33581df01da12fc0ca957f0ede261437388cd10aa0fac21d40ed804224dc076876f09de00844a78413072a12fc01084ef0cd606540efc615016d065601082732b7903b61558021081e18349e5892b0dce5ea439b960f096d00ae071801f013206540f980ed035a24840f4802b0c1a1b9c3b7895700421bbc3b0815e81db02640d6892109de1ab4076887505c216d4a7396150f3204ec01680890f66170486540ed8622077c490838f09de207c2078021076e07dc37785370fee42fc03d80ed2ec640020fbc9210d5a1e6418883b7071e1f64016847b0f66052c10c41f3803e4cca0f4c1ad05c216d4b0a802109de1b7c356820908f50656071801f2666065404c876509de539c4ab875b035a0b8435689210f3216d401687b30b8247c20e1c1230331065606893f1005a008423d81ad01fe1ab449087a10f6615fc2e091c6827315b429641118142010441240e3803e229406e80e281d709bc15a81f32db9037600f844d123e229401688c302961e8412588fc803f026400f883301b9007e00f80dd80220954bb88718803f007c04c40b7805a015a051c011004901fe00887b0803f626420180212b3a258403f80a3129e252c42a8011110e01043c682ff071e04c400f8730814701fc4b084032b3a626401081a100220a0c3d88713004a032c3da80a3041a09e4088407f92c202dc0d0831108065674c4c8021002201fc1418713004a032c3e287b501461e64106827903c604e43d99094816f100cace98990042253c498894b05c6004421189610bee1e340658371089e) (q (ReplayFast.packedGroup 6 0x133402741fda19212b20fbc5d5181d07c62c486a8807b0f5c01e41df863200220e9c31d001107163088008838711ec01184e883571f9c4a482b50ffd06a6179816f05f1067e2d9800e832f1f6c652407d80fa003a0c5c6d30bf2094a0c1c01908a61dd42fc83bf120254ca0b3c167031504ae1d78c0482530b3416882b71b51047e09281290ced00260108008822f20cc514800702861704b03943f2219037e09881331ab1031687a8169207902ce0598056817b2534a71819e816f1e1c10f846f21e9022e0ce819b10fa022c0ea865c815f050c3c389670256001c87a408baa7a24a4062408987620bb2040c081001d017e3e28927061223b202ec87511d2022c356400d84ea003a004c7e50082002400f8721001a06bc999400d8fca007c3908247002220a4141827f25f24d342d6823a80130c0c20487dd001209bc130800d03e220540e59902801b1f74004929f08125a5c02083b326661834a7381af311608ca004c429060601043ee800907664ccca73833d055d00263ee84092d2e089c21480412c16017c00680092c2a640c9a6805d11b6073c05b827f055606a404c8615250203449ec819680bf10a40ce811f0335011e234800e8083060c49b80bd0082011c33582e300be1c64019833080bf01040c18937008e19ac20b895700be1dbc0fb802d0ce5017e05e80410112101c3ee96970852011c0c183030df24f2c42097a90c1a1f7411982ae808f010404480df05c616d4023833d017a1cc421587df030624dc1818235015e1704306805f2e02624c04c947709120b3cacc40df817a022402082350afe539c057c2e30306255c49b871907de59ec16f89770f1e233415080de808f01040448407017a0c0c05794c5250e089c0e988552fae07140c1893701120104b00804712621cc408b82c103561c62057c041015e010404482e3025a02f40c189370bf21dd4b3d897112024aa411a8672817b02f417140e78aea17442b940bd830624dc0738719129e02f40af41b18b6a0822073c94f0fca007c07381830e4224dc1ca866b03be106c020879910824f2c171876f0b6a56f2073c357008102264438183126e0b8c09a83a101121c641c9880b0645022604480410fca048ca67801e8113060c49b8887038619ac20b80890aa21cc2044c1c30cd6077c0c18937082e022446288c724e649d440980e703621bf44a5802d2d1e03c43e9837504f9070e02081c3118e49d41ab81b08387060c49b888707420fa40e196871295070e0c181fd08f60b8c0208089081624dc44383a10f260bf4c1681c30e3107f6443804105c6202c05741f78c2a1e5c2d495bc8387585436f4089a5f221540c184b7011102be1ab87188113060c49b88870742252c0448099015e1c640208183126e221c1d0837b118a49cc04c80e706ae19aa073c1df2ad902be36980ae81131c840c18937110e01041d0894b06f6231493980e7003e1c6412f808881cf060c49b88870742252c1bd88c724ea1f940d840a7875216a43cb861501cd00ee20d8216801f003c05381c3007502e63ba8312814f03cc05c800f112e14fc0fe400f801e070c0fb81a12ee21862007d771001e029c2858210814f070c0fb84f9034230741fd800f09d260a40a486cd1829003e0e1800f0a52070c0fb81a109f2108c0cd81492862582c053878b06190256000804704ae031404a84ba838700440e141f98fda1ddc42441c38172225c28d80b9038607e400885271c5d07e605c81f8838702e40e181f98022225a0f7c3b12fc9070e00880b91c52070c71880b903de02e439081fd01ee4a8c7198d6503b717149f841c383b6070c39080b9104e103c41a8e331c5212cc04e86b903fa0dac6cf41db8386076c41a80b91c521b546b295430d9224ac3b788271c661ae413884291b3e4d6c3b0804308f5076e00880b91c521b4471841c38a5202e40e1974303b60f44259809d002238a47198e3118061b441b581efa5f2367a0edc0110a52070cba180b91c5238cc7188c03033a034407885ef1b3d070e0e184310ad5070e96a809d2b221b2439080b90d7200440fe8d9f1c520dac719415185f206f417d40b9817205440e1870703b5070e0a88433038600ec1ab80b9070606b45f087771839076e0e1843303b611ec0a893f1017200ec2e28d7507060ebc1ab8181035a0a445f08c1d176e0dfc3f641db838605449f880b9086600ec2e28d7507060ebc1ab960b076e1e1c39282fb2359070e142815182a2068c0fb4151817205448ff86b90436070a0a8c0b90a5205440e1c20d183d054605c84170436103c2938577038605442b181ad179a0d940fc41518172086c20785770386105c219847b2a8a25fc97281ad054a305205cc21900420e340e18151050a192a014c16f017200a40f781db04cd086e0a881c32c16201c219821b09a6170c3af883b0a7e06b423d8c1d182a202c5f0421b8d6223bc019891a82a305443cc8397035a3074b5b8c1482a3086c0a891ff034607dcaa1821d1b5e11546bb421d87d21e641cb84170eee21fc91b85c905b205b4aac421b8f320e5c35883ef22ce246a0a8c799072e05440d181f7043612ac29f822e8437550c9578ddf22ce376a10cc1ad0c31085e1ce8799052e56f44ae85c92f21085610b9259042a49a210bc2170f761f1c9274217a4b61ef492142158f824932109d11d223e) (ReplayFast.packedGroup 6 0x4a0201cd2f9007200144938747034a0e64016805e807300ac08997710082091c2209720805700e40c4874700561ec4002892707224be438983b9014500ae01c842525f21c4c002892707fa510c3a38099034a0ae4352802b2dca01e49f8917100825d4403d865f29c25d9a015c03907fa510c04c85bf12721d1c0a6802a80730014071977100824be43a38279022206940f99176805707bc3d34005aee20012003c3e102b6029a002c0070082236c3d880390e8e0e940578103005601fc49c802d11da1f1400281cb2e4e1c4a03fc747000e010446d80af020600ac01688ed00721f143cb85a9022e02643b99431083a03c4389402b808200ac065807e83971ddc3b041038e8e0b4408882292e4e0262057c0410e8e02bc168851d013102be3a3804100f600b4476800711b61ec401c87c50f2e02bc01281c7009e0764a78813f205d02be01688ed000e236c3d88103313202ba081c747000e010446d87b1074a00b447680390f8a026400286a51266116420e87128073001cbb888db0f6200b4b7f88ed007220a4057c93910161e9a003c74703d60ec400397710226072c13782f50e8e07ac1d880392c1623b42d480990d4a20a449c82ab0f6a58ec36892a500b20fd43b781030f61001ebb8811300724fc49f48449083e02a441481cb04de02bc40b8693000d02bebb88113039609bc17a84491052111c20f88230f560ddc3a18519015e430431f41eb8226072cb0588ed01321d1c3e2841d0ee500ee2da803a81471a9415c919a800f1e1c003814312ce43d201cc011048e00e203fc04100fe01ec7e69807301653c483b8a91014506ce214867e827301040d6990310e64b54025410f836624841c7887480c7018c21f86df10bd041e02081ad3206012cb2540b7828602da082c19b02920f8207fc0e501e64be44af918d097206b40d081ea81cb039429080f3021e03c4079810f027208b4155825881f7327c0238c9c81cb0eec12a810700fa022412880ff020a3f5c13180e501f601f40d081ad01e606f40f68c9d2066011c64f42638a4e095608380f30556043c09c97250a81041e079851b070e04e2082c107020a3f3a128c0f30119093683382412095091682f9067045e414a114c02505861d1a0f6c04909f64e320f5cc4f056e31d2080cca5057e31d207dc0f3057604a2072c0e5059a0b441618d6e81cb039416582d319c503961288d1a809f013c7ff80fb02ea451a027c0fb228e013c26691492976013c07d914701ca14ec08090d7098207aa080c0fb02da451a072c04f01ca14f413340e5809e13348a480fb228e03943e0914f06e607aa072c04f096a4514080802d01c907ae0b2912081cb010447a80e4820303ec8a385630ace07ac07d91470aca159c080914e83d72534890404f81f6451c0f59145045e013a0f5c1eb009f4524027915083d703ec8a3824122864d84a5b410186e6448207dc22909963ffc0f6810101f605a40b0908503d642f20f6c2290a4a07b402042298b8e07b6310915083d7435c0ea912083bb07b43cc826a839b1a743cd87d0834f068c01240b9aa8a02e44be812d24ea49740a693d482df04cc131411385de044c293804082370f845e34115a4c20092089c51d0225028e09880a280ff068403f41138a4e0bac089801101420bbc0658721022a1f94004801f000e050cb05857f0b8241f208ac52703960bac0898011055609540d080250f4e1dd4bd641138a4e00440d087b482171b5412d40738226069c21981dd00e6042c0f5411384ce069c219895703460b9c08a81a703ba046c039810b022613ac3894115834e09340b780f30556045403c809905ce1ffc1748948834f099c03981dd023600840b780f305de0b9c0fb889f103e1fdc0d386d72b1e25cc44a810b0399077608d807302de0aac134825f034e09cc44f881f0dae563c97c807912e61bbc04c8895045209140bd81dc84e70ebc12f82ab049a17e403c809905ce254c46c425f80f2007a08dc25f00e609a408d81ea84d30bbc133c0790131097e126807901320bbc12f802d050a0e3447486ad2f82248212fc07300f2026417782e704ce097c1778415049a0aac134840084cf1bbc0d1811b0e25098e18f93d484c318ecb56425f823601ca12dc1830e6509360b7880d004223f43b4807325f201e4481809905de0b841d684eb122e046c0d187a683d700841a2411385de05bc1558739113e109c1d681130d2a207401688ea839b1bbc0ee95f8829b0fec1fc8024821710a40cd819d029a042c0e641c383d62224470824c8327064c602851b0081064e020825b0386064c2078409081a2e0c5ef866d1769064e02084310325096e02088270c0a1f3431141d38ede1de43ba8bdf03a607da0f8d3e9019e59fc9f881f12715094e14c82111a81093e0c180d2841317f42424129849e04a45ce8209179504a609482bf19e5093e68d812901a509362458482801f129c007424b8936003a121c49d001d090624c800e847b16ec007423b8b4e003a11ac497001d08ce24a800e845f124c007421d8922003a10dc48f001d0866246800e842f127c00742118d4e003a0c1c6a3001d03a63aa839e817316740c1401b8bf202e200ac015003500d61d98034819b03a406641458d9205120d7c011035d037601080dc827303cc09c41d7880e075a106c4170481082615b85b8809f)))) (q (q (ReplayFast.packedGroup 6 0x144178404f80220542022d18d273e11d2010c04f00a20054303855b0022015403480210e0e0d5c9f8843105f61bdc1de816301524be48c6804480430144008802125f24632010c051002a01a402a8607002201cc23296c100c2061c0298067077a014400a86070ab6004401082f10f0e058c14780c5227211ba033c01500aa00441de84c900cd014e028801500d201cc03086072d82061c02a801100a60ef402880112a760082039c051002a181c9d6818f30865b0a029c051002a01a402a8607002201bcb608061030e614c0398053077a40cc0b490ee80e700440b140698c0e0a02033c01500a2019c02e405380c20054027805500a2004402980690102582c1da94372b7601cc14784748103217c375842906de0674039828f05e1014e30380c106f213dc0298121029e19c40454069809e014400a80550c0e156c008806905f644cc04040698a4e0052030c01528b204840308068810302040238ba1035a3452040cd17035a2e8a034c0150c0e01a414e4073a346407c11a91a680d3181c31185210a1e143400585c280c30054a2c93130c0e0a7496a804f00aa0044310992700c2143400640678022097417d40618a42005202ec05d234a05d480f405d82e605dc812405580aa01a426094dd28b101560cc819b00ce0f44bb1404f8a520052022c68b01de46a2010c02102e605ac7f04021a03e05a4871401580ba216c00a805100ba4be40d5807901320044022802108da05ec12f4021804201cc28389670f0e140a022c05d00a20054b3c801100e6008497c804f035601141c6825e808b01e404c80110089013e02a81ab1126141c027806102ba071c44583c509d62192030c7390ffe1fd4275880480bb005400cc1ad00810056028801100ba00541ab88a50096101c97c82f10031012e0088357009602040c8405d8022207c04d80990fee03cc039802125f207dc37782ad003201160bd846327ae036c0eb80b503fd00663fb881f0dde0ab443a8537009e1cfc86694f1097a083c3bd82e0802b0144008852d002a4b540258191080e4be42ad853705e2013a00ac01100a214b4356809b013201740048107002a0b84452812d008a031cb0581b30ce6015400c405d802201442968537277e62540274051802200a620580610052010407f8139035a02fc058805100ba0206008835727e24fa4025864680bb00b40ff805c80a3004409c80b1017e01040d68009020e229407e819504da07fc06340298022115c8358079025a17b404c80510a0e0e3406e802910121fec2178768805301e404c805125f2008422b80730022037401486bf0a0e07f41da80ad023a0ad4075887b124a1dec48640618112550c205857701d2004403083ab01ca4bfc303818f04320eec059852301021d6482040b3845a407a044d543081615dc074801100c20eac07292ff016202fc303818f036a10c410c81bd03520eec80f8175010246942de87b3016646ba030c0e901ca06b403d92ff016202fc2058607031e06d42189543002208640de857724d60eec044901f0352095c12e80f7207e030c03085bd03323fc499795d72066069480740f78f66577c35b85bd294644e2074c0e525fe02c405f840b0c0e063c0da8431002249ac0de80e9035a34546798d1f0252347407b85271a3504a620585770022342468f81bd19e653bc0d48d1b077602240be40e9a4d6550c205857717364bfc05880bf0c0e063c0da8431175a2e84096812900ae1a0c2908b992a862e8c0218047033e0d4c5d540e5a5fe02c405f840b0c0e063c0da8431002206f42bb954301ca03a45cd8b9d172e2eb421b8439057a034ca778bab0f32459c5d14129af822e8a074c40b0aee004407292ff016202fc303818f036a10c40de9543025203a45f882b5179104a640c8c1081d3550c2058577002203941d581bd01d219cc0a5830903c608ba074d543081615dc00880e507560aac97f8607031e086405880bf037a01840cc95d702520b3c07480d3045a0eec99c87990d1240fa094c0e502522f2c11685ce81d3550c2058577002206f411481f505564bfc05880bf0c0e063c0da83db07b2086429c83bb2672081486080e8845f5f045e8422d8a720202114c40b0aee07d400895430352022411480e502520b3c0694229aa864bfc2058607031e086405f8577044a4ce434597333029089600883ba84335384260819883e706840d68c9c83db4c3493841eb83d608cc125921683d7414c10c904a8397229c2e141c18c3e190a0d2c35b1035054e0a98c8e831306240d2822f046a415a0d2d051042e48ba0c4d061247a08cc9194179a0da48e410e922882e3056c82b9049048241820adc15b2436085c911415b8486092c91e41418282414482b8219209105060a0921b046648420a0c24b043a48ba08bc3970f3249b2039c1170a7e01ca08bd77125f206a2088c171004a1b540bc4103820605a40ad8ff88207050486940f1999204c4071cdef0266323a06fc0df00490346310816d20a902be99490fa8147044c35a407f90b2256422f4039830608ec3e8402b871a640a002c039124e00ac00287cb004224e41f792f9050a00b438987c511da08943a34039871a00aec8180058056044cbb88041048e00e422495d11272110404c92f9000a249cb72807f0e8e0e740d281c080ff4be401581132ee208dc17a405f81a2) (q (ReplayFast.packedGroup 6 0x8e400240dd8676001206dc75f0009035e92e800481ab035400240c790ce0012060d4590009008e0118004817f16f400240bb904e001205cc82f000902d629980048167148400240b18c460012056c621000902a630f80048137186c00240998c0e001204ac6050009022e28d800480ff05b40b4905680ef00142f385e30bd201fc03b408982220684254407f80fe022400180050c42132c0a18ecb02d23c32044c0050c42000c2de84cb09920f74765817302d2066ca2a8f771e1a4c4419e873d06e63f22040c527000901fe2f1818f0322001431083dd0006132c76581611e4207540ce40798a52001203bc6230a420702039d555000901ae0ba912a80cf06f40024061a61a5192006c4d10019017697f80048083228c3558ec0801321a4a054005800a010403c852b0131001600481a100090026008805d01e6002202ec1a1035e001200bc01700ba1484170405d80ba0184722405d980e08f497c818305c2368c0fd80630972380c02e8e490e021962031c1a1193d018629382e080bb10c417081830342327c1c1827127e2374472385c5125e35a202ac21704964892029c24d20bd0116029805501a6008429a8973109e1b4402283fb00ba30d40f78bac80bb0ffc02093370676291c00e86fd0f1e0aac1c4872d22ce0a9a02ac0d3004214d44ba88510da201141fd85ff0302010401680cb0dee029485c8185105e0882029c1810042010441b8113084619bc1b8802d0f2a4de432040458056034c0898041106e06042118371021100ae1fd80212b9225ac939802b008a582c01085ff07f657244b8890112d649cc02997950ba256ac5fb87750b6a04cc2ae40538096106c407404ba5f22f22022c80300ad00ae015870130524be40a48bc9104222640d88bd080571c04b058057002660a497c81490235002e287850d001500860258bf52c16015c0228be3008200846029829029213e46148011170e0ea43bb83e10b5200ac615404b808a2f8c1c782ff004230140088b870262010427c9775185101160208021180a13e46148011170e0fec0098bf5073a0114615833b0f1e459c610404580423014020801317ea13e4614982902920f9c610402180422f8c0228429085a2fd402e8bce808b0114614804104e2014a022c43300aa11ec0108be3008a30ac0258bf50852041202ac02117c6582c5fa8055009630a202ad60b17ea00845f1804100aa2f3c35c80528043011461584330082068c5c384d3004207745fa40218082068c5c385a3025a30842698bf5008a30ac35c8bcf00760aa4010405d809630a402ac04518560104154845501a653bc5dc404b8aaa3082022c1a300822e1c38393e90706034c9f8864f17c62ee4025804500a5012e2188433008210545e795f50256012c2b5805383462e1a025c0d305920104c5a8c2907921fb42088639170d01161ab87fd185100b60228033176a00b402b804100962f1441381a3004a01041c1960b03c1012e0198bb5075e011401680570082068c012960b17661e645dd85b505be2f0c41886b901a60aa45d74045977600cc5da804517865cfc016805727aa25c44268775075e16d48b3878f2cfe2f1414b960b176501160198bb5034e00cc5da8045008214841d795e9081e4f2c9e38bbb1772011cbc791e4808b4f2cac88667008218143c480d70ec613d429386f480670104022802d00ae2eec02080112c1660a40a68bb302920e741f3916704162f12016c033176a2eec2a2859d00962f14016804b178a010441a8bc301720efc36d402d805a2ec40e783671765012e020808f004600945e1814d02dd00ce019805300962ec45e1973f00820e0c012816f177500ce0298bc3178a00cc5dd405380962ec40298bb30082134c0d3405380962ec40278bc52f822eea027c4310389012e0258bc30082069c0278051040e2eca028c4130949013e0d388b512fe56045e283571786012e4058bba805b0104016804589f22f0a016c3a90b5200b40208045178a023c19d8249004901161fa83a90b52029cae08114805b01043b7877701aa2f0a015c2490675007e1a78b80803730a45c880a517850066122905f265207aa004c009003201040d688748033006400d84290012007cc81960b0c6e17042ac80ba8037006400f82e10d5a2484271815e801300540158041002a0014004836907f6007c2d280ed0b5600b400d847a805f011cbd7401f803e582c00f82852dfe010401584ef005e06b4452402f850a00bcb7f804108f606b4170880b10e9007eb7f8285005e1c8400f87e5005a043c1db85c10afe259cab3402fadfe0104c818407035a012a00ec82f2e61004eb05801d127e0ecc1fe80410022236c0e78013106a044c181841f008a617c49e97cd27ba0c2c01782232dda12c40a2404587660ff4a6283030e865fa200ec8db06060ecc1fe801d008a00d405185c3001a50e4c54806b10b1011646b8b04806b1bac03f401d8a420102009c82f02260c0c20f83b307fa004c06598313002025400e8077025e03641a38097097611f401a82312b96178c00184c10be6549422f858b027e03d2010c76f01a620c40ef4015802a146c00a852900a6013c02a80210b4604f426984070966181c0088051008a01a4b6080c910be01740ce809707ba15f2029c02109a60892027c021080e12cc2d1813b002204f4269804f00c6) (ReplayFast.packedGroup 6 0x2e2461980e5186900e621b807901021e7404585a908260ebc06980210072174c2eb85d90bb6135404889091222241c93a88bb12b6271c02887c906361f440e683010d3e01a40dc8648807301e404080d301160174164802d011a052c3ce85a9075e10cc01080390e4e1f444ad895d0346241c4799275007d017603c808101a60b3c045814b0f3a16a420983af00421b3c36587290fa2256c45889070f920d8c07381bb06021a1408c827a807301e404080d301160b24016808d02961e742d48433004200e41b181a3116622e44799275121e00fe4e3803f09da1724a29403f80f2022c04e805d02362e4421880f6807301e404080d3059e052c3ce85a908260ebc04287c9117222c4487895b01ce00fc01c408580f202040db808b02961e742d483af01a600841e6830105fe02140738909120e49d40bf895b138e0c6c3e881cd0d3e18bc4aa80690ef9021603c80810f3a16a41d780d3010a02c61a6872a811b052c2d48413075e0d9c09b89330c2a551404683090bae151c1e683c103761a7434f80c713020af439387293066230408c4097909e02cc12d406980f216d4034802d002a025c21880f703462e4204bc079002a025c0df809980f210a40cd960b0292083402b4097a5f2020403c80d303462e4c5c082a916f901a6040807901160ebc219802101a608dc16483eb0daa033c03480970dee026407f93f10f0e4de48e891fd06825ce4b7083b68133020403c80990866312441d881d016200dc23d4097810201e4045823700d2026401080d30daa0b241d784330fba0d5c20792d501de03b4b61809d05ee217c04b861d006e17ac5ed85891132471a067c08100f2034c045802103460b2411b83af08662e440678b93082e03ce19b88cb109e02cc08540cf80f202ec02781430f2a033a01bc079010200da067c08100f2033cb3f90ed21ee0d04b9c967280ff05cc03f40f180f21e5403c93790f0e050c88840dfa6e256aa06ac23d010201e45f880d30f22060c182400d815a0032068c7dd0e75033605981ec818f106c08b40c18102502a055c081263502860409536813f020462d409b80f20204a3b4083885a020a046c3272b0101b618881430f0e0234063809b03420124036409b811a0684664408d834202346638cb90da20c4402483f50fe625cc427953118a902363bd813506221e1c0a1806d8b6a442c056911c80cb01e406f879505960a7a00fc079003d018e03c80ab035a018a029c07918222f2c2d08c06806f02fc01b403f8d0a01940e1400380f2023401f809b0102000c35a805303960342029c03f00da033201fc11500a6027c921803f20be08d40819230813f045404f80a1048a085c11992348143040c029409f822a014c01fc10f042900de01f80ad006e000c04c88a70d6a0342044cb81008a2ffa03ac00d0a1a014c0cc800d0a0a044c08f858700ea18d203dc5c3023a003200fc0a1003d010602081c9110a08047a2406b8022323c0d0977117d9002606a867d00920684bb89378800f01ac0d08c53190e03d4c148107071633040048007257e32ec63c81550b5a3252035c3ff00220684661982901ba5aac00e400b801650c2004c0f30e420b4403d809f00d6030481880b9034202240088cc328621a94813800904ca31e488d902a81131bdc81480110111030607980b3011901ae079806a813f03cc04f806b802a01aa04fc7210892027cacf80b30519027e05986b48093054c3bb810c800f1ddc1fa8006806f026403c806d009201cc3b3818d006e4eb201fc109007e21149d581988037006c06080a1013e3302060c01b014235f203bc3d700ed01362fe85f718650126024804d0181038e14f80c70da6037a063c0e3062204d407840b5835a068400a8c4e80ff03140b58fec80ab015405a807f031202b492a8235247101b604d932f09f613cc036864280ff01fc02a8141015a05e205ac055018e049405a86b50311049602a80c703124ca40a040c7815a41b2036c04d024a4a44bb6405580aa0454233817128ce14340cc4055811601540368fa91f06198c0a3406d80aa1414093806d0cea031c994923d0206194c92841278102015435a922280ff198c045847680ab0154824807f20d2043e045806c8207022c4ac932f0ced01fe03f87c720ad01fe0948581020604a42bc8ec3021d015602a807f024e04a60458674824f16040458103a65e040a03fc055042e022c997807f2211015634d815b015a48a2029c05300aa490c121922081a3034491a92170486414a068c0d1043608d482540d1a0ce087491240618e9a0182035c1f30041018608e80a9015a000c03080d100d601e403e824e81a3018408e80ad2cae3edc03c86770cf2005435a824f25f2591c10181a10306316a035c6b5001a01ac03c824f0a1a4be4a1881a903cd01ae11d81650482094c9868ff280c3047435a80a9015a000c035905501a205947f480611fed01ae0b0817502d201ac88380619f6e003403a850d00c1047603c808c823745f40d181ad1725045604086b4800b076c00240d181a2001200ec01d0009044e0e0800480d301a4002411189720012021c0430009043e0938004821307a4002410789f20012082c4d3000903fe1c1800481fb13f4002408f811e001207bc56f000903d6337800481df1ae400240ed8aee0012075c4af000903a6263800481cb))) (q (ReplayFast.packedGroup 6 0x1c00a8027002e0454006858100e9005e0018159006a236c051807a802b00540a1401380060044059804d000e0454833800f83060844010809e800f02cc08e40058006041c008806b0046001c01086d119120124626802d24ee5ec2001c0150042000c01280b3001e004c00280210306007c64f818b194d003e010801f0035000e0458005004200a4001801f00c6015cb05801b194e16d42fc86d119221dd41ce80590166060a001c03f0052001401080030852533c0ce800f0ede1e1cc2f802f080a0c0c0158017298a0dbc0558033012600c40228041013500c600f8c4e802f00a409680050042007c03180570036329c2fc86d10d21003ea67842928aa00a40028021001e1014181801706de00aca208037009600cc00f806300c2011c0608ca70eea0382015c4050002074402d401786065fc414d400f80520014010801f00c6320c4058ca68007003c014800327d224a42188050801f00a400193e9125202cc08a85c308f201d2002c015002e008400f801b193e013c654800f007e1854be08c910852034411392f9033a001402f8c74801f007c0458017009e008400d8c9f0b6a582c0598c91010e013407d8183073a003c25087d0802f022c018840f06ae03bc076807325aa585409183b70dc6610c0158043007e1ecc00f80170186449c0a58dc91c16365c3bc842080631f7404a8031017607c2018c01f0042327c6548c83006216d40298779007e00ec3df40538042327c6548c83006218543cb83a90ef2029c1df95bc800700fc010801f00c6000cbe08ca8800b01540028052800708fc0014069810201b4001406581020192003c0070005019e040829e80c302d4001405d8102038a02bc1f30005015604081010005014e04081970005014603c80bc809b01f4001404b80f250d2023c08110d1011634c8002807f01e423d403980f213a201bc07906a900ce04080792ce100be04093dc805b54c4001402b80f20322011c08102ad00860d08002803f06b4001401d810201e417a401b81023292009c2cb00050016169800381660014083808100f2022c002801b01a6007c040807901a6000c02b81830b86022c002823b00360084be08047003a022400980f10f2a050c057401d80220012001c01d015a007400280030b060044040807901a6060c35a807900360014045925b01e21e640098088803b01e404080d3003a08f435a81832485007604080790036001404580d3003a007e619802b00222e2200ec0790102022c03080050042034c0cf8047003a05140c18481011603f499487e301e1007603c808b0042011c0cf805529fe486a002c0b3010201e4002801d08f6006c069960b25f22fc406a80df1795007603c80050036201c60397c117e2533c97c814900a5006e03c801b005a00740838c48803b01e400d808b003a2e4c3f2804500590076008802c803700b406e801f00360ffcc1483730039006e0408079011600b406e801f0f5a015c2d4878f011e008c05c80d3006612a437b80cb003607e485c801302cd006e03c80810116032c37b84a9003642e200fc079010200b406e878f011e008c05c808b01a600bc01984a90dee032c075801f17b2006c15982f52135007e03c808b01960084ac790b912e2007c052884d073a566c5c4402f810201e401680eb07fe02e499a86fd01ba1a3c3c7808f0046022c01080d301120e7400e80b303ea060c1dc86b5047a1f8c01786d118662f645d5804703c64622017c08100f202c4069402d80f200146088079005a00140c98c06805b020403c808b004200140fb85fd01a61b440168c0703a61fac4b88973120223dc059808100f2022c01085fd01a61b44017402d816608f2002c08100f2022c01080d3006e001401c802d007e271c0288971078e105c4568c351802068c1928b93020a2fba016c079010200e4002808b075e034c01087e500d230d420b804b01e600b2025c7e500d210cc03180790fca01a401b811117ed00e6040807901a60b3c164802d009601c40d18005006e026401c404b810201e406982bd006e012a002c08100f2034c02e804d059200b415e82cf0346019c0028b7c80cf01e40338b7880e301e45d1405d80f200dc3f2806917ee03a42078070809b020403c808b01a6008401f86d1138e025c4b9403980f230040888b92806f020403c80370fca01a4209808b075e034c0108039005a0d0c079403980f200dc3f2805c806f020403c8433007211ec069808501160084026803f05ba00b40d180370b6a0ebc3ba8059030602fc2098051057a02341a5403780f22e2401b808d8102001441d80da807f01e401f4085810201e4045802101a61b440348c33010201e4045802101a61b5401686d100bb01a4219803908f6068c0218b88807f01a46194039807e01e4040841301a600e415e805100d21e74045814b06ba16a41d780210f920d8c1e081bb0602079432a88c5119208ac426831b0fa21a7c324403f810201e420980d300720af40288069011a22c44ad81a3007d014603c808101160ebc0698209004100e603c80810116052c3ce8413075e034c010803906ba082403c808100d200e40a5879d0b52104c1d780d300a210ec46288c91162241c42687c906c6039c18d80f90fa20c0413d869f0d5d0146040807900d2034c046841307820fb43e488b112b600fe18d876f00f2) (q (ReplayFast.packedGroup 3 0x1c000950b03b256dc39f8629001a084c033806500ba571410f400d801a02a406640058026000c083801101ae001200dc7870006004406b80070012087c23780ad221500560098003020e004406b8015000b022c0024017803a0e241d88016802b000c08380130f0e00440038015003a01fc001801101ae006a00ec7870006004406b8007018a006e0108048802f1e1c001801101ae001c10f80b708de05cc7f640158006107ca2a960b305250c4221891300ee50a400e400580d20012009c0032c1660a4a18810700220ff41d980d9060600f446d84bb010600ac130893c802302cc0019829024250c403780110026) (ReplayFast.packedGroup 2 0x2cc001801101ae04540078001009a001c05690668003022c00080032862001c059850d0152013400c40018006108ca18800100ee002c284887c8003000c0838013002e001400a8003020e004c3c3960b007216a4c14801101ae001c1b783730002002400d821f08de442c050821280031e1c001801101ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39946 : (runProg 6 (evenMask 217) (s39946,get4 s39946 0) p39946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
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
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h60 h64 h76 h79 h80 h84 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s39946 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3207,Z6795,(R u1 Z3 1)⟩,⟨Z992,Z4166,(R Z7726 u64 64),Z992⟩,⟨(R u93 Z1529 93),Z4848,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2339 45),Z5654,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u12 Z161 12),Z3498,(R Z6916 u64 64),(R u12 Z161 12)⟩,⟨Z1170,Z4379,Z1170,Z1170⟩,⟨Z1765,Z5114,Z1765,Z1765⟩,⟨(R u49 Z2589 49),Z5805,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3710,Z7259,(R u16 Z364 16)⟩,⟨(R u29 Z1267 29),Z4566,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1969,(R Z5342 u84 84),Z1969,Z1969⟩,⟨Z2796,Z6200,Z2796,Z2796⟩⟩,⟨⟨Z671,Z3884,Z7583,Z671⟩,⟨Z1409,Z4756,Z1409,Z1409⟩,⟨Z2224,(R Z5489 u106 106),Z2224,Z2224⟩,⟨Z2990,Z6548,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3261 u111 111),Z6819,(R u65 Z31 65)⟩,⟨Z1008,(R Z4262 u84 84),(R Z7753 u64 64),Z1008⟩,⟨(R u93 Z1581 93),(R Z4869 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u104 Z2478 104),Z5693,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z262,Z3540,(R Z6981 u64 64),Z262⟩,⟨Z1196,Z4431,Z1196,Z1196⟩,⟨(R Z1839 u40 40),Z5142,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u60 Z2643 60),Z5868,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R u65 Z434 65),Z3761,Z7308,(R u65 Z434 65)⟩,⟨Z1328,Z4604,Z1328,Z1328⟩,⟨(R u104 (R u103 Z2061 103) 104),(R Z5373 u84 84),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2840,(R Z6292 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),Z4002,(R Z7631 u64 64),(R u16 (R u12 Z788 12) 16)⟩,⟨(R u12 Z1425 12),(R Z4790 u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2247,Z5533,Z2247,Z2247⟩,⟨Z3018,Z6640,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3315 u124 124),(R Z6838 u64 64),(R u65 Z64 65)⟩,⟨Z1116,(R Z4305 u84 84),Z7821,Z1116⟩,⟨Z1641,Z4896,Z1641,Z1641⟩,⟨(R u113 Z2518 113),(R Z5732 u106 106),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z291,Z3594,Z7100,Z291⟩,⟨Z1212,Z4476,Z1212,Z1212⟩,⟨(R u104 Z1857 104),Z5163,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2714 113),Z6008,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3818,Z7501,(R (R Z507 u76 76) u106 106)⟩,⟨Z1351,(R Z4667 u106 106),Z1351,Z1351⟩,⟨(R u104 Z2082 104),(R Z5404 u84 84),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u104 Z2874 104),Z6416,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4028,Z7668,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1469 29),Z4809,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z5577,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u60 Z3060 60),Z6696,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3372,Z6869,(R u1 Z102 1)⟩,⟨Z1140,Z4336,Z7846,Z1140⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5090,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),(R Z5769 u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3649,Z7220,(R u79 Z334 79)⟩,⟨Z1231,Z4534,Z1231,Z1231⟩,⟨Z1924,(R Z5314 u84 84),Z1924,Z1924⟩,⟨Z2771,Z6084,Z2771,Z2771⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z3861,Z7549,(R u16 (R u12 Z570 12) 16)⟩,⟨Z1383,Z4704,Z1383,Z1383⟩,⟨Z2162,Z5445,Z2162,Z2162⟩,⟨(R u113 Z2921 113),Z6488,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z936,Z4132,Z7688,Z936⟩,⟨(R u93 Z1495 93),Z4828,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),(R Z5618 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6752,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3228,Z6803,(R u65 Z19 65)⟩,⟨Z996,Z4172,(R Z7731 u64 64),Z996⟩,⟨(R u93 Z1533 93),Z4853,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2363 109),Z5659,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3505,Z6952,(R Z190 u84 84)⟩,⟨Z1175,Z4386,Z1175,Z1175⟩,⟨Z1815,(R Z5120 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2603 113),Z5810,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z380,Z3718,Z7273,Z380⟩,⟨(R u93 Z1292 93),Z4572,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z5352 u84 84),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2815,Z6220,Z2815,Z2815⟩⟩,⟨⟨Z715,Z3979,Z7591,Z715⟩,⟨Z1413,(R Z4761 u106 106),Z1413,Z1413⟩,⟨Z2231,Z5499,Z2231,Z2231⟩,⟨(R (R Z2996 u106 106) u124 124),Z6564,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3294,Z6824,(R u1 Z36 1)⟩,⟨(R u29 Z1044 29),(R Z4273 u84 84),(R Z7762 u64 64),(R u29 Z1044 29)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z4874,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2506 113),Z5708,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z269,Z3563,Z6994,Z269⟩,⟨Z1200,(R Z4444 u106 106),Z1200,Z1200⟩,⟨(R u104 Z1845 104),Z5147,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2651,Z5964,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z447 65),Z3767,(R Z7352 u64 64),(R u65 Z447 65)⟩,⟨Z1335,Z4614,Z1335,Z1335⟩,⟨(R u104 (R u103 Z2065 103) 104),(R Z5378 u84 84),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z2853,Z6364,Z2853,Z2853⟩⟩,⟨⟨(R u16 Z792 16),Z4007,Z7638,(R u16 Z792 16)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z4795 u84 84),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z5538,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3042,Z6656,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3327,Z6843,(R u65 Z68 65)⟩,⟨Z1122,(R Z4310 u84 84),(R Z7826 u64 64),Z1122⟩,⟨Z1650,Z4903,Z1650,Z1650⟩,⟨Z2522,(R Z5737 u106 106),Z2522,Z2522⟩⟩,⟨⟨Z296,Z3616,Z7154,Z296⟩,⟨Z1216,Z4496,Z1216,Z1216⟩,⟨(R u104 Z1861 104),(R Z5176 u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2734,Z6024,Z2734,Z2734⟩⟩,⟨⟨Z512,Z3827,Z7506,Z512⟩,⟨Z1356,Z4675,Z1356,Z1356⟩,⟨(R u109 Z2121 109),(R Z5411 u84 84),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u104 Z2878 104),Z6436,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z905,Z4034,(R Z7672 u64 64),Z905⟩,⟨(R u29 Z1474 29),Z4814,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2297 45),Z5587,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3067 60),(R Z6712 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3385,Z6875,(R u65 Z116 65)⟩,⟨Z1145,Z4352,(R Z7852 u64 64),Z1145⟩,⟨Z1723,(R Z5095 u106 106),Z1723,Z1723⟩,⟨(R u113 Z2554 113),Z5775,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z3654,Z7235,(R u103 (R u79 Z341 79) 103)⟩,⟨Z1241,Z4539,Z1241,Z1241⟩,⟨(R Z1946 u40 40),(R Z5322 u84 84),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2776,(R Z6100 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z3868,(R Z7560 u64 64),(R u16 (R u12 Z576 12) 16)⟩,⟨Z1389,Z4714,Z1389,Z1389⟩,⟨Z2199,(R Z5457 u106 106),Z2199,Z2199⟩,⟨(R u113 Z2934 113),Z6508,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z958,Z4142,(R Z7704 u64 64),Z958⟩,⟨(R u29 Z1501 29),Z4833,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),Z5624,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3176,Z6758,Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3234 u64 64),Z6811,(R u65 Z23 65)⟩,⟨Z1000,Z4183,Z7736,Z1000⟩,⟨Z1553,Z4858,Z1553,Z1553⟩,⟨(R u45 Z2383 45),Z5668,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3528,Z6965,(R u1 Z195 1)⟩,⟨Z1181,Z4404,Z1181,Z1181⟩,⟨Z1822,Z5127,Z1822,Z1822⟩,⟨(R u113 Z2613 113),(R Z5845 u106 106),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u104 Z386 104),Z3724,Z7280,(R u104 Z386 104)⟩,⟨Z1307,Z4584,Z1307,Z1307⟩,⟨(R u103 Z2016 103),(R Z5358 u84 84),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2821 103),Z6248,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z3990,(R Z7617 u64 64),(R (R Z721 u77 77) u80 80)⟩,⟨(R u60 Z1417 60),Z4766,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2238 u111 111),Z5516,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u60 Z3000 60),Z6580,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3304,(R Z6828 u64 64),(R u1 Z40 1)⟩,⟨(R u93 Z1077 93),(R Z4280 u84 84),(R Z7781 u64 64),(R u93 Z1077 93)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z4885 u106 106),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2510 113),Z5715,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z281,Z3572,Z7019,Z281⟩,⟨Z1204,Z4452,Z1204,Z1204⟩,⟨(R u104 Z1849 104),Z5152,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2677 u84 84),Z5984,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u12 Z471 12),Z3794,(R Z7391 u64 64),(R u12 Z471 12)⟩,⟨Z1342,Z4619,Z1342,Z1342⟩,⟨(R u104 Z2069 104),(R Z5385 u84 84),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R Z2865 u40 40) u64 64),Z6384,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z4014,(R Z7642 u64 64),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z4800,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u60 Z2256 60),(R Z5552 u106 106),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3047 u124 124),(R Z6672 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3337,Z6851,Z88⟩,⟨Z1128,Z4318,Z7834,Z1128⟩,⟨(R Z1656 u80 80),(R Z5078 u84 84),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2526 49),Z5742,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z300,Z3632,Z7181,Z300⟩,⟨Z1220,Z4516,Z1220,Z1220⟩,⟨Z1868,Z5182,Z1868,Z1868⟩,⟨Z2748,Z6048,Z2748,Z2748⟩⟩,⟨⟨(R u79 Z555 79),Z3831,(R Z7511 u64 64),(R u79 Z555 79)⟩,⟨Z1360,Z4687,Z1360,Z1360⟩,⟨Z2150,Z5427,Z2150,Z2150⟩,⟨(R u104 Z2882 104),Z6452,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨Z926,Z4043,Z7679,Z926⟩,⟨(R u93 Z1484 93),(R Z4819 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2302 45),(R Z5601 u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u60 Z3077 60) u64 64),Z6724,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3455,Z6894,(R u65 Z126 65)⟩,⟨Z1154,Z4362,Z1154,Z1154⟩,⟨Z1735,Z5100,Z1735,Z1735⟩,⟨(R u113 Z2558 113),Z5782,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z3671,Z7241,(R u103 (R u79 Z346 79) 103)⟩,⟨(R Z1248 u84 84),Z4549,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R Z1950 u40 40),(R Z5328 u84 84),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2781,Z6148,Z2781,Z2781⟩⟩,⟨⟨(R u12 Z580 12),Z3876,Z7572,(R u12 Z580 12)⟩,⟨Z1395,Z4720,Z1395,Z1395⟩,⟨Z2212,Z5463,Z2212,Z2212⟩,⟨(R u60 Z2949 60),Z6524,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z979,Z4148,Z7716,Z979⟩,⟨(R u29 Z1505 29),Z4838,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),Z5638,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3182 u64 64),Z6768,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3246,Z6815,(R u65 Z27 65)⟩,⟨Z1004,(R Z4254 u84 84),Z7748,Z1004⟩,⟨(R u29 Z1564 29),Z4863,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2456 u40 40) u64 64),Z5675,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3534,Z6975,(R u65 Z232 65)⟩,⟨Z1190,Z4415,Z1190,Z1190⟩,⟨Z1832,Z5134,Z1832,Z1832⟩,⟨(R u113 Z2617 113),Z5855,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u104 Z395 104),Z3756,(R Z7286 u64 64),(R u104 Z395 104)⟩,⟨Z1321,(R Z4595 u106 106),Z1321,Z1321⟩,⟨(R u104 (R u103 Z2057 103) 104),(R Z5368 u84 84),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u103 Z2830 103),Z6272,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z3995,(R Z7622 u64 64),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u12 Z1421 12),(R Z4786 u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2243,Z5523,Z2243,Z2243⟩,⟨(R u60 Z3006 60),Z6596,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3311 u124 124),Z6833,(R u1 Z44 1)⟩,⟨Z1107,(R Z4294 u84 84),(R Z7790 u64 64),Z1107⟩,⟨(R u16 Z1623 16),Z4890,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2514 113),Z5720,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z287,Z3578,(R Z7030 u64 64),Z287⟩,⟨Z1208,Z4470,Z1208,Z1208⟩,⟨Z1853,(R Z5158 u106 106),Z1853,Z1853⟩,⟨(R u49 Z2682 49),Z5993,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z478,Z3803,Z7495,Z478⟩,⟨Z1347,(R Z4656 u106 106),Z1347,Z1347⟩,⟨(R u104 Z2073 104),(R (R Z5399 u84 84) u106 106),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u104 Z2869 104),(R Z6400 u64 64),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4023 u106 106),Z7653,(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z4804,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z5568 u106 106),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3051,Z6683,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3352,Z6865,(R u1 Z92 1)⟩,⟨Z1134,Z4328,(R Z7841 u64 64),Z1134⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5083 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),Z5749,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3641,Z7208,(R (R Z325 u15 15) u39 39)⟩,⟨Z1226,(R Z4526 u106 106),Z1226,Z1226⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5188,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2757,Z6064,Z2757,Z2757⟩⟩,⟨⟨(R Z562 u76 76),Z3854,Z7519,(R Z562 u76 76)⟩,⟨Z1375,Z4695,Z1375,Z1375⟩,⟨Z2157,(R Z5436 u106 106),Z2157,Z2157⟩,⟨(R u104 Z2886 104),Z6472,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨(R Z931 u84 84),Z4048,(R Z7684 u64 64),(R Z931 u84 84)⟩,⟨(R u93 Z1489 93),Z4824,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2309 45),Z5607,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6741,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨Z141,Z3489,Z6907,Z141⟩,⟨Z1161,Z4367,Z1161,Z1161⟩,⟨(R Z1760 u106 106),Z5106,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2578 49),(R Z5797 u106 106),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z356,Z3677,Z7248,Z356⟩,⟨(R Z1252 u84 84),Z4555,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u104 Z1962 104),(R Z5335 u84 84),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2785,Z6180,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z585 12),Z3880,(R Z7577 u64 64),(R u12 Z585 12)⟩,⟨Z1403,(R Z4752 u84 84),Z1403,Z1403⟩,⟨Z2217,Z5476,Z2217,Z2217⟩,⟨(R u60 Z2962 60),Z6533,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z986 u84 84),Z4155,Z7721,(R Z986 u84 84)⟩,⟨(R u29 Z1509 29),Z4843,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2335 45),Z5646,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3197,Z6774,Z3197,Z3197⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3208,Z6799,(R u1 Z4 1)⟩,⟨Z993,Z4167,Z7727,Z993⟩,⟨(R u93 Z1530 93),Z4849,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2357 109),(R Z5656 u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z164,Z3500,Z6946,Z164⟩,⟨Z1171,Z4380,Z1171,Z1171⟩,⟨(R Z1788 u39 39),Z5116,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2590 49),Z5806,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z365,Z3712,Z7262,Z365⟩,⟨(R u93 Z1281 93),Z4567,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,(R (R Z5345 u84 84) u106 106),Z1975,Z1975⟩,⟨Z2802,Z6208,Z2802,Z2802⟩⟩,⟨⟨(R u16 Z682 16),Z3885,Z7585,(R u16 Z682 16)⟩,⟨Z1410,Z4757,Z1410,Z1410⟩,⟨Z2225,(R Z5490 u106 106),Z2225,Z2225⟩,⟨(R (R Z2993 u106 106) u124 124),Z6552,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3263 u111 111),Z6820,(R u65 Z32 65)⟩,⟨Z1009,(R Z4266 u84 84),Z7754,Z1009⟩,⟨(R u93 (R u79 Z1582 79) 93),Z4870,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R (R Z2484 u80 80) u111 111),Z5698,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z263,Z3545,Z6987,Z263⟩,⟨Z1197,Z4434,Z1197,Z1197⟩,⟨(R Z1840 u40 40),Z5143,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u60 Z2645 60),Z5930,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z440 65),Z3762,(R Z7342 u64 64),(R u65 Z440 65)⟩,⟨Z1329,Z4606,Z1329,Z1329⟩,⟨(R u104 (R u103 Z2062 103) 104),(R (R Z5375 u84 84) u106 106),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2841,Z6352,Z2841,Z2841⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z4003,Z7634,(R u16 (R u12 Z789 12) 16)⟩,⟨(R u60 Z1426 60),(R (R Z4792 u84 84) u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2248 60),(R Z5535 u106 106),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3019,Z6644,Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3316 u124 124),Z6839,(R u65 Z65 65)⟩,⟨Z1117,(R Z4306 u84 84),(R Z7822 u64 64),Z1117⟩,⟨Z1643,Z4897,Z1643,Z1643⟩,⟨(R u113 Z2519 113),(R Z5733 u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z293,Z3613,Z7111,Z293⟩,⟨Z1213,(R Z4487 u106 106),Z1213,Z1213⟩,⟨Z1858,Z5164,Z1858,Z1858⟩,⟨(R u113 Z2720 113),Z6012,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3820,Z7502,(R (R Z508 u76 76) u106 106)⟩,⟨Z1353,(R Z4668 u106 106),Z1353,Z1353⟩,⟨Z2083,(R Z5407 u84 84),Z2083,Z2083⟩,⟨Z2875,Z6424,Z2875,Z2875⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4030,Z7669,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1470 29),Z4811,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z5579,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u60 Z3061 60),(R Z6700 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3373,Z6871,(R u1 Z103 1)⟩,⟨Z1142,Z4347,(R Z7847 u64 64),Z1142⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5091,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),(R Z5770 u106 106),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z3651,Z7227,(R u103 (R u79 Z335 79) 103)⟩,⟨Z1235,Z4535,Z1235,Z1235⟩,⟨Z1930,(R Z5316 u84 84),Z1930,Z1930⟩,⟨Z2773,Z6088,Z2773,Z2773⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z3863,Z7554,(R u16 (R u12 Z571 12) 16)⟩,⟨Z1384,Z4706,Z1384,Z1384⟩,⟨Z2189,Z5449,Z2189,Z2189⟩,⟨(R u113 Z2927 113),(R Z6492 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z941,Z4134,Z7691,Z941⟩,⟨(R u93 Z1497 93),Z4829,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),Z5620,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6753,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3229,(R Z6805 u64 64),(R u65 Z20 65)⟩,⟨Z997,Z4174,(R Z7732 u64 64),Z997⟩,⟨(R u93 Z1534 93),Z4854,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2364 109),Z5662,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3506,Z6956,(R (R Z191 u76 76) u84 84)⟩,⟨Z1177,(R Z4396 u106 106),Z1177,Z1177⟩,⟨Z1818,Z5122,Z1818,Z1818⟩,⟨(R u113 Z2604 113),Z5816,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z382,Z3719,Z7275,Z382⟩,⟨(R u93 Z1293 93),Z4575,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z5353 u84 84),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2817,Z6224,Z2817,Z2817⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z3980,Z7612,(R (R Z718 u77 77) u80 80)⟩,⟨Z1414,Z4762,Z1414,Z1414⟩,⟨Z2235,Z5501,Z2235,Z2235⟩,⟨(R Z2997 u106 106),(R Z6568 u64 64),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3298,Z6825,(R u1 Z37 1)⟩,⟨(R u29 Z1057 29),(R Z4274 u84 84),(R Z7767 u64 64),(R u29 Z1057 29)⟩,⟨(R u93 Z1592 93),Z4875,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2507 113),Z5711,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z270,Z3564,Z7002,Z270⟩,⟨Z1201,Z4447,Z1201,Z1201⟩,⟨Z1846,Z5148,Z1846,Z1846⟩,⟨Z2660,Z5968,Z2660,Z2660⟩⟩,⟨⟨(R Z455 u77 77),Z3773,Z7377,(R Z455 u77 77)⟩,⟨Z1336,Z4615,Z1336,Z1336⟩,⟨(R u104 (R u103 Z2066 103) 104),(R Z5380 u84 84),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨(R (R Z2861 u40 40) u64 64),Z6368,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u16 Z793 16),Z4008,Z7639,(R u16 Z793 16)⟩,⟨(R u12 Z1430 12),(R Z4797 u84 84),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2253,Z5541,Z2253,Z2253⟩,⟨Z3043,Z6660,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3328,(R Z6847 u64 64),(R u65 Z69 65)⟩,⟨Z1124,(R Z4312 u84 84),Z7830,Z1124⟩,⟨(R Z1653 u80 80),(R Z5073 u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2523 49),Z5738,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z297,Z3617,Z7156,Z297⟩,⟨Z1217,Z4498,Z1217,Z1217⟩,⟨(R u104 Z1862 104),Z5178,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2737,(R Z6028 u64 64),Z2737,Z2737⟩⟩,⟨⟨(R u12 Z522 12),Z3828,Z7507,(R u12 Z522 12)⟩,⟨Z1357,Z4676,Z1357,Z1357⟩,⟨(R u109 Z2122 109),(R Z5413 u84 84),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2879,Z6440,Z2879,Z2879⟩⟩,⟨⟨Z906,Z4035,Z7673,Z906⟩,⟨(R u29 Z1475 29),Z4815,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2298 45),Z5593,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3068 60),Z6718,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3403,Z6876,(R u65 Z117 65)⟩,⟨Z1146,Z4354,Z1146,Z1146⟩,⟨Z1729,Z5096,Z1729,Z1729⟩,⟨(R u113 Z2555 113),Z5778,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3656,Z7236,(R u103 Z342 103)⟩,⟨Z1242,Z4546,Z1242,Z1242⟩,⟨(R Z1947 u40 40),(R Z5323 u84 84),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2777,Z6120,Z2777,Z2777⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z3873,(R Z7565 u64 64),(R u16 (R u12 Z577 12) 16)⟩,⟨Z1391,Z4715,Z1391,Z1391⟩,⟨Z2209,Z5458,Z2209,Z2209⟩,⟨(R u113 Z2939 113),Z6512,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z959,Z4143,Z7712,Z959⟩,⟨(R u29 Z1502 29),Z4834,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z5633 u106 106),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨(R Z3179 u64 64),Z6759,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3235 u64 64),Z6812,(R u65 Z24 65)⟩,⟨Z1001,Z4184,Z7738,Z1001⟩,⟨(R u29 Z1554 29),Z4859,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2385 45),Z5670,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3530,Z6966,(R u65 Z221 65)⟩,⟨Z1183,Z4406,Z1183,Z1183⟩,⟨Z1826,Z5128,Z1826,Z1826⟩,⟨(R u113 Z2614 113),(R Z5846 u106 106),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u104 Z389 104),Z3733,(R Z7282 u64 64),(R u104 Z389 104)⟩,⟨Z1309,Z4587,Z1309,Z1309⟩,⟨(R u103 Z2019 103),(R Z5363 u84 84),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2822,Z6252,Z2822,Z2822⟩⟩,⟨⟨(R Z722 u77 77),Z3991,Z7618,(R Z722 u77 77)⟩,⟨Z1418,Z4767,Z1418,Z1418⟩,⟨(R Z2240 u111 111),Z5517,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u60 Z3002 60),Z6584,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3305,Z6829,(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),(R (R Z4286 u84 84) u106 106),Z7782,(R u93 Z1082 93)⟩,⟨Z1606,(R Z4887 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2511 113),Z5716,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z282,Z3574,Z7027,Z282⟩,⟨Z1205,Z4454,Z1205,Z1205⟩,⟨(R u104 Z1850 104),Z5153,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2678 u84 84) u124 124),Z5988,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u12 Z472 12),Z3799,Z7489,(R u12 Z472 12)⟩,⟨Z1343,(R Z4651 u106 106),Z1343,Z1343⟩,⟨(R u104 Z2070 104),(R Z5388 u84 84),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R Z2866 u40 40) u64 64),Z6388,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u16 Z797 16),Z4015,Z7643,(R u16 Z797 16)⟩,⟨Z1440,Z4801,Z1440,Z1440⟩,⟨(R u12 Z2257 12),Z5554,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3048 u124 124),Z6676,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3339,(R Z6855 u64 64),(R u1 Z89 1)⟩,⟨Z1131,Z4322,Z7835,Z1131⟩,⟨(R Z1657 u80 80),(R Z5079 u84 84),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2527 49),Z5743,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z321 u15 15),Z3633,Z7183,(R Z321 u15 15)⟩,⟨Z1221,Z4518,Z1221,Z1221⟩,⟨Z1871,Z5183,Z1871,Z1871⟩,⟨Z2749,Z6052,Z2749,Z2749⟩⟩,⟨⟨(R u79 Z556 79),Z3832,Z7515,(R u79 Z556 79)⟩,⟨Z1368,Z4688,Z1368,Z1368⟩,⟨Z2151,Z5430,Z2151,Z2151⟩,⟨(R u104 Z2883 104),Z6456,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z927,Z4044,Z7680,Z927⟩,⟨(R u93 Z1485 93),Z4820,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),Z5603,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u60 Z3078 60) u64 64),Z6725,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3456,Z6896,(R u65 Z128 65)⟩,⟨Z1155,Z4363,Z1155,Z1155⟩,⟨Z1736,Z5101,Z1736,Z1736⟩,⟨Z2575,Z5784,Z2575,Z2575⟩⟩,⟨⟨Z353,Z3672,Z7243,Z353⟩,⟨(R Z1249 u84 84),Z4550,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u104 Z1951 104),(R Z5329 u84 84),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2782,Z6156,Z2782,Z2782⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z3877,Z7573,(R u16 (R u12 Z582 12) 16)⟩,⟨Z1396,Z4730,Z1396,Z1396⟩,⟨Z2213,Z5468,Z2213,Z2213⟩,⟨Z2952,Z6525,Z2952,Z2952⟩⟩,⟨⟨(R Z983 u84 84),Z4151,(R Z7717 u64 64),(R Z983 u84 84)⟩,⟨(R u29 Z1506 29),Z4839,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2332 45),Z5639,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3183,Z6769,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3258 u111 111),Z6816,(R u65 Z28 65)⟩,⟨Z1005,(R Z4256 u84 84),Z7749,Z1005⟩,⟨(R u29 Z1566 29),Z4864,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u104 Z2472 104),Z5678,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R Z244 u77 77),Z3536,Z6977,(R Z244 u77 77)⟩,⟨Z1192,Z4418,Z1192,Z1192⟩,⟨Z1833,Z5138,Z1833,Z1833⟩,⟨Z2628,Z5856,Z2628,Z2628⟩⟩,⟨⟨(R u104 Z398 104),Z3758,(R Z7289 u64 64),(R u104 Z398 104)⟩,⟨Z1322,Z4599,Z1322,Z1322⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z5369 u84 84),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u103 Z2832 103),Z6276,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z3996,Z7625,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u60 Z1422 60),(R Z4787 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2244,Z5527,Z2244,Z2244⟩,⟨(R u60 Z3007 60),(R Z6600 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3312 u124 124),Z6834,(R u1 Z45 1)⟩,⟨Z1108,(R Z4296 u84 84),(R Z7796 u64 64),Z1108⟩,⟨(R Z1628 u64 64),Z4892,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2515 113),Z5721,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z288,Z3579,(R Z7035 u64 64),Z288⟩,⟨Z1209,Z4471,Z1209,Z1209⟩,⟨Z1854,Z5159,Z1854,Z1854⟩,⟨Z2705,Z5996,Z2705,Z2705⟩⟩,⟨⟨Z491,Z3806,Z7497,Z491⟩,⟨Z1348,(R Z4658 u106 106),Z1348,Z1348⟩,⟨(R u104 Z2074 104),(R (R Z5401 u84 84) u106 106),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2871,Z6404,Z2871,Z2871⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4024 u106 106),Z7654,(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z4806 u106 106),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z5571 u106 106),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u60 Z3054 60),Z6684,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3353,Z6866,(R u1 Z99 1)⟩,⟨Z1135,Z4332,(R Z7842 u64 64),Z1135⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5084 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),Z5752,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3642,Z7210,(R u79 Z328 79)⟩,⟨Z1227,(R Z4527 u106 106),Z1227,Z1227⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5189,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2762,Z6068,Z2762,Z2762⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z3858,(R Z7521 u64 64),(R u16 (R u12 Z566 12) 16)⟩,⟨Z1380,Z4696,Z1380,Z1380⟩,⟨Z2158,Z5438,Z2158,Z2158⟩,⟨Z2888,Z6476,Z2888,Z2888⟩⟩,⟨⟨(R Z932 u84 84),(R Z4126 u84 84),Z7685,(R Z932 u84 84)⟩,⟨(R u93 Z1490 93),Z4825,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2310 45),(R Z5610 u106 106),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6748,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3491,Z6908,(R u12 Z158 12)⟩,⟨Z1165,Z4370,Z1165,Z1165⟩,⟨Z1761,Z5109,Z1761,Z1761⟩,⟨(R u49 Z2579 49),(R Z5800 u106 106),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3679,Z7250,(R u16 Z358 16)⟩,⟨(R Z1253 u84 84),Z4556,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u104 Z1963 104),(R Z5336 u84 84),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2786,Z6184,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z589 12),Z3881,Z7578,(R u12 Z589 12)⟩,⟨Z1406,Z4753,Z1406,Z1406⟩,⟨Z2218,Z5477,Z2218,Z2218⟩,⟨Z2965,Z6536,Z2965,Z2965⟩⟩,⟨⟨Z988,Z4156,(R Z7722 u64 64),Z988⟩,⟨(R u29 Z1510 29),Z4844,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2336 45),Z5648,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3198,(R Z6778 u64 64),Z3198,Z3198⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3209,Z6800,(R u1 Z8 1)⟩,⟨Z994,Z4170,Z7728,Z994⟩,⟨(R u93 Z1531 93),Z4850,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2358 109),Z5657,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3501,Z6947,(R (R Z188 u76 76) u84 84)⟩,⟨Z1172,Z4383,Z1172,Z1172⟩,⟨Z1789,Z5117,Z1789,Z1789⟩,⟨(R u49 Z2591 49),Z5807,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3715,Z7263,(R u16 Z367 16)⟩,⟨(R u93 Z1286 93),Z4568,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5347 u84 84),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2805,Z6212,Z2805,Z2805⟩⟩,⟨⟨Z696,Z3886,Z7586,Z696⟩,⟨Z1411,Z4758,Z1411,Z1411⟩,⟨Z2229,(R Z5492 u106 106),Z2229,Z2229⟩,⟨(R Z2994 u124 124),Z6556,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3292,Z6822,(R u65 Z34 65)⟩,⟨Z1010,(R Z4270 u84 84),(R Z7758 u64 64),Z1010⟩,⟨(R u93 Z1583 93),Z4871,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2490 49),Z5700,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z267,Z3546,Z6989,Z267⟩,⟨Z1198,(R Z4442 u106 106),Z1198,Z1198⟩,⟨(R Z1841 u40 40),Z5144,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u60 Z2646 60),Z5956,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u65 Z441 65),Z3763,Z7346,(R u65 Z441 65)⟩,⟨Z1330,Z4607,Z1330,Z1330⟩,⟨(R u104 (R u103 Z2063 103) 104),(R Z5376 u84 84),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z2844,Z6356,Z2844,Z2844⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z4004,Z7636,(R u16 (R u12 Z790 12) 16)⟩,⟨(R u12 Z1427 12),(R Z4793 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u12 Z2249 12),Z5536,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3037,Z6648,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3318,Z6841,(R u65 Z66 65)⟩,⟨Z1119,(R Z4308 u84 84),Z7824,Z1119⟩,⟨Z1645,Z4899,Z1645,Z1645⟩,⟨(R u113 Z2520 113),(R Z5734 u106 106),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z294,Z3614,Z7113,Z294⟩,⟨Z1214,Z4494,Z1214,Z1214⟩,⟨Z1859,(R Z5173 u106 106),Z1859,Z1859⟩,⟨(R u113 Z2726 113),Z6016,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3823,Z7503,(R (R Z509 u76 76) u106 106)⟩,⟨Z1354,(R Z4671 u106 106),Z1354,Z1354⟩,⟨(R u45 Z2084 45),(R Z5408 u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u104 Z2876 104),Z6428,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨Z883,Z4031,Z7670,Z883⟩,⟨(R u29 Z1471 29),Z4812,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5580,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u60 Z3062 60),Z6704,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3375,Z6872,(R u1 Z104 1)⟩,⟨Z1143,Z4350,(R Z7848 u64 64),Z1143⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5092,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),(R Z5772 u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3652,Z7231,(R u103 Z336 103)⟩,⟨Z1236,Z4536,Z1236,Z1236⟩,⟨Z1943,(R Z5317 u84 84),Z1943,Z1943⟩,⟨Z2774,Z6092,Z2774,Z2774⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z3864,(R Z7556 u64 64),(R u16 (R u12 Z572 12) 16)⟩,⟨Z1385,Z4707,Z1385,Z1385⟩,⟨Z2197,Z5454,Z2197,Z2197⟩,⟨(R u113 Z2928 113),Z6496,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z954,Z4135,(R Z7696 u64 64),Z954⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z4831 u106 106),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2322 109),Z5621,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,Z6755,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3232 u64 64),Z6806,(R u65 Z21 65)⟩,⟨Z998,Z4175,Z7734,Z998⟩,⟨(R u93 Z1535 93),Z4855,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2365 109),Z5666,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3512,(R Z6958 u64 64),(R (R Z192 u76 76) u84 84)⟩,⟨Z1179,Z4402,Z1179,Z1179⟩,⟨Z1820,Z5123,Z1820,Z1820⟩,⟨(R u113 Z2605 113),(R Z5838 u106 106),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u104 Z383 104),Z3721,Z7276,(R u104 Z383 104)⟩,⟨(R u93 Z1299 93),Z4576,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5354 u84 84),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2818,(R Z6232 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z3986 u84 84),Z7614,(R (R Z719 u77 77) u80 80)⟩,⟨Z1415,Z4763,Z1415,Z1415⟩,⟨(R Z2236 u111 111),Z5502,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z2998 u106 106) u124 124),Z6573,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3299,Z6826,(R u1 Z38 1)⟩,⟨(R u93 Z1070 93),(R Z4276 u84 84),Z7776,(R u93 Z1070 93)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z4883 u106 106),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2508 113),Z5712,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z275,Z3566,Z7016,Z275⟩,⟨Z1202,Z4450,Z1202,Z1202⟩,⟨Z1847,(R Z5150 u106 106),Z1847,Z1847⟩,⟨(R Z2675 u124 124),Z5976,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z459,Z3774,Z7381,Z459⟩,⟨Z1337,Z4616,Z1337,Z1337⟩,⟨(R u104 Z2067 104),(R Z5381 u84 84),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R Z2862 u64 64),Z6376,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z4011,Z7640,(R u16 (R u12 Z794 12) 16)⟩,⟨(R u60 Z1431 60),(R Z4798 u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 Z2254 60),Z5546,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3044,Z6664,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3333,Z6849,(R u65 Z70 65)⟩,⟨Z1125,Z4314,(R Z7831 u64 64),Z1125⟩,⟨Z1654,(R Z5075 u84 84),Z1654,Z1654⟩,⟨(R u49 Z2524 49),Z5739,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z298,Z3619,Z7165,Z298⟩,⟨Z1218,Z4507,Z1218,Z1218⟩,⟨(R u104 Z1863 104),Z5179,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2743,Z6036,Z2743,Z2743⟩⟩,⟨⟨(R u79 Z550 79),Z3829,Z7509,(R u79 Z550 79)⟩,⟨Z1358,Z4679,Z1358,Z1358⟩,⟨(R u109 Z2128 109),Z5420,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u104 Z2880 104),Z6444,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z907,Z4036,Z7675,Z907⟩,⟨(R u29 Z1477 29),Z4816,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),Z5594,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3072 60),Z6719,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3434,(R Z6877 u64 64),(R u65 Z118 65)⟩,⟨Z1147,Z4355,Z1147,Z1147⟩,⟨Z1730,Z5097,Z1730,Z1730⟩,⟨(R u113 Z2556 113),Z5779,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3658,(R Z7237 u64 64),(R u79 Z343 79)⟩,⟨Z1243,Z4547,Z1243,Z1243⟩,⟨(R Z1948 u40 40),(R Z5325 u84 84),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2778,Z6136,Z2778,Z2778⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z3874,Z7567,(R u16 (R u12 Z578 12) 16)⟩,⟨Z1392,Z4716,Z1392,Z1392⟩,⟨Z2210,Z5459,Z2210,Z2210⟩,⟨Z2942,Z6516,Z2942,Z2942⟩⟩,⟨⟨Z960,Z4146,Z7713,Z960⟩,⟨(R u29 Z1503 29),Z4836,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2329,(R Z5634 u106 106),Z2329,Z2329⟩,⟨(R Z3180 u64 64),Z6761,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3237,Z6813,(R u65 Z25 65)⟩,⟨Z1002,Z4186,Z7739,Z1002⟩,⟨(R u29 Z1555 29),(R Z4861 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2394 45),Z5671,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3531,Z6969,(R u65 Z226 65)⟩,⟨Z1184,Z4407,Z1184,Z1184⟩,⟨Z1827,Z5129,Z1827,Z1827⟩,⟨(R u113 Z2615 113),(R Z5849 u106 106),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z391,Z3735,Z7284,Z391⟩,⟨Z1310,Z4588,Z1310,Z1310⟩,⟨(R u103 Z2022 103),(R Z5364 u84 84),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2823 103),Z6260,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u79 Z767 79),Z3992,Z7619,(R u79 Z767 79)⟩,⟨(R u12 Z1419 12),(R Z4784 u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R Z2241 u111 111),Z5520,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u60 Z3003 60),Z6588,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3306,Z6830,(R u1 Z42 1)⟩,⟨Z1091,(R (R Z4288 u84 84) u106 106),(R Z7786 u64 64),Z1091⟩,⟨(R u16 Z1612 16),(R Z4888 u106 106),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2512 113),(R Z5718 u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z284,Z3575,Z7028,Z284⟩,⟨Z1206,Z4462,Z1206,Z1206⟩,⟨(R u104 Z1851 104),Z5155,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2679 u84 84) u124 124),Z5989,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u12 Z475 12),Z3800,Z7490,(R u12 Z475 12)⟩,⟨Z1344,(R Z4652 u106 106),Z1344,Z1344⟩,⟨(R u104 Z2071 104),(R (R Z5397 u84 84) u106 106),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2867,Z6392,Z2867,Z2867⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4016,Z7645,(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1460 u76 76) u84 84),Z4802,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z5557,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R Z3049 u124 124),Z6680,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3341,Z6863,(R u1 Z90 1)⟩,⟨Z1132,Z4326,(R Z7836 u64 64),Z1132⟩,⟨(R Z1658 u80 80),(R (R Z5081 u84 84) u106 106),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2528 49),Z5745,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3635,(R Z7187 u64 64),(R Z323 u39 39)⟩,⟨Z1223,Z4519,Z1223,Z1223⟩,⟨(R u45 Z1879 45),Z5185,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2750,Z6056,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z557 79),Z3842,Z7516,(R u79 Z557 79)⟩,⟨Z1369,Z4691,Z1369,Z1369⟩,⟨Z2152,Z5432,Z2152,Z2152⟩,⟨Z2884,Z6460,Z2884,Z2884⟩⟩,⟨⟨Z929,Z4046,(R Z7681 u64 64),Z929⟩,⟨(R u93 Z1486 93),Z4821,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2305 45),Z5604,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3105,Z6726,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3458,Z6904,(R u65 Z129 65)⟩,⟨Z1158,Z4364,Z1158,Z1158⟩,⟨Z1737,Z5104,Z1737,Z1737⟩,⟨(R u49 Z2576 49),Z5788,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z354,Z3674,Z7245,Z354⟩,⟨(R Z1250 u84 84),Z4551,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u104 Z1953 104),(R Z5330 u84 84),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2783,Z6160,Z2783,Z2783⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z3878,Z7575,(R u16 (R u12 Z583 12) 16)⟩,⟨Z1400,Z4731,Z1400,Z1400⟩,⟨Z2214,Z5469,Z2214,Z2214⟩,⟨(R u60 Z2958 60),Z6528,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z984 u84 84),Z4152,Z7718,(R Z984 u84 84)⟩,⟨(R u29 Z1507 29),Z4840,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2333 45),Z5643,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3195,Z6772,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3259,(R Z6817 u64 64),(R u65 Z29 65)⟩,⟨Z1006,(R Z4258 u84 84),Z7751,Z1006⟩,⟨(R u29 Z1568 29),Z4866,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2473,Z5679,Z2473,Z2473⟩⟩,⟨⟨Z247,Z3538,Z6979,Z247⟩,⟨Z1193,Z4419,Z1193,Z1193⟩,⟨Z1834,Z5139,Z1834,Z1834⟩,⟨(R u60 Z2633 60),Z5864,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R Z400 u80 80),Z3759,(R Z7291 u64 64),(R Z400 u80 80)⟩,⟨Z1323,Z4602,Z1323,Z1323⟩,⟨(R u104 (R u103 Z2059 103) 104),(R Z5371 u84 84),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u103 Z2833 103),Z6280,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z3998,(R Z7626 u64 64),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z4788 u84 84),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u60 Z2245 60),Z5531,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3009 60),Z6632,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3313 u124 124),Z6836,(R u65 Z62 65)⟩,⟨Z1111,(R Z4298 u84 84),Z7818,Z1111⟩,⟨Z1637,Z4893,Z1637,Z1637⟩,⟨(R u113 Z2516 113),Z5723,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z289,Z3589,Z7083,Z289⟩,⟨Z1210,Z4472,Z1210,Z1210⟩,⟨(R u104 Z1855 104),Z5160,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2708 113),Z6001,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z502,Z3813,Z7498,Z502⟩,⟨Z1349,(R Z4659 u106 106),Z1349,Z1349⟩,⟨(R u104 Z2075 104),(R (R Z5402 u84 84) u106 106),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u104 Z2872 104),Z6408,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4025,(R Z7659 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z4807,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2273,Z5572,Z2273,Z2273⟩,⟨(R u60 Z3055 60),(R Z6688 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3357,Z6867,(R u1 Z100 1)⟩,⟨Z1137,Z4334,Z7844,Z1137⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5088,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),Z5756,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3644,Z7212,(R u103 Z330 103)⟩,⟨Z1229,Z4531,Z1229,Z1229⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5192,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2764,Z6076,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z567 12),Z3859,Z7546,(R u12 Z567 12)⟩,⟨Z1381,Z4702,Z1381,Z1381⟩,⟨Z2159,Z5439,Z2159,Z2159⟩,⟨(R u49 Z2895 49),Z6480,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z933 u84 84),Z4130,(R Z7686 u64 64),(R Z933 u84 84)⟩,⟨(R u93 Z1492 93),Z4826,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2312 45),Z5612,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6750,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3495,Z6910,(R u12 Z159 12)⟩,⟨Z1167,Z4374,Z1167,Z1167⟩,⟨(R Z1762 u106 106),Z5110,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2587 49),(R Z5801 u106 106),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z359,Z3707,Z7251,Z359⟩,⟨Z1254,(R Z4563 u106 106),Z1254,Z1254⟩,⟨(R u104 Z1964 104),(R Z5340 u84 84),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2787,Z6188,Z2787,Z2787⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3882,Z7581,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1407,Z4754,Z1407,Z1407⟩,⟨Z2219,Z5479,Z2219,Z2219⟩,⟨Z2971,Z6541,Z2971,Z2971⟩⟩,⟨⟨Z990,(R Z4162 u106 106),Z7724,Z990⟩,⟨(R u93 Z1527 93),Z4845,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2337 45),Z5649,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3205,Z6793,Z3205,Z3205⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3211,Z6802,(R u1 Z18 1)⟩,⟨Z995,Z4171,Z7730,Z995⟩,⟨(R u93 Z1532 93),(R Z4852 u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2359 109),Z5658,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z189 u76 76),Z3503,Z6948,(R Z189 u76 76)⟩,⟨Z1173,Z4384,Z1173,Z1173⟩,⟨(R u103 Z1796 103),Z5118,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2602 113),Z5809,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3716,Z7272,(R u16 Z370 16)⟩,⟨(R u93 Z1287 93),Z4571,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 (R u103 Z2006 103) 104),(R Z5350 u84 84),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R Z2810 u39 39),Z6216,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z714,Z3978,(R Z7587 u64 64),Z714⟩,⟨Z1412,Z4759,Z1412,Z1412⟩,⟨Z2230,Z5494,Z2230,Z2230⟩,⟨(R (R Z2995 u106 106) u124 124),Z6560,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3293,Z6823,Z35⟩,⟨Z1042,(R Z4272 u84 84),Z7761,Z1042⟩,⟨(R u93 Z1590 93),Z4872,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),Z5701,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z268,Z3547,(R Z6991 u64 64),Z268⟩,⟨Z1199,(R Z4443 u106 106),Z1199,Z1199⟩,⟨(R Z1844 u40 40),Z5146,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u60 Z2648 60),Z5960,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z446 65),Z3765,Z7351,(R u65 Z446 65)⟩,⟨Z1333,Z4608,Z1333,Z1333⟩,⟨(R u104 (R u103 Z2064 103) 104),(R Z5377 u84 84),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2847,Z6360,Z2847,Z2847⟩⟩,⟨⟨(R u16 Z791 16),Z4006,Z7637,(R u16 Z791 16)⟩,⟨(R u60 Z1428 60),(R Z4794 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2250 60),Z5537,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3038,(R Z6652 u64 64),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3325,Z6842,(R u65 Z67 65)⟩,⟨Z1121,(R Z4309 u84 84),Z7825,Z1121⟩,⟨Z1647,Z4900,Z1647,Z1647⟩,⟨(R u113 Z2521 113),(R Z5736 u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z295,Z3615,(R Z7117 u64 64),Z295⟩,⟨Z1215,Z4495,Z1215,Z1215⟩,⟨Z1860,(R Z5174 u106 106),Z1860,Z1860⟩,⟨Z2731,Z6020,Z2731,Z2731⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3826,Z7505,(R (R Z511 u76 76) u106 106)⟩,⟨Z1355,(R Z4672 u106 106),Z1355,Z1355⟩,⟨(R u45 Z2095 45),(R Z5410 u84 84),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2877,Z6432,Z2877,Z2877⟩⟩,⟨⟨Z894,Z4032,Z7671,Z894⟩,⟨(R u29 Z1473 29),Z4813,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z5586,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u60 Z3066 60),(R Z6708 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3382,(R Z6873 u64 64),(R u65 Z115 65)⟩,⟨Z1144,Z4351,(R Z7850 u64 64),Z1144⟩,⟨Z1712,Z5093,Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z5774,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3653,Z7233,(R u79 Z340 79)⟩,⟨Z1237,Z4538,Z1237,Z1237⟩,⟨(R Z1945 u40 40),(R Z5318 u84 84),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2775,Z6096,Z2775,Z2775⟩⟩,⟨⟨(R u12 Z573 12),Z3866,Z7559,(R u12 Z573 12)⟩,⟨Z1388,Z4708,Z1388,Z1388⟩,⟨Z2198,Z5455,Z2198,Z2198⟩,⟨(R u113 Z2933 113),Z6500,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z957,Z4138,Z7699,Z957⟩,⟨Z1500,Z4832,Z1500,Z1500⟩,⟨(R u109 Z2323 109),Z5623,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3175,Z6757,Z3175,Z3175⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3233 u64 64),Z6807,(R u65 Z22 65)⟩,⟨Z999,Z4182,Z7735,Z999⟩,⟨(R u93 Z1536 93),Z4857,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2381 u106 106),Z5667,(R Z2381 u106 106),(R Z2381 u106 106)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3527,Z6959,(R (R Z193 u76 76) u84 84)⟩,⟨Z1180,Z4403,Z1180,Z1180⟩,⟨Z1821,Z5125,Z1821,Z1821⟩,⟨(R u113 Z2612 113),(R Z5843 u106 106),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z385,Z3722,(R Z7277 u64 64),Z385⟩,⟨Z1304,Z4583,Z1304,Z1304⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z5357 u84 84),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2820,Z6244,Z2820,Z2820⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z3988 u84 84),Z7615,(R (R Z720 u77 77) u80 80)⟩,⟨(R u12 Z1416 12),Z4764,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2237 u111 111),Z5510,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z2999,Z6576,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3300,Z6827,(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),(R Z4278 u84 84),Z7777,(R u93 Z1076 93)⟩,⟨(R u93 Z1594 93),(R Z4884 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2509 113),Z5713,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z276,Z3570,Z7017,Z276⟩,⟨Z1203,Z4451,Z1203,Z1203⟩,⟨Z1848,Z5151,Z1848,Z1848⟩,⟨(R (R Z2676 u84 84) u124 124),Z5980,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z465,Z3793,Z7390,Z465⟩,⟨Z1341,Z4618,Z1341,Z1341⟩,⟨(R u104 Z2068 104),(R (R Z5383 u84 84) u106 106),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R (R Z2864 u40 40) u64 64),Z6380,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z4012,Z7641,(R u16 (R u12 Z795 12) 16)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z4799,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u12 Z2255 12),Z5549,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3046 u124 124),Z6668,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3335,Z6850,(R u65 Z71 65)⟩,⟨Z1127,Z4315,(R Z7832 u64 64),Z1127⟩,⟨(R Z1655 u80 80),(R Z5077 u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2525 49),Z5741,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z299,Z3620,(R Z7166 u64 64),Z299⟩,⟨Z1219,Z4515,Z1219,Z1219⟩,⟨Z1864,Z5181,Z1864,Z1864⟩,⟨Z2746,Z6040,Z2746,Z2746⟩⟩,⟨⟨(R u79 Z551 79),Z3830,Z7510,(R u79 Z551 79)⟩,⟨Z1359,Z4680,Z1359,Z1359⟩,⟨(R Z2133 u106 106),Z5426,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2881,(R Z6448 u64 64),Z2881,Z2881⟩⟩,⟨⟨Z908,Z4042,(R Z7677 u64 64),Z908⟩,⟨(R u29 Z1483 29),Z4817,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2301 45),Z5599,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6720,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3451,Z6881,(R u65 Z125 65)⟩,⟨Z1148,Z4356,Z1148,Z1148⟩,⟨Z1734,Z5098,Z1734,Z1734⟩,⟨(R u113 Z2557 113),Z5781,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z3660,Z7238,(R u103 (R u79 Z344 79) 103)⟩,⟨Z1247,Z4548,Z1247,Z1247⟩,⟨Z1949,(R Z5326 u84 84),Z1949,Z1949⟩,⟨Z2780,Z6144,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z579 12),Z3875,Z7571,(R u12 Z579 12)⟩,⟨Z1394,Z4719,Z1394,Z1394⟩,⟨Z2211,Z5460,Z2211,Z2211⟩,⟨Z2946,Z6520,Z2946,Z2946⟩⟩,⟨⟨Z962,Z4147,Z7715,Z962⟩,⟨(R u29 Z1504 29),Z4837,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2330 45),(R Z5636 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3181 u64 64),(R Z6763 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3242,Z6814,(R u65 Z26 65)⟩,⟨Z1003,Z4187,(R Z7740 u64 64),Z1003⟩,⟨(R u29 Z1557 29),Z4862,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2435,Z5674,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z227 65),Z3533,Z6971,(R u65 Z227 65)⟩,⟨Z1187,Z4414,Z1187,Z1187⟩,⟨Z1828,Z5133,Z1828,Z1828⟩,⟨(R u113 Z2616 113),Z5853,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3737,Z7285,(R u104 Z392 104)⟩,⟨Z1316,(R Z4593 u106 106),Z1316,Z1316⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z5366 u84 84) u106 106),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u103 Z2827 103),Z6268,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z3994,Z7620,(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u60 Z1420 60),(R Z4785 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2242,Z5521,Z2242,Z2242⟩,⟨(R u60 Z3005 60),Z6592,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3310,Z6832,(R u1 Z43 1)⟩,⟨Z1095,(R Z4293 u84 84),Z7789,Z1095⟩,⟨(R u16 Z1620 16),Z4889,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2513 113),Z5719,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z285,Z3577,Z7029,Z285⟩,⟨Z1207,Z4464,Z1207,Z1207⟩,⟨Z1852,Z5156,Z1852,Z1852⟩,⟨(R (R Z2680 u84 84) u124 124),Z5992,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z476,Z3801,Z7494,Z476⟩,⟨Z1345,(R Z4655 u106 106),Z1345,Z1345⟩,⟨(R u104 Z2072 104),(R (R Z5398 u84 84) u106 106),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2868,Z6396,Z2868,Z2868⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4022 u106 106),(R Z7651 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1462 u76 76) u124 124),Z4803,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u60 Z2259 60),(R Z5567 u106 106),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3050 u124 124),Z6681,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3351,Z6864,(R u1 Z91 1)⟩,⟨Z1133,Z4327,Z7840,Z1133⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5082 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),Z5746,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z3639,Z7203,(R (R Z324 u15 15) u39 39)⟩,⟨Z1224,Z4520,Z1224,Z1224⟩,⟨(R u45 Z1880 45),Z5186,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2754,Z6060,Z2754,Z2754⟩⟩,⟨⟨Z558,Z3847,Z7517,Z558⟩,⟨Z1370,Z4694,Z1370,Z1370⟩,⟨Z2156,Z5434,Z2156,Z2156⟩,⟨(R u104 Z2885 104),Z6468,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R Z930 u84 84),Z4047,Z7683,(R Z930 u84 84)⟩,⟨(R u93 Z1488 93),Z4822,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2306 45),Z5606,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6737,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3488,Z6905,(R u65 Z130 65)⟩,⟨Z1160,Z4366,Z1160,Z1160⟩,⟨(R Z1759 u106 106),Z5105,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2577 49),(R Z5796 u106 106),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3675,(R Z7247 u64 64),(R u16 Z355 16)⟩,⟨Z1251,Z4552,Z1251,Z1251⟩,⟨(R u104 Z1954 104),(R Z5334 u84 84),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2784,(R Z6168 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z3879,Z7576,(R u16 (R u12 Z584 12) 16)⟩,⟨Z1402,Z4732,Z1402,Z1402⟩,⟨Z2215,Z5471,Z2215,Z2215⟩,⟨(R u60 Z2959 60),(R Z6532 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z985 u84 84),Z4154,Z7720,(R Z985 u84 84)⟩,⟨(R u29 Z1508 29),(R Z4842 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2334 45),Z5645,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3196,Z6773,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3260 u111 111),Z6818,(R u65 Z30 65)⟩,⟨Z1007,(R Z4260 u84 84),Z7752,Z1007⟩,⟨(R u93 Z1580 93),Z4867,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u104 Z2475 104),(R Z5688 u106 106),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z261,Z3539,Z6980,Z261⟩,⟨Z1195,Z4427,Z1195,Z1195⟩,⟨Z1838,(R Z5141 u106 106),Z1838,Z1838⟩,⟨(R u60 Z2639 60),Z5865,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z429,Z3760,(R Z7292 u64 64),Z429⟩,⟨Z1327,Z4603,Z1327,Z1327⟩,⟨(R u104 (R u103 Z2060 103) 104),(R Z5372 u84 84),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨Z2835,Z6284,Z2835,Z2835⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z3999,(R Z7629 u64 64),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1424,(R Z4789 u84 84),Z1424,Z1424⟩,⟨(R u12 Z2246 12),Z5532,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3011,Z6636,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3314,Z6837,(R u65 Z63 65)⟩,⟨Z1114,(R Z4300 u84 84),Z7820,Z1114⟩,⟨Z1639,Z4894,Z1639,Z1639⟩,⟨(R u113 Z2517 113),Z5724,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z290,Z3591,Z7084,Z290⟩,⟨Z1211,Z4475,Z1211,Z1211⟩,⟨(R u104 Z1856 104),Z5161,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2713 113),Z6004,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3816,(R Z7500 u64 64),(R Z506 u76 76)⟩,⟨Z1350,(R Z4666 u106 106),Z1350,Z1350⟩,⟨(R u104 Z2076 104),(R Z5403 u84 84),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2873,Z6412,Z2873,Z2873⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4027,Z7667,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1468 29),Z4808,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5573,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u60 Z3056 60),Z6692,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3359,(R Z6868 u64 64),(R u1 Z101 1)⟩,⟨Z1138,Z4335,(R Z7845 u64 64),Z1138⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5089,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),(R Z5768 u106 106),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3645,Z7216,(R u79 Z331 79)⟩,⟨Z1230,Z4532,Z1230,Z1230⟩,⟨(R u109 Z1917 109),(R Z5313 u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2768,Z6080,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z569 12),Z3860,Z7547,(R u12 Z569 12)⟩,⟨Z1382,Z4703,Z1382,Z1382⟩,⟨Z2160,Z5441,Z2160,Z2160⟩,⟨(R u49 Z2907 49),Z6484,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z934,Z4131,(R Z7687 u64 64),Z934⟩,⟨(R u93 Z1493 93),Z4827,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),Z5615,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6751,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z160,Z3496,Z6912,Z160⟩,⟨Z1169,Z4378,Z1169,Z1169⟩,⟨(R Z1763 u106 106),Z5111,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2588 49),Z5802,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3708,Z7258,(R u16 Z361 16)⟩,⟨(R u29 Z1255 29),(R Z4564 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 Z1966 104),(R Z5341 u84 84),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2791,Z6192,Z2791,Z2791⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3883,Z7582,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1408,Z4755,Z1408,Z1408⟩,⟨Z2223,Z5480,Z2223,Z2223⟩,⟨Z2979,Z6544,Z2979,Z2979⟩⟩,⟨⟨Z991,(R Z4163 u106 106),Z7725,Z991⟩,⟨(R u93 Z1528 93),Z4847,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2338 45),Z5653,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3206,Z6794,Z3206,Z3206⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39946 ok39946)
