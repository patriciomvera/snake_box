import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s20729 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (node (lf 3825606665) (lf 936838892849070116) (lf 3825606665) (lf 3825606665)) (lf 57729796874249) (lf 1135037413930598572)) (node (node (lf 1155085) (lf 112161863598126) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1153059509154873452) (lf 1450033) (lf 1450033)) (lf 6510223437) (lf 2105577)) (node (node (lf 97316510998665) (lf 112160789856286) (lf 97316510998665) (lf 97316510998665)) (node (lf 135802102669491) (lf 7674584201973245181964) (lf 135802102669491) (lf 135802102669491)) (lf 2056415) (lf 3244301)) (node (node (lf 51129237020685) (lf 139653010145376) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564735) (lf 8781541981979301953572) (lf 1564735) (lf 1564735)) (lf 1876069) (lf 3440973))) (node (node (node (lf 4630618117) (lf 1179664) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416781) (lf 1130511270421233712) (lf 59926672416781) (lf 59926672416781)) (lf 128106595131529) (lf 1144045712696983726)) (node (node (lf 95118293082253) (lf 117659958689846) (lf 95118293082253) (lf 95118293082253)) (node (lf 864788446912544912) (lf 7674485120582419595272) (lf 864788446912544912) (lf 864788446912544912)) (lf 14295916691) (lf 9445872513900345131228)) (node (node (lf 12013707411) (lf 98967723868206) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558581) (lf 8560027918612425900046) (lf 35737953558581) (lf 35737953558581)) (lf 15101305037) (lf 3473695)) (node (node (lf 2080612369) (lf 1130537656016338952) (lf 2080612369) (lf 2080612369)) (node (lf 17114325175) (lf 9445525690541763067942) (lf 17114325175) (lf 17114325175)) (lf 15369543845) (lf 3440987))) (node (node (node (lf 2617319431) (lf 94568469331996) (lf 2617319431) (lf 2617319431)) (node (lf 103915460010125) (lf 1130538758749208632) (lf 103915460010125) (lf 103915460010125)) (lf 59928551661581) (lf 16443662517)) (node (node (lf 87420906365067) (lf 117661435084876) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325255864341) (lf 9445480638052814864392) (lf 64325255864341) (lf 64325255864341)) (lf 1761367) (lf 9445881521099197104318)) (node (node (lf 117110136348821) (lf 116560312827956) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548459) (lf 8781478922788425629716) (lf 1548459) (lf 1548459)) (lf 8523604055) (lf 3359023)) (node (node (lf 98967590576260) (lf 1130494775464869902) (lf 98967590576260) (lf 98967590576260)) (node (lf 11953940565911115726917) (lf 8781587024572645507120) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 16577847527) (lf 3211625))) (node (node (node (lf 13355901063) (lf 123155906297886) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943850287122169870) (lf 1153059506604736582) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 8707854107422429315212) (lf 16577781943)) (node (node (lf 1140973577) (lf 95667980976156) (lf 1140973577) (lf 1140973577)) (node (lf 9002857885867424759972) (lf 8707908112678497615880) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1761481) (lf 141304224555201)) (node (node (lf 819742003734659206) (lf 112163608428616) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094074925) (lf 6789194542823244169252) (lf 4094074925) (lf 4094074925)) (lf 17248821457) (lf 3506491)) (node (node (lf 3288653861) (lf 1153059503249293332) (lf 3288653861) (lf 3288653861)) (node (lf 127008023044231) (lf 9076861041537218084932) (lf 127008023044231) (lf 127008023044231)) (lf 15906726059) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1130500274633703462) (lf 1400875) (lf 1400875)) (lf 110514274869385) (lf 1135037413527748780)) (node (node (lf 80999653353768227677749252) (lf 138550143057966) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362477615) (lf 1153059509289091182) (lf 4362477615) (lf 4362477615)) (lf 6510223377) (lf 1024123)) (node (node (lf 792713258540826760) (lf 7084333445201925619756) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 135802102669479) (lf 8707800028486463782924) (lf 135802102669479) (lf 135802102669479)) (lf 9224371956932425629850) (lf 3162391)) (node (node (lf 990895282651873428) (lf 1130484879457419272) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228309039) (lf 8707800041680603316260) (lf 4228309039) (lf 4228309039)) (lf 7852630117) (lf 3359055))) (node (node (node (lf 10000343173) (lf 86871082516496) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238059478307651596) (lf 1130533260654116912) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 15638012041) (lf 16443662547)) (node (node (lf 112710479093893) (lf 112163071557696) (lf 112710479093893) (lf 112710479093893)) (node (lf 11289920813158069854226) (lf 7305649318299359805448) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 64327135158293) (lf 9335178535360133824700)) (node (node (lf 7748434236364146507923) (lf 7822284274044454305838) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719541) (lf 6789149494732342476814) (lf 106115288719541) (lf 106115288719541)) (lf 16980353237) (lf 3211553)) (node (node (lf 6509813777) (lf 1130484879725854732) (lf 6509813777) (lf 6509813777)) (node (lf 1581121) (lf 7674737338654227218470) (lf 1581121) (lf 1581121)) (lf 7047274567) (lf 3318163))) (node (node (node (lf 4764852231) (lf 109961632350236) (lf 4764852231) (lf 4764852231)) (node (lf 8707709976289488486540) (lf 1130531062973005892) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 100344827939109294114947084) (lf 16443547829)) (node (node (lf 96217938911371) (lf 117661971955796) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 9445525674049088651272) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 12617996332616565440534) (lf 70927023841345)) (node (node (lf 954862087519248516) (lf 109963377180726) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564843) (lf 7674584207470803320854) (lf 1564843) (lf 1564843)) (lf 8523603999) (lf 3162419)) (node (node (lf 1026919682631049348) (lf 1130512367651176462) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 112713432342661) (lf 8560172056890246201400) (lf 112713432342661) (lf 112713432342661)) (lf 16577781927) (lf 3244397))) (node (node (node (lf 79174032212100) (lf 98967589650476) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318524477583) (lf 1130537660848177232) (lf 97318524477583) (lf 97318524477583)) (lf 5436399631) (lf 17249001717)) (node (node (lf 44533509398543) (lf 109961632350236) (lf 44533509398543) (lf 44533509398543)) (node (lf 1499191) (lf 9076870015751124008968) (lf 1499191) (lf 1499191)) (lf 1843401) (lf 3187075)) (node (node (lf 963870386419851398) (lf 139651399532616) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389107757) (lf 8560081973902582349860) (lf 8389107757) (lf 8389107757)) (lf 942181) (lf 3408193)) (node (node (lf 3825606695) (lf 1130512368188047382) (lf 3825606695) (lf 3825606695)) (node (lf 1035945575462789254) (lf 9076861042636729712710) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 68726792478797) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 94567664025616) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 1130517866820010022) (lf 11611234443) (lf 11611234443)) (lf 15638012103) (lf 13503584176538450182190)) (node (node (lf 86321394720907) (lf 116560312827956) (lf 86321394720907) (lf 86321394720907)) (node (lf 35737416605713) (lf 5239505895649074839560) (lf 35737416605713) (lf 35737416605713)) (lf 123709085556881) (lf 2056435)) (node (node (lf 1204243) (lf 100067101294636) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 6051198666989325418510) (lf 105015642742935) (lf 105015642742935)) (lf 8389402717) (lf 3375389)) (node (node (lf 2080563215) (lf 1130500272620437512) (lf 2080563215) (lf 2080563215)) (node (lf 8523341871) (lf 9445669804630327558180) (lf 8523341871) (lf 8523341871)) (lf 15906709733) (lf 3424597))) (node (node (node (lf 11074117765) (lf 7084333429808762830864) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 1153059505128341552) (lf 97318390292621) (lf 97318390292621)) (lf 15772262603) (lf 68727329415253)) (node (node (lf 7527046286980976582794) (lf 1572928) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282388627) (lf 9002749773083725561864) (lf 12282388627) (lf 12282388627)) (lf 102762974726246480931749908) (lf 115457138711704186634747998)) (node (node (lf 46732801187861) (lf 116559910174766) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565532897460) (lf 9076861011850404134926) (lf 105565532897460) (lf 105565532897460)) (lf 16980353181) (lf 3260711)) (node (node (lf 6510092317) (lf 1130511268005314572) (lf 6510092317) (lf 6510092317)) (node (lf 106115691389105) (lf 9445777892120896274470) (lf 106115691389105) (lf 106115691389105)) (lf 7449927719) (lf 3490145))) (node (node (node (lf 9597689991) (lf 123155772080156) (lf 9597689991) (lf 9597689991)) (node (lf 26941189316623) (lf 1130538759554515012) (lf 26941189316623) (lf 26941189316623)) (lf 130306155323589) (lf 69826975031351)) (node (node (lf 783713206245908618) (lf 1753174) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 103916265447589) (lf 8560117987306438590472) (lf 103916265447589) (lf 103916265447589)) (lf 16577650887) (lf 17249067261)) (node (node (lf 10256777031044682629126) (lf 138550679928886) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2056363) (lf 6789149506826970382372) (lf 2056363) (lf 2056363)) (lf 17114587351) (lf 3473717)) (node (node (lf 10847144912193109417990) (lf 1130534357884059662) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1026937276964864197) (lf 9076861034940148318264) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 7047258185) (lf 3285391))) (node (node (node (lf 109960827576454) (lf 116559775957036) (lf 109960827576454) (lf 109960827576454)) (node (lf 131403384971407) (lf 1130534363923857512) (lf 131403384971407) (lf 131403384971407)) (lf 5033746447) (lf 17249001657)) (node (node (lf 44533509398541) (lf 139648446742556) (lf 44533509398541) (lf 44533509398541)) (node (lf 65424767508503) (lf 7674485122781442850828) (lf 65424767508503) (lf 65424767508503)) (lf 778323) (lf 3449251)) (node (node (lf 1302683) (lf 138552156323916) (lf 1302683) (lf 1302683)) (node (lf 12953559197) (lf 8560118002699601379364) (lf 12953559197) (lf 12953559197)) (lf 1594336947366314084) (lf 3195205)) (node (node (lf 7046897703) (lf 1130534358420930582) (lf 7046897703) (lf 7046897703)) (node (lf 57729259987013) (lf 9076870068527682142312) (lf 57729259987013) (lf 57729259987013)) (lf 13429788191944845393964) (lf 3391869)))) (node (node (node (node (lf 1409359877) (lf 105562780467216) (lf 1409359877) (lf 1409359877)) (node (lf 1053937981860438154) (lf 1130537658029604902) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 128107132035269) (lf 1144045712696983726)) (node (node (lf 112710479093899) (lf 139650057355316) (lf 112710479093899) (lf 112710479093899)) (node (lf 106114751783057) (lf 6051171642093026263048) (lf 106114751783057) (lf 106114751783057)) (lf 123159329702032) (lf 114852675792889672658419772)) (node (node (lf 3422740499) (lf 116559775957036) (lf 3422740499) (lf 3422740499)) (node (lf 9076626847213796245654) (lf 6789140487533087719438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6241820701) (lf 3490077)) (node (node (lf 999886538786652302) (lf 1130517864806744072) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575583) (lf 9076861023945032040484) (lf 12953575583) (lf 12953575583)) (lf 15906676933) (lf 3473751))) (node (node (node (lf 13221798021) (lf 112159850332176) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 1130531062167699512) (lf 97318390243469) (lf 97318390243469)) (lf 59928551710789) (lf 13724936101522781667380)) (node (node (lf 3154255887) (lf 117661166649416) (lf 3154255887) (lf 3154255887)) (node (lf 64325255864371) (lf 7674593206973476683784) (lf 64325255864371) (lf 64325255864371)) (lf 16443416773) (lf 115457101795695841518534718)) (node (node (lf 117108525670547) (lf 139649654702126) (lf 117108525670547) (lf 117108525670547)) (node (lf 417835) (lf 7305649324896429572116) (lf 417835) (lf 417835)) (lf 794719) (lf 3440941)) (node (node (lf 1297089473536032784) (lf 1130533258238197772) (lf 1297089473536032784) (lf 1297089473536032784)) (node (lf 1153027620231119024) (lf 7674728336952530599984) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16040927463) (lf 3195235))) (node (node (node (lf 10134610055) (lf 95668115193886) (lf 10134610055) (lf 10134610055)) (node (lf 34637770711055) (lf 1130533262130511942) (lf 34637770711055) (lf 34637770711055)) (lf 8707854109071898132676) (lf 16577880247)) (node (node (lf 9346855575561) (lf 2064508) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025301) (lf 7674737322161552801800) (lf 134702591025301) (lf 134702591025301)) (lf 9076798001593970114710) (lf 17249067201)) (node (node (lf 118208171532435) (lf 112163071557696) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575925) (lf 8707610890496253411364) (lf 4362575925) (lf 4362575925)) (lf 8657838161) (lf 3359035)) (node (node (lf 126456052433063) (lf 1130512368053829652) (lf 126456052433063) (lf 126456052433063)) (node (lf 1026937276964839556) (lf 8781541999571487998020) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1925227) (lf 3277173))) (node (node (node (lf 11476770955) (lf 139649520484396) (lf 11476770955) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 1130534364192292972) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 12322920488879407054862) (lf 2105589)) (node (node (lf 114908697059469) (lf 98966650126366) (lf 114908697059469) (lf 114908697059469)) (node (lf 93696104730989123407855638) (lf 7674512144379207122956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1810635) (lf 3178761)) (node (node (lf 1946329101) (lf 139652204838996) (lf 1946329101) (lf 1946329101)) (node (lf 16980091061) (lf 7674728330355460833316) (lf 16980091061) (lf 16980091061)) (lf 1925351) (lf 3211591)) (node (node (lf 7046832165) (lf 1130504672546062372) (lf 7046832165) (lf 7046832165)) (lf 57729259986953) (lf 139104127590573) (lf 3506557))))) (node (node (node (node (node (lf 155659) (lf 3441023) (lf 155659) (lf 155659)) (node (lf 7046897713) (lf 1130517866685792292) (lf 7046897713) (lf 7046897713)) (lf 114912455614661) (lf 1067481769849749676)) (node (node (lf 42333143965709) (lf 116559910174766) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719405) (lf 1130537662861443182) (lf 3288719405) (lf 3288719405)) (lf 5436448785) (lf 2105529)) (node (node (lf 114908697043081) (lf 117658348077086) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015777091751) (lf 8707601870102859120652) (lf 105015777091751) (lf 105015777091751)) (lf 2056403) (lf 3260685)) (node (node (lf 85837127663780156267462668) (lf 139654889193596) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592311) (lf 9076689887159191650340) (lf 4362592311) (lf 4362592311)) (lf 7315726437) (lf 3457357))) (node (node (node (lf 4630683653) (lf 138548129792016) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 1130512369932877872) (lf 59926403915789) (lf 59926403915789)) (lf 15638077641) (lf 7986913395)) (node (node (lf 112710479126669) (lf 1490998) (lf 112710479126669) (lf 112710479126669)) (node (lf 105564995960976) (lf 6125057697579801018376) (lf 105564995960976) (lf 105564995960976)) (lf 14430134419) (lf 9445872513900345131196)) (node (node (lf 14161191059) (lf 7896026214343152943150) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 8781388847497343172622) (lf 3825655861) (lf 3825655861)) (lf 16980386013) (lf 3490079)) (node (node (lf 4362330141) (lf 1130538755527983112) (lf 4362330141) (lf 4362330141)) (node (lf 12819226783) (lf 7674674288259443916838) (lf 12819226783) (lf 12819226783)) (lf 1892455) (lf 3473755))) (node (node (node (lf 4764803079) (lf 95667980976156) (lf 4764803079) (lf 4764803079)) (node (lf 130303739076749) (lf 1153059505665212472) (lf 130303739076749) (lf 130303739076749)) (lf 100344827939109294114947140) (lf 16980549861)) (node (node (lf 96216999387275) (lf 1671244) (lf 96216999387275) (lf 96216999387275)) (node (lf 64324987297813) (lf 6789194527430081380360) (lf 64324987297813) (lf 64324987297813)) (lf 65426781003799) (lf 9408965512754617893054)) (node (node (lf 954848892909928580) (lf 117659824472116) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548443) (lf 9002902902068126203924) (lf 1548443) (lf 1548443)) (lf 6376054815) (lf 3408175)) (node (node (lf 125356406571173) (lf 1130500273023090702) (lf 125356406571173) (lf 125356406571173)) (node (lf 11953940561512800755716) (lf 9445777897618454413360) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16040911047) (lf 3228009))) (node (node (node (lf 13356032135) (lf 1294366) (lf 13356032135) (lf 13356032135)) (node (lf 97318524510375) (lf 1130531063778312272) (lf 97318524510375) (lf 97318524510375)) (lf 8707854109071898083468) (lf 16577650871)) (node (node (lf 26939175854089) (lf 98966515908636) (lf 26939175854089) (lf 26939175854089)) (node (lf 9002857885867424759956) (lf 9003056017858387312648) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15101239497) (lf 17248821441)) (node (node (lf 963857191810515078) (lf 117661166649416) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094074909) (lf 7231916400593078714404) (lf 4094074909) (lf 4094074909)) (lf 1153045214564942032) (lf 3522875)) (node (node (lf 3825524773) (lf 1130494776001740822) (lf 3825524773) (lf 3825524773)) (node (lf 126458200129735) (lf 8560226107782356140102) (lf 126458200129735) (lf 126458200129735)) (lf 16040943819) (lf 3277175)))) (node (node (node (node (lf 1204357) (lf 3211649) (lf 1204357) (lf 1204357)) (node (lf 3154485291) (lf 1130504672680280102) (lf 3154485291) (lf 3154485291)) (lf 14027399367) (lf 1957999)) (node (node (lf 81000833945388945089052676) (lf 100067638165556) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719377) (lf 1130538762775740532) (lf 3288719377) (lf 3288719377)) (lf 53331750395921) (lf 1040507)) (node (node (lf 936828446616682632) (lf 95669054717996) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135802102669463) (lf 8781713105571002810380) (lf 135802102669463) (lf 135802102669463)) (lf 1810525) (lf 3211543)) (node (node (lf 990895282651873420) (lf 1130485978969063432) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309023) (lf 8781587017975575740452) (lf 4228309023) (lf 4228309023)) (lf 7315693637) (lf 3408207))) (node (node (node (lf 11074084997) (lf 6420241635954756255760) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238057828838834188) (lf 1130534360165761072) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 8560226109437932765320) (lf 16577880275)) (node (node (lf 112711552966797) (lf 116561118134336) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282405043) (lf 7674584199774221926408) (lf 12282405043) (lf 12282405043)) (lf 64327135043605) (lf 2089087)) (node (node (lf 1220629) (lf 109962840309806) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 7674638246268285353998) (lf 12416639157) (lf 12416639157)) (lf 14832803997) (lf 3277089)) (node (node (lf 6510092319) (lf 1130494775330652172) (lf 6510092319) (lf 6510092319)) (node (lf 8657575993) (lf 8560226090190170095654) (lf 8657575993) (lf 8657575993)) (lf 7047274535) (lf 3375457))) (node (node (node (lf 2617434119) (lf 112160655638556) (lf 2617434119) (lf 2617434119)) (node (lf 8707709974640019669132) (lf 1130533261996294212) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 100344827939109294114897932) (lf 16443416757)) (node (node (lf 96217938911367) (lf 1736788) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973740197) (lf 7231952413996934955016) (lf 101716973740197) (lf 101716973740197)) (lf 12618104422856248672278) (lf 70927023611969)) (node (node (lf 1237015) (lf 112162400469046) (lf 1237015) (lf 1237015)) (node (lf 2056383) (lf 8707754997987748134934) (lf 2056383) (lf 2056383)) (lf 15101321431) (lf 3375413)) (node (node (lf 1368103) (lf 1130517865209397262) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 8560181064089500958776) (lf 125908377247941) (lf 125908377247941)) (lf 15503777959) (lf 3260781))) (node (node (node (lf 900799099506311300) (lf 100067101294636) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131403519221927) (lf 1130538760359821392) (lf 131403519221927) (lf 131403519221927)) (lf 6376005647) (lf 2023669)) (node (node (lf 1140957193) (lf 112160655638556) (lf 1140957193) (lf 1140957193)) (node (lf 31339772796967) (lf 9445804897225986129928) (lf 31339772796967) (lf 31339772796967)) (lf 123159665344712) (lf 3195139)) (node (node (lf 237595) (lf 116561923440716) (lf 237595) (lf 237595)) (node (lf 8389107741) (lf 9445525689442251440164) (lf 8389107741) (lf 8389107741)) (lf 876647) (lf 3522881)) (node (node (lf 3288653833) (lf 1130517865746268182) (lf 3288653833) (lf 3288653833)) (node (lf 126458200121478) (lf 9445804931310846591046) (lf 126458200121478) (lf 126458200121478)) (lf 68726792233005) (lf 3187075)))) (node (node (node (node (lf 80273610948740) (lf 95667175669776) (lf 80273610948740) (lf 80273610948740)) (node (lf 15772000427) (lf 1130531060959739942) (lf 15772000427) (lf 15772000427)) (lf 13490512009) (lf 140203773485231)) (node (node (lf 95117487743115) (lf 117659824472116) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362477585) (lf 6493884492663606050824) (lf 4362477585) (lf 4362477585)) (lf 123709085524113) (lf 2056427)) (node (node (lf 1543675923) (lf 7527172396562072010796) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 6051207674188580175886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6510321693) (lf 3391773)) (node (node (lf 86441664369572064459407374) (lf 1130504670667014152) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341855) (lf 8707908128071660404772) (lf 8523341855) (lf 8523341855)) (lf 15638241477) (lf 3473749))) (node (node (node (lf 13221601413) (lf 7379481334988652527632) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577771) (lf 1130511270958104632) (lf 130304007577771) (lf 130304007577771)) (lf 13758980235) (lf 68727329169461)) (node (node (lf 7527046286980976582788) (lf 138551351017536) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1089971177462849682) (lf 9445471630853560107016) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 12544308438262509764628) (lf 115457138711704186634747966)) (node (node (lf 10182981059645553156114) (lf 117659421818926) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 499763) (lf 9445804900524521013262) (lf 499763) (lf 499763)) (lf 9298167940976408625308) (lf 3326247)) (node (node (lf 6510092305) (lf 1130512367516958732) (lf 6510092305) (lf 6510092305)) (node (lf 869299194305118384) (lf 9076861025044543668262) (lf 869299194305118384) (lf 869299194305118384)) (lf 7986798663) (lf 3514795))) (node (node (node (lf 10134560903) (lf 1277980) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060967) (lf 1153059506470518852) (lf 61026184060967) (lf 61026184060967)) (lf 114912724033677) (lf 13798732086116386390070)) (node (node (lf 783713206245908614) (lf 138552827412566) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 103916265447573) (lf 7305793433487435923464) (lf 103916265447573) (lf 103916265447573)) (lf 14430036119) (lf 141304359002337)) (node (node (lf 10256777044238822162438) (lf 139650191573046) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056347) (lf 7305658340891777351716) (lf 2056347) (lf 2056347)) (lf 14967038111) (lf 3522869)) (node (node (lf 100617059360903) (lf 1130537656418992142) (lf 100617059360903) (lf 100617059360903)) (node (lf 954875284611965060) (lf 9076870042139403075640) (lf 954875284611965060) (lf 954875284611965060)) (lf 1621353597059760200) (lf 3482023))) (node (node (node (lf 109960827576452) (lf 117659287601196) (lf 109960827576452) (lf 109960827576452)) (node (lf 131403384938639) (lf 1130537662458789992) (lf 131403384938639) (lf 131403384938639)) (lf 7449665551) (lf 2023657)) (node (node (lf 44533509398537) (lf 94568603549726) (lf 44533509398537) (lf 44533509398537)) (node (lf 65424633159703) (lf 8559928838321111941132) (lf 65424633159703) (lf 65424633159703)) (lf 680011) (lf 3482023)) (node (node (lf 1269907) (lf 139651667968076) (lf 1269907) (lf 1269907)) (node (lf 16980123837) (lf 8781478931584518651940) (lf 16980123837) (lf 16980123837)) (lf 1892581) (lf 3227973)) (node (node (lf 7046750217) (lf 1130537656955863062) (lf 7046750217) (lf 7046750217)) (node (lf 40136939708425) (lf 9076870070726705397868) (lf 40136939708425) (lf 40136939708425)) (lf 13429788191944442740780) (lf 3416479)))) (node (node (node (node (lf 4630585349) (lf 112159850332176) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 1130538757541249062) (lf 1417261) (lf 1417261)) (lf 114912455598217) (lf 131407344877742)) (node (node (lf 86321394720901) (lf 105565330604086) (lf 86321394720901) (lf 86321394720901)) (node (lf 106114751766673) (lf 6124958618387998687240) (lf 106114751766673) (lf 106114751766673)) (lf 1008921229187940496) (lf 114852675792889672658288700)) (node (node (lf 5570224147) (lf 117659287601196) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651826838) (lf 7231862345302922264590) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8389369933) (lf 3522845)) (node (node (lf 999903581552459926) (lf 1130531058946473992) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114341567) (lf 6789194543922755797030) (lf 17114341567) (lf 17114341567)) (lf 15906676901) (lf 3490135))) (node (node (node (lf 1105927) (lf 138548129792016) (lf 1105927) (lf 1105927)) (node (lf 130304007577765) (lf 1130533261190987832) (lf 130304007577765) (lf 130304007577765)) (lf 59928820162629) (lf 13724904574675183108148)) (node (node (lf 2080497675) (lf 1638472) (lf 2080497675) (lf 2080497675)) (node (lf 64324987412517) (lf 8560036922513145774088) (lf 64324987412517) (lf 64324987412517)) (lf 14295802005) (lf 9445881521099734106334)) (node (node (lf 117110136283283) (lf 105565196386356) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178124558540946620442) (lf 7674584206371291693076) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 8523620447) (lf 3457325)) (node (node (lf 1351717) (lf 1130534357749841932) (lf 1351717) (lf 1351717)) (node (lf 1153027620096901296) (lf 7674737344151785357360) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 16577798375) (lf 3260771))) (node (node (node (lf 11208351879) (lf 98966650126366) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 1130534361642156102) (lf 61026049777679) (lf 61026049777679)) (lf 8117504253868195217548) (lf 17114783975)) (node (node (lf 1140973581) (lf 2080894) (lf 1140973581) (lf 1140973581)) (node (lf 103915996881045) (lf 8560181037701221892104) (lf 103915996881045) (lf 103915996881045)) (lf 15101255893) (lf 141304358772929)) (node (node (lf 100615985488007) (lf 117660629778496) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575917) (lf 8781397866791225835556) (lf 4362575917) (lf 4362575917)) (lf 12987084341976450695248) (lf 3391803)) (node (node (lf 126455515504774) (lf 1130517865612050452) (lf 126455515504774) (lf 126455515504774)) (node (lf 1630279) (lf 9076689904751377694788) (lf 1630279) (lf 1630279)) (lf 7449976939) (lf 3309941))) (node (node (node (lf 13624254603) (lf 98967723868206) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 1130537662727225452) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 12322920488879407022094) (lf 17248985273)) (node (node (lf 97316511015049) (lf 100066161770526) (lf 97316511015049) (lf 97316511015049)) (node (lf 93696104730988573316399126) (lf 9002677717688710758412) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 2056413) (lf 3211529)) (node (node (lf 4093878285) (lf 138552827412566) (lf 4093878285) (lf 4093878285)) (node (lf 12684992669) (lf 8560172045895129923620) (lf 12684992669) (lf 12684992669)) (lf 1990887) (lf 3260743)) (node (node (lf 3825508361) (lf 891802890870751259) (lf 3825508361) (lf 3825508361)) (lf 57729796874309) (lf 130307497500845) (lf 3539325))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3473791) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 7046832137) (lf 1130531060825522212) (lf 7046832137) (lf 7046832137)) (lf 13490512069) (lf 1135037413930401964)) (node (node (lf 42334217707533) (lf 117659421818926) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737416622125) (lf 1130538762373087342) (lf 35737416622125) (lf 35737416622125)) (lf 6510223433) (lf 1908921)) (node (node (lf 114910844559501) (lf 138549069316126) (lf 114910844559501) (lf 114910844559501)) (node (lf 135802505339063) (lf 7674638245168773726220) (lf 135802505339063) (lf 135802505339063)) (lf 2056395) (lf 3162383)) (node (node (lf 846763051944411276) (lf 1130480481410842632) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592303) (lf 9445624768634053771300) (lf 4362592303) (lf 4362592303)) (lf 7852597349) (lf 3490125))) (node (node (node (lf 4630814725) (lf 139647641436176) (lf 4630814725) (lf 4630814725)) (node (lf 90671650296583557193433100) (lf 1130517867491098672) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 14027399305) (lf 7852679219)) (node (node (lf 112711552868493) (lf 138550679928886) (lf 112711552868493) (lf 112711552868493)) (node (lf 105564995944592) (lf 6493992579054663139336) (lf 105564995944592) (lf 105564995944592)) (lf 1089988771796639890) (lf 9445872513900345000124)) (node (node (lf 12013723795) (lf 100067235512366) (lf 12013723795) (lf 12013723795)) (node (lf 4362543159) (lf 9002749776382260445198) (lf 4362543159) (lf 4362543159)) (lf 15101304989) (lf 3522847)) (node (node (lf 6509813789) (lf 1153059502443986952) (lf 6509813789) (lf 6509813789)) (node (lf 17114325167) (lf 8560118003799113007142) (lf 17114325167) (lf 17114325167)) (lf 7449944167) (lf 3490139))) (node (node (node (lf 1543626759) (lf 98966515908636) (lf 1543626759) (lf 1543626759)) (node (lf 6936768500368374268044) (lf 1130512371275055172) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 100344237589254090412032012) (lf 16980549845)) (node (node (lf 87420906365063) (lf 138552156323916) (lf 87420906365063) (lf 87420906365063)) (node (lf 93089501971846011145191444) (lf 7674638242969750470664) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 65426780905495) (lf 2105473)) (node (node (lf 954862087519248530) (lf 138550545711156) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 2056381) (lf 9076861015148939018260) (lf 2056381) (lf 2056381)) (lf 1040479) (lf 3457327)) (node (node (lf 125355869642884) (lf 1130504671069667342) (lf 125355869642884) (lf 125355869642884)) (node (lf 11953940565910847266820) (lf 9076861030542101807152) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 16040911015) (lf 3309929))) (node (node (node (lf 1122313) (lf 138549069316126) (lf 1122313) (lf 1122313)) (node (lf 97318524510351) (lf 1130533262801600592) (lf 97318524510351) (lf 97318524510351)) (lf 5436432399) (lf 140204310421687)) (node (node (lf 44531361898505) (lf 105563585773596) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002839869819446395028) (lf 9445777875628221857800) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1843413) (lf 1157564759124213952)) (node (node (lf 963870386419851410) (lf 123158724870216) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8389107765) (lf 7305703376888051138596) (lf 8389107765) (lf 8389107765)) (lf 843877) (lf 3350935)) (node (node (lf 2617548809) (lf 1130500273559961622) (lf 2617548809) (lf 2617548809)) (node (lf 117661167575174) (lf 8707800060372300988486) (lf 117661167575174) (lf 117661167575174)) (lf 16040943787) (lf 3309943)))) (node (node (node (node (lf 1138823) (lf 85771570872336) (lf 1138823) (lf 1138823)) (node (lf 3020251147) (lf 1130511269750145062) (lf 3020251147) (lf 3020251147)) (lf 128107132035271) (lf 8523735147)) (node (node (lf 81000834017446539126980612) (lf 105565196386356) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362477613) (lf 1153059509691744372) (lf 4362477613) (lf 4362477613)) (lf 123709085556937) (lf 2072827)) (node (node (lf 936845489248256140) (lf 7527082324569524437036) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 100617327796375) (lf 9076861010750892507148) (lf 100617327796375) (lf 100617327796375)) (lf 6510321749) (lf 3277079)) (node (node (lf 8117414155484147122316) (lf 1130493675550572552) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341879) (lf 9002947946860493013028) (lf 8523341879) (lf 8523341879)) (lf 7852564549) (lf 3457359))) (node (node (node (lf 13221568645) (lf 7084324422609508073488) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238059478307602444) (lf 1130537658700693552) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1663051) (lf 16577880243)) (node (node (lf 7526974222789667537028) (lf 117660629778496) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12148170899) (lf 8560027915313891016712) (lf 12148170899) (lf 12148170899)) (lf 12544308438262509879364) (lf 70927023792239)) (node (node (lf 29139004465171) (lf 112161863598126) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526455) (lf 8781442890692871716878) (lf 12953526455) (lf 12953526455)) (lf 16980353229) (lf 3162407)) (node (node (lf 4362313745) (lf 1130500272888872972) (lf 4362313745) (lf 4362313745)) (node (lf 8657575985) (lf 8707908129171172032550) (lf 8657575985) (lf 8657575985)) (lf 7986864231) (lf 3408225))) (node (node (node (lf 4764917767) (lf 116558702215196) (lf 4764917767) (lf 4764917767)) (node (lf 8707709976289488437388) (lf 1130534361507938372) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 114912724082829) (lf 2023543)) (node (node (lf 6420178585566483398790) (lf 138552693194836) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973740181) (lf 7305739390291907379208) (lf 101716973740181) (lf 101716973740181)) (lf 103367511432038389123694614) (lf 70926889394241)) (node (node (lf 47832447049751) (lf 116560447045686) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466539) (lf 9076861016248450646038) (lf 1466539) (lf 1466539)) (lf 17114603743) (lf 3391797)) (node (node (lf 3691372583) (lf 1130531059349127182) (lf 3691372583) (lf 3691372583)) (node (lf 117111747289221) (lf 8560226100085774745656) (lf 117111747289221) (lf 117111747289221)) (lf 9076870068535266164902) (lf 3309933))) (node (node (node (lf 900799099506311300) (lf 105564659515436) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105015240155279) (lf 1153059507275825232) (lf 105015240155279) (lf 105015240155279)) (lf 7449747471) (lf 16577896633)) (node (node (lf 26939175837705) (lf 116558702215196) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772698647) (lf 6051171644292049518604) (lf 31339772698647) (lf 31339772698647)) (lf 761931) (lf 3219847)) (node (node (lf 253979) (lf 9298113888429124780108) (lf 253979) (lf 253979)) (node (lf 12953559221) (lf 7305739405685070168100) (lf 12953559221) (lf 12953559221)) (lf 942183) (lf 3547567)) (node (node (lf 7046832167) (lf 1130531059885998102) (lf 7046832167) (lf 7046832167)) (node (lf 1646665) (lf 9076861048134287851600) (lf 1646665) (lf 1646665)) (lf 13429788191944845590604) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 98965710602256) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 1130533259983028262) (lf 11745452171) (lf 11745452171)) (lf 128106595147913) (lf 140203773452463)) (node (node (lf 112709673787531) (lf 1474612) (lf 112709673787531) (lf 112709673787531)) (node (lf 106114751783085) (lf 7674476113383164837896) (lf 106114751783085) (lf 106114751783085)) (lf 123159329734856) (lf 2072701)) (node (node (lf 3422724115) (lf 109962706092076) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 6125057700878335901710) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6241820749) (lf 3440925)) (node (node (lf 105014031999119) (lf 1130511267736879112) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575607) (lf 9003056033251550101540) (lf 12953575607) (lf 12953575607)) (lf 15638241445) (lf 3359063))) (node (node (node (lf 11074183301) (lf 95667175669776) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125901) (lf 1130512370469748792) (lf 130303739125901) (lf 130303739125901)) (lf 128656552321162) (lf 13724936101522781798484)) (node (node (lf 1171471) (lf 139650862661696) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 6494001586253917896712) (lf 1482805) (lf 1482805)) (lf 14295916693) (lf 115457138711704186634616894)) (node (node (lf 10182981059645553156100) (lf 9371909855430677545006) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 516139) (lf 6493992585651732906004) (lf 516139) (lf 516139)) (lf 1826911) (lf 3375405)) (node (node (lf 1297071879068286992) (lf 1130517865075179532) (lf 1297071879068286992) (lf 1297071879068286992)) (node (lf 1153027620231151800) (lf 9445804913718660546598) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7986798631) (lf 3539297))) (node (node (node (lf 11208302727) (lf 138548935098396) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060943) (lf 1130517868967493702) (lf 61026184060943) (lf 61026184060943)) (lf 130306155323533) (lf 13798700558169410289718)) (node (node (lf 783713206178758790) (lf 1835104) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973625493) (lf 7674728314962298044424) (lf 101716973625493) (lf 101716973625493)) (lf 118211661586583) (lf 141304359002305)) (node (node (lf 10256777044239291965446) (lf 109964048269376) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9224227824150015983770) (lf 7674593222366639472676) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 17114587295) (lf 3359031)) (node (node (lf 127005875364007) (lf 1130538755930636302) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026932878649892996) (lf 7674737355146901635140) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15638257865) (lf 3178869))) (node (node (node (lf 1006739467) (lf 1409068) (lf 1006739467) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 1130538761970434152) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 12322920488879407054918) (lf 16577798329)) (node (node (lf 79724190736521) (lf 7379481342685233922078) (lf 79724190736521) (lf 79724190736521)) (node (lf 93694038668630720082395158) (lf 8707502790911056789516) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 104576584825608356753915930) (lf 3514795)) (node (node (lf 1269899) (lf 9372081008709192351820) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 9445561718239270469668) (lf 12685058221) (lf 12685058221)) (lf 1925349) (lf 3293509)) (node (node (lf 3825606693) (lf 1153059503383511062) (lf 3825606693) (lf 3825606693)) (node (lf 57729796874311) (lf 9076897092324469669996) (lf 57729796874311) (lf 57729796874311)) (lf 139104127639725) (lf 3441021)))) (node (node (node (node (lf 1409392645) (lf 116557896908816) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 1153059504457252902) (lf 26941055082509) (lf 26941055082509)) (lf 15638012101) (lf 139654017663150)) (node (node (lf 95117487743109) (lf 109963377180726) (lf 95117487743109) (lf 95117487743109)) (node (lf 105564995961004) (lf 6493893499862860808200) (lf 105564995961004) (lf 105564995961004)) (lf 5839167571) (lf 114852675792889672121417788)) (node (node (lf 5570453523) (lf 138550008840236) (lf 5570453523) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 7305649321597894688782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6241755165) (lf 3359007)) (node (node (lf 999903581552459918) (lf 1130533257969762312) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292335) (lf 7674638259462424887334) (lf 12819292335) (lf 12819292335)) (lf 16443547845) (lf 3359067))) (node (node (node (lf 1006706695) (lf 139647641436176) (lf 1006706695) (lf 1006706695)) (node (lf 103915728511117) (lf 1130534360702631992) (lf 103915728511117) (lf 103915728511117)) (lf 44535388872717) (lf 13724936101521842143284)) (node (node (lf 3154370575) (lf 138551887888456) (lf 3154370575) (lf 3154370575)) (node (lf 64324987412501) (lf 8707610875103090622472) (lf 64324987412501) (lf 64324987412501)) (lf 16443416725) (lf 9445881521099734106302)) (node (node (lf 99516339626117) (lf 109963242962996) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564861) (lf 6789149498030877360148) (lf 1564861) (lf 1564861)) (lf 6510338079) (lf 3506477)) (node (node (lf 3557138469) (lf 1153059502712422412) (lf 3557138469) (lf 3557138469)) (node (lf 1613893) (lf 8560226095687728234544) (lf 1613893) (lf 1613893)) (lf 15638257863) (lf 3342691))) (node (node (node (lf 13355835527) (lf 105563719991326) (lf 13355835527) (lf 13355835527)) (node (lf 91276186993368266130636814) (lf 1130537660177088582) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 8707800064226900869260) (lf 17114783959)) (node (node (lf 26939175854093) (lf 139654889193596) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322458773) (lf 8560226073697495678984) (lf 134702322458773) (lf 134702322458773)) (lf 1761493) (lf 17249050849)) (node (node (lf 118208171532423) (lf 138551351017536) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575901) (lf 9002758795676143108132) (lf 4362575901) (lf 4362575901)) (lf 15101321425) (lf 3440955)) (node (node (lf 126456052375686) (lf 1130531059751780372) (lf 126456052375686) (lf 126456052375686)) (node (lf 5839069255) (lf 8560226106682844512324) (lf 5839069255) (lf 5839069255)) (lf 16040960235) (lf 3162487))) (node (node (node (lf 11476787339) (lf 100067235512366) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 1108015261108060268) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1712209) (lf 2007273)) (node (node (lf 114908697059465) (lf 105563719991326) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107957927) (lf 6493992581253686394892) (lf 101717107957927) (lf 101717107957927)) (lf 1827027) (lf 3178765)) (node (node (lf 6241361933) (lf 139652339056726) (lf 6241361933) (lf 6241361933)) (node (lf 16980091053) (lf 7674737337554715590692) (lf 16980091053) (lf 16980091053)) (lf 1990891) (lf 3293511)) (node (node (lf 7046897701) (lf 891802894427799588) (lf 7046897701) (lf 7046897701)) (lf 44535120437257) (lf 139104127393965) (lf 3359103))))) (node (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 7046897673) (lf 1153059504323035172) (lf 7046897673) (lf 7046897673)) (lf 128106595147973) (lf 9298226494919463764140)) (node (node (lf 42334217805837) (lf 1425454) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189365777) (lf 1153052355081388059) (lf 26941189365777) (lf 26941189365777)) (lf 5436416017) (lf 1153056760913526968)) (node (node (lf 114910844559497) (lf 139648580960286) (lf 114910844559497) (lf 114910844559497)) (node (lf 101717107859607) (lf 8707691942095406694412) (lf 101717107859607) (lf 101717107859607)) (lf 1663131) (lf 3277077)) (node (node (lf 990878240020267148) (lf 1130481580922486792) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523358271) (lf 8560226089090658467876) (lf 8523358271) (lf 8523358271)) (lf 7047258181) (lf 3539277))) (node (node (node (lf 9463472261) (lf 85771570872336) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238059478307651620) (lf 1130531061630828592) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 128107132035209) (lf 16577896691)) (node (node (lf 95118293049477) (lf 139650191573046) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 6789140484234552836104) (lf 3691421747) (lf 3691421747)) (lf 1744981) (lf 9445872513899808129212)) (node (node (lf 14161207443) (lf 9371765740242601426990) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 9076536752677232869390) (lf 4362543157) (lf 4362543157)) (lf 14832804045) (lf 3178785)) (node (node (lf 4362330129) (lf 1130481581190922252) (lf 4362330129) (lf 4362330129)) (node (lf 17114325151) (lf 9002839861568947552294) (lf 17114325151) (lf 17114325151)) (lf 7986815079) (lf 3539291))) (node (node (node (lf 2617368583) (lf 105563585773596) (lf 2617368583) (lf 2617368583)) (node (lf 8707655931444491223180) (lf 1130517868833275972) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 100344827885064449117683724) (lf 16980549813)) (node (node (lf 96217938927759) (lf 139651667968076) (lf 96217938927759) (lf 96217938927759)) (node (lf 93091568025198314593337380) (lf 8560081958509419560968) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 12618104422856248672326) (lf 70927023841377)) (node (node (lf 954862087049461892) (lf 139650057355316) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564851) (lf 7305649325995941199894) (lf 1564851) (lf 1564851)) (lf 778271) (lf 3522863)) (node (node (lf 125356406513796) (lf 1130511268139532302) (lf 125356406513796) (lf 125356406513796)) (node (lf 125907840344261) (lf 7305793459875714990136) (lf 125907840344261) (lf 125907840344261)) (lf 16577781959) (lf 3195245))) (node (node (node (lf 9740205138888510980100) (lf 95669054717996) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 105015240155303) (lf 1130534362313244752) (lf 105015240155303) (lf 105015240155303)) (lf 7449747527) (lf 9372058511608756486326)) (node (node (lf 5435957263) (lf 7527172387765978988572) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424645268) (lf 9076861008551869251592) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1745097) (lf 3162371)) (node (node (lf 963870385950048390) (lf 138551887888456) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094009373) (lf 7674638258362913259556) (lf 4094009373) (lf 4094009373)) (lf 876645) (lf 3375425)) (node (node (lf 7046750245) (lf 1130511268676403222) (lf 7046750245) (lf 7046750245)) (node (lf 126457260597382) (lf 9445669823322025230406) (lf 126457260597382) (lf 126457260597382)) (lf 1941613) (lf 3342711)))) (node (node (node (node (lf 1204359) (lf 86871082516496) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 1130512369261789222) (lf 11745468587) (lf 11745468587)) (lf 114912455614601) (lf 8523735087)) (node (node (lf 81000834017453136398098436) (lf 112162266251316) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3288702993) (lf 1153059509825962102) (lf 3288702993) (lf 3288702993)) (lf 114912724066449) (lf 2089211)) (node (node (lf 936845489248239752) (lf 98967589650476) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 135801968418967) (lf 9445804899425009385484) (lf 135801968418967) (lf 135801968418967)) (lf 6510321741) (lf 3326231)) (node (node (lf 1302559) (lf 1130494775062216712) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 9076734923155465437220) (lf 4228243487) (lf 4228243487)) (lf 6778560549) (lf 3539279))) (node (node (node (lf 10000375941) (lf 94567664025616) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292645) (lf 1130538758212337712) (lf 97318390292645) (lf 97318390292645)) (lf 630859) (lf 2007157)) (node (node (lf 7527046280383705464964) (lf 123158187999296) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16308936883) (lf 8707601867903835865096) (lf 16308936883) (lf 16308936883)) (lf 12544308438262509879316) (lf 69826975227999)) (node (node (lf 29139004465157) (lf 9371864819434403758126) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953526453) (lf 8781713106670514438158) (lf 12953526453) (lf 12953526453)) (lf 14832738461) (lf 3211559)) (node (node (lf 6509797393) (lf 1130504670935449612) (lf 6509797393) (lf 6509797393)) (node (lf 96718788228421268288241712) (lf 9003056034351061729318) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 7449927751) (lf 3473761))) (node (node (node (lf 4765048839) (lf 117658213859356) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 1130537660042870852) (lf 1433647) (lf 1433647)) (lf 130305886871693) (lf 69826975260759)) (node (node (lf 783705509597364358) (lf 139652204838996) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 99517816152213) (lf 7674674271766769500168) (lf 99517816152213) (lf 99517816152213)) (lf 16577650899) (lf 1729453183866765376)) (node (node (lf 10256632915856606773254) (lf 117659958689846) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056371) (lf 6494001601647080685604) (lf 2056371) (lf 2056371)) (lf 15101321375) (lf 3424565)) (node (node (lf 3691307015) (lf 1130533258372415502) (lf 3691307015) (lf 3691307015)) (node (lf 125907840311429) (lf 9003056044246666379320) (lf 125907840311429) (lf 125907840311429)) (lf 1908841) (lf 3162479))) (node (node (node (lf 109960357789828) (lf 112161729380396) (lf 109960357789828) (lf 109960357789828)) (node (lf 131403519221903) (lf 1130533264412213352) (lf 131403519221903) (lf 131403519221903)) (lf 7449698375) (lf 2105591)) (node (node (lf 44531361882121) (lf 138548935098396) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424767508519) (lf 6493893502061884063756) (lf 65424767508519) (lf 65424767508519)) (lf 761883) (lf 3318163)) (node (node (lf 1286299) (lf 117661435084876) (lf 1286299) (lf 1286299)) (node (lf 12953559213) (lf 7674674287159932289060) (lf 12953559213) (lf 12953559213)) (lf 942187) (lf 3178821)) (node (node (lf 3825524745) (lf 1130533258909286422) (lf 3825524745) (lf 3825524745)) (node (lf 44535120453701) (lf 9076861061328427384936) (lf 44535120453701) (lf 44535120453701)) (lf 13429720636300764741676) (lf 3375485)))) (node (node (node (node (lf 872488965) (lf 100065222246416) (lf 872488965) (lf 872488965)) (node (lf 15772016811) (lf 1130534359494672422) (lf 15772016811) (lf 15772016811)) (lf 14027399365) (lf 139654017663206)) (node (node (lf 95118293049483) (lf 138550545711156) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318524526737) (lf 8707493781512778776584) (lf 97318524526737) (lf 97318524526737)) (lf 123159329734800) (lf 70926889558125)) (node (node (lf 5570207763) (lf 112161729380396) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 6493992582353198022670) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8389369941) (lf 3473693)) (node (node (lf 855771350710796430) (lf 1130512367248523272) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575599) (lf 9445777891021384646692) (lf 12953575599) (lf 12953575599)) (lf 16443613413) (lf 3424599))) (node (node (node (lf 13221666949) (lf 105562780467216) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511141) (lf 1130517868027969592) (lf 103915728511141) (lf 103915728511141)) (lf 1679437) (lf 13724936101522781798452)) (node (node (lf 2080514063) (lf 116561655005256) (lf 2080514063) (lf 2080514063)) (node (lf 31339638579237) (lf 6789149491433807593480) (lf 31339638579237) (lf 31339638579237)) (lf 14832803989) (lf 115457138711704186097745982)) (node (node (lf 99516339626131) (lf 138550143057966) (lf 99516339626131) (lf 99516339626131)) (node (lf 516123) (lf 6789140490831622602772) (lf 516123) (lf 516123)) (lf 6510338135) (lf 3391789)) (node (node (lf 1297089473536049168) (lf 1130531059214909452) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 1153027620231151792) (lf 8560118009296671146032) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 6912794663) (lf 3162467))) (node (node (node (lf 13355786375) (lf 139648446742556) (lf 13355786375) (lf 13355786375)) (node (lf 25841409253391) (lf 1130531063107223622) (lf 25841409253391) (lf 25841409253391)) (lf 130305886822541) (lf 17114783987)) (node (node (lf 1187857) (lf 138553498501216) (lf 1187857) (lf 1187857)) (node (lf 134702591025317) (lf 8560172030501967134728) (lf 134702591025317) (lf 134702591025317)) (lf 135804116066455) (lf 17249067233)) (node (node (lf 100615985488019) (lf 7822338327135587500096) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548349) (lf 8560036937906308562980) (lf 1548349) (lf 1548349)) (lf 1843297) (lf 3424567)) (node (node (lf 100067236438150) (lf 1153059502846640142) (lf 100067236438150) (lf 100067236438150)) (node (lf 1026937276696404100) (lf 8560181070686570725444) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 128108541542600) (lf 3195253))) (node (node (node (lf 9597722763) (lf 138550008840236) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 1153059508886437992) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12322848423588385046542) (lf 2023609)) (node (node (lf 97316511015053) (lf 95668115193886) (lf 97316511015053) (lf 97316511015053)) (node (lf 93696104730989123407855654) (lf 8781289767206029213708) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1827037) (lf 3547567)) (node (node (lf 1286173) (lf 138552693194836) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 7305793448880598712356) (lf 12685058205) (lf 12685058205)) (lf 1990885) (lf 3162439)) (node (node (lf 3288637449) (lf 1130494776941264932) (lf 3288637449) (lf 3288637449)) (node (lf 44535120453641) (lf 9445840980998586548332) (lf 44535120453641) (lf 44535120453641)) (lf 139104127590605) (lf 3473789)))) (node (node (node (node (lf 2483134469) (lf 123154966773776) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416805) (lf 1130504673351368752) (lf 59926672416805) (lf 59926672416805)) (lf 13490495625) (lf 139654017630382)) (node (node (lf 112709673787525) (lf 112162400469046) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318457409680) (lf 6789041405042750504968) (lf 97318457409680) (lf 97318457409680)) (lf 14430150867) (lf 114852565098911132447113276)) (node (node (lf 10134659219) (lf 139649520484396) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 7674584203072756809742) (lf 1515577) (lf 1515577)) (lf 8389369885) (lf 3440927)) (node (node (lf 8191210140077751713934) (lf 1130534357481406472) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 8560081975002093977638) (lf 12819292319) (lf 12819292319)) (lf 16443547813) (lf 3391835))) (node (node (node (lf 1543577607) (lf 86871887822876) (lf 1543577607) (lf 1543577607)) (node (lf 130304007577741) (lf 1130537659237564472) (lf 130304007577741) (lf 130304007577741)) (lf 59928820162573) (lf 16980549875)) (node (node (lf 81604190059559036492267526) (lf 116561923440716) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339638464533) (lf 9002758780282980319240) (lf 31339638464533) (lf 31339638464533)) (lf 9003002017000365523092) (lf 9445881521099733975230)) (node (node (lf 117108525670533) (lf 112162266251316) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548467) (lf 8560117993903508357140) (lf 1548467) (lf 1548467)) (lf 778327) (lf 3522861)) (node (node (lf 125906229502117) (lf 1130485979371716622) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 8707800048277673082928) (lf 46734412161093) (lf 46734412161093)) (lf 15638257831) (lf 3178857))) (node (node (node (lf 11208417415) (lf 117658348077086) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943850287122169894) (lf 1130538759688732742) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8707854109071898132620) (lf 17114783927)) (node (node (lf 44531361898509) (lf 86871887822876) (lf 44531361898509) (lf 44531361898509)) (node (lf 6936804533563976614036) (lf 9445669789237164769288) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1843415) (lf 17249050817)) (node (node (lf 118209782210711) (lf 139650862661696) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389140541) (lf 9445480653445977653284) (lf 8389140541) (lf 8389140541)) (lf 15101305041) (lf 3473723)) (node (node (lf 1035927981531652230) (lf 1130533258775068692) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12027736550504451858438) (lf 9445669822222513602628) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 15906726091) (lf 3211639))) (node (node (node (lf 7453250302387237781643) (lf 105564793733166) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 1130538762238869612) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 5436448841) (lf 2007225)) (node (node (lf 114910844559503) (lf 109961766567966) (lf 114910844559503) (lf 114910844559503)) (node (lf 101717107957911) (lf 7305649320498383061004) (lf 101717107957911) (lf 101717107957911)) (lf 1827019) (lf 3195149)) (node (node (lf 33537050976269) (lf 138553498501216) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091037) (lf 8560181053094384680996) (lf 16980091037) (lf 16980091037)) (lf 133056612319460) (lf 3375437)) (node (node (lf 7046733833) (lf 1130512369127571492) (lf 7046733833) (lf 7046733833)) (lf 57729259970569) (lf 1135037413930598604) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p20729 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19f45c78b8d0c4601bc00a802d00522de459d858d058212ac1e286ef0c75341e014806e9a0b14ac0c34d038aea186a673c7eb0e1115962b48565098a331c17887e58efa1f9432a44bd897612f46738b789a030b4c166835499ff1a04339867d17222e3c5c686ad0c46194a67dc5db0bdd33e61348c5484cb038458f423384ca08cc03e821899cf16345c646578cae15fa331cb870cc633b42c881ef04022d545b385bf03b6175c2088ce716f91f9e3b287e68f731fb43dc85708fcb1ea43f246638cc633ea377c6ef0ee922f63f587dc8cc733e433185bd03ba076c1ce88bc99fb1ab430848bd8b7a2e2450184110d0219f434283e917222e342698697062e0cfc35188bc8cc716f433a8b6f03de2d540ee866307d533e65be8cf90b7e33ee5aa81ef19d933e63428b6f03de08045aa8b6719ce076a3ebc7d70c6d33de03b80f7019d33d62ee860299e70c240ee4cf180360f12677c5dd0c3533b63428b6e99d7339c62a4ce9842e0d52673cba904d233965c58ce388e62c7a66fc03719bd33862df8c5899bf10741eb4ba984d6315211ecba901ae08f4555841f00e133761d38cdb8aaa066a5d4cba919b32aac11ec0e1163e016c0f98b54846308f4118835499af001c00784bd05b2051a5d4c03b16f2015c5be80551752014c5a48b5503e22dbc1f8867719ab2e3c669ccc719a31df4666cccd0ba5333e003800d0b062e242c3823f16f2115c0574ccd8f521f12665c473171530f60318c3c997b331c65e81529993167425c8c84997b32f43bd4cc78b6613141ef4cc580a601ba18dc5c700ae0fa218cc319068e0c6a661c04503220542660c04500ea001265fc00b000e058265ec7d10e190b9e02e83e685cb0b9c19f82e49863018c6184169804e01a400680ae82cb05a4007816498af197c62b4cbb8062070265cc323064e226a304c0110132300a302c6090aea181265bc345067a1b4c3604cb58d12146c0428c6f0bd608a439fc7f70e771f4c39d43438eda1cfa182c20b04c106761a1833d0a9e0672180c30506020d52659c39d062532c608f816297ff09843458bfe975316a42d58ba8995f047c0a34ca380ee02ba63ec33b18fa1fba605c1711816142264fc17109ee327a09cc139194532b646a8cab8352218a0d0c8530342218a225c397089532a645881a710c50846067821100ee092a652c1b3116131a66348ca48ec7202419d876d0ec50be617c8ca790061d5e3f48756994b21440d08860994714ac0c44ca1994206cc0d4885c994321840d388ae993f033c0ce418b82de062a633cc67036606bc42340ad80ee02b264ec7c119371fb43eb4c998422004a64bc3970765325602783de99271f443ec4c918b8a15fa647c5c500aa076a646c06f00e201440864c8b88020fd44cb4c89841e09d2643c7f50f231fa43c84c85883e00b41eb4c83906e209c0d18828990315fc348862b0a1131fe63b885298fb1ffc3ac4c7b870a0eba34cc35f0d3131e63f5877698ef06b445846998d121a62314c6910c5131d62c383fb078518a6314850898e7047c0a140b38aaa0e9c36040b1816200240594c7187361a3c32b86d90d7d31be1b485eb0d39066e0b8819a8d4f1a3c1cd854d0db61afc2e083730a461a9c636c5dd029113b62a68c6c8897083c14a827a888f111c276844a98db1a3c36d8c6b87361b02634c1af035220fa633c851035a22ba313c52d0d4d052634686a50d4e189c2cb857e828b0514005814898cb000c000843d01150eee01583b98b3e0b5c0e3407387760cf41dc407180e6001c0384c6380a601c2630c03707a5317e00286ed8dda1baa2f1c5e3086931763fe87aa98b716542eb4c59860e077262bc3a10d7931562df81da98a7149c22f4c51806e051a3edc11f02cd1b0e34786c28f9f1fac3e746ef8dde1f6a627c5a100720f52626c7a90ee9312e269840b07c9312620685bd07cd05d6090835480ff05d403f426384ce098c1aa4c4788ee311637987209803166c301478d98021e32621c5dd0c2d31063c487ee987f1a3c0ef85c50b921b0a61ec5cb07cd1c662928718987704fc09c80129873172c1f54c2d82de30b261bc5cb03bd1f861b883b68e031f843804c3586e60eda615c16f18551e263ff87888e0f1f4438347c98fc21f223a9c52108b51bde37b875298671a3435347718fda1dc2618c5cb03b930be3e487e10ee51e563ff8794984330843ca46f38de61e3239bc7f30e6d1e6e3d9879a8de31bc43cb4c2982de30a2616c52f18570dc40c54bf98a5e2fe2614c53118511af634786bc98530dfc0c54c27983630962ee860098471d3c3f487f498431ffc3a54c1f841e09da60ec57b0afa185a60dc5730aea185a60cc7fd0fdd305e1a6827e982b02a40c54c13841e0922608c68d06fa17f4354472d8d121cb2389c7f30e25303e60283ae981b032c0ce4c0b824e066a3a6c7f30e99132e24e84ca98130aac603c20f06ea0d52602c7f10ed1300e0c5818706ee051a396c51f0d35187e2ce83d68c3b1fac39640d38c3a15e430f40d181a2003406947b790120ebc3b5c6f70ed51d1e37b87468dd31ba43db857097ff2ffc35b4c018fa620125ffc8050e8b1f4c3a247418ffe1d025fec11f00252fee0b8819c8fe31fcc3f8471d8ffe1c72391c8070f661c8a3fec7ff0ff92fe60b780ab0e330dec0c546f58dea1c620c4c16f0311) (ReplayFast.packedGroup 6 0x1d9439940bb81762df4020815507da05441f88b79097631846428599059a2d245c48cc9171a0b4c2d486eb16aa03445b786830cee2e445c78697098a0bcc31181530caa04443ef8c510fda0ad43eb40d182a205541f686eb01a10b360148053059a01aa375c0410c5300a425ec05500dd0b3608f8c730026028c297823d8866117a0aac041005208f45aa815516de1bac5a48053023e331427084e70fb60cac0a3423d85a601040a885a900aa08f438482cd171e334c5a4423d8082015401484bd16ce01a407d823c897b2dbc101815085a701040a885810b0e12f205dc04102a22df431483f116f233245c680bb05a62d5459d85a90eee2d240898ccf02a7188c26282f302a518a605d82d316aa2df43148b490dd705442d486770cfe2e3c5c68623098a1bac663462996fa2cec3148b8d00821ddc5bc877502a11dde016841f19891dd62c285a90e1f008c25583c50e1b33343ba46298cfe02ea169c04100aa2df40a882d307da0fc468942d381762df402080550e122e3c0a885a9059a2d241698cc6859b010402a81510b520c1c0eb81dd0b8a2e2c16684c107be0b4e3be87a90f8a19fc5c685850ba50b36020816502ce002c03480c719c502ee16680ba82a7054c32a87e70e1d0b3659d8b6f008205445be83f116f233245c682c105ca225205dcb6f02a202ec068c1f116a902ee02080d11692014c5be80bb059a08f611e8b1e859b010402980fb04cb09a40348009019d08f63ee847303b617145c540d196de2cec5be8041022632f45c7815516aa015406880ba82ab07c40a840d196fa17243f140bb96de05441018b6680830544555820716de02ec021804116f902ee3d08b6702a22aac0f98b550176018c2e581db04d62e2c1038b6f0e122e3c618868318ae194c5c840bb82a22df455581f316aa081c5b787a116ce02ec6658b48817705445be85a915560fe405d84c107be1dec3e8870d0eee1fac37c81f316aa034402d823d163e019c0008cc281a305445be85a915560fe405d84c107be1dec3e8870d03e62d543d08b6701a2000431440d1955605445be85a907f202ec26083df0ef61f4438687770fd61be40f98b550f422d9c03380d704ca130413481d705d203440aa423d99b2054205dc15115562df40f98b55040e2dbc3d08b67199605445a480bb16762aac1038b6f047a335c5c68585001e2df41fc85a903e62d543d08b671406280445c84bb18a20b34169826319aa0c242e481d891732aac0a88b4916fa0fe42e7842b117233942628b8e847b08f45a44b8783ba076c17e8262847b2aac0a8820716de02ec59d8b7d07f207cc5aa8709171e331c3bd87d10e1a13142e78a01117210ac25d8037047a076c0eb857305d20f640a981110026050c304c52f0c1108f65be8151155607cc5aa87a10fba2d9a05dcb7d170e02ec6728b8e8177054455581f316aa016c58f83f9098a02ec06c823d160133960a88aab03e62d541038b6f0f422d9c18485c90fba07625c3caab022605445be83f903e62d541038b6f0f422d9c3848b8f198e13143bd87d10e1a18a60a982e9170d049e3148509024e129266fc4ab0789333e33b8b8e846717841194ccb860e017c5c3c7dd03ad1f8e0ed87dd84d209ac672423d81ae1e845b38151199e08f23d0caab040a05423cbc4f50f2e1fa43d04041808200fc5aa8b490f8f0c1c618473180f61422384c5c919e5194e35688da82a305443428b8689af1ccc2b887650f7912d625a850885db018426b83e882a30bb45c385bd02a20fb4329805707cd194e329870916a9194e5c382ed0b7a05441f6806307cd0bb65c382ed19d917662dc85d685db2df42ec87c71556014458f8b870ca617643e38aab00aa2d540298b4905da2df42db8051163e00ec0a883ed170e19cc33e8b8f171a131431186550fc61f4439881d108e6093c5c587d99a06175a3e3c5d9000e2df40a883ed170e0fcc5bc86850ce619f42c9875907ae2dbc5c78b8d16760b9426e82c103de224c5aa84c500be2d223ddc7ed0f8d17665c386850bb1194e2dc8cca8bb32dbc5be815107da2e1c339867d171e2e342d9862319be2aac6868b671a0e2cec1608d1116f2343c3ea87eb0fba17642df85b916aa2e2c1778cfe8bb319f45c682c116fa19cc5c785b319d62d5402782ef0ce62e3c33e8b8d0c46163468787d90faa1f443f587bb0e621f742b881d119fe194c2ec824f17161aac30c4ceb99d62df2686cb8703d22d542df8b870ce62e3c33e8b8d0c4605441f681dd1a0e0ba459d82c11a1a343c689cb791a2300b40374d0f8b1a12ac31d4d0d970e19f45c681510ce62e3c31185b30faa1fac3ee83dd0ca9337e5b78151170e0fcc5bc859303de2d542df815107da175c5c347058fd61c1244ec2210b16110467d47598b261d623f2c54d0ac51d6625d8cde8cc71ffc3ac833a82a32e1c33181510d0a018c5aa80570e132aac0f78b6e8dd70bcc3f244bd897a32145bc4151970e198c342815081a3063c06840bb8032044c05d806682a30544029805516aa2dbc5a482ed085219cc44e415196fa2aac5b78d0d16de00ec5a486730cfa2e3c5c685b3098a0bc466386230fc902ee37c87eb0e121bec3f686eb02a202ec0024d0d80be07bc5aa4d0b8afa186a65ec4c505e232f2684c5bd082a0f9a44ec3191139198e3318aab170e1a142148b6f0ce6)) (q (ReplayFast.packedGroup 6 0x86208dc41308522dfa08bc04700aa045c020804700aa1f443f68a00822f30e45b24047822e2c5408a8047162e10a40f68b2082330e641db411789fa04542148047022a104c55540e7887631d2024c41310c1011e08a8429022a01043f68047162a2c8458e8b7d0092107c58d83ed0b0e1c343938aed0ba61efc63c83df0e66014c58981f1098a045c58c40478fda0454020841f09d611a402383ed16fe27ec4fe8b7701ce07c45b68b39168e0644232846b115e040457f80750e4e1e9c3b78773023604643828701017e319412c825702f605f40aa48af968e064407388ae8f4f011c3d348af915e2c7a59ccb7716fe161c5be80530e66239c57f4b278a461a82592c58319a12c7e40f8b23101d2c461a0818a9407160c2e948e78e1a1c9a17fc2ff02cd22e63e085d290c3107c5bb47ff874e1fce2aa8bfa8fdb104c08a47d98a4211623d3c07500422c7a09dc13b02511c9e01087ec822b045445d44fd88d2010225fc58d07890f4e2e98b270f7e31e466341178cee2c9a08ac11500820f4c342811500820f4c3d381170eb22c446648b25163a2c6417282c107ba224a1e9c7ff0fe606e602b8d10822b045402a87a90372010402a806f004e01c40868ba9140106e608a80550f52010468887ea822b0f4c3428114836f00b42c983d4822b239c02088b907a6239c08a8041167211a402280710372064425f80d702022bfc03a8681170a0eac0db87270e0a02fc500824f0b721f62275c46916a50f4e473804109fa218403887eb090a11a4555810109d600b434184e5190a0f4c2cc852108be214627f856289d71fac27584bb0efa280c42848af8ab222ba27ecb7b03e213f25bec5ab0b6e2dfa5bdcb5307ea2d5a5bcc37103112dbe1cc819696cf0ab40944b5580aa01b25a4c52f030d2c7e58f87ec96732ce40204b3b80aa1f4259cc469168d2c8e2a7819894072bfc0bc8b38940311b42348b8091cf015c1f247a780ae1e9a3f4c5bf0bad16462aa819e89fb11a45bf4181886601fa0b1c5910bad04560298115198a00a4016800b02c6059c1cf818117f512fe5a98b6d03d22d920c0c4fd09ee153c275867d097d045e58e83ef16350456662802d0016014c0208a011406058c0b38071073e0454183811716422c7458c87d30fa205fe1018b16822f11a42368b6d17021f443f4411581ae063c0148027005a0054020811515da2c6c588843d17f613dc27f8179030e116c473411588d211942358b7f13f627f457f8b7716722d4c03a87ed008e1dbc3b980050e0a1c0408b811518ca02fc0c0817f04ae09640aa4b1f800a1dba580c7e916d92aae5bf8b5303da2d92500c0531401280e02983e494030f943f5c7eb16fe0fec5bb48b988d22db2457c68317090fa62e183e890c32dc41fa8b6c8fff2c841fa8b1c8fe72c841fd8b1a8fdb10f463a47eb87ea0fbc5bd47e996ca080c5bf47e78122004a3f1c54f17f51f763718072837315643408b84811701d40bc801d011606e439587028faf14940c347d388d2119c59147d184d61f162e281da8f7b22bc43081a310a11ece42987b1836222c23d4c5cb07d11e9e2de83e88f4b05bc6014565809a15923d1c36919691cce013873285a7014416947a18d1231ba353c6a709d91e7e2978c148d3f1a2434f418382d6060a0c9c16d03251db61d18c0c8d671a2c35946b98d161ae235ac68b0d691ac634586b08d371a2434d469d8d121a7235bc68b0d6d1c963b687248e371db438d479d8f661ec23c2c7b30f091e0e3e987828e9f1fa43a7475b8fe61d6a373c7f30dcd1d763ff875c8eab1ffc3aa472b8fa21caa37fc7ed0dfd0aa63f582a8800b1fac00245718f7a15c227ac7a709e91d7e3d184f48ebb1e7427a475b8f3e13d219dc75d06751d263af833a8dcf1d6c19d42a98e920aa2002c6e700091df60b78d048ef7153465b46278d1a189a3bac68f18d51d960308c4a8ec3017c62c472d8b7e316a38cc16f0e3104a60b981288d771a3c35d46bf8d1e1afa360c68f0d8106160b78184830f05bc0c3418d82de0632352c68d0d491a8e34686a28d431a34350419982e206620cfc171033d065e0b881968d531a34354445386d61cb2176c5c705d90c4602f8ce0849b016c67c40b38d1e02ca0a8c063186d02ee2968c10809301240278b148097114c1ea404182a201040258053049a2df405d8049009e2c7c5aa83110ec203ec5b3820316de0c1c0eb80c7197e138403747618622010402584e118c50c461268b7d0176013c5aa8049163e0104025805302a20c4407d876116ce0c1c1018b6e862309345be80bb009e2d54020804b00a6012458f8151140201a4004800b0052009c0b3816316762c04183831116de080c0bc8b6704d2327c0c388528ec3059406381d68e670404034424d849a0104025805309a60f92385c0c1002509362098040848f091c1a0824c80971ccc020804b00aa2d24026870b16f91cce020804b00aa02ec385c5cb0ddb104c1f3404b9692012c5aa42d381f601a20aac4f5067605543d2404b8082012c05d841302a20b4c58f86ed0dd703ec03842d38082012c05d82d3171e0bcc0a886eb0ddb07b45b346eb808202ec209805700e2341c03781011676005458081130322053c66086ed0e150c6e2e183e685a7104c268831a859b0e7460441558f661d820a9c5c50c2d044602a870881a3) (q (ReplayFast.packedGroup 6 0x7cc573401f84da2fbc00f817e808b00d4022401f800a2b9c00f820117890a8e2a98bfa84db0014573801f040a2f12133c0350b3e0b740e3426589022352131c5a100720f6210cc07b0bc502fe2f28218803f007c13585c51a06007c13585c503b6001c0ec800515ce29fc53e826317de081c0ff8bd117320c0c17e80be84c70014573801f14fe29f43428bd103f62e640e281c7046e08bc15583550742034a120c06307d613841f3421d80720f5a0ddc26919ed012e2d084170095044e2c98419009700cc025408b8f061d7a022c595007b0b540e3401f97e6007c01e8bef000a2b9c0228bc5040205fa022c03d17de001c0028ae703760934598847304822fa201ec015000e00240028ae703e608140ff8bb3178a2e6401c803500622f845a28b0d007a2fa4233847317da2cc413480ff019d00f62c3800515ce0ffc0ff8b99040a2f141038bd103e62ecc53f8a7d0226172c5988b87007a036411b82d100ce070c37d859f0ee2337c5fa401f97e600145738a7f14fa007c586804501162e6410e8bef03e6081c10283f917662f445e2826317d108760458b9907da0014573868517a207bc3968bb28117001457381ff03f605fc5f74045800a2b9c00b8a7f14fa022c5f48045166200f406c80670df61bfc10e8bef03e6081c10281ff17662f445e28b9904c7018c2e58b87046e0b440e0421d800a2b9c06c8075043a2e640f28bb300c6090623686ea843b16f40028ae7002e16540e2821b011a10dc10e8be1087a2fb420685d6843b101c1ea4045800a2b9c0898bef008a2f1412681bb976607bc0bfc68517a1044e02e800515ce07cc1028bb3178a09a4070c5cb03b5022e0028ae714fe29f42338bed08e62cc40458bef03e6081c10281ff17662f445e28b9900b609a40eb81db05fa0c0c2b980bf838e0714168822f06a9022e0028ae714fe29f40228bc501fe09345d981e503de2e645e88595038e071411b822f05960d5413683b1054501160028ae714fe29f40f581f717662e6402d84fc803f0014573801f173207945d981f7178a07fc5f7824d166207ec5e88311169a2fcc0708191008a099c0cb880f020a11b45f64045849a3154598806308d5007e0028ae701162f4400f8bb303e607ac022408b800a2b9c1008207008b2f145f782390111007e5f9800515ce29fc53e801f178a08145f784fd00c6016c5f484731661007e00f8239038a32ec2b9857505962e1c131800d03b208641818354803f0b441204005803e104c5f48005004e022c5e2842917de07b45d9805500d203d459884250829007e0028027017e2f440458bc5003e01ba002c0bf17a2022c5e28005003f01545d981ed0d0a2fba002c00517da109403880fd1662035c0bf8b4d161a022c5e28d0700de2d14015801f17310016045847d000a00b420f8c8c800b022c5e28b0d01e205fc5a68be1004210f418381bb166201d4022800500ae0992002c17f169a2c340458bc51a0e01bc5a2802b02262e6410e80050dfa02320ddc08b00a201bc01581bb17310c1e0458bc5082610a45f48bef03da2ecc233846900aa2fcc0bd8b3082ff02fc5e8808b178a014c3598413084a10a45f48bed17de07b45d9846708d20c1c5f9817f16611ace0458bc5198a00ac3598b98817f022c5e280bf03d22eca05fc08b178a02fc1018bee8f4f167c0e340bf81162f1453f8a7d017e07d45cc473385560e7418b472b8ae60f9a382c0a503bd02fe015805509f902262ca81c4803f064403a821d003e01140bc80890dfa1c0c382872b017e0a240da41bb88fa2f840dd8bc5161a091c0ef821d087a21ba375cc4917d91ace0fc81e103ea2fbc5d9831117a1090612081c089fb16fc2ca81dd03b6071c16681c484b316840e342358ec61aca045c08b17662cec5f982351662096423544eb805a106c03644b78b42071212cc259020e103c0384259846a2cc45f6808b04b1119611c81c488bb014c034408b846a2cc40458413084a10545f4408b88ca1174038810702022fb40458bef168a2c340bc884903ce06145cc837b06ee00ac0e0446587da11945f684b5820e01c2235c47317d111961f6846517de01c4045c68117ee11745a282351662035c0808b0d0ab21a145e883ab011610dc21e81b717c111961f683f507f62fa40dc8be088bb00a422e8be908c7015c209806e88bb08d4598845d00e210945f6823508d22cc222ec107082b11a45f643d380ae3422132c46917d109665d98b3b08da2fca11ac0fb00a201a411a8bb30dd603ec028800900562e640f38bef082a109c5f48bed08ce033c1378bf2846b03ec0288264842f09bc06741df88ba13e4231417f84e617140ef417d823e1c2c658417b84e61f120aac39f062d045625b84b4808f161c4734003822a011c00187ed163a0554589804d07da10a420f8b21163616a42c3817b163204441e9417b8006045402080470fda2c743e9842916422cec0bf41558006011c02a811508522c840aa85c51676077458b830704062c620aac00300821fb43e98b1c80f308d42f08078829f17240ed411b842e15fa08bc1290025000e27e8002809315e42ff4003822a012408d81170fda01042c380e9008e01541f6815502222e0c2d385d30f7e1c14673817b0b8a323c0ee824f05d20c1c5a38045032202fc001814e82f7280402041558b9e0a04580407980f2) (ReplayFast.packedGroup 6 0x1a6a17ac37b05e91d8e25081288ebf07945cf42f58a4a15ea12ec2f5032209722afc5470abd1d562cd81c6847f30a4298823f1865073e1b78295039d1d1e0508c288dff02840c246eb885e11e235bc05b002515d62bb85748afb1fe43ce855a8abf02f40c944fd84a20bd2261c395065a0eca256c73f044d124e3a2825e888b1a2c32882a7088911ee1ca832d07690f9e1b9821e841b0e8c10643bf817a151c345860f08f21e2c3c786f30eb61c94402819309861ae21c0c545085e1052045c6e3011504be30786b68117022c1b7829b081a0f9c248849308fa087c09783b707020efc4b9896912a624e4483842f017a101c26f897c880f151c0a683dd188e064a1dfc36f076e0e0420684df077e11ec47d88ff11ee240c1ee842f0a8a183c328840708e911ee1df8549110e228c468842f0c1e02f40a686ff08f1110e61182c8882b1adc3c68478881b0e6c36d83b681171b8c04544078f1a1ae21dfc97312962584496896f12020e2c2a2860f07ba194405e86b90f1a11ea1a1c141031104be1cc83b701fe1f8a045c4e50abe022c1b6821f07ce124424984df025e252c4b0892d12d625bc1c4853f065e0ed41cd89730c1e0d0c32885e50d7104be045836d043e0efc097891d065e01cc1da80ff020a0e641cd8419120a260c06988ef09fa10340438af6825f137c248849307ce022c1b6821f077e18141978073076a03fc0828399073610640698407025e246449885eb082904be097851b0d1212b42f58911122a246c2178545088512b628d8689025e10bc2a28415124a24cc4958443893a1e5c1a144158c1e2cbc58580bd0829101e483891f127223c405e8406881b183c49b43bf86da03e632386a481170f9c24884930116148c37083730d4a30cc2cb86030af2177435380f9043e10344a48953124a183c322894d07a20efc26f83e3129e0f745ec440d892612441f3808b0a461b841b986a518661a9c07c85e708fa10344b4842f0c8a18bc4bc8515077e137c221897d0f0212743c884ac881b022c1b986e10a461a9461985970922180c35383e70afa15e437584df0cce124c1f183d1043e03e42ee867f0cfa01cc08388d10ca21d1c206860f07ba24c41df8bda8e8f2fc45e9820715d11bae04583730dc2148c355c6450d4911163b186b8881b183c495421f8532073e1cb83b681f318bc4a58961127e245c4b982a70646073a045c3e70922124c43a808b01f2252c4b0893f12e225cc1538323043e073e0e7874b0f2a13944b5834309be25ba1a1c54507ba194424e84c6843f18cc272896a839f0d840e782c911d604ac096c52516f103e60458875092218141f3842f025a25444a28983054e0d841a188ef0a4a0dc40c5818901f20414095840d0e961b8c1b08983076e01cc1cb8399063e24dc0698905058a183c05e8b2d043e2cba206c38d0d161b8c1db8397073224dc482820b02da198a1a1c49308fa05dc22284e512ed0bde32886b4825b10bc045887508fa1a2428d85eb06d204b44a3854505ee238c0b5808708921dfc3c387830eba1c6c3fb81830d3e12a4272894085ef21d4045812d0bd6146c21784910c0a11f429283710316020407c810508921e0c3fb87a10d8a0edc1cb8399081a23e2096c42f092611f4096844504571394465412f82d605b446f412d86d217ac28d847d0a4a0dc40c581890102041409584490f021e1c3c1874f06861fdc34f87a10d8a01cc0968339057608aa096c31f037a0b12045c12f0736153436d86bf0c9a1aac43a849107ce0ea4249855708fa197427282f7085e022c4bb894d11da04b44a0408b885e1454222893d11c625144a183bf02d61a242f5853f093a022c22144458a2a0d8422285eb0c661a7c3fb87f90f061bd422186cf077e23a2222c51512ce23bc1df80870d9e1bac22246cf86c2145404383358262060a17bc94b12c223ac49f897112de0a9c1ee853f064625ac319849d039e3084263420d818e1f8a0e7c367037a0b1a097c6db073614941b8818b020a0eda096c1bd064617ac28d8361054e021c224877f0f021e1c3c187550e9e0d0c3fb82c504561e84097812d066a083436782f71016073c62f4717818e09ea37fcc4503251bee3a3878e8dd71e0c38b46b3805601ba2f2c79b100d175e3c287f88af702840c545758afa17fa25fc03503810f9e1f384ab865a1f7220ac8f3010e237a206c0d3128e24844878945017a183c2f58b2e87cf0e5407f87e310c61b8c082841905320a6c08380ff09220f9c42984ab081a105457944ab8532041414d8107072a124419683b506da0dcc30284ab08d613f42ba84bf017a24b225fc0870bd612fa2bac0bd121513f605e8936897f2a5c58181fb160d12ae24888c3053621d4248829b072a0cb41da83730c0a041407f808715ea17ac46c446b8b2a070a20cc5251855105643a80871185103605e888687cf0e5419683b506da0dc41b983e7017a1814496890b11c224dc04385eb160e081c54b4407810e17ac57a43e7880e081c0fe81f115320f9c54d4407953e07fc0f98b1916520f9e0e181c10ae6001c0ed43b18a4a062a188c06107c90c1e2ca802b03890c0e02c8bfc85fb048415942dd8a9a1afa136c05d063505fe25584be82f7016c0bd401f8af6342a002c01f17660014573817f03de2f420bfc68502fe2fba10ec5a1043905fe00f8bb3000a)))) (q (q (ReplayFast.packedGroup 6 0x59a130c3910172183c2a28483085e098239fc73f0d3d1966155865897eb191c48e4bf385c2166c5ac416180b20582112c20b04492fc636c8b9097df01440344bed87322fea5f1c52708b12a8e55b8aa303fa2aea16cc2d9121d1d7e5f18b690ebe2b1a5f1cbe303e607fc5a744158a8a10523e1c7c90f852fa6028805504e9052658380b30b8205225f1caa503ce2ad25f0c399076918662e2861895cb080410281eb17492ace57281f915652b661f88ad897bb0aac1894b2180a62c825edc19b00b22fea5ecc375027a029c0c24a9d80d22a74014818497a31fbc577c7fd05ed2a76013806881df2a7457780ef16552b0650f89930406266a50fc991143e081c5134a93953a2a4c06f8ac4846b0bac11a47f38fe62b02055c52b01552f165218a7703fa281a5d9ca4314ee081c4d242ef859e0d5211ac38905de095c11a4ba980a6059a5ccc05f0fa12e4e13d82750b8a01540ee4b918cbe2c1a5c7c51b087e1a723f9cab303ce2b922f9c555074e1fca2f8c35f0d35159e2f985670be12e362f382288f0f16e42bf41358692092a099c60b0c9a2c7a097c545025d000609a8001026513ce27b8786899b1a4c109835485cb014403641bf837e1924172447788ee0f7427984cc890f0fe45e64477890e0f7423b4b8b82e60ab46034b7b81962dea224c7d30bae1122498c13d12612e2631186ee965f2fec03b8b2e970f017c0ed4b858a6614225c1cc2f0bdd2e0609b813d0025112628d85eb08912df64a0819a8fe730fc02d87f2869b0d341a082e096f703240094b778336302c0b346ef8dde05fa5acc2e105c600d40e24b538cde2c7a5a6c2ad00250d0e297837706861e7c0c4876d0c122d1e09b8012968b09dc5a2827a9673062459c818a8237046c1aa4089806202225a2c05b03b92ce601780ae9663062c0c4802f19450abe1578354965f066c5fd8059019d2cb601983d8965300440b34b2180a2164256ecb0715ba02ca165c2cb06a92c7e2aa83a70d852c4e30a857e8cc314ac5894449810a120c2244659873e0d52232c03108c905061bb834281570dd40a080ab031907562bf865903aa0c52318c6310f71196632c86610afd05561558154963b0ddc0c444078716101a58dc4270fd11826004860896170e6458544cb8a6e132a58cc5a5140524f6240893c9273151449c49438366250a11fc37d047d085e07f821685ff049417f42f7871a0bda3ccc3790f3106ee02d81ba813b145c04e48eb86e623aa0bfc02302fd15ee1bd857a868714ac1a1404d809a331a58bc3990fc51e7e0b7879e8edb05c43b644b7807212da474c37311d12476298891c836f10840db47a980c61ea258ac18b128a02ba589c189031601dc61d413f827e063217bc54105ed2c362a683a10d7d2c2e14d83b6960f15541d386be960710bc28a84f48f33191c35146b784ee09ec03b86b68c4f14bc0c545fd8bfa189a32bc65b0cad16461d385908c23176c308458f8a7e12743cc84c8804b00942c783c49603014c3ed4aff8b86185a41fc1b1035620fa57bc1a5108d11462c383c28807100c2288c4e848700c412146fb80721bea57acc930c75035606a810a95d319fc57446ef8dde343a121c59b04860712579c02b0df52bb663f8c829533041c54c4ae98d061a92573c3f511752b762e0861a8df708ec37d4aaf8d0a0b8a555c3f311752a7e081802700d92a6e27382628a3f016c06a441b8a3e0dac34e40e180c603821eac599005a106c1ea4a99884a01c254bc42500dd29fe36f83b694fb16fc0b14a018c7e1a924fec835106e0a1441749fb8b72185a4bcc40b11750f7e0d288628087010c1ef49778bba3242301c5790c0525ae21288ba92a7166420b83d588a20f524a4c59f1291253e03a80dd0119253622083ff07851f363e68c4d0785252e268831692930b5c0e14945985200bc4874943836220324a0c15902ba004a49ec50f089124e610580b91271057e1cf855302be066a3ccc4770de61e6249cc287126f0e443078bfe92670e7c0ad8196926302a40c6492597ba2b741f98be28c8b14ac36e8645123924861bb80810761247e2ef8434923b0dfc35244cf899e14223eec5310fb9243e298890e92370d6c142891a8aa32abc5c981f316b109f632e85510d7d09e613e834904f11e86287857d0f41246e1058228923312743ae4915874a1b02488c0a31851243e1bf818888ab0dfc61484550c4d242e051818692031e0c39048e98a4623a2116c28304591e8e10582870f4523ee31982c891df0e5c14f48ed8dbe0ed2391c5490726194439147978f2e1fd2163c74f058d23ae1cd86d507691fb61cb829907651bee2cd81c484c3098437d847886cf0d9c36786330e361fec3f648e98dc230ca315c1230c561292473c62d05f91c8e0a686b90e46064a3f2c6db0fc922be3318735044d1ce619783b4845b0d841538323037a0b1439c822c8e93166c0e1425d839a0e2c0b6833b0e921d5c3a2825c90c304ac0c2484986e20ed2405c59f0b361aa23fcc0a318591fb62f5851b0d3d1f761bf8c328fa7146c3d047398e9e1ce219cc7370e9a0ce2224c42f08910ce6114833905911f1636e80f88f37165c67a47978f2212ba0e9c1d319651e3e1c386b4813b0d94319869a8127027404980128f0f13fc22f47858b320f5a3c0c37d0dba148c352477f994e1ad2221c3650886) (q (ReplayFast.packedGroup 6 0x331409445b58b2a16f201fc3fd07da298c634867f0cee29cc53a858d0c461d944f6803f18d630c450982f30b6a2bfc397805d07ca31bc640c1eb144d31be07f84df09311cbe4e68a1306a20d2c3478a7104fe096c0e889270e5e18343dc4c6b8cee0d2c1a78c3d063931a61f6876514720d2c1a7894b18cb07bc50945c78d221a3c2e3494b9862252c3d442c194e6292453a89dd0c460b02073c01b01cd2ab63498691155918c63dd86310bd9318e34786168bd317a43dc40e3843a12ec0714c618d261a3c0a94c5f8cee286a62cc3f102fd31562c383ff19e1314601c8351068a3142310c6930d1e1882628c04b12a60922626c67714e916f634986910b79312e018823901ee328a00cc26f01a5005e00b801913513126129892a988f038c10e494d802e160c4a64c4588820f0a61fca11141a283c2018a148ccf1a4c346866695ff1a4c3478afe8ccf08ec30045c78b8e13443334c3987f20ffc522483f85e6131441f4c3794a60fcc4d24a519346297c1f98a509843263c50783f3141920fe12989228f7b20fc3de4c07980e0fd41fd8a44980f29541f88a468623134c18846218b8618825f1c6930d2216842bf4be194ae29241f9899a97bb161c2c28a4e96af0dcc5ab42d180aa0b423c7c6cb0f1d2f2641d85eb10712ee61b8818485830b0437747c586f2148c3e24271873609c25dbc54f0732066a54fc425153d2e1e0188239038a15cc5c3463d85ae18f25d2c375180e133430d4b9f847212da033c01701d6019a44ec239011116de2db8c948f9b110401087cd1139251e36589469573078c55c490d8882088c486430b86e20c2a5cdc3b508f60e6c3334087918621d404388528287003c0a14b4b829a2d2a572c36d15ca0ed22d6c5ad19f92dc636e891c96af1b843524b5186e61b841db4b158c8e2c52585c6df18412a561d286bc8f2f027431987968a870e4c0c9436386fa0d8a1c5c38b0a8519260808648825f0e440974a9186de2c2a19cc361067111161c68444877f0e4c1df417d80b205f21c1c387070a0e0c49340f397722b141f98bba81d312ec5f140e389720b8a06ec0d901c603740748a9481e303cc0788a90955b172c2bf445788ae2ab2565cacb07e22b32596cbc907e62f2a594c769075d2c561bc86a8961317ac5844ae5868e0cf41704ac78022002c0574ac18a621aa2165c75f0596289c4c881f31411287e5608a1e901f0db464b407d80fa0d52250c557101d04ee250813a8cb305c432c4ac1958208041028a38956b2e040c44909956a24224abc50f0a1a255a561c59b0c0d2aee2988c2900ee2c523bfc53b0f410bee1c6877f05f5203e6348ab70aae31a44074ab7834a203255acae5156a07b41018ab6956b2b9455d81e915a121761bb8b4d17020b8a156c09f002504ee156813a85db2c7c1d382ed033520fe41f8af7107e2172556c59916592a9e02b82d1805601b2165c2d105952a8e5568ab5154e079c0ff8aa2956b2ab410381f115452a9e55381f316a12ab65568ab503c607ec5514ab5974a07945684aad96e22d5c0f78aac9287155c4a18c67103124264188b9b173e081c55a483190622b1c0f88ac2906307cc0f78bb68527016402d8bdc85170a4c145482b86ee05bc147cb4d06a90a2e1458909051e20c2149c2931055189e051862692db1444287850d12d920b62ab8ca1101e06ac40c482b85120a34415400d801a2ca2145c28b050620b259fc52b0af5150e2a1814d03251a8e14186a2967b05c40b0819e8f3724743cd87dc966f0a6c3f04755849200d43aa46a38416097a118c231023118b61538c10867732ec25f8184861714ac0c5416186160d52066c0cd02c105261bf8148861f0e9c5c8827d02cd0c2e187833a84632c1c1b88be1074e15540cd830b17b61ffc059816f0d1e0cec1aa80bf0462061413e87da81df002407745f9805601a2066c011001e033228ccb3d167e079c59b43638bf2190c351433b824a18b415940b98a8a02e419d433586c6146419a47b78f6e0bda602cc0518f530be0a682f8827f14ac1bd80a7027d308e11f811891df23bc1da4c2186e6120a164c359059130561af869c850f171c640426184160a1c1304c1184160d84373411986e2046219dc60f067530364878945028d302639b86e70576089a2fec37d0bf928061be8a009807166c2ff46ab8022003c06745298cbe1b0a241c5290d550cee217848308f10ac61588316858f0b1c19d4bfd87da12622fbc52d0bed1a86059826f0ffd17de2fb86430d4116f62de857e91f71d3c19d48ed8742197c138c6d90d7d02fe13880be85f30e3432882f905ed1e9e09888fa84b300e412c463d80621e9a07cc37901f103961bc80e5076918e61bc832f11d915a631e85690c712c4e3098b128287001c0a14b5586f22fcc3544b0585c600d41704a9d801a001c0574649804e2d52320c3a3153a032c0298196888f111c2eb87d283a7268434b899c8303085404c818082b7056c0e946018b3618020eac2ab0c9219040ea4a938d2633a22bcc5790c0117760ad815700250b660ee805f04e90abe34882ae83bb09ec13a85c503b903be00380ce81cb0b6448e40bf80fa02fa06cca9301de03640728b04829314c43ee81490bba02ca5a3c6470da22472590cb2100d524c6297837712612c760a0860986ee05bc297879f0c122d1c58e4bf780c2) (ReplayFast.packedGroup 6 0x1584372834506960ecc537868f0d1a15843728a490a0a13ec14d8a990472266c4db846101d6110440d42e7868a0d2c17343c594ee1ab422c41db8d261a442bf82010b3e166c2c085b3002e0d1427d81db14de292c53d85d30f821efc3b88c7918b2013423989df13de273c01a811f00b2004c03b89b900420f14253818b18e50c563dc87c083b7005c0ed84e11175076e2ed859f0b0216cc3268201002e0fc4539862308b21ab453b868314720b0401a81db0f721de20edc64d06960d3c026847313da273402c811f1962059c5bd81db0629116634788da87e3176c2d9868f0ba61efc63c87cf009a11cc374862313e6274c02c83f10c9e25a43088425049e26840ed81f314310fc64b18043084a268218ec43700421c341e142018846037a081c60f12d1037e00b88ba815709dc624404b86a20d14081403f8baa15fa00bc3ed007e037c00b85950096313c3398a51015617643408c37063a267c1d6899d040219f44d043ad8d261a342ff42018d5a080218ec0df07da012c62780ab002e00fc3408c370b2a17643398a510d261a341f98a4d0d5a0c7452785ff0402292a18ec67d002d0806346868f0d2e260a055c3ed002e16543f480df07da012c627803f002e265c610868503de28d2025c017015609641f6821d0eb2012a055c0170b2a037c01f83ed068a0d2c3398a51063a17640558a5b1446080434083b684031a3c100868114c1080635683ad12bd02ae1f68017063a037c01f872d0d0a308405583f314420804519431d8a0a13ec333889d08c102ae4c881e91325023e28284fb08b6090c22c404b868a0d3c3258aae802f02ac06f803f07da2f844cd8a57096e0964627821d07ee086c15a8437094e298c02584bb136e277400b800181d605e404780010e0e1c0a055c03f01be0c741f6821d09ca02aa18ecc39132e0fc44ca40ab815600fc06f8bfd03210b9e33383b284a30d14280834b09f609440c48bf903161e7c04c833b026e004c5ed882d1942207a128cc671286207a0c8cc8b13320fe452a40ab807e037c64583ed0a020d2c0c883f907e226540558998832300fc06f8c8b07da14041a5899714aa0ffc52280ab896e0964627821d04a2124405580ff05362fec3de41038206041c12440df8b12014401f83ed03220c7406f85ad05ce16542ec85c707de272c2398a668b8f271c2398a4c8b5b0f8462742e7980e0b9a06fc191007e037c2ca85a1180e295a06fc03f063a2bcc52c858900aa283c02889c90322295401583ed0a0a13ec0e2821b0472117c4d98c4f087e037c03a8c07148a295c01086730bb21a040468a5f14b6298437e825b0bb61f3c2d6431d807e16240c8834b06a2014402a82750d1e034c18e8a55139211b452d431d86960d4413a868f01a60c744e583d588ce274218ec68f01a611cc2348a6683231624028805300aa00fc1f68351068a01c408181070ba206441f8831d096e0f54124431d941a07b4510425198a212da0c8c03f0b12014402a805307da01c408385d106960d4413a86930d221404281819113da27942ca857f0b7616e426c86850b8d06462e886930d22064450989c10b2a15fc2dc8473142d06462e8834b06a209d434986910a020d3c2818191139a270c2ca857f0b7616e418e84d913aa20fc4e841918d261a440c8860d04a2096c5138a2b0b2a1e1a306c34b06a209d4280819f10b117461a5835104ea14040cf89c9141e27a45118251032221622e3c34b069e0c742e389f108e626fa2e3c5c7138207a44e245c78b8e282c50d8a17098a0bc412a89228b8f11cc0f48a3c8b1300ac1f6806e8773295c173ca4907de298a143c351068a07040e3859b049100fe1f6803f0d660b9a01fc03f0b6a0fb41dc8a49189e087426b86fb07c229bc1438589097229ca26bc5b50b422ab4201cc8114250f8628284fb0df62e7c22f4287877216d401f8a490b420fb45f185c314e2100c53785db0a0213ec349850506a60a1c53a821d094e168c12c82b5097229cc311863b0dd21f521dcc03f07da10042e8820703e60ee461e8a0c87730f6c349850506a6140427d8039096e168412c8be3189e087410d8aad050e0ad42e18437094e30fc5058a1b142e0ee467d8a190f96188c57a42f39496199c51042e7807e16d41f6899b132a096410e82e70b0a192c4d042e7807e26542d08aad131e2f8c2e1899f0a0213ec349850506a60a1c4d185b513360fb410e84a717c6168c12c82b509722684311863b0faa1ba42ed899d03da1bec4c8403f8d260d44282869106a614041a584fb0d1e0d3c01f858707fe0b9c55682870afe168c2e185c70076018402e805707c2262c18e827f130e263c4d1899f05e6096c491892703a2183432784d68b8f00fc1ff82e7155a0fb41fd85c7131e1a44349857f0b86267c28084fb0a0a0d4c14389a31332168c2c3876507ca262c26082f30e5607c44c9867f1342188c32a87df0f72176c333899c8e57263c0f689908b8f2ab41a88505069e140c0158aa7038a331468381290026024c03f80fb01fa15c651281ed14210b9e01f83ff07da03462cf859b0ae6161c1a5834f05ce1cac01d806100c6015c4c5898f133a26844c385ab15fe267c2ed825b01a2268c33b83130b8d034631182f30ae203440e8403f8b6a00fc4cd83ed0d67015c35945bd86a214141a7850301fa040c03f80131a0e))) (q (ReplayFast.packedGroup 6 0x1441dd8a730bf21a5c07a8a7708de26da00cc68f0032126a023c015011e0f6c00b854312c210ac01582d3007e150c3478c1b08ca11a402389a68a87005404781bb007e0f6c00b8351068a1a3c26c84c5010209242a1802b183607122a1c42b12c11366349835106961a3c30b80d30b8a09d2026c4c508d216a400b89cf08ba270c2e282050406261c4e281110ec227544df8b25009913160bd84c509b2282410283f1131d13660f981ed07e22642262c9ad03da26aa24dc4691399011e1608017008d11be2348047139a05ec50981e90d0628e222ec9cd138607b44e040478b52011a1f8c05107e100fe23380150582023c00b86930d2206ec53c843b08ba29c42ca803f12c111761608467002a023c0dd8a7908760f6c00b85cf12c211a421589d10056014422e8573038a11bc07d85f888df01441a8834507e2092222ec5cf002a0f6c00b808f12c210ac280850305ce28ac10181ed147a285c3b0811109b227c454284c512dd0bce15a8b888583005452382c105e629242ca84518d261a443c343f181ea17e218ec6930d1a166c11d860685e70054523846708d229344e3817b141a07cc0f6899514420b9e01582d28583119c526426b980629920b4c239020205a2100c021188906ee349868d1805037e23489ce808711a44d34023887610f44ef82431351005600a80df084a008c02185850b5209ac10080171766287c33383f10d2e174c3e087bb0ee2326c1608993132a07c462c898f131200d40dd85ed0ace15bc10d8637056a07020ddc4370882261411c810503762a744c387d108e6267a160c023008616141358017040e07cc5198a0b003625341e189af086e08e408281bb153a27143e8847314790056021826b002a19bc520820703b6268a021c02304d600541008a7503b6266c3378a771472005c34883450d1a1a3c45d84e109d2010c3338a6f0d2e237446b81ef0d96284c45985c91735008e00a8201004629cc3358a74804709ac1608023147d0b061358015058219ac52042c1840e076c33589a28047081c0f88203134228640118a2c84d7005433f826b0cee2a2a135c0150cee080453a826b03b6268c3468205145e199c002869711b109ae3418a8e83b7005c4b541538b0e188c2e987c10ee2326c62a83c10c6a17a44ce40b199a20132057c46f0eb9010e00b896b143d008e212810705a1005606f8015004608042128683008629c44cd8a3918c23192021c0150d06109401180430d261a3c0a9899f009f081c51e4043802a1a0c2128043131e081c505404383e207cc4c9401580460804346868f002a010c5248a71009e29bc0578a2704ce02c4212899b03b619fc5398697130613a4270897f12f61b2c328895d065a25420edca1303de28e2058ca6f002e0d141a5868d0d1e25a44b386c90d2e2554539867f076902be1008a49009e29bc349868f015e054c50940af8402005c34681eb03d2266c51c84250cfe259c34b8a72809f005c349868d0486166c33385ff0c0226dc51384370436008405783c30ee6013c3808a13129e05ec4e640af802e1634539867f147215944f681db143d013e3338a27002e1dbc63c804d03d627b40ed899a8087005401185b3002e1a4c346804f149a161c0218a790486166c2ff831d1375010e2c385b3002e0d2c2e987c10f7e1dc463c804d13e2076c4cf80430036253410284c1078626ec51584370062041411c82a5015e32ec058884906520032133c6930d1e07461358618809f16cc00b86930d1e034c60d8617049e171402787bf03a228342c385d283a316cc00b81ed03a2174a0e9c99d0cce26420e8c5870b060bca027c201002e31e4026804f0b0e160c5ee8a0d13ce292c33f81ed03b6199c418404f802e31e4026861d0b66099c02781ed03e207cc0e885b70ca2074c21281db096a27920e9c50509f61a3434789951322264c33384650cfe2674230898503a611044ba4267802e28344f181db131e0814504866708ca28544d5870d1299076e01584251989005601182010d261a3c53b8a8914a6005451886170b8a076a00ac26715021a3c60d8017002a11944de844108a21dbc63c804d13ea0b041738b9914390b9e0f989a5020e1172160c6930d2200ac64889a503e6287200ac0150042071411c89bc84cf161c00b86930d1a090c2cd86670bfe18044de8a31086e086c01083c30ee61c044a789d702f6076e0f68a1c804708040ed857305820b9c2d9864d002e1a3c0118bdd0d0e174c3e08771007a194c5468a5318b2278201ec0350079008e1ed820103b615cc16082e70c9a182c2e685b3002e1a4c34682670cfe126c52989e10b0e008c2e987c10f7e1dc463c83c3009a10dc4fa85ff00be2a0422089bd153e2eca24dc017068a0d2c346868f0d5a25a44c184e913021b341da895e85cf1b14160864d0c1608041ed81db0b9a16cc23e80170a0a14041a584fb0d1a1a3c2b086790dca1a0c5ee82e7078a174c3df8c79009a11cc2c0896512d2259c28886af0ab61eac38e854311fe2fb40cd80ff04d2126c5c384608b0316cc5ee85d30f7e10941f885db0b02081c22c8a3e8b03176c2d98bdd0ba61efc4d084598c461ba21f8ca3b040e26721e2c34506960eca160c64d0c1608041ed81db0b9a15cc00b83c50cf21a0c51c82c1006a07141f8866708e6273402d8a97143d0fc6341868f0d1a) (q (ReplayFast.packedGroup 6 0x26840228985008e280c3e087bf0ee222f40bf83c1131218c42b7804b131e07b44c8823919760b540f889928097170c618806305d20fac26084d10caa268a023c99b0b56169c4c789a300c61f443848a1e808b10ec2c187270ee61dc43e487c10ba615ac2d585ef131e088403187d11321010e01080170086266c4ca85a5008a2644023898500961c9a023c02108fa023c625846d130d01160108043132a10ec4cd85a50b06182c2f3847d011e005c1a8834b0d1a0d3c281828101b61f34496898512e202c413b8031143e01743e387090d6e19fc09489a313420b540a98633127d010e010847d011e005c0158045008e010c03440b18502182c1a8834b04f60384496825508b901a614080570c160d441a58069009e09ec07081ed141901a614085e706a20d1412489b1087e088448b404f81ea01a2023c047009d012e3b8804a808710ec021404f808a00ac010860b08fa023c1a5868f155a071402782391442307c21d89730c1e24b2027c02b038a086c2c18021002e013c4d8843f00eb2c643e18cfa809f00ac0e2821b0b4a160c01080170876013667d87bb00971f0450140458042292421d8044808f015c2b986ec808b008423e808f002e010e20989608043005401080750bce011c0218045009a295a022c5950b6a265c21383070bb2012c0298a5a8087011c0108075002a005c34986910086291452b858b0b2a013c022867f13b229740bf876f0afe01b62d185b90b76296c52f85db08b1013e00a804f0baa1a4434985950afd013e62d8a350b7e07bc507404380860082023c06d0042013c00a804703b6265a023c04715fe267a027c06d002a013c52d820503e6288c1338a0e809f01b40108075002e013c33f8aff1506160c05881f3142d02c661882e906122a142d386230ba61efc45e840b0caa13043d4404f80da2bfc027406d804202c4021806d0b4a01d42c18015002e2914511899701a21c3400b8201136608e431e8cbb14ba0b540bf89d881a3081c51a406d802a011c5118107084a014e015860b002e0d44280834b05a20b940368a0f139209fc029825b1066067c05b88f48163008405880d10056015c207806e81a30344102899481a3008405885a500ea160c00b87cd01be08144c2863d13421c3400b817f131200f420580d081bf0a042e78a1e81b7093c12980e1131d02c600a8075002e160c52287cd136607b41028a0f132e015454f4075802a005c0218a4514b2166c3338a2300ea295c05889970056071c15a8203146a0eec16a8a5d00322762058c07514ae199c055c205144501d63338a230b361a4c3488075132e07ac50785bf0afd01d6511801706a20d2c2138b1b0bb2283c0558a5a809b266c023c02b00ae103c2de8aa68087005c4bc40218d261a34047826b0042291c00a8a550b6a298c2c38017008628dc0238a6716321f043b88201136a08e41018a24808f005452a85b514c6010c03a8a368087005452a85b514c6010c5348a470b0e005c0238a111862018c174830914d6188c2d3804d14ce1f4451285d30f7e22f432a84c107d2104c1028998809b169c31185870bb60132023c01514aa008452385b514c6161c00b80470f821dc410089b5047207b451240478b56174a021c01514aa16d4531859f155a19fc50881f1146d008600a8a550b6a298c0478017004226d4023804314c902360f989988087291c2c382010ee21f040218a371632299c03ac203040e07c4512899916762842023c6930d1a2b0a021ca470b0e08043b887c10cee29ac01fc5a70ba5008600a8a550b6a298c5238017006232ec0e282b50b3e29a401082d50032276a010c01514aa16d4531808f011900662c3817f0dde1dc42b688b8802b005c00a808f0582006401f8a630b52161c0238a690086008403a89b51976023416a870f13b5023651b8207040626640b48a2480eb005404782c1003200fc531804714d2010c53285a9002e161c38682008087005c121859b063a2894102820303da266451b8a110056044401e828714d60bcc4ed402184360b0400a8019007e298c2c3801714ca008453385db0086006400a8a65007e298c0108a670bb6023c160804714d2161c2d4801704722894102820303da266451b8a11022229ac311804d862a2c62010c019002a0b0401f8a630b0e16a400b8021136a08e45128205040607b44cc8a37142204442e28a6b0ec202c44f5402180320054532821b058200fc5318587002e1a4c1a883450d1e02040108441040209243b981d10e0228440f9899905ce272c03a80db0119011e2c380170d261a3c2cf804d144a0c742328a65136a110410087730f92037c10d8cfb14ce074450881f303e2011a06fc59f038a25240158a370113081c4cc404d840a080c023c999077628da01fc015011e16541d6859500320b0400a80170d261a44532803f14ce16bc2ed857f0b7616fc5358a11008e26d40448239144a07ac4cc83f108e6272a023c58b04021dbc37486230cfa29a2021c9b508822e0c100403f8d2616e463140198d261a3c01f89fb0582006421d843d008629bc12189b68087011c01f82c1003210f4262804d0486010a026c03f008e0b0400c843d0099011e1608019087610f400a808f063a26e462580de803300fc1608015011e0f6c00b868d0376011c537801909b2289c0bd8a1312e225840f4842b1472) (ReplayFast.packedGroup 6 0x1b61bf818c80a70db402940698a5e242a032cacb07f20ffc5e3406386ca303c04e405385560ca4171404f85560ca41ca8312809b14e424087a080970e6439c40478a761e3a022cc5d0ab5010e1cc82a2807f0e5c644403d84e6033a015c6d91521008e1d18bfa80430ffc56c401d86da0eda00dc71b160500660d28852802f15cc301401586e21982002c52316ad000600a8259068a0d3c0008005082e038a002c0170032001453140178002005412c8345069e10743ac8c46800b006400b800514d1005e0008019146e00546648088800b173c000801504b216841a2834f0c5e0b8c25d8263190a0f8450f4001803200545f185a304b2005c16b8001000a29a42c285d3000a006400a825905ae29a40008be30036172453585850c46168415a87c1193618ec2538263190a0f844cc820514490016000801517c6006c34986910b42324412c82d70b460ad401c801712a6105c341821d094e001453c8a891506160c34b85d3193a15a2002c015082e313c21b803912a600045f1801b0b92168c25b821b002e007400285830099007600b801504b20b5c01c8953082e1a0c6278437000212dc10d868f003a2a34540858500e900763568968800300545f1801b0b7e006425b800118a2298a00dc019002a12dc00d8c51003a1a14531401d8032005425b801b18a215c200dc01504b20b5c14086850002006c20b8683189e10dc00e84b5002a2f8c2d184b70436005c4d281d313421a5c2c185d30f86159a00ec0150d0a000437d802b002a096416b86850002006c3418417002e00743468a1d14321a5c4b3401d8d0a07cc000401b802a006450885ad083e0232000c01504b212dc5cf85a1007a006415a821b14c627744db841703b60074627821d133610dc25380008033005425b803908fa006420f8c4f0b5a01bc0388051014a043200cc019002a006c0108023007e16d426b86fb14dd00fe00a8be314b2295c37d85bf144607ac50740238042005400d80190046296437d80aa804711f400a8023002a168455685cf008a008600a801b003216844ce89970df616d4034401b88fa005402180470d26005434885a1003632445f185bf0042081401f40478d26005434885a100a6006e00a8be3008e006c51385b90041006e00a8be3008e012c02785b90035013e0f5804e8097266c2dc804a808b011412c404f88ce285a023c5cf002a0964022872a803300542d08019008e018c027806900ca265a034c99113362ab40344065808e0064031804f13362644032806983da263a032c019009e00542d086930d22014e648804a809f005425b85e706a20d14023824900a6013c26c4053802a12dc2f38351068a011c124805300ca013e00a8039009d014e00a84b70bce0d441a28047049201a40298a5a80d3005425b8409154e02946274053808e179c00a84b706a20d14124801500a6102401c846d1392013e028804e80a7005425b8c4f014a2a9c0294063802a12dc2f38351068a011c124801917c616d42dc8063084206dc052807080cb11a41ea4063932e012e233899e808f005423e804387c2098c27385ac804710142d6401988fa005400c8043002a2f8c01185c50032107412c8045002a2f8c01185c500321074201404580ca0d441a9834b143e08141654023802a006423e802300870f8454d4023802a0064202841d0046081452b803f88ce29c2011c01500321014511802188ce28aa00cc015043a139400a8345043a12e412c834f0a0a179c23e8c4f01d20b8c25b84fb08be02941978250802b005400c85cb0481006601180150b6a006420181f3040a282200dc1eb1425006600c80150b6a008c0108017007e2924509801b0b1610ec1e1876f03de28e433f8a7315fe29c402285b1008501164e6846d14e1010e524858b008629c42ed86e90c463132021c26f0c4100fe011803f03e6283201fc0210032008c00b80e70ee21f040f982071416280c2d38c5e805707cc50a4019808601145258021002a16d4537803f142a2ab42cf8a7b00c630c42e580e1005610f44dc8031002e08e40e083eb056a134c268873305aa006201fc045002a16d453781f3004500ae010847d011e00ac525831d008500ae00a85b5004211f4047802b0046006c0108c750ee21f042c38023004211f404780170086081c18e8a3b0cee00fc0024043808600542da8023144e28a40f9859b155a2822021c0150b6a008c010847d011e0814015c1bb14dd0056011802108fa023c00a802b14ae010c52c831d0155010e00a8a450056295c0108023002e1a4c34780e70ee208140f987c11446283c0e88b1914b500ae0118015148a006c01080170b2a011452c858b08760f0c3b987c90056086c021402b802a2914010804514b210ec011801b002e162c1e1876f0b2a1a4c348846b0afe16fc0368a0f14ba07bc16b8a348047008400a8351068a008c2ca85b5132e0c1c02380450492114452d83f10055011e01180150b6a265c183821b148a1654010847d011e005c18e846514b226cc2c5843b04021dcc3e480438d261a4467d878714b5008e010847d011e00540118a45008a296421d88c2805711b44e44023804211f4047802b008606ec4ce40198032008a022c02108fa023c0dd4043802e104c45d402b808600ac23140438086008400b86930d22266c4cf89950b06170c21d857f0b3e))))) (q (q (q (ReplayFast.packedGroup 6 0xd540908b7a8827101c3ff440f98761df2203c0c5080d10361b883990559102e025823088133374614890f04ee1ffa08ac55d0a4a2de420c816f0d1e13b403d811485db10c42bf426d8ffe09b41764407818230ec03444058dba17f20f8c37b0e32025c0c480a703e1100e66e8337001a178a200c5250a9e13943468c29121e251436e87c5028e1f7402a812280af015c03543ff8c160fd636b80b287e70e9402d43f182d61d6a1f5c263162201fa1f4c54f0bba066a091c16f024614221f0c37f15750f6e2f386c50fb90f661bd818a87ab0d1c60b43c58e8e244400b87dc84031b5c10043c38cba2c7a1e0c39117fd0efe2a883bf175a079457043bf83fe079c55e43bb86ee189a183c37f060d0ee63ff86e486d30da43e985eb095907460e887f316be07cc5cb42f38a2215f404e40cf874a0bca066c6dd164d01f65638c0c80b3016406680cf032a01f21d6c51b085e13d21cac5eb088d01ee03d844d0bc50d4e1bf8ac084df06640cb84f704dd002e005800702cd0d461b7821e869f04c413f41d5865607520c8c55503210946240825080970db4025402187f60082008c00b0021075e36b81d680ab113c02a434586c2302211ac25b04690cde5ed8b76863b14fc23b41d5873a075218bc54108890c560b683be86270ddc55a430986d61e9a176c55505d90c1e368848286070e6c36c827c857f336c15f87fe80b71b4c02d41eb86f607aa0fcc2a7185d07860f081f917610b2619082a705910bce2a686c08163144405842e98cee2c1a036c53100d90b9e30780bd0e4503c61058c7c81db13a41eb40dd8dae023a06cc0d901ba03c455080ed15e10b965e4882e85bf122441042658aae099446142d78732153c5ed8bb7162e05c4346837311d21b845a883b50466071a16ac54f022d0116022812e85a70e8c063819685a3196c30a8a9483e30e8c0f841538a9a054a165c28518f50b1612687d2858319fc03942bf81820c0a129c3710a4a0ec41298188855b2fec5ed866080230044007885c84a72edc13b8b16848b083c13a8c1304a60912151c54d0db60e6c35f42878a9e1db211cc2390ecd07c62a787e30606066a02dc54d0a461afc0f886c0807b016c01e427780ee00bc181427397f609be19e818a84d30db43f642238a46153c1bf8189076225143f1819b00ee0c0a0fac37d14020d8c61985f50afd07c62e08c6d1865075e32f8b0c80bb01741f241918d1e0e9c605414f893a14dc26441178a4212442b1411186e629fa083c03308ae0f642ce86a880ab177c03d843480a3041c0fa81f11176044408381f5187a173c0288055022e0fe40eb4117800226340fe899280ab0d2c1a78055029e1ddc25a822280a3045c02a805103ea30f42e781910ac234441114191868a041c1a583b304ed045e028810703ea30f4346868f032215841e286e4822301440fa8c3d0b9e0d4428283450d1a1a3c1a7850304e609a414380550c92341c03f8117022209ba08bc777005a045a143c05103ea30f41a2868d0d1e04440c888ba822315843728111093109ce08381f50b9e09cc50f427f893a09ee28b879684e70d2c0838345076601440fa8c3d0b9e0154346868f0dca1584139806e84ef0144346868f0dc9075e0008a3503fa27fa0a7c14f062e075a126c2390fdd07c600081f1049a27e20f8c00103fa07c44fb424d83fa079c50541f583ea1a0402841f5820e09340008a05147207d4513424d820e28e41268001140a07ec4cd424d820e093425e84b5187a09ce016826f844622ea126c001140a28e40f18a128447301c1dc41078d060142081c10312550146126805114c2000450381f903fe28c44d28071020e2b9c53640518002281c0288a7703ce088a126ca7700a31a140284223987a2872028ca430002281c02881fb134901465218001140e01440fa8a3080a3088c0838a430002281c1a88505068a13ec1a78051178a078c4f082df143a0afc324805514fa26f42758a81049611844868a52844700045e2824d14860004503826f0c9229f4111424d94860004503824d04df078c50e424d94da0d2c1a78b3b049a29dc1fa83fb14c2294c3bb894a849b2a24536824d08da275a028c001140e014452181fb03c609ba028c001140e09cc5188051134a07fc3428a7680a3341c02b84b500a22984536846913ad09ce0008a0703ee0784137c9a50c522872111ca8114da000450383510a0a0d1427d845f137a092c21f82231225048e0918c0b067a0622135c7eb0081099e04a82ac84c7026c3f34255959a2b441fa8ace84a7166c4bb4251890a2582120c20f044102be2a0868b093a14342ad87ab0ffa1e5435a86b1098e0cdc05742398ffa04ba110c3a30e2d080e2a980228403153435d41e98aaa07a20f6c6df184507ae050824483d31b543ba41db8d8e1f4a0e9c6df0f3107463f981e503fe2ec20e3c2ff06a90716477807283770e6c35e41b787ea1004569418d8cfe00120bfcbdf17ce0fcc56f417b972e07b45af4023818e008a0b4c6d51869054e36b856282530a6c1b7840c8223087c34187ec807f0a5401f40f58dbe11ea074c3710765039e06387fe81c72d4c05940e187f22b5206fc6810ce62c1a06dc7830f5d03461ee847481631b342f840ab885e02f4203408f874e09f2046c6470dbe2472044c1bd051a2d82032c065165a2b4203ac8fb0589) (ReplayFast.packedGroup 6 0x942035c385070e24ba02bc50f0a1a22fa028c28510e9009e45881ab004e218a01ac1ab10c5009e3d988b103660144091802711122204409807d10f6025c26e8882804f009c45887b300a2048c0af81b3006a206c463889f118a01f4097888f1002202419087f10ed6027407988bf167e21ba01ac8b102be009c1c187b300a2048c0ee81b300d6057c2a9807d020600d404980c501821984207833d01362df201ac07d02be154c0a880b517f6066419e834902b205741318057030a2504014803502120a0409e849f025e20043f887d3182a179c125886b064221a209ec35f01de31ec11c813c82a305441c0849e82a303bc1c0813d914e226446788790c660a9c1bd80a110c2110a081c8a5112e23741908359054e0e0409780b5100620240cc87570ed6052c081402791621ecc028812302be023c1e187ff004e137430580b500fa230c46c88951196134c620809c82471b1436586cd011e2372028c15f0aa61a3402841078362214a081c4fd18f503ce1ad82ca81df0d7c21d40d981f22b1c0a340938a56154c1a5809b04e501f62a9843700fa026c04884211282066203ec553086e01b421289410842015a02ac093049101462988c29128a0144013843d02460154222405198520dfc298805101f2120c02c807c80db0ddc09e818480a3154c34687dd0a6230a44a28055024610f2013c06d004e01640778ca3128630a4028406d804e0164362894303660f8443688a910fe1e8c459406b80b2208c41288110efe206a02bcbfb0692126c139402789c2009a028c557092e0a8425a82e4804f250c416805907720dfc03583b90da2009c02c805109ba155c24b82a101b214c41bf86d104a2041c14580d3178203cc081405181a609442ab849700b20a844fe8ac517762f04340810307f22ef2013c55302e21b1402882510aae125c02c82a102a201b4372837f0a62072401380d903322ce426a8730804f009c02b41c981a6155c24b82a113fa2cac5ce8bc104b620d2036c5910786057418d4031839200d4018806c80d714c44a2818b153a01aa013c02708c50ee62ab83b885cb18144fe82e5177d08160ff8b6a83ef08140fb8b9689a714e437544ad99de12b430d44d197422f0c0f38b6a8993132456781e5174513260fd8ab88897010422581fd03c62eaa225cbcd03ce2e8a159c41b0d3a05d61b288e2809315cc024417382e605d20eec5110a1e231201fc39706de112c01f81dd183a306c5498c9083bb0e5c10781dd0896003c15944bb8976131636586cd130512ee4af86c712b912e65828c72896b120441c44ad84260922251c249048e00d464c42e38cd219c417142ef80020bba070c925004203845ea449f914e0c8444c449b89f201fa231c02900d90bf62a983a317f6066c0ac8b7a80b3208402c8caa84ef32ac410413f920e1b1c48240a7871e02f41c040978a721204179405982e2154c0af847506f62fe402c83a3041e2fec0cd80c904ee25040538bd9030a0f6401a84fb04960d542ba82fc80b311d41bd805908820e6404b84630d8a0ed409f823108cf20f4363883a84f713c413d446388c60c0c41e4463808602d45fc883510720b3e1c88380812f01641cc847508820dec04b86c5076a04fc11882ad91b6084636388d8812f016404b830311b5025e04b8474827f154c1cc819b02b22f6c0b88bd919322cbc6158bb909f6340204bcbf9110e02e44614059994a016436288370d96023c4124059994a11d45fc837b02be154c0b888191026206c40b850f012e02d423188250d1e0e9c2048cdd17b6208c09f881500b22cbc29c8481085e061416782110bce30543f7878908f2182c1e1413f874e0ab440e840908ce208a04bc15f102e0dec2a98bfb033204fc1a4815902ba207404b8013128a029c5ec8823030a2054319812b054e0c842214463870a2fe4231881a812f025c03f84f907b104fe09f834a893302e4454447798521b9206dc0db127911d64108473835e214a0e2cae9038908ce4a2853116f21a3436f8b0b011a08cc606811f16dd11be1be848284470e8c111436386c6195a236c46d12b507d6368836303ea2804589865b152911b6365897c85673074159446b870e11aa1e4c3c903bd07c629281f0868b1fc43448c150d3213bc1a2446b870a24d205cc0b90f1a04ba08cc119089b1a0c0744099985a1e7c09c80990bba107a205c4cd167a1aac15943b18db2073a0c4c39b0db21ce2096c6d90815045609684190a4a05bc347854d09da0a8c3f2807b022a18ac28440778c1e1132017c52507620624017839f07d201dc3f14277921e09dc61444678c660a9c190844302562cbc0c24169873605a2232c5d71279118e05a83818c1e12041c0405b86fa016a22ec295065e203a22cc6e308f5115e1d086650d8510fe1cc8553087e010a228c5dd032d067e2a98941033d02a604c80a90025113e1908062857f0e9c15f434b8aa6127c295816f03322fec139894106961cc2226c20b0781111e1bd86fe887b154c2108199087a09ca06dc0db0ab511163ee867906a511062a98043073230a4487843f84ee066a21ec091128110ee3e98285180910de2518159026e2d9a213c399022110961378421818a1c2a20fc3a316f6065a20ec417073e14ac0cb8bfb02ae13fc13183eb081d105e0628932846704641cc837102de1f746118233053e)) (q (ReplayFast.packedGroup 6 0x23440688055016a10545c784e5067e060a02ac7e3033a2c8c1a4815d02b20152068c281064a0eba067c49d01a2232c27188ba819b1e043e284df0cfe225433588d1064219445e940bd91b6151410688870d160bd4429816b0a9e05c40af839f11a21f8c0cd80c1019a0fa4097880109ca1d6c24e88ca80b70bd4429816b02e21a3c3ff8cdd074e1b5c0eb80dd018a016c0598b0709ca0c3c45188d111b2196c46581250d122e9405e88950e960a9c1908308819b1a34291837d0f021b742378127123e30ca05ec53f123102ae0d382f5014f110c431401b91aa029c00d86950156230c4588821035a214c05e86c507d20e9c16e865f060102f6410844910e902ae46a80a700361a5410688c31162221c02880ab11b60fa412682508157083444383851186146c43a86950d12153c3ff83a7016a10bc05582510d8a0b74360865f0cba182c272830111a20c1446588530a7e1d0c24e83f081571ffc05a838510ea1fbc3a083ff0609006e46188b110ea236400d8821035a214c1118409110e098446d401b90ea230c10680cd11b61a2c20087c510a6137c272889511a2232c2a0801a814f230c05386950c0a2354055887510c6221c2f580ef0d8a0fa406784df03ae13a430a88d1017a228a077c86302da146c34487d30fde10bc2a3875d09be08ac46840bd82ca22ec1f183dd169502ae34a868900a202ac1c883e1116221d4431844304a20d7c2f5820b06d203bc0b687ef0fee198c15b873b112a248448d40ab90c6236c221852503ae054c27484df114611f445d80ab11a1029e46188d5014e048405e41a799522082090c0d915d9029e46c88d5034e1a2c053868d1162218c221888702da15240b7837f121e04ac36e87c509be19145b883c5112a303446888cb0c5e190c31f8121093a046c581839d0dee080616488a2834f236443188db08860dfc1f980cc817b22cc43281a71045029e10088d900a2218c05388750f8a1b741c888b1088622541d5860f017a30a44878b710fba0c14040812b0c5e179c19c874280a3014445840a790ea1524105860f014d110e458824f8346214a100c8db049e2364066c6d70a9a080419e877b0d7e17043358cef0199080629186d718661a9400b866b19de0802068c53f085e11fc068401b82d61b3c24e801a88831b6412540e58daa039221ec87d0ca2221221dc325064e222a20ec341042a2ce213cc27907c5100e26f82d687cf1b841f340d98dba036213cc05d04f10fae42388ab0262223213cc5c3187a09e208ac6e3152101ee151854d09da1a3c0b78525083204543f2807b099d08ae24e822a86031b5c05980dd0a4a0c021b1c36311510fa646d83e191621b2446c433f8952232a180c555074e1a3c20142e386ee1a3c1d3855502fa33745ed87ff001a002c5a6882b170202fc05982e3163d01b666e84170ffe055c131806d08410a8636f804a82a31b14025401382a2085400941e9893a07a425741bb95220612072c39b01ca06ea125c371043d089614182248137105c20e80c10cc2103c61d833f0136098c2ee876283d30a843c941d38496074a0e3c0f7185105f61bd80a102f906ee1b8839b02de1a3c36a87dd121e30a41f388eb078a33bc03c81bb06aa0c0447341858aaa0e9c5ed8cdd0ffe05c4347837303d223ac05f81c682fb33743ff800b02fa0612174c68305d103a614d80e8856314c4346837705610f660638023082e0b4c27b84ff02ae0fac189434d81420dec5ec83d9030a105c27d813719321962158c647162a196419585e118020d320a3ccaf0562051a1dcc37301e90eb61cc80a10af62ee427b8bdb0fb6066a1c1c2990732083c16c410983322c040844187873e2fec0cb84f7030d0d2e240804485fb194405742d9818e0b641694187882e10740ab82630f4a0424014818685df2514657890e804f009c46140f98dbe03e20f5c39705320bba013c2fd0d8a07ac013808f068f236c36588b0804f0bf401381eb0aa6008c1d18347088211d217ec1eb0696009c1c182fd104206bc2248853128a23621c1c05910e90e0640881b310d90d8e40c844911650d2e0f585530046009a0f5c863035607ac45886c5004e0e5c0e7834707ce036425043478d8a09f415641eb835622c40d48821004e0e5c0f58299022107ae0d588b103522084013839705320064074832f03d621d446c82650a7a1e8218dc8d9182a22c206cc37f0a6230a44a2890f09060362177c44d0fc107ae14c820f03d5010e1b8830b0272098a013c0270606010a108c5eb08c907261c481c88087010c46141c9839a1a8a053c0bd0781010e443802705de029c2208043055a02d416788da814f236c01382ef06e2029c362821108f614c4046886304ee228c2bd889502da02f443a828b0c1e1e2c0e440a7814e218a177c8db004e0b6c021839906360dcc17786c50ab2012c26e83b710a611d444a814511960a6c07b80ff0262021c57c42ef85de009a1a1c1af10410c6e15682db11b60bbe02182e5816a0b3a16dc3df10a50b2e0de836885431e0c49e41eb86e202840f5875517710a2e1c8868b0c59096e1b7829b098505d61b5817484a321d43e988d884970d1c5f9423991c2183c47842358d120eb20e4c48109a5062624484b482a30b6c177413d8da20d8a091c39f07d1040e1b68188812f1a2c11a407d82de0d0a013c02709c2) (q (ReplayFast.packedGroup 6 0x7540088012831f0b7c46d85390ab605563d587fd03a5053e15a815106da053c19787ec829f01340aa40f589120bf2026c0f50356063c0f281f3029e21b4454804d1165076e10881da83e706ac0d288e503cb06a415a836d065e05443f6882081eb03d45a381e481eb06ac0c780f503ca053c0a088b5004e22ac04a88ad03e2226a0f2c0f503c907c60a6818283cb06ac57b40c39182234c3e98872812b191c1a9837905560cac170859b06560aac323837916b101fe10a80c30866025403f41e197d201ba0bdc4d102f60784268415b8a26143c4254053865e09a2009c36d074605c4155815b00a60b84582801283bb009c46841d385ee228a023cc19008d073e0e781f71565073e5e182051591072624280e0835b031c1d18171052e083c1ba8241014a0abc122419f874610dc4988b7b0302067a0a8c1510076218c0d28853035a023413b8103055a073c0e987f90a6e07740e441d38206023415687ab0f5a1ff43f881d305ee094412d88a283a7040c46d41cf8ff2230a0e4c2650ab506ee0c18816835b218c0d0c1ab116106763078982816302c44584193829a228a0a8c8d1031605440c980270ff200620c9c1a91041062e01d886282ab155c656882882a300ec0a8895b0356240a0a8c027007605440d58151029e06c446f4151804e23f457b814f877620b209bc0a5048d00ee01d888681d31b540dd406d95d20ed2027c36f0aaa23b463886d904e215541d3868f02e22b74109840a80772254027803b020622c2027c03b009e04dc458815110a622c446d808d033a1fe41cc832f01d204bc40087f100d904de027803b026e1b14025803b009e0d1c09bc8b1054204dc42388b51032126440c8bf9127221b209bc36d11b6214c08e88210a76234409b81dd0326011209bc141163a2fe409b82df127221c417e886a823b0474013413787320ca41498932823b14bc5bc843f0315013e0278151068d013e01d804f054222c2027c03b068622c402788da80db21d40ed88c2809f236409788050e8a20043f8860f07220db41cc832f07660a6c289817706d61a6c317806d06da21d40e486a31146072c15580530972013a036c12f100e1e7429c855b090a139c45d403b912a221c0ba803b0342009c036810681631b3446c406d80da0b8a04bc48f018a108413383c8807705d401d80970e8e041a04bc3a9068e236c0d8864700ce009c42982b106a630a42f3808110ea246c46888a315de1cd2033c91110a500ee1d484bb11b606c40a781750752155c0ce86e502aa009c429834d088e02845ec857b026e109427b842117ee059c5d481090076017c085828106be144429d868b070a155c069849507da04bc307880110122fac5758bb5161e2ccc54387f10ed611c403382570dce1d6c05883af012e1be408e8625055105565fc8852829f05d426281b1029e21e446e885707760134463414f836214ec0ce8511029e21041dd834b10dd053e288853b06b60a1410581a1004e06b40a0812f0c1e2004401880710120f043f886f10f3a1dac3e98c7b118222fc18f849d0ab611a40a784c702960bc43268155113d06b60d882c5109506861dd8106833b14ec42a83770282189c4b6834b1189064e24588c28307194417b85e5099505d60d98820817f06cc40a40b382e21a3c1d380b3160e1ffc05f8cdc82cb0e3c2af4075854e0e2403a416186e20cea0aec73f044d056625f8b40827b33bc2b98c248127101c049412983be314c1e582ec81ab03545588b9503e62d7207fc0ff0ffd02fe05f816081ab03540f381ff157d03565d781e515c50026004800701a9049607b87fe824315cc60d8b4481b30d8410580d8822b082413a40f5865e0dcc31c864703a503be1cf845081bb124c402401f803e115a018c37f0a62202c01840d98c1e0c5a068c2c9019f082c14287510e9a1cec3b4822907b603ca066c35f06420d1459440bd985e0ccc056c3870f6d018e193806281070e84294401b874a1b4400d405b99de315a00dc1f509ee245435f86130279001646a801b00b6137c46184e5000a234437188211196236428a849d0d1202b446d8541017a094c0258853112a05d40b580830c6604c419a87110e2a1c6c3ae87910ff612c421c869e817b150424e88210dc602ac431837102da0e4c23d88a3029a02dc05e8234815b001446c88cb10421b8c1cd854d054601ec476810310a602ac44a814501062c5c5db863306ce04c40058875015a0dbc57d866d076902f63928192800b0b5c00280ab83422082002c6e1000a036411f82c080b7235426f801b11aa02ac02d81150dc6096c0e788d110c6221c05cc2e71145016e055801b11aa1b8c05c825305ae012c27288c300b6236205cc4e91176230c27480b90c0a022c468887510c623641ee851b0bd610bc23f831517ca221c14c8278817313a41b9852307ce23a407a87c5002e058c0ec8749011611fc574844a8157006c46a80ab0252236a055c01b11aa230c46d86a711b2139403d810300b721d442988cb06ce225202ac20b050a24da017cbd10fa5006e46188b111aa006c0558055104206b442981f106f61004443802f0602236c1f480b880ab235400d80ab041a0bd44438853070a05ac28e835d085e016c46d80d30d16183c2a280bd114603341f488d9025e200440288090e261fc43ad86f30ed60c6c22985e7019e) (ReplayFast.packedGroup 6 0x3f40c581a51089006605a840710e222ac4418055119d005e45981ab10c9004e00b801f00261104026401381fa225400f801707360094009801906e200bc44088c50d120d9436c847b166e1f8444f886f0502082c057402f803e004c012801700320e6c36c8b370fc20a0402888d8802f009c468801f009a0dc400b82990206130c197831f0026011c46d401781fa2254461804d0086236c012801302da1a2c1c988d906ca014c01788a310ea005c128402f90ce00bc43e4053804a236400f837109860a04028c88701e621d2021c04d004a007c009825b167e02845dc812b0086237413f88ce804b007c01280e5009b00640094047912a07e44514025803e004c01281dd1616236c021c8a303e2232a012c3b9003f0684009c0d70026011c1d48299031601340bb81b50e521dc4431812d11860a6c14c800f00a2221c00f829b001e01440998161094e0c2c0218081020a03dc08080e300822dbc1de802500c20724340817e80a3071c5b78b0b05dd0136009804710c60a6c013804d030a049407f88c30266181446c8875010e2c22026c29900a1011e023804d01ce218a026c013008e0a5c00787b3004e155c431802305a6013429a82ef112a04cc041813301b62362026c29701360b4c198800b0266052c0e0889502a232e40de8b750082041423b40478f66062c023805310c61ffc66e84090a7204cc05a814b01061024013804d00f2009c223812b11a2012613f88ca808f062c3d9801300a6218c01380470092015c46088bf118a14dc09982f280af221c00fc0570a7204cc06d801e809322c41ac805701fa0a046148945038e024407785390266221c2ad87ab0f6a1ff43b5812f093e31ea023c0fd0502009c2238747014215ec0958047009213dc04a80b504de2fec657805f873e002a029c7b300262cfc14e404d804e14e402b805f11a5012645688d3119211ac0314047917e2314454806b00c5007e1a588dc80270134023801310c604b41cc81110266009c29c837100ae130c1d680c28027218c023804d002600ec02988948027004c073842702c9004e01383990aae01440b487ff19ba02d406080c50296004c03c839902e20dbc26682ff0765004e29985550d1e05c421a8013066e064400f84a4808f218c026804701ce008c06382d309ee052c3d981870af6003c08c80271122224c44c81831115011e026802703161ecc02387ff19ba102405a80c50296012403cc8d1026614e402b808301b6017a024c409088e05f408f804900f1020e45f82f311890126131844706f612b402484a280f31554041405f80be2332023c18b004e234403c88c30212011c46d818705ca221a084c027088e02842bd812b09ee025405a81870211036e17987a110e1025604a827f119e0b3c441409591120b3c46e407981fa3034614890f128a1d1c040812b00f2025445881330a72015c06d855b0bce1eb41a9874d0c5e080203cc37f0d1a0e7c0b980790fba0d4c33d8669028d036e29c805701b5025644088a9113e0254437404d809a050443181eb1616039c0b2c15b1186236446d808703b621d20adc25b07050506026886301ce0b4c0a587b30282026c44a8119804e033646888b111b602b4451404d90c6062c026839902320332071c8d9072a21d2066c04d00a233742aa80fd004e2fc436c82710be6002c54880730cea07040bd4051910e236c0ad853902660112026c027009a1a3c3ff8555074e030406287b30a56026c20783370432038a026c7b3167e026c0288047819a22c446d804d008e2202028cb3f1162026c0138c29121e02040958051110a21cc04a88a080a32cfc458809b11b6221c026c051009a228a0aac8ad0362213a0a8c87910e621b4056886a829f210c0d8887e808f009c43f888910ce10f402387d2819b009c44288ad10e6234c0a7846b1142082c2f582850199033e28b80ce829f009c460411d86e20472099c2650009015e02b800482070dc43f640fd856a054201fc295007d03e607e8b9281eb09ec17940f384160b2a078c93d12020592067c633013a321c25940af854e0c8c12e4089864e0222056c2a706420be2026c35900990256105828506b20c8406780f305921da43178737171a0d4a02fc481085e156c3d587890f2a11e409984ca809b0c840564017854e03c2008c2a706460be2007c0110a261434287800f1096050445f400f8022144c288850b001e050400b80f910a9005e00781410022144c0838846801f00442868511002e0eec007808d1199005e2868513109900460088017105a250c0078381031214e4026840906c606cc40d87a1104501360088017001e009c46883811286050402681b300be02541b1404d8022005c007802711a214e40c483811286050440e881b104a1e8405788230ca2025440b400f9286050415a8151105a01f4304819f1262155400780cb1266234420f814b009a017e40c88b5113603d4455404d836620740dd8824802f013443182b502a2004400b83d90f65005e00888b1056a05441698103004e003401184f704ca14e407381070626017c00b80c38ab6009c3d687f10186055446d4017856a054401184f701ce041c1bb80c70c8e2c5400b8c4307aa2ba45aa410380220eec3d94013886a2e12008c2b502a2014c08182b502a2053c1b68475023a23440c7832f02e20e5c1b682ab1526)))) (q (q (ReplayFast.packedGroup 6 0x14442d40178022005400781ab0076005c00d80110026005400f80230032024c468401980360044009852f17f2028c015853b002a003c44188c910e2154c00c40238056004400783a90036027431987ef0fea1ff43a7812f005d007e01a800e802f006c00880130a5e2fe40518025005614ec00a800f0752005c46988770406154c444801984e602d402a40158036004400781ab0032218a008c175001f003c008801b0046006401b400f910e008c008800f0036006400a88d102be00ac0bb801f02d604bc40088a3051621d200ac011002a008c548829b07320dbc34183b280470f7c00740158f62003a008c343001f214c02980451162006c00a8bf9001e225400a83710f3e00c401382df023a234400d80290056232c0238139083e052c00888a2802b009c011801b002a015c0078869102a226401f888e80af117444a4015804e00c42ab849705be047446883710c820e5c0b782b50052005419d804100ae14ac185840d083a2ce45988a9d0a022dbc1aa800d05fe0c342644057804622fc40e88cf10e200fe04281da802b0dc40b78023052a130c01f80cb002a232a022c053116200c408e80270056221c16f88d10a6e144400d804480a7236442988b100a6035c1198caa80a7214c0298057004e20ea02bc95d00a700940298233004a09da029c025106d01461018892809f03240c0404786e2026201dc863006f080c468402b91b6008e011868f003600ac007805102e215541d3803b19ba1db40738b8b059a01640b3402b804600dc01580e7007500ae011802b0356216a01bc023017e00ae011802b1119008e011802b0f6500a629b801b05e5008e15a801b008e013c00980a300d200943138bf902560cf402885550826008c66e80190ffe2f6c15f811f005200dc18788d911a20f0c0af813d012e077c136847d0d06037c21d80f500ca22da028c035008d013e0ba8047805622c2021c821052221d2012c01b004900be00d80190026053c442806902be04ac164887c80571b6400d802f00261fe4028802a805f00ac1d8802f0036003c44a402f80560ec400d82770ffe33742aa82b500561b641818b9104e21a84039800b0cea2fbc0e081ce805700bc021802b005e010c01d82b5009d010e16d8031804e09da017c02f025a00bc00d8853035e208400c830311a1009e00d8026805f1b641cd801b05b60dc41db829f004f1fe4009401b8d8a009c00d80530976010c5fa804680371b14018801b0096218a00dc1a9003600c4017808d156d00be01886c5005e015c025813e80af006c01781a908cd00c644a802780a60d1c018804300ae009c43a81ed195500c615a804300ae086c0188b0b00361b140de8559185230340208455158d015e156805380ae06a40d98053005e016c20488fc80b7015c0d781b3005e239202bc05300361b1402b81ab036220a40a4882680af00bc00d883680a702c4017c02f025a010e2398026805f32ac013c821003700bc362804306e6006c013852d0d4a1fe433f86c5076a0e6416d4043855a00bc181801b80362342017c34700861b142ab808f04fa0cf401780268087006c23680b10086006c4ad404383560554204885e805f189c3de401b8d8a00bc021801b00a30a641cb82db043e01cc1a0832d05b1011e4a3893a805f006c00f804300a20dcc362847b0036011c429816b00861b14451888711b60b6c548802e80a30ab4023c01b0086011c5f882da808f011c00d801e808f011c00d82da808f010c07e801b09821b1454880e901660d5c44388a310a605ac43a88d9050606f4105868907120a9c19188af0d2e0b1a021c7b300371b1400d80430a621f742f380470e8e30ac5bc808102560ee445180fd112a21d41168886808f0d1c021891100860c1c00d80fd0d8a1d1c1e2890f02561b143ee8c290102179c48e862f0292016c02888a3035623dc47988f90642011a028c95711fa2564028819301e101460f48928808f0d64614890f010204ac068404380861fe40584043855a02c41b8801b01fa1b141cd82310fc22cdc1da8281063e23643448043112a218c295836502da2de409586c510ea221c23d820b037a01d4451404392da03f444a88c306ca21d444388cb041617ac0de863302b9006e021804712221b143ee891d0b2e0dfc1d2868f02de2d1c168801b0c7e046c3cd8a9518ae239c48740478d8a092c05840438d8a092c1a34019803200ec44a8013035a003a00cc01300860064023841300d201360958048808f0064073810700320e9c2aa868f0086130400988b110a60d3c465852717e20cdc21886d915b900660218047002601a4095827f0ff2130400c804d05a500660218047002601a4095827f0c4e0cf45fc87f90a6e130400c8197009b052c465809b0199011e083804306ca1a5434485370026214c0b5834f008e0b4c0a580c7074622c446d88cb0532013445182a7071a0bdc32882fb1002072c08a86e6809b056c14c802309fe13dc169807f082e130c0ab85dd0682099c1e68221184e1182023c043020e214c069816b06ca144434482b5002622c446d88870c1e0e4409788010fe20acc34d85e7008e21d406c8c1111460aec15e82b9065a05645b9404786de0a6c12d80a50492228c10483168087004c021891111b1010e3d9839911b2004c29686df06e601b2017c0d910e900964888012803f) (q (ReplayFast.packedGroup 5 0x89439e86f50042007446d402184720cd4465401b81a61b8c45181d9077e074406a81bd039a1a5c0ce8b5a802f005c00d87850041002629084910ea6117c2cc8008808f00441dc803708061a9c0228001050221d444a88a311b60d84105868b015e218a010c3e30041011614c8886808712dc3ec82430ea500fe1fd88ba80770fe445d403987ee22ea00fc01f0021003e000800e806f1f14008402389d2004200ac039006e008c00a8863016e137c4688651029a0e2c390871f0de61bc4274831d117500e620c80050146208201bc07b11b5008e01188a2806b010c458403380221014002403187ba22ea010c42b004222ea017c4df002100b62a686db022d00ae26f88d080530834008401d8722037435c40078dc6000e1cb8299076e0d04039800309d2001c00e8029092219dc27282a302420f42014c39705320edc1a0807309d2000c33b84e50546043c019812107ad007601681e0800f0a640398397076e0d040018007024219dc16e400786a20e5c14c807309d20edc1a0801d0006070c26f868504f222ec00380f904d622540de8874800f022c0104003865a0a6403986e3002100060088005014a14842488003000e000411d822f046e08f4382845f09e600e412c8507005200bc08580c508420a3c0ca813b01d900a600284910006001c11d80290e09001e17a829b000e029a009c24f10c5001e00284910a420294009845b004e13fc26f84e90d0222ec003802b164603ec02e802080570c446628020800f001c1f2802101f61f8c02f81988027000c0158012805f03ec3bb81988057001416a86810922137c27284e90d06321445d83d7000e0f94017802b11a100be12a802f16da07fc5e5402f87ee121a015c3dd00562aa41038b7e805707f40fd8ada8053029414b800880270a5c001800509220294004c4e509d2321400483d6800700142488521014a0bd414b85fb047a1c1422f84f30b420f1c1e780270d8a137c0a986830cde00a401580030a3e12f40854003800a17ec382859d01760f3c1e385930b420ef42b980a50aee04a414d8281154603ec3bb800300de0c640a181bf002622cc44683eb019e22aa009c43b0a32004c161889910b6222c05e889280272e9c0f38012805700141e785930b4215cc09181d903361ddc5514029867a04d2010c02901c200840db402981c200a41fe83ef15b500a656b83f717ad009e27c8850804b0eec002402386e2116200fc6e31161006e00b816280331b8c02540178ae615e200ac2530021003e05281df043a04da002c00f0009004e5d78b9503c62f3a008c8d5001f003c0d88853002a006c0088013001e06ac1dd80170316) (ReplayFast.packedGroup 4 0x68c4318029110e00440028491001a043405a812f002e200443a87f10066236420d84e509d2179c007400d9162003442981a310c600a41448886801b22c40028bf9051a21d2005c8db00160044006807b000a153436b8117034d0036002854d0dae045c055400b91b600441d3855517b6066c3ff802f000a14840eb84e90dae054c1fa800b001a0b5417480df042e00f459089088027001400980110dba006c00483730a5a10140e240139162004400286dd0036101415282d51222004a00dc011000a00dc36e84050bee070c00e88b1112a00142028875037a0a3400d401d831a1b7403980050dba17dc01b8405038622c444a808910e9006e011801d00361d7c00d8b69003a2a9401d8026803b004400e804100420012013cc3d16c900862488070803b006c5b4803f15ce2d8c0dc8b648037004400e8aa50852006c5b2803100550076008801d0082006c5b2842315562d8c0898afd0eb22cd43eb817901d60014248880c803b006c5b280230071006e20883d3154a004426f86850f522d840f78b4e802f151403b4009808a004414c800105021b8c27480470116137c01384e510ea001416a802d0ff2045c02180090a6a0204080809f002e1f6430f83d70ae6164c00d8895065e2b9200dc6e300360cb4343864d1546072c1b0820b037a))) (q (ReplayFast.packedGroup 3 0x6446888cb069e2252003c0011042004400288b1195231dc1c3854f10a62fe42008875006a236449c888700fa0e8c143804f112a066c0a5800711a202b4451815701522d24207804c800f00442a7800500fa22540af84db1146113c465400180220004004800d0a96153c4688863001e228c1738007110d003e2558010801b00041d48011000a007c08b4001802200140008853122201a401288d90256225426f88d109ca0122000c005001a21d40528001001d003645881a310c600a444380110a9e0d740b5800d070e1a2c105812f0c1e005c4008805101202d437387450ed62fec12f8c7b073e0bac451400f9162) (q (ReplayFast.packedGroup 2 0x100463f88208007004426f8011002a000436288d1000e218c05580030012221c00780b8800f2344008801510a6001400086c50a4205c42a78403162e2edc2b188d9016a052c23e848d0eca139400c80311196051444a858f0c6604c42168b4313b2049a000c0110002001c00a801310a602ac26f88d909ca) (ReplayFast.packedGroup 1 0x2c0028001000622c41f0800710c632a40d180671041001e000800307c21b14008800505aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20729 : (runProg 6 (evenMask 217) (s20729,get4 s20729 0) p20729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h39 h56 h76 h80 h103 h108 h120 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4105 u12 12) u56 56) u76 76) u120 120)
  have u81 := (R (R (R (R Z4106 u12 12) u56 56) u76 76) u120 120)
  have u33 := (R (R (R (R Z4107 u12 12) u56 56) u76 76) u120 120)
  have u97 := (R (R (R (R Z4108 u12 12) u56 56) u76 76) u120 120)
  have good : Claims4 f s20729 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z1006 20),Z6370,(R u20 Z1006 20),(R u20 Z1006 20)⟩,Z1837,(R Z2782 u120 120)⟩,⟨⟨Z247,(R (R Z4970 u12 12) u76 76),Z247,Z247⟩,⟨Z1201,Z6688,Z1201,Z1201⟩,(R u39 Z2032 39),(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨Z391,(R (R Z5281 u56 56) u120 120),Z391,Z391⟩,⟨Z1390,Z6951,Z1390,Z1390⟩,(R u109 Z2320 109),Z3375⟩,⟨⟨Z689,(R (R Z5865 u56 56) u120 120),Z689,Z689⟩,⟨Z1553,Z7535,Z1553,Z1553⟩,Z2522,Z3674⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z4747 u12 12) u56 56) u76 76) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1111,Z6456,Z1111,Z1111⟩,Z1860,(R Z2839 u103 103)⟩,⟨⟨Z287,(R (R Z4996 u12 12) u76 76),Z287,Z287⟩,⟨(R Z1251 u120 120),Z6740,(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u109 Z2116 109),Z3205⟩,⟨⟨(R u65 Z440 65),(R (R Z5517 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1414,Z7089,Z1414,Z1414⟩,(R u109 Z2357 109),Z3464⟩,⟨⟨(R u16 Z779 16),Z6020,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1592 93),Z7577,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2558 113),Z3737⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4906 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1138,Z6528,Z1138,Z1138⟩,Z1943,(R u124 Z2976 124)⟩,⟨⟨Z328,(R (R Z5023 u12 12) u76 76),Z328,Z328⟩,⟨Z1323,Z6817,Z1323,Z1323⟩,Z2189,Z3261⟩,⟨⟨Z504,(R (R Z5634 u56 56) u120 120),Z504,Z504⟩,⟨(R u93 Z1486 93),Z7244,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2394 45),Z3536⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6120,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1733 u33 33),Z7663,(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R u113 Z2612 113),Z3794⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4932 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1172,Z6600,Z1172,Z1172⟩,Z1975,(R u124 Z3034 124)⟩,⟨⟨(R u16 Z358 16),(R (R Z5111 u56 56) u120 120),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1355,Z6869,Z1355,Z1355⟩,(R u124 (R u108 Z2276 108) 124),Z3306⟩,⟨⟨(R Z559 u76 76),(R (R Z5757 u56 56) u120 120),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1505 29),Z7501,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u108 Z2478 108),Z3595⟩,⟨⟨(R u20 Z990 20),Z6232,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1811,Z7761,Z1811,Z1811⟩,(R u113 Z2714 113),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1042,Z6404,Z1042,Z1042⟩,Z1848,(R Z2786 u120 120)⟩,⟨⟨Z268,(R (R Z4977 u12 12) u76 76),Z268,Z268⟩,⟨(R u20 Z1206 20),Z6700,(R u20 Z1206 20),(R u20 Z1206 20)⟩,(R u39 Z2039 39),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z400 u80 80),Z5420,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1395,Z7011,Z1395,Z1395⟩,(R u109 Z2328 109),Z3422⟩,⟨⟨(R Z720 u80 80),Z5964,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1564 29),Z7541,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2527 49),Z3680⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4780 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1119,Z6476,Z1119,Z1119⟩,(R u108 Z1864 108),(R u113 Z2927 113)⟩,⟨⟨Z291,(R (R Z5003 u12 12) u76 76),Z291,Z291⟩,⟨(R Z1278 u17 17),Z6797,(R Z1278 u17 17),(R Z1278 u17 17)⟩,Z2146,Z3209⟩,⟨⟨Z455,Z5535,Z455,Z455⟩,⟨Z1440,Z7096,Z1440,Z1440⟩,(R u109 Z2361 109),Z3470⟩,⟨⟨(R u16 Z786 16),Z6036,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1606,Z7597,Z1606,Z1606⟩,(R u49 Z2578 49),Z3756⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4911 u12 12) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1145,Z6548,Z1145,Z1145⟩,Z1948,(R u124 Z2987 124)⟩,⟨⟨Z340,(R (R Z5036 u12 12) u76 76),Z340,Z340⟩,⟨Z1330,Z6828,Z1330,Z1330⟩,(R Z2211 u44 44),Z3268⟩,⟨⟨(R Z511 u76 76),(R (R Z5668 u56 56) u120 120),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1490 93),Z7312,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2398 45),Z3553⟩,⟨⟨(R Z934 u81 81),Z6136,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1751,Z7691,Z1751,Z1751⟩,(R u113 Z2616 113),Z3813⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4953 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1180,Z6620,Z1180,Z1180⟩,(R u39 Z1984 39),(R u124 Z3079 124)⟩,⟨⟨Z363,(R (R Z5153 u56 56) u120 120),Z363,Z363⟩,⟨Z1360,Z6879,Z1360,Z1360⟩,(R u124 (R u108 Z2285 108) 124),Z3318⟩,⟨⟨(R Z563 u76 76),(R (R Z5785 u56 56) u120 120),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1509 29),Z7506,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2492 49),Z3615⟩,⟨⟨(R u20 Z994 20),Z6260,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1815 u97 97),Z7789,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2742,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4736 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),Z6420,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u108 Z1852 108),(R Z2809 u56 56)⟩,⟨⟨Z275,(R (R Z4984 u12 12) u76 76),Z275,Z275⟩,⟨Z1215,Z6713,Z1215,Z1215⟩,Z2071,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z406,(R (R Z5450 u56 56) u120 120),Z406,Z406⟩,⟨Z1403,Z7039,Z1403,Z1403⟩,(R u45 Z2332 45),Z3451⟩,⟨⟨(R u16 Z729 16),Z5984,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1568 29),Z7545,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2549 113),Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4815,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1124,Z6492,Z1124,Z1124⟩,(R u109 Z1905 109),Z2952⟩,⟨⟨Z297,(R (R (R (R Z5008 u12 12) u56 56) u76 76) u120 120),Z297,Z297⟩,⟨(R u93 Z1292 93),Z6803,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2161,Z3232⟩,⟨⟨Z478,(R (R Z5568 u56 56) u120 120),Z478,Z478⟩,⟨(R (R Z1460 u76 76) u84 84),Z7165,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,(R u109 Z2365 109),Z3503⟩,⟨⟨(R u16 Z793 16),Z6064,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1637,Z7622,Z1637,Z1637⟩,(R u49 Z2588 49),Z3762⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4916 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1154,Z6564,Z1154,Z1154⟩,Z1962,Z3018⟩,⟨⟨(R Z350 u103 103),(R (R (R (R Z5043 u12 12) u56 56) u76 76) u120 120),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1344,Z6833,Z1344,Z1344⟩,(R u108 Z2223 108),(R u124 Z3291 124)⟩,⟨⟨(R Z534 u12 12),(R (R Z5703 u56 56) u120 120),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1497 93),Z7490,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u109 Z2420 109),Z3568⟩,⟨⟨(R Z962 u17 17),Z6156,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1759 u97 97),Z7725,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u20 Z2644 20),Z3823⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4959 u12 12) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1190,Z6660,Z1190,Z1190⟩,(R u39 Z1990 39),(R u124 Z3085 124)⟩,⟨⟨Z369,(R (R Z5189 u56 56) u120 120),Z369,Z369⟩,⟨Z1370,Z6893,Z1370,Z1370⟩,(R u45 Z2302 45),Z3333⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5812 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1529 93),Z7516,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3633⟩,⟨⟨(R u20 Z998 20),Z6280,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1821,Z7838,Z1821,Z1821⟩,(R Z2758 u56 56),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4740 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1091 u81 81),Z6440,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1856,(R Z2835 u120 120)⟩,⟨⟨Z282,(R (R Z4990 u12 12) u76 76),Z282,Z282⟩,⟨Z1235,Z6734,Z1235,Z1235⟩,(R (R Z2081 u103 103) u120 120),Z3180⟩,⟨⟨(R u1 Z420 1),(R (R Z5490 u56 56) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1410,Z7084,Z1410,Z1410⟩,(R u45 Z2336 45),Z3456⟩,⟨⟨(R Z772 u80 80),Z6000,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1582 93),Z7559,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2554 113),Z3721⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4872 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1133,Z6512,Z1133,Z1133⟩,Z1930,(R Z2969 u60 60)⟩,⟨⟨(R u39 Z310 39),(R (R Z5015 u12 12) u76 76),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1311,Z6810,Z1311,Z1311⟩,(R u108 Z2176 108),Z3237⟩,⟨⟨Z492,(R (R Z5583 u56 56) u120 120),Z492,Z492⟩,⟨(R u29 Z1477 29),Z7206,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 (R u39 Z2384 39) 45),Z3530⟩,⟨⟨(R u16 (R Z803 u12 12) 16),Z6084,(R u16 (R Z803 u12 12) 16),(R u16 (R Z803 u12 12) 16)⟩,⟨(R Z1657 u80 80),Z7644,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u113 Z2602 113),Z3767⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4923 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1165,Z6584,Z1165,Z1165⟩,Z1971,(R u124 Z3029 124)⟩,⟨⟨Z354,(R (R (R (R Z5052 u12 12) u56 56) u76 76) u120 120),Z354,Z354⟩,⟨Z1349,Z6848,Z1349,Z1349⟩,Z2241,(R u124 Z3297 124)⟩,⟨⟨Z551,(R (R Z5721 u56 56) u120 120),Z551,Z551⟩,⟨(R u29 Z1501 29),Z7496,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u16 Z2455 16),Z3589⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6200,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R Z1763 u97 97),Z7737,(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2681,Z3847⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4965 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1197,Z6676,Z1197,Z1197⟩,(R u39 Z2001 39),(R u124 (R u108 Z3090 108) 124)⟩,⟨⟨Z383,(R (R Z5243 u56 56) u120 120),Z383,Z383⟩,⟨Z1383,Z6909,Z1383,Z1383⟩,(R u109 Z2315 109),Z3351⟩,⟨⟨(R u16 Z682 16),(R (R Z5849 u56 56) u120 120),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1533 93),Z7523,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2511 113),Z3644⟩,⟨⟨(R u20 Z1002 20),Z6360,(R u20 Z1002 20),(R u20 Z1002 20)⟩,Z1828,Z2778,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z1007 20),Z6372,(R u20 Z1007 20),(R u20 Z1007 20)⟩,Z1845,(R Z2783 u120 120)⟩,⟨⟨Z262,(R (R Z4972 u12 12) u76 76),Z262,Z262⟩,⟨(R u20 Z1202 20),Z6692,(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R u39 Z2034 39),(R u124 (R u108 Z3097 108) 124)⟩,⟨⟨Z392,(R (R Z5299 u56 56) u120 120),Z392,Z392⟩,⟨Z1391,Z6954,Z1391,Z1391⟩,(R u109 Z2323 109),Z3376⟩,⟨⟨Z696,(R (R Z5871 u56 56) u120 120),Z696,Z696⟩,⟨(R u29 Z1554 29),Z7537,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2523 49),Z3675⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4749 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,Z6460,Z1114,Z1114⟩,(R u108 Z1861 108),(R u49 Z2895 49)⟩,⟨⟨Z288,(R (R (R (R Z4998 u12 12) u56 56) u76 76) u120 120),Z288,Z288⟩,⟨(R (R Z1252 u84 84) u120 120),Z6793,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,(R u109 Z2122 109),Z3206⟩,⟨⟨(R u65 Z441 65),Z5526,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1415 20),Z7091,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u109 Z2358 109),Z3465⟩,⟨⟨(R u16 Z780 16),Z6024,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1593 93),Z7580,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2575,Z3738⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4907 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1140,Z6532,Z1140,Z1140⟩,Z1945,(R u124 Z2983 124)⟩,⟨⟨Z329,(R (R (R (R Z5025 u12 12) u56 56) u76 76) u120 120),Z329,Z329⟩,⟨Z1327,Z6818,Z1327,Z1327⟩,Z2205,Z3263⟩,⟨⟨(R Z507 u76 76),(R (R Z5639 u56 56) u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1487 93),Z7262,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2395 45),Z3538⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z6124,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1735 u33 33),Z7677,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2613 113),Z3795⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z4933 u12 12) u56 56) u76 76) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1175,Z6608,Z1175,Z1175⟩,Z1976,(R u124 Z3035 124)⟩,⟨⟨Z359,(R (R Z5123 u56 56) u120 120),Z359,Z359⟩,⟨Z1356,Z6871,Z1356,Z1356⟩,(R u108 Z2279 108),(R u124 Z3309 124)⟩,⟨⟨(R Z560 u76 76),(R (R Z5775 u56 56) u120 120),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1506 29),Z7502,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R Z2485 u80 80),Z3596⟩,⟨⟨(R u20 Z991 20),Z6244,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7770,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u113 Z2719 113),Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3888,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),Z6408,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u108 Z1849 108),Z2787⟩,⟨⟨Z269,(R (R Z4979 u12 12) u76 76),Z269,Z269⟩,⟨(R u20 Z1207 20),Z6704,(R u20 Z1207 20),(R u20 Z1207 20)⟩,Z2045,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z401 u80 80),(R (R Z5427 u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1396,Z7027,Z1396,Z1396⟩,Z2329,Z3424⟩,⟨⟨(R Z721 u80 80),Z5968,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1565 29),Z7542,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2528 49),Z3682⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4799,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1120,Z6480,Z1120,Z1120⟩,Z1867,(R u113 Z2933 113)⟩,⟨⟨Z293,(R (R Z5005 u12 12) u76 76),Z293,Z293⟩,⟨(R u93 Z1281 93),Z6798,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2156,Z3211⟩,⟨⟨Z459,(R (R Z5547 u56 56) u120 120),Z459,Z459⟩,⟨(R u124 Z1443 124),Z7110,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u109 Z2362 109),Z3472⟩,⟨⟨(R u16 Z787 16),Z6052,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u16 Z1625 16),Z7606,(R u16 Z1625 16),(R u16 Z1625 16)⟩,(R u49 Z2579 49),Z3758⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4912 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1146,Z6552,Z1146,Z1146⟩,Z1950,(R u124 Z2988 124)⟩,⟨⟨Z343,(R (R (R (R Z5038 u12 12) u56 56) u76 76) u120 120),Z343,Z343⟩,⟨Z1335,Z6829,Z1335,Z1335⟩,(R Z2212 u44 44),Z3274⟩,⟨⟨Z512,(R (R Z5676 u56 56) u120 120),Z512,Z512⟩,⟨(R u93 Z1492 93),Z7365,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2409 109),Z3563⟩,⟨⟨Z936,Z6140,Z936,Z936⟩,⟨Z1755,Z7699,Z1755,Z1755⟩,(R u113 Z2617 113),Z3814⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4954 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1181,Z6624,Z1181,Z1181⟩,(R u39 Z1986 39),(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨(R u16 Z364 16),(R (R Z5161 u56 56) u120 120),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1362,Z6880,Z1362,Z1362⟩,(R u108 (R Z2290 u76 76) 108),Z3319⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5798 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1510 29),Z7511,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2495 49),Z3619⟩,⟨⟨(R u20 Z995 20),Z6264,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7793,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2754,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4737 u12 12) u76 76),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u93 Z1077 93),Z6428,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u108 Z1853 108),Z2828⟩,⟨⟨Z276,(R (R Z4985 u12 12) u76 76),Z276,Z276⟩,⟨(R u20 Z1218 20),Z6719,(R u20 Z1218 20),(R u20 Z1218 20)⟩,Z2074,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u1 Z408 1),Z5464,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1407,Z7054,Z1407,Z1407⟩,(R u45 Z2333 45),Z3452⟩,⟨⟨Z750,Z5988,Z750,Z750⟩,⟨(R u29 Z1569 29),Z7552,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2551 113),Z3712⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4816,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1125,Z6496,Z1125,Z1125⟩,(R u109 Z1906 109),Z2965⟩,⟨⟨Z299,(R (R Z5010 u12 12) u76 76),Z299,Z299⟩,⟨(R Z1304 u81 81),Z6805,(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R Z2162 u44 44),Z3233⟩,⟨⟨(R Z482 u12 12),(R (R Z5573 u56 56) u120 120),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u29 Z1469 29),Z7169,(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2381,Z3506⟩,⟨⟨(R u16 Z797 16),Z6068,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R Z1653 u80 80),Z7625,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u49 Z2589 49),Z3763⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z4917 u12 12) u56 56) u76 76) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1155,Z6568,Z1155,Z1155⟩,Z1963,(R Z3021 u60 60)⟩,⟨⟨(R Z351 u103 103),(R (R Z5045 u12 12) u76 76),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1345,Z6839,Z1345,Z1345⟩,(R u108 Z2224 108),Z3293⟩,⟨⟨(R Z536 u12 12),(R (R Z5704 u56 56) u120 120),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1498 93),Z7492,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u109 Z2421 109),Z3570⟩,⟨⟨Z979,Z6160,Z979,Z979⟩,⟨(R Z1760 u97 97),Z7728,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R (R Z2649 u56 56) u60 60),Z3830⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4960 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1193,Z6664,Z1193,Z1193⟩,(R u39 Z1996 39),(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨Z372,(R (R Z5218 u56 56) u120 120),Z372,Z372⟩,⟨Z1380,Z6895,Z1380,Z1380⟩,(R u45 Z2306 45),Z3335⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5813 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1530 93),Z7518,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2506 113),Z3635⟩,⟨⟨(R u20 Z999 20),Z6284,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1822,Z7844,Z1822,Z1822⟩,(R Z2760 u56 56),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4742 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,Z6444,Z1095,Z1095⟩,Z1857,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z284,(R (R Z4991 u12 12) u76 76),Z284,Z284⟩,⟨Z1241,Z6735,Z1241,Z1241⟩,(R Z2082 u120 120),Z3181⟩,⟨⟨(R u1 Z421 1),(R (R Z5495 u56 56) u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1411,Z7085,Z1411,Z1411⟩,(R u45 Z2337 45),Z3458⟩,⟨⟨(R Z773 u80 80),Z6008,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1583 93),Z7567,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2555 113),Z3722⟩⟩,⟨⟨⟨Z88,(R (R Z4899 u56 56) u120 120),Z88,Z88⟩,⟨Z1134,Z6516,Z1134,Z1134⟩,Z1936,(R Z2970 u60 60)⟩,⟨⟨(R u39 Z315 39),(R (R (R (R Z5017 u12 12) u56 56) u76 76) u120 120),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1316,Z6812,Z1316,Z1316⟩,(R u108 Z2177 108),Z3258⟩,⟨⟨Z495,(R (R Z5604 u56 56) u120 120),Z495,Z495⟩,⟨(R u29 Z1483 29),Z7207,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u45 Z2385 45),Z3531⟩,⟨⟨Z883,Z6088,Z883,Z883⟩,⟨(R Z1658 u80 80),Z7652,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u113 Z2603 113),Z3771⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4924 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,Z6588,Z1167,Z1167⟩,Z1972,(R u124 Z3030 124)⟩,⟨⟨(R u16 Z355 16),(R (R (R (R Z5053 u12 12) u56 56) u76 76) u120 120),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1350,Z6850,Z1350,Z1350⟩,(R u108 Z2269 108),Z3300⟩,⟨⟨Z555,(R (R Z5739 u56 56) u120 120),Z555,Z555⟩,⟨(R u29 Z1502 29),Z7497,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R Z2456 u44 44),Z3591⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6204,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1765,Z7739,Z1765,Z1765⟩,(R u49 Z2682 49),Z3848⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4966 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1198,Z6680,Z1198,Z1198⟩,(R u39 Z2002 39),(R u124 Z3091 124)⟩,⟨⟨Z385,(R (R Z5254 u56 56) u120 120),Z385,Z385⟩,⟨Z1386,Z6914,Z1386,Z1386⟩,(R u109 Z2316 109),Z3352⟩,⟨⟨(R u16 Z685 16),(R (R Z5858 u56 56) u120 120),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u93 Z1534 93),Z7525,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2512 113),Z3647⟩,⟨⟨(R u20 Z1003 20),Z6365,(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z1830,Z2779,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3884,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u20 Z1008 20),Z6380,(R u20 Z1008 20),(R u20 Z1008 20)⟩,(R u108 Z1846 108),(R Z2784 u120 120)⟩,⟨⟨Z263,(R (R Z4973 u12 12) u76 76),Z263,Z263⟩,⟨Z1203,Z6696,Z1203,Z1203⟩,(R u39 Z2035 39),(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨Z395,(R (R Z5308 u56 56) u120 120),Z395,Z395⟩,⟨Z1393,Z6974,Z1393,Z1393⟩,(R u109 Z2325 109),Z3382⟩,⟨⟨(R Z718 u80 80),Z5956,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1555 29),Z7538,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2524 49),Z3677⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4750 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1116,Z6464,Z1116,Z1116⟩,(R u108 Z1862 108),(R u49 Z2902 49)⟩,⟨⟨Z289,(R (R Z5000 u12 12) u76 76),Z289,Z289⟩,⟨(R (R Z1253 u84 84) u120 120),Z6794,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,(R Z2133 u97 97),Z3207⟩,⟨⟨(R u65 Z446 65),(R (R Z5528 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1418 20),Z7092,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u109 Z2359 109),Z3467⟩,⟨⟨(R u16 Z781 16),Z6028,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1594 93),Z7582,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2576 49),Z3739⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4908 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1142,Z6536,Z1142,Z1142⟩,Z1946,(R u124 Z2984 124)⟩,⟨⟨Z331,(R (R Z5027 u12 12) u76 76),Z331,Z331⟩,⟨Z1328,Z6821,Z1328,Z1328⟩,Z2209,Z3264⟩,⟨⟨(R Z508 u76 76),(R (R Z5648 u56 56) u120 120),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1488 93),Z7285,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u45 (R u39 Z2396 39) 45),Z3540⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6128,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1736 u33 33),Z7680,(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2614 113),Z3799⟩⟩,⟨⟨⟨Z141,(R (R Z4935 u12 12) u76 76),Z141,Z141⟩,⟨Z1177,Z6612,Z1177,Z1177⟩,(R u39 Z1981 39),Z3038⟩,⟨⟨Z360,(R (R Z5144 u56 56) u120 120),Z360,Z360⟩,⟨Z1357,Z6873,Z1357,Z1357⟩,(R u124 (R u108 Z2280 108) 124),(R Z3314 u120 120)⟩,⟨⟨(R Z561 u76 76),(R (R Z5779 u56 56) u120 120),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1507 29),Z7503,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2490 49),Z3613⟩,⟨⟨(R u20 Z992 20),Z6248,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R Z1813 u97 97) u103 103),Z7771,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u113 Z2720 113),Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4733 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1050 29),Z6412,(R u29 Z1050 29),(R u29 Z1050 29)⟩,Z1850,(R u39 Z2801 39)⟩,⟨⟨Z270,(R (R Z4980 u12 12) u76 76),Z270,Z270⟩,⟨(R u20 Z1212 20),Z6708,(R u20 Z1212 20),(R u20 Z1212 20)⟩,Z2067,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z403 u80 80),Z5434,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1400,Z7029,Z1400,Z1400⟩,(R u45 Z2330 45),Z3427⟩,⟨⟨Z722,Z5976,Z722,Z722⟩,⟨(R u29 Z1566 29),Z7543,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2530 49),Z3684⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4802,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1121,Z6484,Z1121,Z1121⟩,Z1871,(R u113 Z2934 113)⟩,⟨⟨Z295,(R (R Z5006 u12 12) u76 76),Z295,Z295⟩,⟨(R u93 Z1286 93),Z6800,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2157 u44 44),Z3216⟩,⟨⟨Z465,(R (R Z5555 u56 56) u120 120),Z465,Z465⟩,⟨(R u124 Z1446 124),Z7114,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u109 Z2363 109),Z3498⟩,⟨⟨(R u16 Z791 16),Z6056,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u16 Z1626 16),Z7618,(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u49 Z2586 49),Z3759⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4914 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1147,Z6556,Z1147,Z1147⟩,Z1954,Z2999⟩,⟨⟨Z347,(R (R Z5040 u12 12) u76 76),Z347,Z347⟩,⟨Z1336,Z6830,Z1336,Z1336⟩,Z2215,Z3280⟩,⟨⟨Z531,(R (R Z5689 u56 56) u120 120),Z531,Z531⟩,⟨(R u93 Z1493 93),Z7390,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2411 109),Z3564⟩,⟨⟨(R u20 Z941 20),Z6148,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1756,Z7706,Z1756,Z1756⟩,Z2626,Z3816⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4955 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1182,Z6628,Z1182,Z1182⟩,(R u39 Z1987 39),(R u124 Z3082 124)⟩,⟨⟨Z365,(R (R Z5174 u56 56) u120 120),Z365,Z365⟩,⟨Z1368,Z6887,Z1368,Z1368⟩,(R u45 Z2299 45),Z3320⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5800,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),Z7513,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2496 49),Z3620⟩,⟨⟨(R u20 Z996 20),Z6272,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1818,Z7810,Z1818,Z1818⟩,(R Z2755 u56 56),Z3868⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4738 u12 12) u76 76),Z35,Z35⟩,⟨(R u93 Z1082 93),Z6432,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1854,Z2831⟩,⟨⟨Z277,(R (R (R (R Z4987 u12 12) u56 56) u76 76) u120 120),Z277,Z277⟩,⟨Z1229,Z6723,Z1229,Z1229⟩,(R (R Z2077 u103 103) u120 120),Z3158⟩,⟨⟨(R u1 Z414 1),(R (R Z5469 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1408,Z7082,Z1408,Z1408⟩,(R u45 Z2334 45),Z3454⟩,⟨⟨Z767,Z5992,Z767,Z767⟩,⟨(R u93 Z1580 93),Z7554,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2552 113),Z3716⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4822 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1131,Z6500,Z1131,Z1131⟩,(R (R Z1920 u97 97) u103 103),(R Z2967 u60 60)⟩,⟨⟨Z300,(R (R Z5011 u12 12) u76 76),Z300,Z300⟩,⟨Z1307,Z6806,Z1307,Z1307⟩,(R u108 Z2166 108),Z3234⟩,⟨⟨(R Z485 u12 12),Z5576,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u29 Z1474 29),Z7203,(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2382,Z3527⟩,⟨⟨(R u16 (R Z798 u12 12) 16),Z6072,(R u16 (R Z798 u12 12) 16),(R u16 (R Z798 u12 12) 16)⟩,⟨(R Z1655 u80 80),Z7629,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2590 49),Z3764⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4919 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1158,Z6572,Z1158,Z1158⟩,Z1966,(R Z3023 u60 60)⟩,⟨⟨(R Z352 u103 103),(R (R (R (R Z5047 u12 12) u56 56) u76 76) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1347,Z6840,Z1347,Z1347⟩,Z2230,Z3294⟩,⟨⟨(R Z537 u12 12),(R (R Z5713 u56 56) u120 120),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1499 93),Z7493,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u109 Z2424 109),Z3572⟩,⟨⟨Z980,Z6164,Z980,Z980⟩,⟨(R Z1761 u97 97),Z7733,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u124 Z2662 124),Z3842⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R (R Z4962 u12 12) u56 56) u76 76) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1195,Z6668,Z1195,Z1195⟩,(R u39 Z1998 39),(R u124 Z3087 124)⟩,⟨⟨Z380,Z5225,Z380,Z380⟩,⟨Z1381,Z6896,Z1381,Z1381⟩,(R u45 Z2312 45),Z3337⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5816,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z7521,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2507 113),Z3639⟩,⟨⟨(R u20 Z1000 20),Z6292,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1824,Z7846,Z1824,Z1824⟩,Z2769,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4744 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1107,Z6448,Z1107,Z1107⟩,(R u108 Z1858 108),(R (R Z2837 u103 103) u120 120)⟩,⟨⟨Z285,(R (R Z4992 u12 12) u76 76),Z285,Z285⟩,⟨(R (R Z1249 u84 84) u120 120),Z6736,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,(R u45 Z2084 45),Z3182⟩,⟨⟨(R u1 Z426 1),(R (R Z5504 u56 56) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1412,Z7086,Z1412,Z1412⟩,(R u45 Z2338 45),Z3460⟩,⟨⟨(R Z774 u80 80),Z6012,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1590 93),Z7570,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2556 113),Z3733⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4900 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1135,Z6520,Z1135,Z1135⟩,Z1937,(R Z2972 u60 60)⟩,⟨⟨(R u39 Z320 39),(R (R Z5019 u12 12) u76 76),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1317,Z6813,Z1317,Z1317⟩,(R u108 Z2178 108),Z3259⟩,⟨⟨Z502,(R (R Z5613 u56 56) u120 120),Z502,Z502⟩,⟨(R u93 Z1484 93),Z7216,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2386 45),Z3533⟩,⟨⟨(R u20 Z894 20),Z6100,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1712,Z7661,Z1712,Z1712⟩,(R u113 Z2604 113),Z3774⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4926 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1169,Z6592,Z1169,Z1169⟩,Z1973,(R u124 Z3031 124)⟩,⟨⟨Z356,(R (R Z5056 u12 12) u76 76),Z356,Z356⟩,⟨Z1353,Z6857,Z1353,Z1353⟩,(R u124 (R u108 Z2271 108) 124),(R u124 Z3302 124)⟩,⟨⟨Z556,(R (R Z5748 u56 56) u120 120),Z556,Z556⟩,⟨(R u29 Z1503 29),Z7498,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u108 Z2466 108),Z3593⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6212,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u39 Z1770 39),Z7742,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2708 113),Z3850⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4967 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1199,Z6682,Z1199,Z1199⟩,Z2030,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨Z386,(R (R Z5264 u56 56) u120 120),Z386,Z386⟩,⟨Z1388,Z6947,Z1388,Z1388⟩,(R u109 Z2318 109),Z3372⟩,⟨⟨(R u16 Z686 16),(R (R Z5859 u56 56) u120 120),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u93 Z1535 93),Z7531,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2515 113),Z3649⟩,⟨⟨(R u20 Z1004 20),Z6367,(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z1831,Z2780,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1009 20),Z6400,(R u20 Z1009 20),(R u20 Z1009 20)⟩,Z1847,Z2785⟩,⟨⟨Z267,(R (R (R (R Z4975 u12 12) u56 56) u76 76) u120 120),Z267,Z267⟩,⟨Z1204,Z6697,Z1204,Z1204⟩,(R u39 Z2037 39),(R u124 Z3100 124)⟩,⟨⟨Z398,(R (R Z5309 u56 56) u120 120),Z398,Z398⟩,⟨Z1394,Z6987,Z1394,Z1394⟩,(R u109 Z2326 109),Z3417⟩,⟨⟨(R Z719 u80 80),Z5960,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1557 29),Z7540,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2525 49),Z3679⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4764 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1117,Z6472,Z1117,Z1117⟩,Z1863,(R u113 Z2921 113)⟩,⟨⟨Z290,(R (R Z5001 u12 12) u76 76),Z290,Z290⟩,⟨(R u29 Z1255 29),Z6795,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2136,Z3208⟩,⟨⟨(R u65 Z447 65),Z5531,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1424 20),Z7093,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u109 Z2360 109),Z3469⟩,⟨⟨(R u16 Z785 16),Z6032,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1595 93),Z7585,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2577 49),Z3741⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4910 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1144,Z6540,Z1144,Z1144⟩,Z1947,(R u124 Z2985 124)⟩,⟨⟨Z334,(R (R Z5028 u12 12) u76 76),Z334,Z334⟩,⟨Z1329,Z6823,Z1329,Z1329⟩,(R Z2210 u44 44),Z3267⟩,⟨⟨(R Z509 u76 76),(R (R Z5649 u56 56) u120 120),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1489 93),Z7311,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 (R u39 Z2397 39) 45),Z3543⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6132,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1750,Z7688,Z1750,Z1750⟩,(R u113 Z2615 113),Z3811⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4952 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1179,Z6616,Z1179,Z1179⟩,(R u39 Z1983 39),Z3051⟩,⟨⟨(R u16 Z362 16),Z5148,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1359,Z6876,Z1359,Z1359⟩,(R u124 (R u108 Z2282 108) 124),Z3317⟩,⟨⟨(R Z562 u76 76),(R (R Z5784 u56 56) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1508 29),Z7504,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2491 49),Z3614⟩,⟨⟨(R u20 Z993 20),Z6256,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R (R Z1814 u97 97) u103 103),Z7775,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2734,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4734 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),Z6416,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1851,(R u39 Z2807 39)⟩,⟨⟨Z273,(R (R Z4982 u12 12) u76 76),Z273,Z273⟩,⟨(R u20 Z1213 20),Z6712,(R u20 Z1213 20),(R u20 Z1213 20)⟩,Z2069,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z405 u80 80),(R (R Z5439 u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1402,Z7033,Z1402,Z1402⟩,(R u45 Z2331 45),Z3430⟩,⟨⟨Z724,Z5980,Z724,Z724⟩,⟨(R u29 Z1567 29),Z7544,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2532 49),Z3688⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4809 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1122,Z6488,Z1122,Z1122⟩,(R u45 (R u39 Z1873 39) 45),Z2946⟩,⟨⟨Z296,(R (R Z5007 u12 12) u76 76),Z296,Z296⟩,⟨(R u93 Z1287 93),Z6801,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R Z2159 u44 44),Z3228⟩,⟨⟨Z476,Z5558,Z476,Z476⟩,⟨(R u124 Z1452 124),Z7163,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u109 Z2364 109),Z3500⟩,⟨⟨(R u16 Z792 16),Z6060,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1628,Z7620,Z1628,Z1628⟩,(R u49 Z2587 49),Z3761⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4915 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1148,Z6560,Z1148,Z1148⟩,Z1960,Z3011⟩,⟨⟨(R Z349 u103 103),(R (R Z5041 u12 12) u76 76),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1341,Z6831,Z1341,Z1341⟩,(R u108 Z2218 108),(R (R Z3289 u56 56) u60 60)⟩,⟨⟨(R Z533 u12 12),(R (R Z5694 u56 56) u120 120),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1495 93),Z7489,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 Z2412 109),Z3566⟩,⟨⟨(R u20 Z944 20),Z6152,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1757,Z7720,Z1757,Z1757⟩,Z2628,Z3818⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4957 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1184,Z6656,Z1184,Z1184⟩,(R u39 Z1989 39),(R u124 (R u108 Z3084 108) 124)⟩,⟨⟨Z366,(R (R Z5188 u56 56) u120 120),Z366,Z366⟩,⟨Z1369,Z6889,Z1369,Z1369⟩,(R u45 Z2301 45),Z3326⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5803 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1528 93),Z7514,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2499 49),Z3632⟩,⟨⟨(R u20 Z997 20),Z6276,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1819,Z7835,Z1819,Z1819⟩,(R Z2757 u56 56),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4739 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),Z6436,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u108 Z1855 108),(R (R Z2834 u103 103) u120 120)⟩,⟨⟨Z281,(R (R Z4989 u12 12) u76 76),Z281,Z281⟩,⟨Z1230,Z6726,Z1230,Z1230⟩,(R (R Z2080 u103 103) u120 120),Z3169⟩,⟨⟨(R u1 Z415 1),(R (R Z5477 u56 56) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1409,Z7083,Z1409,Z1409⟩,(R u45 Z2335 45),Z3455⟩,⟨⟨(R Z771 u80 80),Z5996,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1581 93),Z7556,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2553 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4855 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1132,Z6504,Z1132,Z1132⟩,Z1924,(R Z2968 u60 60)⟩,⟨⟨(R u39 Z309 39),(R (R Z5014 u12 12) u76 76),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1309,Z6807,Z1309,Z1309⟩,(R u108 Z2175 108),Z3235⟩,⟨⟨Z491,(R (R Z5582 u56 56) u120 120),Z491,Z491⟩,⟨(R u29 Z1475 29),Z7204,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u45 Z2383 45),Z3528⟩,⟨⟨(R u16 (R Z802 u12 12) 16),Z6080,(R u16 (R Z802 u12 12) 16),(R u16 (R Z802 u12 12) 16)⟩,⟨(R Z1656 u80 80),Z7637,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u49 Z2591 49),Z3765⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4920 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1160,Z6580,Z1160,Z1160⟩,Z1969,(R u124 Z3026 124)⟩,⟨⟨Z353,(R (R Z5049 u12 12) u76 76),Z353,Z353⟩,⟨Z1348,Z6842,Z1348,Z1348⟩,Z2235,(R u124 Z3296 124)⟩,⟨⟨Z550,Z5718,Z550,Z550⟩,⟨Z1500,Z7495,Z1500,Z1500⟩,Z2435,Z3575⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z6168,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1762 u97 97),Z7735,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R (R Z2677 u84 84) u120 120),Z3843⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4964 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1196,Z6672,Z1196,Z1196⟩,(R u39 Z1999 39),(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨Z382,(R (R Z5231 u56 56) u120 120),Z382,Z382⟩,⟨Z1382,Z6897,Z1382,Z1382⟩,(R u109 Z2313 109),Z3339⟩,⟨⟨Z671,(R (R Z5848 u56 56) u120 120),Z671,Z671⟩,⟨(R u93 Z1532 93),Z7522,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2508 113),Z3642⟩,⟨⟨(R u20 Z1001 20),Z6352,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1825,Z7848,Z1825,Z1825⟩,Z2777,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4746 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,Z6452,Z1108,Z1108⟩,(R u108 Z1859 108),(R (R Z2838 u103 103) u120 120)⟩,⟨⟨Z286,(R (R Z4993 u12 12) u76 76),Z286,Z286⟩,⟨(R (R Z1250 u84 84) u120 120),Z6737,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,(R u109 Z2110 109),Z3183⟩,⟨⟨(R u65 Z434 65),(R (R Z5505 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,Z7087,Z1413,Z1413⟩,(R u45 Z2339 45),Z3463⟩,⟨⟨Z776,Z6016,Z776,Z776⟩,⟨(R u93 Z1591 93),Z7572,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2557 113),Z3735⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4904 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1137,Z6524,Z1137,Z1137⟩,Z1940,(R u124 Z2973 124)⟩,⟨⟨Z321,(R (R Z5022 u12 12) u76 76),Z321,Z321⟩,⟨Z1321,Z6815,Z1321,Z1321⟩,Z2187,Z3260⟩,⟨⟨Z503,(R (R Z5621 u56 56) u120 120),Z503,Z503⟩,⟨(R u93 Z1485 93),Z7242,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 (R u39 Z2393 39) 45),Z3534⟩,⟨⟨Z927,Z6108,Z927,Z927⟩,⟨Z1723,Z7662,Z1723,Z1723⟩,(R u113 Z2605 113),Z3793⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4931 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1170,Z6596,Z1170,Z1170⟩,Z1974,(R u124 Z3032 124)⟩,⟨⟨Z357,(R (R Z5069 u56 56) u120 120),Z357,Z357⟩,⟨Z1354,Z6862,Z1354,Z1354⟩,(R u124 (R u108 Z2274 108) 124),(R u124 Z3303 124)⟩,⟨⟨Z557,(R (R Z5749 u56 56) u120 120),Z557,Z557⟩,⟨(R u29 Z1504 29),Z7500,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u108 Z2472 108),Z3594⟩,⟨⟨(R Z988 u81 81),Z6216,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1789 u33 33),Z7747,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2713 113),Z3852⟩⟩,⟨⟨⟨Z244,(R (R Z4968 u12 12) u76 76),Z244,Z244⟩,⟨Z1200,Z6684,Z1200,Z1200⟩,(R u39 Z2031 39),(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨Z389,(R (R Z5273 u56 56) u120 120),Z389,Z389⟩,⟨Z1389,Z6950,Z1389,Z1389⟩,(R u109 Z2319 109),Z3373⟩,⟨⟨Z688,(R (R Z5864 u56 56) u120 120),Z688,Z688⟩,⟨(R u93 Z1536 93),Z7533,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3671⟩,⟨⟨(R u20 Z1005 20),Z6368,(R u20 Z1005 20),(R u20 Z1005 20)⟩,Z1834,(R Z2781 u120 120),Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20729 ok20729)
