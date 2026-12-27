import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s19238 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116554675683392) (lf 57349) (lf 57349)) (node (lf 35737416622125) (lf 1107982273275691056) (lf 35737416622125) (lf 35737416622125)) (lf 2056413) (lf 3522847)) (node (node (lf 1646729) (lf 1130534357481406472) (lf 1646729) (lf 1646729)) (lf 1405189058732695606) (lf 16577798375) (lf 3211625)) (node (node (lf 1237015) (lf 936838892849070116) (lf 1237015) (lf 1237015)) (lf 1892553) (lf 68727329169461) (lf 17046986878)) (node (node (lf 92919941079177) (lf 1107993270875504708) (lf 92919941079177) (lf 92919941079177)) (lf 1712209) (lf 114852565098911132447113276) (lf 6641611587432091074604))) (node (node (node (lf 2483101701) (lf 138551887888456) (lf 2483101701) (lf 2483101701)) (lf 16308936883) (lf 6241755165) (lf 3506479)) (node (node (lf 112711552835717) (lf 1071941932861472780) (lf 112711552835717) (lf 112711552835717)) (lf 1400987) (lf 1621361843598295112) (lf 3252619)) (node (node (lf 10067542152) (lf 137999850078246) (lf 10067542152) (lf 10067542152)) (lf 57730333745161) (lf 2023543) (lf 14227767324)) (node (node (lf 11745468587) (lf 130852286480472) (lf 11745468587) (lf 11745468587)) (lf 64327403610181) (lf 8523849825) (lf 116559775957036))) (node (node (node (lf 13221666949) (lf 136353804124246) (lf 13221666949) (lf 13221666949)) (lf 134702322458773) (lf 12986944728738600517712) (lf 3506491)) (node (node (lf 14026924173) (lf 1062934733740933134) (lf 14026924173) (lf 14026924173)) (lf 4362592311) (lf 59930162339885) (lf 94569274826796)) (node (node (lf 1351843) (lf 1130517867491098672) (lf 1351843) (lf 1351843)) (lf 1679437) (lf 140204310421719) (lf 139646432968734)) (node (node (lf 90673421238059478307651596) (lf 1108016360619688046) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1098999269653250196) (lf 3318163) (lf 116559910174766))) (node (node (node (lf 1368199) (lf 747682759421771784) (lf 1368199) (lf 1368199)) (lf 93696104703966975552176150) (lf 7852597349) (lf 3424599)) (node (node (lf 1543675923) (lf 1107970730417373204) (lf 1543675923) (lf 1543675923)) (lf 680003) (lf 17114718443) (lf 12214362166)) (node (node (lf 1368103) (lf 16845045816) (lf 1368103) (lf 1368103)) (lf 130306960629957) (lf 8121032793) (lf 900819992307105846)) (node (node (lf 25841409253391) (lf 9076590800270807924758) (lf 25841409253391) (lf 25841409253391)) (lf 53332287332425) (lf 3277077) (lf 138550545711156)))) (node (node (node (node (lf 155655) (lf 14362001472) (lf 155655) (lf 155655)) (node (lf 97318524526761) (lf 9076861048134287851600) (lf 97318524526761) (lf 97318524526761)) (lf 1826971) (lf 3309861)) (node (node (lf 9597722763) (lf 698136016963354636) (lf 9597722763) (lf 9597722763)) (lf 94905178124558540946620442) (lf 1958119) (lf 3342697)) (node (node (lf 10256632915856606773254) (lf 1062939682415673380) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1761415) (lf 136905641320661) (lf 139649252048924)) (node (node (lf 128104447402121) (lf 1044949473161969744) (lf 128104447402121) (lf 128104447402121)) (lf 1712333) (lf 1139548161054703804) (lf 95669054717996))) (node (node (node (lf 4630618117) (lf 13690994764) (lf 4630618117) (lf 4630618117)) (lf 31339638579237) (lf 16980353229) (lf 3309873)) (node (node (lf 25840603750407) (lf 738675560569667598) (lf 25840603750407) (lf 25840603750407)) (lf 4362575925) (lf 136355080093864) (lf 3219847)) (node (node (lf 1269907) (lf 1130533259983028262) (lf 1269907) (lf 1269907)) (lf 15638077641) (lf 113039213253971786519461942) (lf 16643981340)) (node (node (lf 15772016811) (lf 138005219033176) (lf 15772016811) (lf 15772016811)) (lf 102762089264516544363790356) (lf 8523620417) (lf 138550008840236))) (node (node (node (lf 1006706695) (lf 16912449632) (lf 1006706695) (lf 1006706695)) (lf 1098977826827436180) (lf 827459) (lf 3408193)) (node (node (lf 1712271) (lf 738675560972320788) (lf 1712271) (lf 1712271)) (lf 4228309039) (lf 139104127639757) (lf 1376419)) (node (node (lf 1351717) (lf 1130531061630828592) (lf 1351717) (lf 1351717)) (lf 44535388872717) (lf 140204310323383) (lf 786462)) (node (node (lf 130303739076749) (lf 1098953083654176776) (lf 130303739076749) (lf 130303739076749)) (lf 103367511432038939215151126) (lf 3178761) (lf 136351119769646))) (node (node (node (lf 1188989884648439812) (lf 137997836550152) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 135801968320663) (lf 7315693605) (lf 3277145)) (node (node (lf 14161207443) (lf 137998776074262) (lf 14161207443) (lf 14161207443)) (lf 97926681079912863791333380) (lf 140203773452463) (lf 918844286085726280)) (node (node (lf 10847144907794593103878) (lf 138004682096696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 8117504253868195217548) (lf 136905708437736) (lf 11275075648)) (node (node (lf 91277957943850287122169894) (lf 936838887815708708) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12691900407449987498068) (lf 3326231) (lf 109963377180726)))) (node (node (node (node (lf 1138823) (lf 139646433230912) (lf 1138823) (lf 1138823)) (node (lf 97318457409704) (lf 9076897092324469669996) (lf 97318457409704) (lf 97318457409704)) (lf 2056395) (lf 3260711)) (node (node (lf 42334217805837) (lf 792718755963994124) (lf 42334217805837) (lf 42334217805837)) (lf 1548443) (lf 1892519) (lf 3309933)) (node (node (lf 12282159239) (lf 792724804284579878) (lf 12282159239) (lf 12282159239)) (lf 57729796874309) (lf 139104933028053) (lf 11677319196)) (node (node (lf 128104984289417) (lf 1071971070926241872) (lf 128104984289417) (lf 128104984289417)) (lf 5839167571) (lf 2089087) (lf 100067101294636))) (node (node (node (lf 9463472261) (lf 963886874932985940) (lf 9463472261) (lf 9463472261)) (lf 31339638464533) (lf 8523620447) (lf 3424567)) (node (node (lf 11745222795) (lf 137998239203342) (lf 11745222795) (lf 11745222795)) (lf 4094074909) (lf 7449976939) (lf 3359103)) (node (node (lf 10478164998020038606868) (lf 1107976778201088038) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 114912455598217) (lf 136905775538391) (lf 918828887084204062)) (node (node (lf 26941055131661) (lf 1130538761970434152) (lf 26941055131661) (lf 26941055131661)) (lf 117112149942421) (lf 8120967233) (lf 100067235512366))) (node (node (node (lf 2617368583) (lf 139654889193596) (lf 2617368583) (lf 2617368583)) (lf 65424767508531) (lf 106994141370981130044981282) (lf 3227973)) (node (node (lf 1450125) (lf 882790749048438804) (lf 1450125) (lf 1450125)) (lf 8523341855) (lf 138554371817676) (lf 11544059948)) (node (node (lf 10773348927598900822020) (lf 1107982275759226928) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 100344827939109294114947140) (lf 2039929) (lf 17046683678)) (node (node (lf 8707709976289488486540) (lf 7674584203072756809742) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14430134423) (lf 3293449) (lf 100067638165556))) (node (node (node (lf 1122439) (lf 1130517864806744072) (lf 1122439) (lf 1122439)) (lf 1107986125593821334) (lf 1892455) (lf 3318163)) (node (node (lf 46732801187861) (lf 1130531059885998102) (lf 46732801187861) (lf 46732801187861)) (lf 112713432342661) (lf 7986913395) (lf 14362001475)) (node (node (lf 127005338443943) (lf 107762542116932) (lf 127005338443943) (lf 127005338443943)) (lf 8707854109071898083468) (lf 16712106216) (lf 963880282695057480)) (node (node (lf 131403519221927) (lf 8707800041680603316260) (lf 131403519221927) (lf 131403519221927)) (lf 1007709) (lf 3473693) (lf 12214599734)))) (node (node (node (node (lf 729663413244969092) (lf 112163608428616) (lf 729663413244969092) (lf 729663413244969092)) (lf 7717953587) (lf 6510321749) (lf 3391789)) (node (node (lf 13758472331) (lf 85221547114508) (lf 13758472331) (lf 13758472331)) (lf 2056383) (lf 1621361843598311524) (lf 3482023)) (node (node (lf 1237141) (lf 1130511269750145062) (lf 1237141) (lf 1237141)) (lf 57729259970569) (lf 1135043461982863572) (lf 524316)) (node (node (lf 1044928033423917192) (lf 127553751547992) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 16309215443) (lf 1148555360443678910) (lf 7822320301741961707564))) (node (node (node (lf 10000375941) (lf 138552693194836) (lf 10000375941) (lf 10000375941)) (lf 93089501971846011145191444) (lf 1827031) (lf 3359035)) (node (node (lf 1433743) (lf 85221681332238) (lf 1433743) (lf 1433743)) (lf 12685058221) (lf 16040943819) (lf 1335324)) (node (node (lf 10551960982613777399830) (lf 882802294390292528) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 15772262603) (lf 140204444672183) (lf 100062001020958)) (node (node (lf 59926672416781) (lf 1108015258624950299) (lf 59926672416781) (lf 59926672416781)) (lf 1098999269653364932) (lf 3219847) (lf 1135002771931004974))) (node (node (node (lf 11208351879) (lf 698136016694919176) (lf 11208351879) (lf 11208351879)) (lf 30239992635415) (lf 1925283) (lf 3457357)) (node (node (lf 14027202697) (lf 1130531059751780372) (lf 14027202697) (lf 14027202697)) (lf 139650796011694) (lf 1957999) (lf 819754099167117364)) (node (node (lf 810742502202319010) (lf 114359611818040) (lf 810742502202319010) (lf 810742502202319010)) (lf 112713566560397) (lf 66528440295513) (lf 900815594260594734)) (node (node (lf 26941189349415) (lf 9076861015148939018260) (lf 26941189349415) (lf 26941189349415)) (lf 53332287348821) (lf 3162383) (lf 963869282746941492))) (node (node (node (lf 11342520453) (lf 1130531058946473992) (lf 11342520453) (lf 11342520453)) (lf 66524279136309) (lf 7986864231) (lf 3514795)) (node (node (lf 12147925125) (lf 747687708499165220) (lf 12147925125) (lf 12147925125)) (lf 112163609419908) (lf 16577880243) (lf 16644333688)) (node (node (lf 8486285992611741450374) (lf 1062957274601717828) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1663119) (lf 2089211) (lf 1376352)) (node (node (lf 8781442908838841073806) (lf 9076861023945032040484) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 104576584825608356753915930) (lf 3408159) (lf 139650191573046))))) (node (node (node (node (node (lf 90117) (lf 14227767360) (lf 90117) (lf 90117)) (node (lf 167129056133164) (lf 9076861030542101807152) (lf 167129056133164) (lf 167129056133164)) (lf 1810587) (lf 3178789)) (node (node (lf 13490266249) (lf 1098963530357309448) (lf 13490266249) (lf 13490266249)) (lf 1405189058732695604) (lf 1908967) (lf 3228009)) (node (node (lf 30238650327059) (lf 1130517866685792292) (lf 30238650327059) (lf 30238650327059)) (lf 1646727) (lf 112434676557187077582389332) (lf 17046683715)) (node (node (lf 128104447402149) (lf 1130538759554515012) (lf 128104447402149) (lf 128104447402149)) (lf 53331750395977) (lf 139104664527069) (lf 7379481350381815316524))) (node (node (node (lf 4630585349) (lf 139651399532616) (lf 4630585349) (lf 4630585349)) (lf 12282388627) (lf 8389369885) (lf 3178801)) (node (node (lf 918828891447050372) (lf 1098963530625744908) (lf 918828891447050372) (lf 918828891447050372)) (lf 2056363) (lf 136904835915945) (lf 3342711)) (node (node (lf 1269787) (lf 1044926383417786406) (lf 1269787) (lf 1269787)) (lf 14027399365) (lf 66528440148023) (lf 14362001436)) (node (node (lf 11611234443) (lf 138004682096728) (lf 11611234443) (lf 11611234443)) (lf 48933972254741) (lf 8523849793) (lf 117659287601196))) (node (node (node (lf 13221798021) (lf 138552827412566) (lf 13221798021) (lf 13221798021)) (lf 846776247694688404) (lf 843877) (lf 3522875)) (node (node (lf 1171593) (lf 1130533258372415502) (lf 1171593) (lf 1171593)) (lf 4362592303) (lf 68726792233005) (lf 95668787241006)) (node (node (lf 1368227) (lf 96767425839152) (lf 1368227) (lf 1368227)) (lf 44535388921925) (lf 140204310421687) (lf 1117002666804314142)) (node (node (lf 97318390243469) (lf 666607515399782408) (lf 97318390243469) (lf 97318390243469)) (lf 1761367) (lf 3350935) (lf 117659421818926))) (node (node (node (lf 1122313) (lf 1130494775062216712) (lf 1122313) (lf 1122313)) (lf 93696104730989123407757334) (lf 7047258181) (lf 3539287)) (node (node (lf 5570207763) (lf 738675561106538518) (lf 5570207763) (lf 5570207763)) (lf 1613893) (lf 140203773485231) (lf 524323)) (node (node (lf 56628540203047) (lf 127553751547960) (lf 56628540203047) (lf 56628540203047)) (lf 121509793800333) (lf 8120901689) (lf 918834390816620598)) (node (node (lf 34637770711055) (lf 9076861016248450646038) (lf 34637770711055) (lf 34637770711055)) (lf 66526963769429) (lf 3162391) (lf 139650057355316)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135024762163740736) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879702701) (lf 1108015258624950360) (lf 11879702701) (lf 11879702701)) (lf 1728715) (lf 3326245)) (node (node (lf 7453250302387237781643) (lf 698139315498287116) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1564861) (lf 16040911015) (lf 3195245)) (node (node (lf 10256777044238822162438) (lf 1071946881670430756) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 126458200129670) (lf 136905641320629) (lf 918828887084204060)) (node (node (lf 97318121808009) (lf 1130531063778312272) (lf 97318121808009) (lf 97318121808009)) (lf 1712329) (lf 1139548161054572732) (lf 7527082324569524437036))) (node (node (node (lf 2483200005) (lf 136353133035596) (lf 2483200005) (lf 2483200005)) (lf 31339638579221) (lf 138553297895628) (lf 3391797)) (node (node (lf 9961448981879698046982) (lf 747682759824424974) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 4362575917) (lf 128108541313192) (lf 3375485)) (node (node (lf 1269899) (lf 1071947981182058534) (lf 1269899) (lf 1269899)) (lf 14027399305) (lf 113038991888536552793096246) (lf 16912449564)) (node (node (lf 8633859947400709554314) (lf 1062977065811017832) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 102762974726248130400632852) (lf 8389599329) (lf 139649520484396))) (node (node (node (lf 1543577607) (lf 17046683744) (lf 1543577607) (lf 1543577607)) (lf 1098981675319459988) (lf 827427) (lf 3506497)) (node (node (lf 1155209) (lf 747682760227078164) (lf 1155209) (lf 1155209)) (lf 4228309023) (lf 139104127639725) (lf 783720904101576748)) (node (node (lf 29140078338053) (lf 1062946279485440048) (lf 29140078338053) (lf 29140078338053)) (lf 51132727140365) (lf 140204310192311) (lf 138546787385374)) (node (node (lf 6936768500368374268044) (lf 9076861008551869251592) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 12618104422856315822102) (lf 3211529) (lf 138550143057966))) (node (node (node (lf 1188989884648439812) (lf 882790748243132424) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 855784546461073558) (lf 7852564549) (lf 3342681)) (node (node (lf 7748434236364146507923) (lf 882790749182656534) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97926681115941660810297348) (lf 17114718383) (lf 13422362691)) (node (node (lf 10847144912192639614982) (lf 138005219033144) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 8707800064226900869260) (lf 16712122612) (lf 1376320)) (node (node (lf 91277957943850287122169870) (lf 7674728330355460833316) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 12691900403601495457864) (lf 3375389) (lf 112162400469046)))) (node (node (node (node (lf 1335431) (lf 16643981376) (lf 1335431) (lf 1335431)) (lf 1466419) (lf 1663131) (lf 3309863)) (node (node (lf 9887652997285959254020) (lf 85221546852364) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 1564851) (lf 1908841) (lf 3162479)) (node (node (lf 14429642887) (lf 1130500274633703462) (lf 14429642887) (lf 14429642887)) (lf 44535120437257) (lf 139104933028021) (lf 12080021532)) (node (node (lf 792726454291169416) (lf 1130534362313244752) (lf 792726454291169416) (lf 792726454291169416)) (lf 14430150867) (lf 8523800687) (lf 11543248940))) (node (node (node (lf 10000343173) (lf 14227865684) (lf 10000343173) (lf 10000343173)) (lf 64325255864357) (lf 6510338079) (lf 3178809)) (node (node (lf 1171595) (lf 882790748645785614) (lf 1171595) (lf 1171595)) (lf 4094009373) (lf 16040960235) (lf 3383707)) (node (node (lf 10478164998020038606860) (lf 1130538757541249062) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 128107132035209) (lf 136905775538359) (lf 11543085086)) (node (node (lf 24741897609229) (lf 1071986464089030764) (lf 24741897609229) (lf 24741897609229)) (lf 134705007206597) (lf 3162371) (lf 9371765740242601426990))) (node (node (node (lf 2617434119) (lf 107762542403652) (lf 2617434119) (lf 2617434119)) (lf 31339772698647) (lf 1925351) (lf 3293509)) (node (node (lf 1712269) (lf 1130511268542185492) (lf 1712269) (lf 1712269)) (lf 12819292335) (lf 138554371817644) (lf 900815593925050414)) (node (node (lf 99517413531813) (lf 1130538758212337712) (lf 99517413531813) (lf 99517413531813)) (lf 100344827885064449117683724) (lf 66528440393785) (lf 783720904437121068)) (node (node (lf 8707709974640019669132) (lf 9076861011850404134926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 16577716439) (lf 3326217) (lf 98962489475124))) (node (node (node (lf 11342520455) (lf 85221278679048) (lf 11342520455) (lf 11342520455)) (lf 1107989974220062870) (lf 7449944167) (lf 3375457)) (node (node (lf 10182981059645083369476) (lf 1062934734277804054) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 117111747289221) (lf 16577896691) (lf 786467)) (node (node (lf 127005875314855) (lf 138001863344196) (lf 127005875314855) (lf 127005875314855)) (lf 1958097) (lf 1024123) (lf 13423149128)) (node (node (lf 131403384938639) (lf 8781587017975575740452) (lf 131403384938639) (lf 131403384938639)) (lf 1007711) (lf 3490077) (lf 1135007169977778230)))) (node (node (node (node (lf 1089541) (lf 116561655005256) (lf 1089541) (lf 1089541)) (lf 3691405331) (lf 6510321741) (lf 3457325)) (node (node (lf 11610988677) (lf 1044920335097200652) (lf 11610988677) (lf 11610988677)) (lf 1466539) (lf 1621353597059760200) (lf 3195253)) (node (node (lf 10134659209) (lf 936839992360697894) (lf 10134659209) (lf 10134659209)) (lf 57730333810761) (lf 1135043461982863540) (lf 954873077803057180)) (node (node (lf 1044931881915957384) (lf 138004279394392) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 14430134419) (lf 1148555360443547838) (lf 900814489917128748))) (node (node (node (lf 11074117765) (lf 139652204838996) (lf 11074117765) (lf 11074117765)) (lf 93091568025198314593337364) (lf 17114587351) (lf 3391803)) (node (node (lf 11745222795) (lf 137998239465486) (lf 11745222795) (lf 11745222795)) (lf 16980091061) (lf 16040943787) (lf 548892)) (node (node (lf 10551960982613777399822) (lf 1130511270421233712) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 13758980235) (lf 136905775440087) (lf 12214255646)) (node (node (lf 59926403915789) (lf 1108015261108060268) (lf 59926403915789) (lf 59926403915789)) (lf 990909030104334484) (lf 3260675) (lf 109962840309806))) (node (node (node (lf 1171591) (lf 698139315229851656) (lf 1171591) (lf 1171591)) (lf 65424633159703) (lf 1990819) (lf 3244369)) (node (node (lf 1712305) (lf 1062934734143586324) (lf 1712305) (lf 1712305)) (lf 4362543153) (lf 69826438324271) (lf 12080930868)) (node (node (lf 774711505958748292) (lf 138002668585016) (lf 774711505958748292) (lf 774711505958748292)) (lf 130306155323589) (lf 66528440295481) (lf 954858789789138990)) (node (node (lf 26941189316623) (lf 7674584207470803320854) (lf 26941189316623) (lf 26941189316623)) (lf 48934106603593) (lf 3244303) (lf 117659824472116))) (node (node (node (lf 13490004101) (lf 1062934733338279944) (lf 13490004101) (lf 13490004101)) (lf 66524816023607) (lf 7449927719) (lf 3162467)) (node (node (lf 14295408773) (lf 792723704772952100) (lf 14295408773) (lf 14295408773)) (lf 116561655931012) (lf 9224480056519836713138) (lf 16643981379)) (node (node (lf 8486322021408760414342) (lf 1071964473856475204) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1958111) (lf 2056435) (lf 16644374648)) (node (node (lf 8781505959783715651726) (lf 792724797640802342) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1827037) (lf 3440927) (lf 9372062982216054931510))))) (node (node (node (node (node (lf 155653) (lf 1135023662652096576) (lf 155653) (lf 155653)) (node (lf 167130062790702) (lf 1108015258624950328) (lf 167130062790702) (lf 167130062790702)) (lf 1827027) (lf 3195173)) (node (node (lf 1138699) (lf 1130537656016338952) (lf 1138699) (lf 1138699)) (lf 516147) (lf 15638257831) (lf 3260777)) (node (node (lf 30238650327047) (lf 90170356072484) (lf 30238650327047) (lf 30238650327047)) (lf 14430052487) (lf 112434528969722038816768052) (lf 6442696732)) (node (node (lf 97318121824393) (lf 114359611883600) (lf 97318121824393) (lf 97318121824393)) (lf 1513262256791060552) (lf 139104664527037) (lf 7527055302971760164908))) (node (node (node (lf 1409392645) (lf 116561923440716) (lf 1409392645) (lf 1409392645)) (lf 16308953267) (lf 14832804045) (lf 3211569)) (node (node (lf 1171471) (lf 1107970729880502284) (lf 1171471) (lf 1171471)) (lf 2056347) (lf 136904835670185) (lf 3449251)) (node (node (lf 237595) (lf 1130531060959739942) (lf 237595) (lf 237595)) (lf 15638012101) (lf 69826975031351) (lf 786460)) (node (node (lf 15772000427) (lf 134150821412952) (lf 15772000427) (lf 15772000427)) (lf 64327403610133) (lf 8523817057) (lf 11543511084))) (node (node (node (lf 7231862348606289805445) (lf 139652339056726) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1098981675319574692) (lf 876645) (lf 3350935)) (node (node (lf 14026924169) (lf 1071941932995690510) (lf 14026924169) (lf 14026924169)) (lf 4362592287) (lf 13429788191944845590572) (lf 109962438402120)) (node (node (lf 1400995) (lf 138000521166896) (lf 1400995) (lf 1400995)) (lf 44535388921869) (lf 135805995245751) (lf 13690830878)) (node (node (lf 130304007577765) (lf 7674584199774221926408) (lf 130304007577765) (lf 130304007577765)) (lf 65426915254295) (lf 3449251) (lf 11677728814))) (node (node (node (lf 145136138895364) (lf 792718755695558664) (lf 145136138895364) (lf 145136138895364)) (lf 135801968418983) (lf 7047258149) (lf 3178841)) (node (node (lf 3422740499) (lf 1130494776001740822) (lf 3422740499) (lf 3422740499)) (lf 46734412161093) (lf 16040943791) (lf 1335360)) (node (node (lf 10846928735012479320070) (lf 138004279394360) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 130305886822541) (lf 66527500640313) (lf 1116992774421282870)) (node (node (lf 61026049777679) (lf 7674593222366639472676) (lf 61026049777679) (lf 61026049777679)) (lf 66526963769417) (lf 3277079) (lf 12214337590)))) (node (node (node (node (lf 1106053) (lf 786496) (lf 1106053) (lf 1106053)) (node (lf 11879702697) (lf 9076861061328427384936) (lf 11879702697) (lf 11879702697)) (lf 2056403) (lf 3162407)) (node (node (lf 1155085) (lf 738675560435449868) (lf 1155085) (lf 1155085)) (lf 1548467) (lf 2023655) (lf 3244397)) (node (node (lf 12282159251) (lf 1098968479434702884) (lf 12282159251) (lf 12282159251)) (lf 1646665) (lf 139104664576213) (lf 94564442800156)) (node (node (lf 128104984289445) (lf 1062963871671484496) (lf 128104984289445) (lf 128104984289445)) (lf 14027432137) (lf 1139548160517701820) (lf 98967589650476))) (node (node (node (lf 4630683653) (lf 138552156323916) (lf 4630683653) (lf 4630683653)) (lf 29140480991253) (lf 1826911) (lf 3424565)) (node (node (lf 1215988393071165446) (lf 792718756098211854) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 4362575901) (lf 1117020816129196200) (lf 3391869)) (node (node (lf 33537050976269) (lf 1130534359494672422) (lf 33537050976269) (lf 33537050976269)) (lf 15638012041) (lf 113039213253971785714155574) (lf 17046683676)) (node (node (lf 1417261) (lf 1071984265065775208) (lf 1417261) (lf 1417261)) (lf 102762974726246480931749908) (lf 8389599297) (lf 98967723868206))) (node (node (node (lf 2617319431) (lf 138555109113976) (lf 2617319431) (lf 2617319431)) (lf 1499191) (lf 942183) (lf 3547567)) (node (node (lf 11879424137) (lf 792718756500865044) (lf 11879424137) (lf 11879424137)) (lf 4228243487) (lf 130307900154029) (lf 810742495423397932)) (node (node (lf 10773132750418740527108) (lf 1071953478740197424) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 59928820162573) (lf 9372063017957968363702) (lf 16643981342)) (node (node (lf 8707709976289488486564) (lf 7674584201973245181964) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12618104422856248672278) (lf 3227913) (lf 139649654702126))) (node (node (node (lf 145140366778374) (lf 1130511267736879112) (lf 145140366778374) (lf 145140366778374)) (lf 1107989974220161190) (lf 7852564517) (lf 3359067)) (node (node (lf 1220629) (lf 1130511268676403222) (lf 1220629) (lf 1220629)) (lf 97926681115943859833552900) (lf 1144045712696983726) (lf 13691543628)) (node (node (lf 100617059377319) (lf 936856485035114564) (lf 100617059377319) (lf 100617059377319)) (lf 8707854109071898132620) (lf 136905708437736) (lf 918844286421270600)) (node (node (lf 105015240155303) (lf 936838888352776228) (lf 105015240155303) (lf 105015240155303)) (lf 12691900407449987498056) (lf 3391773) (lf 116560447045686)))) (node (node (node (node (lf 1204363) (lf 16912449600) (lf 1204363) (lf 1204363)) (lf 3691421747) (lf 9224371956932425629850) (lf 3326247)) (node (node (lf 9887797121270128132100) (lf 882790748511567884) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 1564843) (lf 66527500738633) (lf 3285391)) (node (node (lf 14429905047) (lf 137999849816102) (lf 14429905047) (lf 14429905047)) (lf 57730333745221) (lf 136905641074869) (lf 12214255644)) (node (node (lf 1044931881915957412) (lf 1130537660848177232) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 16309199059) (lf 115457101795695841518534718) (lf 1135001672419377196))) (node (node (node (lf 11074084997) (lf 1135023662652194900) (lf 11074084997) (lf 11074084997)) (lf 64325255864341) (lf 6376054815) (lf 3277113)) (node (node (lf 11745222791) (lf 936833944174329870) (lf 11745222791) (lf 11745222791)) (lf 8389107757) (lf 15906726091) (lf 11275624476)) (node (node (lf 85837127663780156267462668) (lf 96767425577008) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1044949476249731208) (lf 140204444672231) (lf 11677319198)) (node (node (lf 26941055082509) (lf 1099008061853302892) (lf 26941055082509) (lf 26941055082509)) (lf 121510330671253) (lf 3187075) (lf 95663954591790))) (node (node (node (lf 11208302727) (lf 129752774959212) (lf 11208302727) (lf 11208302727)) (lf 65424767508519) (lf 1892515) (lf 3342661)) (node (node (lf 1450121) (lf 936833944576983060) (lf 1450121) (lf 1450121)) (lf 17114325175) (lf 130307833036972) (lf 918829992434565166)) (node (node (lf 95119098552453) (lf 107762541953080) (lf 95119098552453) (lf 95119098552453)) (lf 100344827939109294114897932) (lf 8121147497) (lf 918828893258481708)) (node (node (lf 8707709976289488437388) (lf 7674584206371291693076) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 16577650839) (lf 3195149) (lf 12080119860))) (node (node (node (lf 11342520455) (lf 137997836812296) (lf 11342520455) (lf 11342520455)) (lf 9076653868811560468630) (lf 7986815079) (lf 3408225)) (node (node (lf 12147925139) (lf 1130534358420930582) (lf 12147925139) (lf 12147925139)) (lf 116561924391109) (lf 16443662547) (lf 1335392)) (node (node (lf 100617059360903) (lf 1044942876092203076) (lf 100617059360903) (lf 100617059360903)) (lf 1712271) (lf 1040507) (lf 954875282463555660)) (node (node (lf 7010555477762724118670) (lf 9002947946860493013028) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 680011) (lf 3522845) (lf 136351656640566)))) (node (node (node (node (lf 872488965) (lf 13422559304) (lf 872488965) (lf 872488965)) (lf 12282405043) (lf 6510321693) (lf 3359023)) (node (node (lf 13758472325) (lf 1130531059214909452) (lf 13758472325) (lf 13758472325)) (lf 1466523) (lf 13282196222757368004680) (lf 3309941)) (node (node (lf 1237129) (lf 1130517866820010022) (lf 1237129) (lf 1237129)) (lf 48933703852041) (lf 1117027414004367540) (lf 109957605818396)) (node (node (lf 1044931881915941000) (lf 129752774836312) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1089988771796639890) (lf 1148555359906676926) (lf 7822338316140471222316))) (node (node (node (lf 13221601413) (lf 14362083414) (lf 13221601413) (lf 13221601413)) (lf 93091568025196665124454420) (lf 2089183) (lf 3440955)) (node (node (lf 11745222791) (lf 1044920335231418382) (lf 11745222791) (lf 11745222791)) (lf 16980091053) (lf 9224444023324234301610) (lf 548894)) (node (node (lf 303139) (lf 936845489918836784) (lf 303139) (lf 303139)) (lf 1925323) (lf 136905775440055) (lf 6442975262)) (node (node (lf 90671650296583557193433100) (lf 1108015258960576620) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 1098999269653364884) (lf 3285391) (lf 112161863598126))) (node (node (node (lf 11208417415) (lf 698140414741495816) (lf 11208417415) (lf 11208417415)) (lf 93694038668630720082395158) (lf 133056612319394) (lf 3424597)) (node (node (lf 936845489046913160) (lf 1071941933398343700) (lf 936845489046913160) (lf 936845489046913160)) (lf 11806208975238779568176) (lf 69826438291503) (lf 12080144436)) (node (node (lf 810740302977712260) (lf 10402594872) (lf 810740302977712260) (lf 810740302977712260)) (lf 114912724033677) (lf 66528440164409) (lf 963865989043896366)) (node (node (lf 61026184060967) (lf 6494001593950499291158) (lf 61026184060967) (lf 61026184060967)) (lf 66526426882133) (lf 3293455) (lf 12080382004))) (node (node (node (lf 11342520453) (lf 1130533257969762312) (lf 11342520453) (lf 11342520453)) (lf 66524816023605) (lf 7986798631) (lf 3309923)) (node (node (lf 14295670933) (lf 90170355810340) (lf 14295670933) (lf 14295670933)) (lf 116561924366468) (lf 2007157) (lf 16912769148)) (node (node (lf 8486322024707295297670) (lf 1130534361507938372) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1958031) (lf 2056427) (lf 16912810108)) (node (node (lf 8781505959783715618958) (lf 9076590809066900946982) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1810643) (lf 3473695) (lf 13422362688))))) (node (node (node (node (node (lf 90119) (lf 117654187327552) (lf 90119) (lf 90119)) (node (lf 167130062790700) (lf 9076861041537218084932) (lf 167130062790700) (lf 167130062790700)) (lf 2056415) (lf 3227941)) (node (node (lf 1006739467) (lf 1130538755527983112) (lf 1006739467) (lf 1006739467)) (lf 417835) (lf 16577847527) (lf 3309929)) (node (node (lf 47832447049751) (lf 1044925283906158628) (lf 47832447049751) (lf 47832447049751)) (lf 1892567) (lf 139104933028083) (lf 245788)) (node (node (lf 128104984289447) (lf 138002668650576) (lf 128104984289447) (lf 128104984289447)) (lf 184723389907016) (lf 1139548161054703836) (lf 7822203208151649861676))) (node (node (node (lf 2483134469) (lf 117661435084876) (lf 2483134469) (lf 2483134469)) (lf 1482805) (lf 16980353237) (lf 3244337)) (node (node (lf 25840603750411) (lf 1130485979371716622) (lf 25840603750411) (lf 25840603750411)) (lf 9224227824150015983770) (lf 136355080093896) (lf 3187075)) (node (node (lf 253979) (lf 1062940781927301158) (lf 253979) (lf 253979)) (lf 13490495625) (lf 113039213253971786519593014) (lf 138546787385372)) (node (node (lf 11745452171) (lf 135250333057112) (lf 11745452171) (lf 11745452171)) (lf 64327135043605) (lf 8523817025) (lf 136350985551916))) (node (node (node (lf 1105927) (lf 16643981408) (lf 1105927) (lf 1105927)) (lf 1098981675319574676) (lf 942181) (lf 3375425)) (node (node (lf 1450127) (lf 1130534357884059662) (lf 1450127) (lf 1450127)) (lf 8523358271) (lf 13429720636300764741676) (lf 112161461657676)) (node (node (lf 1466531) (lf 1044931880975925296) (lf 1466531) (lf 1466531)) (lf 59928820162629) (lf 140204310323415) (lf 14227767326)) (node (node (lf 130304812884133) (lf 8560036922513145774088) (lf 130304812884133) (lf 130304812884133)) (lf 12617996333166656897046) (lf 3514795) (lf 1135002771931267118))) (node (node (node (lf 1188989884648439812) (lf 85221278416904) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 135802505322663) (lf 7315693637) (lf 3211609)) (node (node (lf 10134659219) (lf 1130500273559961622) (lf 10134659219) (lf 10134659219)) (lf 97926090784102505085681668) (lf 17114718439) (lf 548928)) (node (node (lf 10847144912193109418018) (lf 129752774836280) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 8707854109071898132676) (lf 136905775554793) (lf 1144014372185554998)) (node (node (lf 91276186993368266130636814) (lf 7674638258362913259556) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 12691792317210438565960) (lf 3293463) (lf 7896107283534492270646)))) (node (node (node (node (lf 1335429) (lf 138546787385408) (lf 1335429) (lf 1335429)) (node (lf 11879686313) (lf 9076870070726705397868) (lf 11879686313) (lf 11879686313)) (lf 1728667) (lf 3227943)) (node (node (lf 24740957888523) (lf 747682759690207244) (lf 24740957888523) (lf 24740957888523)) (lf 1548459) (lf 16577781927) (lf 3260781)) (node (node (lf 14429642899) (lf 1107975678689460260) (lf 14429642899) (lf 14429642899)) (lf 48933703852101) (lf 139104664576181) (lf 11543085084)) (node (node (lf 128104447385737) (lf 1130533262801600592) (lf 128104447385737) (lf 128104447385737)) (lf 1728595) (lf 9335178535360133824700) (lf 9371756731943835041836))) (node (node (node (lf 4630814725) (lf 139651667968076) (lf 4630814725) (lf 4630814725)) (lf 64324987412517) (lf 6510338135) (lf 3359031)) (node (node (lf 1215997189164187654) (lf 85221681070094) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 4094074925) (lf 1925227) (lf 3416479)) (node (node (lf 10478020865789331144716) (lf 1098969578946330662) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 128107132035269) (lf 140204444672243) (lf 95668786282526)) (node (node (lf 26941055131685) (lf 1130534363923857512) (lf 26941055131685) (lf 26941055131685)) (lf 134704470319301) (lf 8389402689) (lf 7379517380278345973806))) (node (node (node (lf 1543626759) (lf 139654620758136) (lf 1543626759) (lf 1543626759)) (lf 31339772796967) (lf 843843) (lf 3195205)) (node (node (lf 14026907785) (lf 1130500273425743892) (lf 14026907785) (lf 14026907785)) (lf 8523341871) (lf 139104127393965) (lf 918828892922937388)) (node (node (lf 10773348923200854310916) (lf 1098975076504469552) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 59928551661581) (lf 9150697582724241866934) (lf 16912449566)) (node (node (lf 8707655931444491223180) (lf 9076861010750892507148) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 16577650899) (lf 3260681) (lf 7822239241346715402292))) (node (node (node (lf 145140366778372) (lf 936833943771676680) (lf 145140366778372) (lf 145140366778372)) (lf 1107989974220161174) (lf 6778560549) (lf 3539291)) (node (node (lf 46731190509587) (lf 85222218203158) (lf 46731190509587) (lf 46731190509587)) (lf 117111747322053) (lf 1990771) (lf 14227767363)) (node (node (lf 96218610196615) (lf 1130517868833275972) (lf 96218610196615) (lf 96218610196615)) (lf 8707854107422429315212) (lf 16712122600) (lf 954873083440300104)) (node (node (lf 97318524477583) (lf 8560226089090658467876) (lf 97318524477583) (lf 97318524477583)) (lf 761931) (lf 3440925) (lf 117659958689846)))) (node (node (node (node (lf 1335443) (lf 17046683712) (lf 1335443) (lf 1335443)) (lf 3557187603) (lf 1810525) (lf 3375405)) (node (node (lf 11610988683) (lf 936833944040112140) (lf 11610988683) (lf 11610988683)) (lf 1564827) (lf 13282196222757368004680) (lf 3342703)) (node (node (lf 963870385950048390) (lf 882796796832153638) (lf 963870385950048390) (lf 963870385950048390)) (lf 48933166948361) (lf 139104664330421) (lf 6442975260)) (node (node (lf 8560081976655523119240) (lf 1130538760359821392) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14295916691) (lf 1148555360443678942) (lf 7527172396562072010796))) (node (node (node (lf 13221568645) (lf 136353669906516) (lf 13221568645) (lf 13221568645)) (lf 64324987297813) (lf 8523603999) (lf 3309881)) (node (node (lf 1171591) (lf 1130517865209397262) (lf 1171591) (lf 1171591)) (lf 8389107741) (lf 15906726059) (lf 95668450738204)) (node (node (lf 10551816850382935736334) (lf 138000520904752) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 1679563) (lf 140204444672215) (lf 12080021534)) (node (node (lf 59926672416805) (lf 1130537662727225452) (lf 59926672416805) (lf 59926672416805)) (lf 134704470204565) (lf 3195139) (lf 11677466670))) (node (node (node (lf 1122439) (lf 698134917183275016) (lf 1122439) (lf 1122439)) (lf 65424767508503) (lf 1990891) (lf 3391821)) (node (node (lf 1712265) (lf 1044920335634071572) (lf 1712265) (lf 1712265)) (lf 17114325167) (lf 138554371571884) (lf 11678277678)) (node (node (lf 99517145063557) (lf 138001863180344) (lf 99517145063557) (lf 99517145063557)) (lf 130305886871749) (lf 8121147449) (lf 11544100908)) (node (node (lf 1433647) (lf 792714902036152340) (lf 1433647) (lf 1433647)) (lf 1108007568553951382) (lf 3244301) (lf 112162266251316))) (node (node (node (lf 1122437) (lf 1044920334828765192) (lf 1122437) (lf 1122437)) (lf 35737953558581) (lf 7047274535) (lf 3473761)) (node (node (lf 14295408787) (lf 1130538756467507222) (lf 14295408787) (lf 14295408787)) (lf 954875284611965060) (lf 16577880275) (lf 786499)) (node (node (lf 127005875298439) (lf 1130531062973005892) (lf 127005875298439) (lf 127005875298439)) (lf 1958091) (lf 2072827) (lf 13691584588)) (node (node (lf 8781505959783715651750) (lf 9076734923155465437220) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1007699) (lf 3359007) (lf 138550679928886)))) (node (node (node (node (lf 1409359877) (lf 136352864600136) (lf 1409359877) (lf 1409359877)) (lf 12148170899) (lf 6241820701) (lf 3457327)) (node (node (lf 13758734477) (lf 1062934733606715404) (lf 13758734477) (lf 13758734477)) (lf 2056371) (lf 1621361843598311496) (lf 3162487)) (node (node (lf 1220745) (lf 91269867700262) (lf 1220745) (lf 1220745)) (lf 57729796874249) (lf 1135043461982617780) (lf 1144024264971190300)) (node (node (lf 3154485291) (lf 138004547862616) (lf 3154485291) (lf 3154485291)) (lf 1744981) (lf 9408965512754617893054) (lf 918828888426643500))) (node (node (node (lf 11074183301) (lf 1135024762163822678) (lf 11074183301) (lf 11074183301)) (lf 93091568025198314593222676) (lf 6510288977) (lf 3473723)) (node (node (lf 1171597) (lf 1130531059349127182) (lf 1171597) (lf 1171597)) (lf 1564735) (lf 1941613) (lf 94569275613228)) (node (node (lf 319523) (lf 936845487771353136) (lf 319523) (lf 319523)) (lf 1663115) (lf 136905775308983) (lf 524318)) (node (node (lf 90673421238059478307651620) (lf 1130538762238869612) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1098995421161226388) (lf 3293443) (lf 954858784957300782))) (node (node (node (lf 1237127) (lf 738675560167014408) (lf 1237127) (lf 1237127)) (lf 93696104730989123407855638) (lf 7315726437) (lf 3539285)) (node (node (lf 1204243) (lf 1098963531162615828) (lf 1204243) (lf 1204243)) (lf 565315) (lf 1648378493627318318) (lf 12215148598)) (node (node (lf 810742502000967812) (lf 8255111224) (lf 810742502000967812) (lf 810742502000967812)) (lf 130306155323533) (lf 66528306077785) (lf 11678318638)) (node (node (lf 61026184060943) (lf 792716001547780118) (lf 61026184060943) (lf 61026184060943)) (lf 53332287348809) (lf 3195157) (lf 136351522422836))) (node (node (node (lf 1384585) (lf 1071941932593037320) (lf 1384585) (lf 1384585)) (lf 1405189058262908980) (lf 16040927463) (lf 3178857)) (node (node (lf 954862087049461892) (lf 882795697320525860) (lf 954862087049461892) (lf 954862087049461892)) (lf 1761481) (lf 66528305913909) (lf 16912449603)) (node (node (lf 97318121824421) (lf 1098986071620747332) (lf 97318121824421) (lf 97318121824421)) (lf 1071978771065159822) (lf 8389566573) (lf 17047027838)) (node (node (lf 1450033) (lf 9076861025044543668262) (lf 1450033) (lf 1450033)) (lf 1810635) (lf 3490079) (lf 13690830912))))))
set_option maxRecDepth 524288 in
private def p19238 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2be44f6848312062404253832513d6008c23589f509e6117425984b70a3209945218a9b0a9a0f4c2ce426584ca099c15345198892161428d851905720e7c26b834105cd2be64f8846715d727ac571c48315e5194e32286a28b83050c0bd4503864a12aa1d0c02307422a4c28185c10ca52b7e24184aa95b714b40334a71802a028a532c9ef13d22b7c2a889ed00de172c2e985d10d521914338864f0cd6184c53289e5027e013453889f50ace2aa44fb4a718906182c19289eb05be008c538460b86162b643054a6580de174433886290906050c5328af895b30e7c5754a6593da2b7c56c814300de174433886370aa2120c126828115b605e4169859993ee240c16d89e715a627cc2cc8a6495b3050c03785d10ce218a42e586a90c9e120c5718ad9091d2b7e56f89e895df27cc1be89d095bf2b7c4fb806f0ba219c43098aef13ca2bee09f804d155311f45544aef93da01bc2e886710c522b7c4fb855d0906050c577824d15f3290c56ccad902f52bde25984d480df01b4000806e95df174433886370502120c2548adb830e2b6a56fc9ed15be2794026806d0b96174435486710c9e184c31b89e915de2b762b1804d027e120c13f816b044e113c56e8af593d62bce19284a695bf27a44f68adf0002012c03789db0b960f5413486a90c9e2a6a56fc9ed0286120c03685cb0ba21aa4338864f0c6e158c56f8a3d030e279c253832513d60b7c56e822715e30b6c1414adf93da01b42e486a70bc6174433886370ba6191433585cb0d52193c031824d04d2276c13f822715be27ac16f8adc8b3b0b5c2ce4a91864a2a42577c24d04a62a6c576c3d513b52bae1d083a513d62a444ea4ae98bda17e2573c5d10ce22b963148ad69537120c185854f064a13cc4f58ae113e914b654d864e8a5314b4226852895c7120c29f8567061627d419289eb15c3008c5494adf8202120c192830b078604841f5810b00820e7c06f80fe95bb008c1758a93073e2ab44fa4adb85b6279a56cc18703ae279c56bc2db04092a8609f8253154201b256ac1db02d12b4e0f88a6695a30c844f64ac5958a1852567c06b0ba61914344849a959b117c24e469b803e1a6a565c1dd02d12a4e16f846b14e30e84175469b82322752333c327152519961c983d68a0b27b402b808309220c2c1e181850286124c2b28acb07d6199c33486650d521a54353869b0d0a178c2de89f306fa13944e8811f13aa29c44ed804f01c2042c12b89f70b7227d423082350a0a113424e4acb810601f41cf82fa9593047c4ea4ac787460baa002c04b021600140354ac58c8a1a2424c49cd804200744e64ac38ce21742139c48d00ae0c2a138c271052609ca015c13d00552b0609f85e4957f04fc12a816b152e127a55ec60f0bb71a842ed4abb827e05a4308ca9f00d5179623b805302d5092e09f80e104a605ac08586110d2a1792124c24b051a092251ec0611479291616b8a4495730cbc2534ab788020fec16a859a8c371a6430d4ab587621052559c2d304d52ac622d8018955f1914344414f827a009c0dd814e955b13cc28e448f891e05f2321c2890c9a190a318c6a50c612aae1ca84fa955309540b54aa7843a0a9a552c2910542072a551c14309161172550c16b153f288c2e44a9d80d218163028a9b8d52172a313c6a10c4d2a6624d8169152f288c33f4a958d4e188a32ec6a50cb92a4e01b82fa89ef11742bd84f708292a4602082fa951f11fc2544a8d8016180c35385b285d30b7c1744a8b8806104c1b44a89827a053a27ac57b09e92a1e16f846306220ba227ac4f5082900ae118846500560542542c463062a1272541c27f0c1a1a9c3194a818a2e162a53fc42505de0da253ec5790876152c2cd4a7b8af214bc2cd43ef8a1a11721aac4b314e50d4e1a983ef06a929e62bb84270a22163a53bc3c90b8a17ea2d1c80d1096168c424458d8852163253ac33d0afa10f4270859d052a12f2539c5770b1616e6279845c8b6f002c2dc85b694e304740ce4a6f8af214bc2cd840509f529b616b859e94d7060c2554a6988ca053a533c143090a061c0bc4a658b261dfa2dec473093d16d631986350b6a16f434f868514c714ac223849c94c310941b64a5f86522976241830a8b3f15e42cf4a5b8d0a296634a863494af0504021801894ab0d8417a4a53884a10522efc6a90bbd1a7635386928b83170434e48c7918e231420a4a5180860be2527c6710ca5293635486048c170f0c1f545c38b86182a045c12b0115292634a86688bef0dd452440fb81f617da525c5790b3929261b981fa948f050c0be40fb8d6619ca07bc0f701f60062522c579087a13ac2ce4a43828612440be45d78d42175a2f0c6950bc11a36350868c948315dc2c64a3f8d52193a51ec49102f519862f686748c331abc30c45c58b8a198251dc6530ce2182251cc4a5066928de31686a50bdd28d62bc85989467193c3548680946312cc2694a2f834207da0a3c145028e0a9a516c6490bdb1abc2f64a2b82a60ae40e5462b8d5e18aa514c3910791289e10e81a105720a9a512c125084604c2511c6a70c1919ee2da867b08a1187e34c861e8c3b1acc30e4a2181ce006250fc39307791ab635786ac943b191c50dc6b30bed17fe33c85fe8d631acc3584a19857207322e3c5c70be5285e092841d055a04c250ac33906cd284e25e82a10829) (ReplayFast.packedGroup 6 0x174c2f4800487a7110c2504085938a27b4042806d064207fc24989e9033a15943e789db07aa27dc23a83d30ca627940268abe87a701b41e189e90f9e276c1ea89f708ea1594190824d0b6a0f4a319c01f00d5039e23a8559093d021603689c513da0c840ff849313d206742b2869f066a2abc02087cf13b6017c0738085009a01244f289d1028612440bc80bb00310216073805f00da18cc4fb8475010a2afc4f240858082050c24881790032075c04280bb00de27444f7cad50b9118ce31989e513de1a6e34d806a93df01b42e985d10c8a19c434486130b7a183457747cf80da159419089ef0f9e27924f7c04b00da0c844f747cf828628f4126806f0f9e1742557c06d092627b44e289e90aca07fc0ce832113aa048402f8aaf009a01244f289d1028628f4248817903e609344f985bd0d0a1a5431a83d2955f007c036806b0ba6174432286710d12184c31b85bd13e60df44e8860d13ca1dc60a18a3d049a0f4a34fc9ed138a27a4036856503fe124c0ce83210ee22abc4ed805f02320c2c4ea8491003e2794026869e955f01b419083c5009627dc246830b00c229564f289ef88ee2a824e6c13f15951f3e338863707a51a7e036806b0ba6174432286710d12184c2de869f13e61d9e244830a8d3f01b4030805b13ca18344e84633828609a451e460d88ee299a2ccc46308e6126a28dcaaf0ba50f062758a6c8763117c24d43a180ca06e42e882030ce218a20c8c05f07aa0c2a036c3a113ca146c4fb847d13d227bc241806d061a0ec402b830b0b3204fc0c889d5078205ac029811b13b506461d089e50a3627dc23e806d061a27bc24183b100ae0c2c21c89e90b320f0c09f89030496276c1e0816b02ce01444e8837d13e6165c0ee859313ce064408a876687830f042a889e9074227944f7848300da0c341d880570616166430686a70c660a0416d8add13cd092e029824a8a370ec408f89ed00da0c341e089ef0ace27d456c84830762015c185853f079e27a41d089e50b32146c01b866705f210941de451b93ea27a44ea8249077e08d43e744f1876e0bea1d8c4f1001a27140368aeb13da0c5c4f5830d05f60be421289e900be276c1d089e504a615444818901066e146c1bd84150762048228dc04d027e27cc23d816b0c1a1a9c2e4863307a6279c06889cd00c913c64e283a113ca27a44f7848300da0c34481890106160f0c2cc84390a3627d427889f707aa0f3c4f6831713d6048402082fb05f20ed456b451b93d20e844f289ef138a146c575804d0ace27dc2ce85538c1a1a9c294c5c900c913c6026847d0aa613c21e0c06d061a27bc24184a6874327bc1d0818913de120c036830d09550e861e089c5074215ac4f789ed00da271418b89eb00c20f041868483061610e40a1890312020f541e785310a7e11740be833d0352139420a84bd15da29521d0c9ef00c2146c4f483c10aa2120c0a1852915a60df44f389d100920e84032824d0ba205f433881d715c914a61e089ef0ace27dc036806113d215441868483061610e448189f30b2e164c294824d0ca6061c4f382db102d14a62c989ef00c2120c036830d06160f0c294869f0d4e18cc1e989e7030e12aa1d0c9ef00c2146c56983a113cd0f06036830d13de120c1e08aeb93de01b44e289ed062e2baa576c3b502410e8616d806507420a0256ec19109551a2e354868a95af0cdc20a4a8384aa2a0c2ce4ad5815e176635385d8955306e4233834f0b092a565328202840b04fc102469784962b2231cc4df0c2a191434b444d8d6618e414443a18c6a1a542e7406d93de01b403089e5027e015c4e2805f13b6011c4f48253152a017c02b806113ca27144f480471552276c550847d13ee159c09089f508f627cc226844313da1544241801303ae0e8429784830aff138422e43a180ae27140068903120213b419e84b306060dec4f8857f074227ac17c82fb084a2ad2554c9e513d2276c1298aa9088611f44fb89ed15c627ac011806b0b96174435486710c9e184c31b8adc9553094c09f848302d6183435385c900d6008c57a4a9b827e076c54ac06f153e0592533c13f15a901b603689c513de120c196807f0955194e0a18a3c8a572af405744f18b3a13c429586530c2912b629f82708783062425643bf877e0ff41e0410b82160384564420582d20814532ca950c19178e35385e28897112c2218a2184a605aa0f6c03d03d9182e19b837e8b3b04fc554451b8a3627322ccc25504a62bb44fb45858962131a2aec0e10215153601c8a208a37120c48189010036008c00f89eb13aa0c9417c82fb06c60d6418583b102f514660f78a668903115400c4265807a0c940f6c36505f105ee21c841480db27bc532844b088612044fb806d13d21204132806f0ba219c431b8629090a050c2a8851913ce299c0c381ed02f609342cc82808a3312140a1851b049a14640be451b8aa20f4a240c2650aa212042b389ed13ea11ac03789eb0ba6191433583250c15099e297845c84cb112c221826513ee099c036c9e5009a01b42e886710c2605ac12a89e884cf27b4241826513d201bc2e886710c5218dc4fb855d04ce279c1e9824d148614660eb8ad687a70b6c1404265888627b4225826513ca013403685cb0ba21aa4338864f0c2605ac1268a9b13d20f5455089da84cf061c254426580de172c354864f0286)) (q (ReplayFast.packedGroup 6 0x110c24f462d89be0e1a0c4c189090a12aa30ac34905d1183651985e68c032a5c2f345f580a218322f4c47702d1179e231849a840b0b6c10245e586922a1a2f0c57109e615ba02ec05d0add177e0f285dd815e2af40b4400b8bc2002a2dfc55b0b7d1756248830a8ba3029c2db45bf88ee2afa2ddc04d157516d623b869a8b670134541459b8afa284a2cbc0490c19165623f8adc8b1f0134533444b80a6112a2c6c13d14d1162e2bb8a80826304940984137824e04da09dc127027516062b98580829b04f40a64151827a0542099c125026504d60928134825f049409742e785be0b9a176c2df05d904e6093813882cb04fc0b24169827e05a20b3c13f02cd16262ba85948b0f0c54351455d8c9a18022a2c64d0be90f4e33883d28a3319c42ee45058d32196227dc6a50c590fae35783ea89f31abc32b44af8d6612ba272c6b30c5d137e350865a897b1aa42ea43e98d4e0fa2228c67d08a10fe633783f8895f19b41fc42898c820a2224bc63d0511111631f828887d718ec144400b8b76002a1f4c5b300150f4e2df800a879f15ec555414f88d2053a1e0c5770b190ebe2428a6a81d704a407543a58af613ea0d5c14503550d762bc8596850315e42cd4179828605e20afc14102bd05760a0815c82b305040ac415b8282056a11ac57d097907ce2bb858a83df15dc2c441d58aee161a0e7c5770b1d064621e83c0830b12340c8405980b214620bec2d514f905ae0308a42820b0d7417c40bb862a1742036c44509bd00260be811d0011015623b813f07a605aa004c9ed0012276c05d804f13a20614248817d00aa073c1be89f3061610e44f4806d0aca11cc480817d120604144f581f313ea118424c86850d2a18d413f82351591041603683151389002603689e913b602ec0c2849102fa01540e7830b04ae27dc4f68565079e013c4e8837d13e611cc21c800900022404481810505020c544ea89eb03e607bc4fa8499074a08d434085df01e5041603689e913b602ec0c281cf04ae27dc4f68565020a14143a141cf93b602ec02789d106fa27cc0be832713d627b418689c513d1042e0e7828f03a902ee4f6817d1592240c0be890102160c340c2849100aa0c2c21c806d062a27ac0f989f5017627a42b283c313b6157411a85e70ce218dc13f41f3806e199c17c83b3075e2b5a05dc17d15920614248817d00aa01b44f489db04ae27dc1268a430aca050c24980ed017611cc4f984e50b7227d412482350ae21f7a05dc0ed0176276c085830d030a12440be8055061610e4036831513d627a412b89f7079e07bc1268a4303ae00dc2b283c30286126433f86850d4e1a5434986350cd207cc4f984eb09ca16e44fa8249074a08d41f4828305ef16a43f141f389b2137c1bf84af07fe0cdc2dc83bd05ed07be0be80371202240c0f78ad705f102ee0c2817d049a124402a810b061a0c2c4f489db04ae27dc1e78a4303ae01b418a89eb006e159421c81431202240c0f98379017627cc20a801908e603ac27c81ef093219fc353869309be12bc22e41ef82fa01b42308667076627d2042c315010906160be89db13ca014c036847713d2042c18689ed0d2e06140be410b93da276c0be806d13d2159408589e5027e11dc12985e50c2a19143358689150a27ac1938667073e0fac0c2c3c3078a09cc4fb410b82fa015c0a184910216061451e817903e207bc24b830b08720dfc205833d07ae151422e4497821605f44f4832713d601b42318143092205f402b818502f207c44f9847313da159424b864f0d010a0608f817c821712444f689db13d201b42b2817d00ae0a0418583c313ce14144fb82570b6a19142f4810a8a0b12440be8057061601b44f489ed0aca14fc2988653148614144f589f10f9e27ca4f8c14309ca1172327c6a90c9e1a8c56449e780da27b42b2881e850301b44f489e7028627b42b2817d01060c9c51e89eb049a118c14049c580da15940be87cf88e61744564428185b60a0452d84a08d4700b4042467985a6289a2f9c5f3051219e4320469f866e0db234dc13f03ba2a622e9c4b308b917460168a85146602121e9ca97093905f64e2806d15a20012042c2df08c62b1a002c3d3078627b404289e7138a01b44f48565000a011c026804b009227944ed89d1028612441ea81ef13ee05f412685b50b7b19142e9806e800b16f408c80048b7b27a44f689c500da15941e989d50c66174c322868902420f544fb8475093d111e51682dc87a7001408c89c507a62794026806d08ee04fc002805f13da27a42b289d50c661744338861302d6167412689f7091a1f3c00b811687a727141e9804913a20df44f9806d13da27a42b284470a4f1a1c27ac6710ba201ba223c5bd00d90f4e00289c50d3601b41e989f708ea001402f849113da27a42b2808513ce174c32286890d461274566844713e213d40a181f1096605f4276824d0b22149a27ac06d0d121a7a074c4f5082a03a41ce400593da27144f4806d13b6012c00289f707a62952002c3c500090f4e4e283d300dd1f3e2e986450d121f3a1e9c5d30c8a1a240368491028627b44f4856507a61f3a510c3b515691f3e036849d159a11844f889f50b7212cc34fc5bd13e500162ad8257000a16d623a85b485d70b7c175448f827e05aa134c13f08ee288202ec05d028609a424745b58d121a8c53140058c8a) (ReplayFast.packedGroup 6 0x1942e48a23091e093c0b481e303c2299c5018ac30d0e173c52c85cb149a00ac4fc8109140e010c06d8a09063e0d143548283093a089c224809302bd0d164e989d9140a00444ff804f1396012400f80650b92288c2478a671406036c5048ac30d0e0c7c13d84a0821300444ff804f1396276400f89d3009201942e48a2314ce280c084812d81b62822084c04f1396276400f801113fe274c02480650b9628fc2e48a2314ce280c2f280d1139d03be2e485e31446172c09f868904a6038422781650ba20422049c04f1396276400f801113fe274c02480650b9e29242e485d90b9612f409f89b9137a06b40e189cf010e025404985b706820d241a2834b025a038c0778a070c8629441fc830d015a10d421983e714150536118814c875f2b0c032406788da08dc032860502a100463348a0d13a61a8c5018003091600445038a0500ce27e419283ae80cf2794118823313b228441db8a908023013c4e580230cd228344e986a31406000c24580490d36019c2e78a59140a1dc40c189f913ca013c4e5802313a601243518a030cd2283434d80670b9628fc52685cf14b21dc40c189f908de0ba41a08a050d26273c54481ad046227641d980390022028a3b8c003140a2a3c2a88770876719a450689bf1376279c23783b293cf089c02789cb0046274c0248669141a1a6c03385cb149a28fc4df89bb05d60ba41cf8341141619c44ec80390b8227e454481ad14e203fa4f2c04f1396008402480650b9629342e78a5902a211bc5038325094e154457849db8b9e296413f4699887a0a02334c04f13961a64334806e93ab119434945638ac60a0a4e8cac30d0e12824e6c627040512ee2328ace835712ec0d546a380061a8c506806115a51a8e00189d3009e272c33486a3009e272c024849f139e27344fc802100d527360bf81c3138b00ec0ad46698006013c4e586690d470c7c1b98a088cd3281456186870c7a282a300c46508e61804349449f803a012403440039416271456186870d46283c0018a0d08e619a424f49c58d461abe027806f13951aa62b28a0a8d4f010c17d4699809e1a644e546a3809e272c0018a0d0d330c84505454d86820ba21c3c1e50bd10de619186b2811311cc293849a80b311bc338400380060164501804f139626fc4dd805b06ea28243518001009601344f189ff14160c7403785cb0b9a0de451f84df140e02244fc85c100761a644e7408986ea282402789cb14160c740a1805b0eee0e1c4e789d901121532351c00306ea282402789cb0d52283c02c8a03009e272c35389d9003e01942e48a230f9e27fc2e684df0b9628fc00183751412016c4df89bb06f2281c34c89cf070e0ece4fc803b0b810e1e02789cb003e11bc35143798b9a137c2e58a4d06ea282402d89bf13760c9452e8379070e0d0417a8a510d2e19b44fc803d0766273c508846d0d251a9e00183751412016c02789cb137e26ec35786a700360084011801d13f2281c4e7832505f6294452e83b506b219b2353c00306ea282402789cb00d2172c2e68a3f09be271435389ce938b271401f804113f21ddc50349c5938a0e1a2e0c1830b8127161a083490d2e281a3e7c47b13991a9e05f800393a6000c50245df870e137c2e64003809e272c02c8a03141e1a9c4e785df0036000c0118a0714161f3c2e4806f061a0c740828a088f9f013c4e581df00922b523a1c2330f9d177e02c8a03141e077c02789cb00922b9c2ef46a7809e272c02c8a03141e077c024801d010e27bc2efc04f00ca272a02cca0f00b203444e78743030e27fc23d86a7138a274c04385de938b013c4e583750d522822481c341120311bc17446a588f6007435246a7941e1d0c0c389ff009e272c06889cf003a1a9c06389d28f9f11b40a8477788de18523a1c48309561d0c1948a088e871d0c50380d1139e0e041a4836b0eed1d0e24185028d8303f41234339867208d202cc04f1396013402489ff00b2274a359c03d02091abe02789cb0d530c7450546a788f60134352c1e515751a8e3388a0a8d43281c34dc04f13960c5c505469986920e1a34bc32505f105e624881788d2b0e041a4836b0ea91a4e01381b5151100b6016823102a11a260298253091d19e61fd83d6809f020433c87730cf20c340278adf1419013e02789f9061a282c18a831b0d111a1608780ea8cf3013c4fc8a0b031e2834342831b0cf11a1606a8a03009e27e40c78a0d141628142b2818113fe128433f8a230bea1a12344ca0714120e2452846858186274a300ca4d0d02126a027c0c3009e1802336c39302f5013e06589d3009e04f40a480d51406273c0858027036a021c08f89d901c201fc50282310d8219b233ec02f08de19c411886550b86054233cc0d7141119c61d182ea8cdf11bc5448a3b05d5170624285c102f2057433c815a8cdb2a340a6466b8872182a334c5651409180608e89e286e311dc300436b86d60ffc1b842e7805a0b9a306c60d0bc9042607081088cb7141c22e46598c36111232bc21d0485194611283ce8c9f06a422e464d8bca0d2431a4645868e2a1a31ac635070d0b9e1d182e68c830cdc1b3426980a609a2300c6010be918be2fa8a230c5d0156231856500a9179601485e488d711ac175463f83b61772295c52b02c918f62b284a08c77110c1744637866e0da231ac4df0ca118be33f84a18942))) (q (q (ReplayFast.packedGroup 6 0x217c19881b70922291c47e804b0b9a189c16d8206809701bc00d830d00ca012c47181150ba913161ba800888f3032442c413d827a0a4415081d106620ec42f184b1036e11a40a786070d1a189c26282070b5e1e9209ec63905220a840e883310762178c0db84030812104c207859b0036223442b84691512180c511813d111e01343e7413d89622234234801b1512181c34684c7149a1a043048ac30c061a8c44d8485148e04f42e88346827b224c446813d001e0a4414e80411116090c22e823109de1b343c0867b08f2137445285430f1d1a8e239849b0642226231cc2910542074419883b10bc606dc31c888d08d200dc258801b1512181c34684c7068e031444481df00fa1d4a31cc40308260cc401b836f05220a840e883b10bc612c40db863908d2053c303868d0c4e2aa426383470c8a0314459464583be080a31cc03711fe0d3c03c87548bc706dc20984031142242c31c85e310fe00dc1b7864512f5178e450801b029e181c30485d70bc519161a787548bc72b0c2f18645114118e623488a10036053c30386090bae2b0c5278639006e21fc2f1864593220d3432245e388261024201840f0356178a322c095000e019231cc8a10036104c201836f12f60d3c3c2873105d218e403e887e8c73104c2048403081e0c4c04a8991014e178e1ba88c687630cc414882a103a2104c0948403081e04ac52b803f06de0ec44bd88a111ba0d3c0dc870b0eaa055c3c580f107761e721d8c403082604ac0948a5706de0cc401a82910542074425883b10bc6215c31c8179111d178e0dc8756876300fc01a812b0252295c00d81570bc606e4322886b0762245c349c1dd08f601341018a6502d10ec6095812914ae060c4ba84730d22149c1d84691864225c2322c1b9069e119c55487850e161e2c34881dd149e0ba417680f11196216c0c1831911ad178e2588035025604a452b801b112a215c2338639111e060c44d831908e6178c1d888970d0228fc322463983ba11ec026863902d10cc634d83308a3701a428d85e686630a4415081d1066206dc094812b0d2506de35181b7113d1a8e0da81b91211197e32f81df03b624aa32fc4130812100c20788ab03ba231a198c29105420744209840312962244198838906d90cc647d81bb025204ac32f834d069e24f449c801902860be4198832f032e1afa350c91703b622ca34dc129025619a2349c6d1003119a60a080188cbf04a409586cf00310d1e32f834d068e225232fc897069e25b2321c327064a065a302c12902561b2c00c41b7836e22322f1c12b0252295c44a801b006a215c18c849b0d0e2b0c2e8c1ab06ea22222c5c4270576162a2a5c091026515162be84b989721052296c39307751406287845c886310c42198740892f0aac100849687a30a3c145816f07a113c60b7819283fb14dc21d828083f307f414a81f8832314dc0c84497833e0702236c54b08d9122e280823a88db0454137446b835e08e21e4c39107ba0f22225c51303e50cfe19f80b3011511160b0852104e105d60ba8ab28137026c22244498342082c05c84eb05ae07ea222c09700310fe610783ed82a6064a1f3c6310bf50f4605a81f4876b151432f43b382a609121d3c293048d0dee14d81cc86c70694268435987260d2e1de83b9068b010417c428382da07d20f1c46f0d2506ae024806482c700b40afc60500dd04b62218168821306ac153401180422a744ea400380220df400140e388ee119424d4085803e18cc296808481270e9c235404f88ee15945424011940a042402789cb13a601240718a07004601a42e48a230b9628fc00889ff0126278c129844b15360ba450180d101b6273c1a48a088127046404941098d42038e0718a0a81df119401084770092172c2e48a4d144616340a885970bd2123c10a82af03c2078c22686170381038e07189cf01de042450640ef809e272c19086af002227fc02789cb13a601242e48a23025a283423b80ee825b038c4e781098126010400189bf13760c9434b82fb06b20dec51040e38126010400889ff13a6013c4e580e3141a11dc08484f11422118450583210abe127c28d849c821300444ff804f1396038c506847713a60c3424f85c914460124077c48f140a00444ff809304a604644f140e38126010434b83370126010419282fb076a1a5c001808d06e60db2049c01113fe013c4e589d30092000c4df89bb13b2007c50280650b9617242e780ef147e176452c89e30126110c2388477141a017c50580ad140e0c943b3837306f60ddc1e8841501c6273c06e8087015e2b8c25581630aa2063413f823113f1038e01e836305f102b600f83170ce1024e4e9804f1396012400889ff13b2007c50280650b92288c2e58a3f14ce05a42478a0303c2078c1278109141a02b450382df01b628241898a0b0cfa0b9c4fc8349031a024c4e289ce815b00444ff804f1396276400f89d3009201942e48a2314ce280c09689d9002227fc09f804f1396007c4e98a05009201942e48a23091e299c5018109141a057c4fc85cb149a08c40a8844905060534155816903c226f412789b903c6111430d81c1010e0fa407184970b8a09ec2e78a490bb203bc505843f063a0fb41e6843501590a0e118800308fe173c52c82830aa22bca0afc00308fe06342814109802227fc502804f1396274c02489d9003e) (ReplayFast.packedGroup 6 0x104c201812b025204f452b8369009e00a4249833312e20cd41a48818866704ac0948a57066625b209ec02d009e04f40148904868f0044300804913420df445c43338a4e16643268990848329cc28f404f90e600a60168129025600a4027885710d6295c42f89d5149a1a042b084a0809f15844e8806e805300b42b084630252013c24e80bb0d021a1c51f8a4d158601bc42b885b0052078c1758a9310be0e7c441803f032b090407f404f809e1a04250404f88ee04a40958a3f149a161c2508687158601bc42b886110b6078c0a1885f007e0062016c007112200b44a38943126a0654432801d064201bc2e58ac3147e29343438565066624e42318a93009e2a141a3894f122211c4239895109e6050c2e9894c866704a40958a57066623ec00c84650286127423b8910832b00b44a38943126a1594448800705420a441a6834f0282050c0e588fb12220654013846508ee1ad4362849d0d7e1a040488a3f05d20c9c49c434f805a251c4a18935000e0d341a78129025600621a7c037006a00cc49c88fb0cfa23321a6c315069a0c3418a831b1272057c49e434d806e24e21a3c4750ab21272199c043008223ec01588cc85db04a40958ab082bf0d6c17c402d825204ac016801902820a4415081cb08b2050c016815f000e0bb419984d50652190c5454333828624440a088fb05220a840e5845902520a5c201829d09a6129c0f985670a22144c49a826d12a203fc12a88cd04621b62198c51103e50bb6448814105220a840e5802d02be1afc35a84ab01221b1c1c683251515057e094812b090101ee21f8828805b01ec49c801b000e0a84148894302be12cc1988865006a00cc0e588fb119a135423783a306820bb432a85c3005a24d2198c15f000e12cc03d837300c6250c49c88910806103c49e8a8b06920cc426a88cd008a0eec0aa818987461dd20afc94300f624e4448815f10ca0c5c0c4893d06920cc446681b905cd0cc618b801b007e23ec0dc8776831301ec49c894302be219418b894d0036001c44882a10522102414b8189007e072c47d846f00de172c51f8a4d15c20ba41758a8902a2253c1a08091073e089c26a84570a3a292c2b389510b261c24252871e831301ec49c894302be219418b894d0036100c20788cd008a0eec1d1806f0b9628fc05684430312060c48885bb03ca0dd4456418986521dba0afc94300f624e4201840f006623341dd83a302be0ccc0c4894d05420a5c48881f7018a22b40f280790eb5057e03d8939128600cc46683a3081e100c1dd8891127a2a2c1a480790ee901ee003889105420a4402181cb064a120c01b88650082100c207807b06b62ae417a84d7029f14441de407b928624f418e806f0b9a137c49e8943087e1c743cd80910709001e19880071296224403d8939006e219402188fb0036250c0a7831d127a0dd44568049075d053e01b8865008623ec0af814e80f7001c448894b0662119c03d81bb11f600d401f8865119a250c18b80ad037316f432a407b8806104c171836f000e22444a5834f06620a4415081d100f600fc46682e30806103c277894280f7100c20982e306de001c448894b069e0cc400d82910542074403d886511f60d3c233814f0c12293c1748095862e250a03dc8fb0066233403d8231126901ee148829d0371001e003829105420744198834712f20d3443d8035036e100c209836f113e025403d8373131a0d243cb830f133902560038331069a21ec01a890905220a840e8834712f2227c0f186070bae006c0db803311b626cc1d882970806103c2cd898d06ea17dc46081df012a0eec17287868b3701f434a43b18cde0e8c4ce434d800e0a4415081d106620d1c4bc889f00360ec4484803f0b3626ac18c85e306fa26cc239860d0699178e003829105420744198834712f2006c44f83b1121200fc2cd89ab0632236c4608049010a26722cdc9790b36174618b899c8b37166c2e58a3f11b625e4201840f133a0eec17383a306922634194879901221c6a1d8c1e30c122b0c03781ab06260ec21a3c01b008600dc02081b7121221ec46d83470b37267403781ab063a0ec6460834d86ea26321a3c5cb149a05344b34007866201dc00341b984861e2a003c29105420744198800707620d1c1b981b8812b021c04a41b990e606e414882a103a2104c201836d10de0d3421f879e868f104c2018857006e00d4019836f036e0dcc1a3888b112a100c207889909df0eec1d1879c897b0e8c40d43b1800e0dcc1d843af829e0ebc30443b180c6001c1d0c37d01b904f60af89d480970b6c3c940078096075c1988007003604f41d88857006e00d444a81b7111a119c1d04469949a18921d8c1b9040618943458a4d1552053c1d88043006e217a1d8c86b006a23fa09ec07710fd001e1508297009607ec0eb83310036001c0db813d08d20e8654489cd0c0d001e1508297009607ec198803f025604a452b81d70036001c1d883a109790ec6095812914ae0ec40344007825604a452b800700de0ec62e585cd147e189c10181b9112a222c23380ad1131001e00383b1097913161ba8990897b22541898375112d0ec60dc82030c4a12f404a8375068d04f600d81b7111a080c3128629097a2b0c0328007012a0d34262404b86620a4415081d1076206dc2f18639027a217c025869311f1012e1d88639027a)) (q (ReplayFast.packedGroup 6 0x246a06bc06102f10326209840906fd00b6013802d00b62162022c1dd152a1f3a005c00b01e500b6432802700c2218402f8857010e011c43381db10ba094c2954027805a035c013402d804e00b40a18129025603240168159004e050c17380070966104c201836905420a440224159804e00b40ac8143025204ac03c801882b300b4150829702f202e40fd414d913606d448340af82b2225203dc1150a7e09ba016c02d0186009a016c291054205340e5807b004e00b40038189015e197c0f18207036a0bc44ea8609149e0bd42f286a085eb1b4417342f1917a076c491420791f2076c45441e389660a442018af71516134c333833115c502be0168189052e0a840fa8291029a072c01380070806081c22c86cb0d6e06d4048808f11f222a436a80511516199c05785190c26078c47c85f5120d081e1508291029a072c01380070826100c17383690826102410342e7825204ac01b8018840f2bdc1bf418985420a440a681cb004e001c20981290812100c095837f040e006401b8188840f009c14b82a103ea00b4447888903b601fc36141e395c60cc4269418986d22bda0acc1b511fd053601381290256053203dc027025204ac03d814d8282032601a801880f7246c44b8027005a0a841488297039600240da80c303ea22d40ed875300f21812022c1cb09a900a60c984aa804f0114014802d025204ac01381430032006c03d889b10ee26240648a570082241c46b81b502b201bc2e58a4d029a258a0acc31d13310326014804500f621dc4ba889b13120d2418981e280f704ac094802702860064022800705420a4414e840f00f612cc55180c90306072c26a84d315160bc457185d50a62053e28383a4819312cc55184910826100c14e840f0ca6140c547853306d20e9428384d080f7032403d8045029e04f609e89710626261209ec317063a25b203dc02d008a04f4209840301920da40ac818912b225544ae834900f5062603785cd0c4e0b6c38c87ff0122081a0acc8971126226416d843f101904f62098045080603241b4802d10ae21bc435834910ce0b6c3ff40c9808a009c204841306fe0c942ea812b0252050c00c8041017205ac08a8120804f011401681290256056442b8861027a032443f81dd08f6053c52b885f004e06d410186250c46293434e806d1511053e437886b061e21ca064c13d061a0114064848305ce053c545413d808a05644378857000e104c0948403081e04ac17a84b3027a050452b801906d221ac01f84d50692216c0aa88730776062209ec00701920bd4259804508260a841488403039604f41b484d485eb0564430804510ae032401682a102520a4414b812b03ee21fc0ee82f514ae0c940e5885f036a1e0a17ac86f10ae104c201836910d60d243de4159805a01140648483000e104c15081290522100c0958159111e013417a814f06d2012c44a80690b96172451f8a230f9e228425984d509a2072c44c81411526006422e88a302aa141c54742f582b2011444b8313029e22520acc1590192120c0a7830d003a00b4022841308060da417382f5068a246c1898916868b01342a987ce85eb2644189897a85cf001c1508129052204ac25984d50956072c0aa866882b300b402280c90906001c20982a102520a44201812b029e0da40ac84b309aa13440e58141003211740aa8a8f040b141c0f94159803a04a409581590282006401f8205009a01a42e585c9147e288c3e7899112f623741a482e71341081648d89170692078e2ef806e82b300740ac891b122e23e40f18a3b0eed056600e804d00d2172c2e48a4d14461f3c48581e312f5053e06481290256295c09ec4830326140a064c045005200b444d88771312248c06483a1135904662c7813c8193013400e8129025607743e7860f0c26189c561820300d206d4189890714ae25d2022c02d0052011443b837306ea226c45e8087135a077c024801d015e176c2e681aa808b120c1508291008a072c0a0812902560ca400c81550955012e00e8023112901161c480070522100c26b81f30652001c26b812b0252135422c80190036114c0a7837305420a5c14e84a70ace012c0ac804506ea07ec523811904dd012e003814f00960dcc01682a1052e07dc064865f040a270449588c508fa0bd2102c34508f60bd40268205115d0bd6024858f05ea184c0438ac31132225418b8068868b247c48b83170f750bd6024863e829f100c207835b065e0d1417a84d509ae114c0a78ab880970dcc42b8007005a012c1c484d6809721fc1508297009605640fb815910c2077443382db0f6d0566148829d090a060c25481590d36144c01f82468097217c0da804b10cd0d36010801d111904f61be88bc805304f41b9802886670ccc18c831f12d90cce437831110d504f609e802980520ccc437831b10e50cce190831f130904f6014802d027a0ccc190889913420dd448288b9036a27542348644866704f4016885710fe217c0da89d50c0e189c3228478827b00a401682a1052e04f442b887f06ea21640fd81df025604a40a080190ebe1c440aa878901220e243de413d825604a452b806586321a42027c5cb00c900a609e804f00520ccc095812914ae01bc5618687068f26842cc8970827b0dcc09e4333827a00b4027802906660d1c4824333911a11941b98089114104f601488990742) (ReplayFast.packedGroup 6 0x5fe2598240810b02144a140e380de004400f803b007200f4007800115861a1c071817f009a06220bfcac30d0e172c51f8007122e032c46584b30912024c2f3892f08ea16e449840e391fe23e423184770935007e0008011000e04a40958031003e0d041b280e302fe01a42e585c9147e288c0db8a8711fe245c0a085970032016c0ca417f825204ac023804d0032050447c40e38022000400f803102fe001c1b283410b962b0c51f8687150e038c48b401f80620004008812b014606b400f858d0c122b0c0bfc069009a012405f88aa803f001c09580a3039206b401888fb11f2013423b804500d2242c2e48ac314461a1c2cb85e703e100060088063000e04ac000801b0046008400f8187006207941b282fd014606b40e48905119223e41db8045121a05fc2af862f03e30df40ca41e591fe066c01b4055868201540cb41e38b9601ba0dbc34106be0d9449e8a871271061e0958186836b06b4051419786be0d944b6417f825625ec0bf890a832b04ac459817f1151061e00d8023004224e447d817f86ca05360e480a2820b29cc055c409052e0a0202ac46305d10046013806300b60374031802700c201540cb829700b60a840fa8047001a001c1b980af0156248c47c8911111e004448b40af8646057a055c027008e02ac4a689ad121622844bd801186320042055c34d154a009c02381030c262b0c03480ab03ca1d4c08280af06320532082c947063224e2081c47b0f9e05a40f288ac80ab009c030806303360152065c9231256166448b40c98646032a055c8bd063222ca02ac02700b6018c02a8947020602ac06441039122009c02d88ad00c22444023800702061a941b9894c82070c3418c893901970d6c5284055804e016c030806300aa197c055c05b00e70dcc06e4055852e009c02d82a100c207d43af4037807600da020c043003900de0e4815a8057032c0388026803b07140ad4007800e00ac4c68041003a25e40bf801d12f2001c186802b131a00dc01a803f10f6236c194899d135606e42c34037800e00ac4c68037065226aa01bc0070056263401b8041865621ea01bc01d12f2118c0a08007061a04a4095802300322674023808511b601ac2e58a3f05d62b841cf819513690076015898d0646001e0038103000e061c02a8979000e0034015898d006e010443d801d020a227a01bc037036a249c02a8979000e011c006802b131a01cc43d8105113e021c06d894b03b602ac2944037806e02940da8927000e0034015898d05420a4414b894b03ea076c06981d102b606dc3a9410380b6230202ac00700c201544a58927008221ec0118103000e011c015898d00b6017c46088f303b601a42e480d30156021c44f4055800e015402b887a80ab015449381b580c2001a02ac00700aa061e02f88f2830b0eec25e40558202040c4ce817f02c2001c0238297053a259c13582530ec201540c689aa82ff040c003890908de008c023800d0252267403585cb147e2934175867102a20e7c46d822701fd040e02085d110f501e60ed825303562a7c0b2404180ae001e003802b01a62632003c007006f00ac06d898c805f050401d8018805700ac44f80cb0056227c017803d00f2230401b890910aa048c43d8021009200c44938967008201a42e585c901de293451189ab0e86167457189b50ace26ea018c1290256050c0308018805f00dc484897908de00bc1c0840308260d9c03c88c10056227c095803110f60c4c024806901c2172c0d68a3f014600e446d80ad133900c61508291025600c406681cd01450386237802f153a2a2203cc02b017e227a01bc02b113e04a4095814100760064023803700f2249c015889f00760e0420984030256015c02d805f10f6230447980e112f20d9c01180a30386252c0ed80690b92288c0da816481c3017c479805b1182015c43d8047006e01e4493802b113e0a8414b80e1138a070c4a581f503b61cbc3ac83050eba041c54d40e191e600dc03c892701c226ac23b8aa112cd038647988c1124e0a8414b829d064a06344a581f512ce09ac0ed82530f5d00de0208057006d01e603080378056227c01d869a805700ac460808d00b600da020c1e310f500de0638006805701041c08413080602341b6802b10f600dc4bc8349061a0cb44d586350bc901061c08413080602341b6802b10f61024052803712f20d2402b800706fe04a40958041003201e42ca89aa80f30d2418880790ed901063748595062226aa01bc037064e0be2015c08d01c200ac0308026805702941c0841308120dfc4b380e1003a04a40f1810302fe061c24f89091356172c2328a3f149a05443bb87430056089c4bc89b511b601041db80fe820707c406b40e183c6127c54f80870092249c08189b3030a23cc09f801d0702104c201808d06da0a5c14e849f0b96172451f80ab03b6252c24481b5091e2b0422789ab0b6e038446d826b05ce24240c685030ec60d244bc42e78702104c201808d06da1ddc4bc80410d2d06d61298966830b249c00e804903c6127c2e585c9147e0614511848f049a06d20c2c44308ee11f44d589bb030a0c9430a897883c70c744ce41b5809204a402f811707aa000c2ce89668207079423d85dc815704fc2ec8a2302d20594055844f02060fa20c4c31f08ee12ea0bcc43702750566199851b12d903ce49e89910f9e)))) (q (q (q (ReplayFast.packedGroup 6 0x1eea006c04b017e0014018800d009a0124455400d852e001401882a103ea006c095812900420064176804b0002001c132800d1166245c0ed86d6801b0504000800704ca0014018801b004601a42e585c9147e288c0068029068224041748207025900a600280310002001c1328141001a008c03485c914460a5c15081f50906006c031812b014606b401480e105fe081c361816902ca129423e824d0a9e243a006c12b11f2016400680e08043012c000800704ca0014018801b05420a5c095804700be016c0fa802f0cbe00840e480a30682015401180690b96172451f8a230d3a0ba4221816900da24aa02ac8eb122e25ec4aa847b154100be0098483096613b422e8303005e129a010c02100aa25b407980230c210086095890b12f600840708069035a172c0518a3f120501560958055035a028c1a080590f9e18b4307405991f2245c0108adb1201015602288f901c2245a025c02700c6016c06e403b8042008c095801f009623fc1af814c806f060c01b402f88120a5c53d401f865e057a00dc005000e006c4a1831d062e24f405789388037250c00d805b115a00140188911009a018c00f88910d4a01cc4a6401f80360a5c00280310542016c0fa8013122201340008483000e10240c3826500d624e42e585c9147e288c5498103129e253425984ed08ba13cc140401b800a00c4488804d0002001c094812b004e00640c38265028224e447d846f012a007a006c341036900160068027007a001449c8095001a009c01c8005119a00ec47d803d127224d433e89428023120c006802705420a5c017837d03e9002620482971495001600680270002018c002816100220134241803b007200f400d800f000e04f40048055119201a407085cb0b9206b451f8a2312021f3c1a08af711b9015601e813d009a00ec00d80070c66172c2e48a3f14461f3c02a80ad05d224144d0834101c206b457b40558076001c221846f02d2242c0eb802f801e0a4420184b309da041426880a109a5002609e804d000e234447f8633068a019c2e4897b12fe288c259845d09e6260423e858f06fa22ca002c001090600341508409052e103c02a80050652297c2fb84a702d614fc08a83d6800b0034013803b000a00f400d802f00ca01bc2e585cf147e2964004895500b223f2004c00d004e00f401c803b0012103c20183bb00f623fc1d182db087e200203dc23105b6158a032c971120a25742378162805f00140068027007600e4464803d11a211bc00d80070826102403785cb147e29344808a89068206b457b802e801325b446a800912b219f44c24055800a0034013803b007200f400d8917119623e4237806f0b9628fc338891e805f02fc1bf401189060034013803b065200a2002c005062e247c000800d061a29742418027007a0a8414b829d027a17dc253807b02d500160068027007a245c0068027007600f447f803911a20004186848300360a8414b813d06ea17dc4aa84a7116605ac1188551035609344ed4001800e0044000830d03da01940008011000e0c340f68975062e2662000c0010112248c0268011128e00144ba8023000e04ac017800d00b6015445e8069120e172c2e481c9147e288c0518a67068218ea017c001002204a40958085005e241a042c011011200044918947009a00144ba802300d2172c51f846f00aa00e404288d6811300040088947000a25d401880390076235c483846f00de26642e58a3f01590216338899880ab00144ba846f004604ac00fc06901c2172c0d68a3f0a9a028a002c007025600f41b280a3035a072448380050062248a002c021009a01a42e585c9149a288c54487cf088604644d640018022018c003812b0002007c00d8023004200c40cb81e501460de40e48004803f0004008801f00aa038c018803d06e625b202ac011003e0154018803d0076022202ac0110002007c02a81290256021452b83790012264449e891b08ca0302042c9170126013403489390cbe032a02ac007032e0234091812b001a011c030805b014602140e480af11fe01a4429891701de22ca00fc0010022001c09582e300aa007c006804700b602141af8373014606b40e4806901c223ec10380ca810b24f4042891a803f0154000801f01c70dcc48d804d01c60dcc1be8085916a18442cb401f80aa118c17180010022007c488893d009a054401c808511990546003835f025204ac00c80a3028206b407088fa803f024c32f801f009201a4065c5c91586288c34385e90195007e455801f018301342da409380c6029400f80c108e6246c026815880ab00c4008803b0a4e0004003806f0b9628fc5268055012612cc1b980090b1a06b426a40e386e624f2049c0310076018c1508297012607ec0ce80d6812702942cc801f88261024201840f098a231a000c0110002007c01e80390076038c049837d0112149c2cc88dd0372161c1a3408991fe1194044897a812700f401d8039000e024c47f88d11166119402480690b962b0c526868702a2126c11b847508e625fc4c0818912f5024e01e803b0072003c0dc81e30a4e293423182eb073e179c25084750aa2024c46488e102a2089c27f8aad11bd024e25085510bce11d42cc8a4d08c60bac1cf8491000e024c2c3819502a2089c0038291080626941a3817f134d0656485890f121a062625984f31545) (ReplayFast.packedGroup 6 0x15f420882a5080e10040a0832501ce12842b2855b1351039e4b080e712d504de16282a9042a0b7409b864686f70cdc52941c38386015217cc2f905b90de620583ff07710dc606d80d106d50dbe330844086cf0674574813886cb0874360434785ae28d219cc4c906710ac6158813082d316a40b442a1855a0d1a049c1a9012500061508001097e0a440e8401f8c42007a024c2b300910d7e159813286b70a2c137434785660d1a0a1c0f502850d5e203841106fd017e02f830a869f124422e434d900a0f64405434980d60c2a1a3c2b70f29087e156813282870e6c0a141cf857614040e741038282040a04ec09d0031050e10f86848207050c0c940338066040a07dc0fb027105ce03f84a302e50d161fe83a4866b098c199cae9011104de1668127026d0cc6284845c865f0cdc04f838914c10cb6213843d14ea075452083ef0516139c5254231884e08c2144c02b087a0a242648a74865710dc50d86b10c3a04e42c481e902021112144c2ed00420a2c1404261824a03c4144826284bb109c1f781f283c313fc130413794361394226813703c20972138c16d017207d2111c21506450446088827082e705cc0cd4109802a088c084415782ae01f40c942e7842a097e165825e850b04940938704821b0434173422b8a2a1b0209ac125050a08ac09a4329842a09820ecc1d904b90c9624684f68647067c15783ea837f18641f5822f037d090642482410f49081615e8204815f09dc057426185620984131431d85aa10f400284e10b3d0c4e29b8664800b10f422e800509ce167a133c2b104c628dc1334305897e13f42c04023857a008a17cca2d04c506de0db84c685eb109c198426181e20982178c5110ad50bb621483c103e6132432d42318a220752115c231045619640de4285855e0a12175c22d03790ba6252819a808f00e414d8046829b0b540a642e78446011a144c5eb0bde113427d846a850b17ac2f8844d0c360a1c11481bc835f06bc14442838a120f3a0b0c2cd02c1099e078848a84cb142405142638562107c078813081130b2c04440438086057212fc107086a097c1f3813884c328dc11d4259855606fa051c4e3014500fe123803f0489093621b82d1027105e616881788483130c41442378576112a103c0ad101907061cd841482c3286c30e813703ce04040b0826a80f7058403d411982320702101c19f037907c60f2880c83d710941b34187859a286c30e813b03d610b40c341ed823206f200ec5f90bfa0fac30f801c83cb05a442541e38a4607261c8803d886a00f20d5c4e1035506e614a814501c206220dbc68d0d0505d60888174836b10f4525828109c200120d5c4e70a01067615b8a24832f0e64298850b01e506561ce8414831310f4015857f1495061e26c8a4a801b058400640ad815a21220c2c1010271060e15682ab0e1905fe20f813082d3169c42340fd8a2a03f41244163948a212a0afc539156e07ca0acc33d09c208d2069c0d307e604ea08bc11702410546252857081a7049c50d861d01a611320a6c5390d31051e110850b048d04f621e8a4a825b12fc53a4123892e046630d85f0820b023424b40cb85360a3c15080ca820703d400c40f384420e92077c245048e00fc0ad40e38dea1172070c2210a1629ba069c1e704b204da002c5490009032e0a3864f054d030616282c10e7100361f3800c815f287416e40ad8b5a211a051c4e908b902860d28338812b10d409d409389c60ce2044c107010f10d409c408581fa0efa03dc4d903d101e610e806480e714cc29e845c80db054c0ce406b88720dfa01dc42f007501a62398acc80cf0b54236406585720eca031c04d070d012e159804a806f0aec01b402d856e00b2015c43d0055016610683d080ab010c0ad404b8842152a024c421088e152a023c16d156500f653b81388017021c012800a80770f64514403985a60a0a01bc51303dd00be15c837b048900b621181328057139c29a835c805314dc2b54023899e0f02010c53504cd007e1608201033e0b74144801d849e079a00dc03503160072008c35706c21052006c263050a0982003c425066e19b2002c54308b900060038413054204a4204829702560004015802d10ca21cc0068859003621bc00f826510d60c3c010886103ea076c00880050da60064017837e800b0034010801f0036001c094812b002200140a08022800b0004015801f000e0034010886510b221840ed801b00220c0c14b82a103ea064c002402386060062008c413081200441bf4021800200ac439801b10de007c016800704ca21ac1878031006e00e442f885b0cfa219a00fc001005621cc00d886f10ee0c6c432800d10b200b4003812b003e00c443081db06e217d4435860f06ca189c05181ad0405007e439886f10ee0c6c0168403081e00f401c886b066a061442d401b80560004069802c801b000401580bf00590016094812b0d860062000c0050002001c20982a108120a5c0188021004e016c0fa802f06fe001401880070002003400f801b122e0c5c48f401b8002006c006800500620084013805f00b6001c14b82a103ea00bc00f803b0046011c0148317068a25ea014c8ef00f22572011c8ab068a2312010c0bf001a0c3400381ed00420dcc09e402188261024069837e801b006c002800105420a5c006803106520dd40fa83730cbe)) (q (ReplayFast.packedGroup 6 0x13520b3c115095905962888a1e82bb10ec189415b84ee0b9a0aac54701dd04fe13b832880fb01f40aa819281fb0f740f140438086294407e411d8fca16bc3f8411b83520ce208bc3890d3d03fe2a3854108b903ee29b850701d603be21d835c80c7107c078806281d7139c2bf40e784ae094c4fe40df93c209544ee40d98ef21dac2d7877c81af0aec28980ee819f0af41028a4109961172066c48706aa290205dc4b30175002e0ce800b005903261c8842f078d031621980fb0881030e21e833d09c20dfa05fc43b0a6e0d7204ec3230c91026614d828f0485022e04c809c804f031c05f8026810b0dbc1314083820e0722037c5050ced018e13183b50755015e1c0835280ab04e4574826280a710a411b40518576091a026c21504f2148c12f404582a60922021c5150109010621d8414806b03fc08b403388a6135200dc51706c9000e1c383010036000c3b9401b861a1044200803300860114020803500360364066836d14a2020a01ac30d0066010c0228003006a015c15184110532050402680cf06e603140fd808b01ae0064028814304e60e24528811a80a3000c0ae404d861a00cc02180450082020c18680330086011402080030afa10441528407053210040a08055070e076c1928489145e059418d894501ce013449040418006030c1518299028225dc1c38a5103b6122449289af008225240fb804d83ba1d7a020c0d900061044200804103860db2021c04d018600cc4bb8407028210042be8411054a0c944d881db124a000c0218227038a2592026c033061a0c7c1908051009a15542038141080215f420882a5064a26a2026c003028225cc02a838714a206b40ed847109120d0402989a3070e11c424c804d14a20d040018055035a1a0433f868b1446018c2c280030192263c020806e819303240c54053830224b425881b701d50146019830d0afa104415284070802050422f849503b60c940c0897300060a6414f80430d4e014c28a826d12c226a412a8764808b00cc061830d000621e443680430d4e01142308495110a14543bd4045828200cc43681db10c6101c200857d08220a9419288870006010c113830d018621e40b38871008a1a3c52c88690ab6095413f4045870e12244408a510682000c02a81ad0192161443e403380660c4418a831910ea05042bd857d08ba12240ed8003006a056c0d689871346031406c88bb128a248402880448067000c061811d10f2015c01a814103b60574492803313160c3c4cd4033827e089c16f82a30822031406788bf113a022c02880190066037c46c800b0746266a0edc57d0af60d3a001c0030afa15ec0a0834e82cf0c6c43a406f928217d43e7899306fa22da029c45f08c226dc06489948007030c00183850add000e2be857b028211742468003018624940378299053e09b44d882550aae1fd2001c053092601bc2be8411054a101c14c8401053e05040018863064a09b4443855b04aa0e1c2448881080e0504200857d08220a9419288870af2164c2b787fa8007076c03780530926066c2be8411054a101c2008141064a059c4948003133e013419085be83b701bc1c38407028210042be8411054a0c9422f847103b6156c0fa849912421a1c19084f483b70e1c23889a90642076c2938acc83eb156c5628afa80df014c4348387090625940fa868715862584190806e83eb0e1c241896503ea12842b0896083eb0c844b041c58aae16ca0c5c3751185060648e8919019224a20b3c57d0aee059a073c0e71345059e0e284d2823b0c5c4cd40eb88be1262061c483070d014e2be8411054a101c2008141064a014a041c16712e60c444c34053830204740418053061a062c01a8407081a050402b83d70ece03ac061835682cf0c5418d896e81d70c3402b8407081a0f5c3b3830b08e20a8c208829f06ea047c075801901161acc0b38315130623b448c895711a60f14125416792c226a42ad816682370a8c14c81f7053e09b44c1891912ae24ec08d897c82cf24844a289611352268c4b9825503ba118c562816683b715642b2896a831f1e9c3e4820110250596151829903ee0a7c1368997128224744ad8993023709540ee87b08107062c0c7894903022494029811d010624944b288f1061a046c1be89af08f6047c4cd88d904960f0c1e282731361046e492896511e2094c14f829904d60c3415181f501ce26bc08f88d9023611ec12583c304e5046e2bc87b30b2626c2073c57d0af6050405dc48908b9020e0ee80ba80a7063c0c0818b010625240738a2312ca2494029811d11e1014e02982530f9e059405dc1db135d020e0738a230316060405d811d010611dc2fa811b00a61a243e788b106fa25a208dc8e9114e046c1c288f6823709540b381dd06fa23d2041c11d0302239448a829f053209ac203840d070e1234499892107ae0f1412b80830fcd02ee5118299053e244c49b847704d2239c1c2826d12a6095449b89530ab6251405d893b064e1fa205dc0bb0236233a1c2c57d08220a94203840102820c92073c18b031e19fc0738949126e18f44a240e78cfe039c1c243878afa15ec0a0845c870b063c2be8411054a101c2008141070a0c944d84385831e06040c589650afa15ec14c829f02821484136838508b9076e0ed837d117d0e16492825505460a6424481f7135e077404187ae81cf) (ReplayFast.packedGroup 6 0x1d243f880fd009a20cc2c587dc870f20f43d2874906f61fc20dbc7a5108e1fc40db87c4870b0e140a6884a870b02f40f8437b8666012a1bcc83104c61f62030caf700c106a610a81a883db02440f6804a813b0b0c13b8215013a070a09ac421012204d402443758402003a1b9c421043d0dc619e841485cf0f6c0e441cb8572083c0a981ca84eb0b9c3ff407b85aa167c03d8274800b1434002436f8b521ffa1b6c14d0fdd0d963d8836382461e420e1c2ab0586070a135c26b10150b4e3288004834f069c16940518a260142195c32b0ffd0d86522831286af1c642d8872886ab1e4c2d887a686a71eac2d4879285a70b4c553434f8e7e16a43a843458e9a16c439f43398fca16c43fa4313862605a42d8884e860b012c1c1836e8233012c048811883a30adc1b3802d01da0234123830503a10cc62838016865b0e0c4114253884a094a121c57b0485081e18c8206829f0c5c2d140398a66053a018c1a10071000e0188002826f09dc09b401f8556007a195c5b110550ca616182c50e69041625f8104864f048c39643258b621f22191c58b0fa90c8601a81ee80330064515431f832e005a18ec2a1026501062bc804081330264515420983de08242b5431b828a15aa042c41d07c20212125c1fd052602fc29b824a86330c642d885af10990c5e18b85a90b5e21420aac4e702a90c6640985ab10290c5e40b85a110290c5617f87fc8627205c2d2881286230c1c17d430f85fe208a125c24b04cd0c360cb82fd8a6e03ac07742fb851200da176c0ff01dd06b621481ac85d7028c08d40a186fa028400b41c1825207020c5c27703150b9e2d7882c85c30ff433c42df899a005a104c531051101d6104815300ea13c2151c11305450a9641d83e110450a8e08780128397072c1b1810a853f08c417884c900e50a6e039856a85330af417a406f88360f84172844100de0d4a14ac61905520b0c0cf82eb06450a26265801684ff09fc40440798a2601e213fc5a9108909e640485b1108109c627e83ac83a709c413c400b83a6002a13cc1d308a109c60e983d284db074c2db426b8b5e2022134c4bf024507662fc85fb07d618c40ec40d1887a0a0429780d084cf00ac06742658732005a130c07f01b9097e07781550011001e21d828b0522292c2a2800683d710ec1c984270aee29041458291000e12e452541d383a607ac37b424b81f60d1407541d383a61b9a0a7c225029d074e37b85a903a61c0a0fcc53b0ad5074e0e981f90a6e092c07986dc8497074c37b85af0b52097c12583e105fe1baa0e9c6f70b5e1bfc13086f70b521bc43778703085e0f6412586dd02be1b840e986bc84971bdc35d826301e217bc32e824a84c31bdc2d4870303f20bd4288828d051629bc068425f8e0607f414586ff05ea1bba12ec53b0a62005a12dc08d097e045a12bc3890c1503ce289856a815f0e6407940098af2292c004828b015e105425a8a4083c3085413c81e083bb10940ee425385de0e341bc836884970b7c1708419075107e637f85af0ded07ae37385b10df5077619b866d072604ac09483090137026c00982f3077506de13d81b680cf087403341db810204820e9c2e1020e0f1c331855d0111057e15d851302bd014610e8050839f10942888379077207ac1ca84c9002d016e02d8a5c8073082401c402f8946054c50c802f034a142c00b41b5896a005a003c00703b9046e003811a8177001c05d40eb800e03aa07fc00701fd033600380cc819f001c06740fb800e03ea045c007011506b600381ce8357001c12e4189800e0a220c0c0070659051600383308283001c1924005800e0012081c007063903de00382ec8147001c05140e7800e0992071c007035503460038188817b001c0da40af800e29ca010c007004101ce00380728137001c07b4035800e140200cc0070135005e003845c80270064003c00702061b22007c2a9015d001e05e800708b2115422d80e2800f0514068814106c203540078013002e001c17d82ff01ce053411b8034800f05042bb814508aa004c177830b000e0a5c0fe80e68283051400782fd0302039a068c0d10282045c21480bc8283050405e414583f202f41b8814181a205040ff81ac828305140a081d2835b039c01b86e501ce116422a845b0dda076c52280e3835a038a0edc6d70dea0b0c0d6814d0da21ae436d81db0dbd039e37280e7049502f622c845508b602f20fcc0db03f2083c364424b88b2115422d80e2817b02f407141f981a211640fc84d482470244091804a83f3116431b842909a505be07683bc817b1bf42d786e480c305bc05e81f8800701840014243872a0dea102c4d900d503261ec80c881fb0b2c07e41e385a6078a001c0030b810596213816480370aec00d40cb852a032a050c4cd014107ee159826083eb0b3c19541bf855e06fa09ac2b302690076164801c803f192c00f4109825204220f1c20d04e1001616a8004836b0b540da40cb8546032a08dc43b14da046c07f406b866e0e2403541dd887603fc14040af858a02bc04441d3857a074a0edc277009106b60d686e4838b0ab4210813080c70e4403141c384020b7207ec10701f906de1008048835b16a438040e78b621be206fc1ad01ce037c4ef40e784b6039c4fd41ad9402039c4f0410380fe040a0d4c52504bd062e10a82668303116417a8231057a))) (q (q (ReplayFast.packedGroup 6 0x1f0a01fc38300dd000e28982bb043a14fc0b3803f048a000c2b6406d80da1ee205ac3250f6d02b618b8429015708dc18b40a784021c3a04dc2ab0402080a03cc5b10fbd01d62d487cc80db16bc3e540678b5e1f8200dc4370aea0b340cf82af009617ac50d86b1089a09340bc82130432085c080826f0a42162426e84db03be006a032c4250135015e197824305bd011e19b8a3114c100be40687dd008e08340028207029e07fc017874b0f8e015c1628005001e20fc09b8726805f0014103814f029a011c107820d0e92049c2b9802e80af05343f94047800a036200ac14f000b001401180148037067c157811903da05e4260814b0152029c0e94005901a1d2400287f10036212c02b882908521e943928065024e0b1c2ba82ab04ee08540d4883d0b4e211c02382dd03f620cc28882310ad6132412e40478c8e192422685ed04c620cc0b280ed025e06c403c40058036015c4148429015a1d2402b8829000a006c42587dd0e4a169c423829f1066098c2f58a1b02f20934052810100861de200dc00500ae018441440058e92006c4258575000a015c4148429024e02b4017401b80ae20a43d287c5008e00143f88749033e0b0c1558189108e09ec0e186471436034c04480a5008220f2002c7490f4a1f140cf804705860aac02b88290852049c002884b0aea1c9400d82dd03ca02b414f87dd1066098c2f585f1089a186c11480ce80371e94023805710521c942ba8127033e0b0c15584290c8e192450d844d0bda18640bc824d01ca033c05380a90292019c15d801b0cae02d441940678f4a0aac023819f0c32033c2f683890de61f743bc80ab045e08b40a5822904c601fc046804f106618dc03683b71391019605687dc800b1e943e2819f008e0aac02b882908521c9400282bb003620cc20f80650bd6185c09880ed0cae29040a480cc80cb0014033883d086a087415d805710520b543d287c5033e011c1618a1b00ca0582002c05710521f1402387a50312211c16182ab0fba001413e82dc800b015c41487a50f8a011c39287dd02fa20f421a82d5033e0b0c32386491436061c2f68139014a098c08080750009019609c80a50202019206ac2f306d1033e12c825b0379033625f8258816b03b40bf40af85ea1444118828d051629bc2648021002e28d423f8568815b08dc0f240ab8bda0d7c09783f10529027621484c9142a075417182708127024c26482eb01fe143c0574093812606b4274811a80f710ec2148577066e0e2402081c1016e022c34f84c901c60bb203cc62b0bda04c4097823904760fc40dd81b3037d010621d8429066e0e2430580c301d603fc1cc80ab0081018621e80b900c101d61c480c3087a0cdc148828d05aa10a40a0826e80db275c06a89c2800b19242f686470c3a286c21e83890c16030c00287bf06f2067c21a8185087a0cdc16a84290aee0424066800500f60a741128194800b10a4066800505a501961c4843d05aa10a430580cd04de0894081406189d6095a02bc3410029011e10087a4808b09a401b4015802a20a2021c20d008d00c605b8012802b02b42c88015029d00be3e287a50fba02743f84015802a203200cc4cb0031005600a87788033144c14d4015815a00bc02180310e921c943f88169002a033c3ee40158a2601d400c8045002a058a021c20d00fe0b1c1428575030605a43d287490e4a024421b842106be17ac2f88a1b0a0a093409d8101014a011c3f88107107a048407680650fba00dc11b83ff15ee12fc10682ff060e2074021883300c20b9402b834880cb1084048835f0bde13ec2e38277042a08e40d78048805f01fc0568169016a083c3a487250f8a01e43f880cf0fba144c017806d00ca132c2518221002d033e14c8833057a0cd409f883d09fa068203cc2ad041e0af40b980790fba04342f585ef09f60a64067883307fa0ffc0788039002e0a240d281ef046a073427e84d9029208fc11e82db050e07d2086c2bd038a098c0768833084e144453c83bd072a0a2205ac2c70aea1e9439287c5033e08040918135097e0c6a058c1a502b100be107807f005d00c6105816d021a02c4018402f805e01b2038c071002502c605a80b100fa004a0d0c1f90411006610581a1003102ee05d8a40863700dc3ee413d83020bd41458af70279013e136804e82c703d407c801281a7286c06940fd806e144c26580210ad5006603a8018815b02b440640c1829a081a056c0c101fa1c940a7828508921d2419487c5015a1fc40b1883d02aa081c0fe80bf052e13841bb81cb08560104125c39901d5072e29b831a82c721242b982ad0112041c2fc85ed06e602343bc81cb0fba003c10a827703b104de156827705ba191c3248a1b0bda04da056c14d015904de1318835026e057207ec80d04821c940b187a502461f12060c80d01fa0cc439280c10496212a188c197062102661078098849710e41258155036e20cc42387f103c21f74071835d070f150407f828914e9038e27080e301d60cfe07f80ae8133054c04c41b7857a07ac26581aa8347068c19f40c18e4a03f4198884b0182291407d81b6870b0a0407183a6826f040409c83f3026d03ee0fe80bf01f60a2c57b81ee866305f442540fd870a1c941c380fd1096099e15e802b01a2099c149839b14ea0cc40f7439b87fa132c144858300420e9207ec83d108e) (ReplayFast.packedGroup 6 0xbdc1a984bf0402048c417829f0ff2003c1a7403b803616c4022803b017a1fd201dc01b0b6201143a68729003e02242fc85ed142e03b421e803b106e162c0c087df02b6003c290818f06ba0af426584e7035500ee21e80890bf61714083833500761f7c29082bb070a0d72022c01b003e10f40c4814d04ce04f4194806300a20114023804d006e12fc03683d901fa14840e4810706c61faa036c7a102462092026c7d70fa20dec3c64047809a17ac2f885ed1436186c32480890fd61e443f6809103860174119809a808b011c3a280450e65018e19487150e421c1c053810707b2003c0e487130a4203f401b405d87b2018a028c7350f6201b419a87c0809b098c3f683750f41011e15683290e761d1c041873704ee0be201cc52101e5006e00f842f07861c643db80470fca0134094873f0036050c3ea87ff0156162c028821d07fa04d401c805d012e0bec0b1853d02ee044202ec5130f26035c0a581510ff9006e40b82cf02520494371805305320bd414f87930516006c3ff4053902e15d4094841d024a10bc1e18803026a0e44131805500c603c42f585ef0bda040427e84af0cba19d41d4844107020d0c1b78429013a07cc039828d06b5013602380bd0fc9011e38c81250f6e007c164873f0112041c2fc85fb0b8a013402388170aea149401d88030b160a643ea82230f25011e2fc85ed008e1ffc133810c809b02242fd85c5020e10bc4098523079201341918802808f02bc029880304c61f5200fc14f0182007c0ac831901c6057404485f90bda011c1ef80b5011a285c41080ed0102036410784a502420174174408d816a011c1ef843f01c6057404485fb0b8a17e427c8107003e056420e8319029e10bc1e1834d0ffa020409b8275087a00ac1c5808d0162138425f835d0a420f341fa835105c628e406c408d811a0c6205ac04707be007c18c85af0ffa02040b580d9041e0ba2046c14502a20362023c0e302ba02242fc85ed003e056420e8047102a285c10f87cb01da023406c80990fc2046c13b895e808f038c0ae810702b2107416580c5011217ec2e285f90d5a17b400f8319029e10bc2d7802b008e138405a80c90faa0cd440180d9021e05140a8813281930ae406881b90526074205ac20f01b1011e0a7843d085e0d7429083ca803f053c060815f01c6056420e831902ba02242fc85ed063a012c04682750192038c0ac841d02ba02242fc85ed063a023408382cb008e057c09280c50702033c40a87cb003e02d406c40cf829e038c0ae8159083a0b2c15080890bf217b409880ed02be049418c85730b5e1edc0cf83eb042608543ea80d900fe0344145822b024e200a023c14f01820564071815f02c209d420e831902ba02242fc85ed063a023402380c987be0f640648839019e2082064c3190b5e1ff40678802808f057c0a7815d01b601b40cf80e302b20a8420e80890bf217b418e808d143619cc32385fb0b8a17f430f81070596058413a81ff085e11041c080c7087a182c26c804703d20f2c064825505ba200a06dc0e302b2107404485f90bda0c74046815f02c209d40ff814f066a003c40180db018e10f408c416181c6053c02585eb14360224060815c82bf1e4c2d787a882bb04743fb41598e3216bc395414b883a0c12093c42f0242040409c85fb0b8a032208dc089020e049c154800f04ee085408d401f8112286c32385fd0c3e17fc08382c50402067c0e1801f03ce0fdc49f8255087e00f20a1c0ad0fa9050640180850fa904de04f80ce826b200c1ec880882671ffc1c187fc8027050c0094113907603c43f1410f887a0e241978077099a01ec010860b09ce03ac02b829d0505033e1c682ef04a6033c1b583010a1206d2084c383105500c604b803080cb15e421d839302ba043c089810900c902b60568312815702ac189412f856607b2095c32d105d04a618981f080ef109403b4003844e000a04bc0970345046e16481d8801300241ae4119808e182a02ac43300a90436025879280f70e2403d410982560422041c0830e690426212841506760192081c2ef071a0c040e740a7814e1c4207ecaf706b901de094839700ed039615d857700a208740ba81630256069a06ac40507f60ef2067c38d14fd02860b884a3033501ee2128337016e02cc04580d5002501de2bc843d15ad01c6038883707ca206a038c3e307c2207a01ac07700e1000e0368035000609fc40485af1086014c01b8827097e1c8c09180fd0f45000e0cb80cf00f6028416681970aee0aec2898237006e0c4400180290806105c25f803305b20d4c00b819f096e0a9c10980e50b520c9c41740e5824e1ffc40b8719012215d415985f3026502861a780a101c71cfc2d7874e819f0bf418b40a18a2600a203dc19705fa02b2035c06b060e028201ac06d04f2081c1898345019e16c4394807b0656055407184bf02460d542658289006a0cfa071c2bb14ea0c82067c313040e162c401881308320f8c38c807b06560554071804b019e0d52071c4330bda19d42208383062901ee103807b0625033e071838701dd033604f810a81071cfc100873280db01b43d6406f8a4a020a036c06f00d902d6052826080eb01fc1fc406f8b5e1eda036c0b500de01b407e80750f6d01be05a873500da00dc25f82bb0a2607cc21487b700ea1e2438887bd02be00a402583650666)) (q (ReplayFast.packedGroup 6 0x89c0088015000a10ec2d68009006e00ec29b835d00521424075401f8002013200cc00f0182053a008c00f00cd00260c5811c8003003c103800f029e004415c8001001e15e421e80c100560c340688293052e08ac2158019001203d42f0839d06e2005a004c2b901a20a4c1158297061a10f42bc8071048e0d74004812103b609ca00cc2b901a20a4c0158449087a0064038801f048d006604b811f02c60c0c255820f02d60fb2008c00f0032019c01e801b00a216b401b814f005605f405f8029007213840c581450075002621e8021067a03a2000c00100fe0112000c011005e009c00c843900120c1c04f80010712015c16f809f00460daa004c00f040e00bc1c4809f004e037405c80190af600041cc8009012e14c41708115054605ac03e8044802300bc013809f0712020417f80dd000a0042017c09f004e0e240178099008900be04b80f901ea00d401880dc804f083c02240238d4e0332008c00f002201ec03b814e802302dc01380c7001e029403280230022053a011c05901720104166800f0046011c15b8423013e0e241b584bf099a00cc2fc85ed00a604c40e380ed005e053c103814700560b7a019c0a502f20254019806301fe0df4077401180ca01640308041059a011c04f800f004610f42bc804b021612fc00880530bf20254031839901d601aa029c2b7084617b4356813104c61604076805309fa0922025c6a705fe00640a9804a80e30ae40a380ea805f011c0768053003203c403284250a59000e001802e80df000c120406d80061bca033c00310910196001880080c7000c403405d800620f202cc0030e790156001874880a7000c3e9405180061f72026c0030f49012e0018768808f000c38b404580061de2021c0030f89010600187b4807f000c414403d80061c9201dc003106500e600187f0806f000c423403380062042011c003101d007e2b3835c8037000c406401980062034002c003000a21240018015000a0064392883d0fba1d2400d80c10fe1006e0018435058a15cc083818b0236056c1b388330f8a148407682d7068e0a0407380d4802b000c00a4019840e003e001800480130cdc0bd40078a6e15ba001c019025200640078207000e16c442080090036000c00f401b800e006400785b1108205f419c8277040e0024011835505560b041a2806100821f240c780a50386067c069864680130064007801b000e00641038357001e16c442083450656106c21d81550066109c1c981eb036e2bdc0044033886620dc13185ed0cea0bfc038881f02121102001c0930005001e003800f0032006e00f83610005001e0078019101205f421d820700360d5c19c81e11006109c1c9800703e6143405d825e8037204c00cc019003600e42d4803300760bdc056858b006e0c44022882f107612fc1a783530866024401f830e8077006401d8429044e00cc01c85a9003615dc022834f083a0b141c48337061210e40ee82ff038220ec08982a50116098c02a81170c6e17bc08084c905c6197412e83a9071e0f5a01dc033007216a400d8019105e0d3c022803d007620ea01ec43305fe0cb404288228073006c00c80390066050c3ff87d50b1600dc1888719100612fc1a98091086200fc18a40398066006c00c8577007210a438c8337061210e40ee834f08620704401808b04c6045c2f584c91436097401e83d7060e099201ec101022a04e416587e48077109c288839305fe0d2a01cc0330036089c00c871908620bfc0998047084e14441ac4033803607f41458537003202fc01980f708fe15ba019c01b0032099c07d401b801e09fc00d87db148a000a00dc00f04fe006400d80330312209a019c033148a1f0a019c7230066099c3d1403385860804024827706d9006e00788088033003c0a7803303220064001801a803300ec0a7800f006600e40be815d00ca00640ac813f09fa00a201dc14f001e00cc01c85af01c610cc05f827500560bfc27088210706056404281cb107100e601c814f001e00cc0fe82bf01c602fc29b843b00ca200c0ac80550202092c1eb4039829e003c01980e3086602fc0ac802b05fe138409987fd010a072c401403384d616bc421400f807604a401d8317001e00cc01e80e50b1600ec0228317069e010c2d482c5107600e43fc40438786205c09a88030fca0b44037403d85ee1f52019c03b008a0c5c0218511069e00cc081829f007a16a43fc815b0a420bc201ec317084e107440b87fd0fca0b441ef8089020e14942fc803d0bda0e3c0b782b0806700ec0078043062e0a64288823105ea0f0c019804b0b521dfc0a880590615012e01d800f00860c5c14c82f5051e0d3c1a980450ffe012c2f58a1b01121f940f1876a808700ec0228317001e10bc1a7804d0b520b1441d80550072098c08087f90bd6286c09d80a500861dfa026c317102e200c168833500a61f92023c1410ff9011639685a90e3100ee522800e803f01e43ea401b80ce1f5200cc8030b5e20e2007c01f003616a401d81290f9a1cb4161800f10760d3c01c87f9008a0bdc0568037105e12fc091801906a501161c883d9083a04a42d4842f04c603c402e85f10bde17b427e861b0cba19d41d4844105c60e040228429004618dc320810506a5011609581510efd00e61c883d902520cd408382f7007200f2007c5a90e5a04a42c582990462) (ReplayFast.packedGroup 4 0x2800100860834022400180aa00f40928009000a00040eb821100fe01340cf80190072006c1608011056a000c1138573001e07fc00a806d002609ec01b801f001a17ac30b819d005a009404780170292063412c800700ba041c04485f90bfa00741f5861f0152086c128824f03d2002c136804f05ce1a0403489c6802f006401c827b006e06642518016803f013401f806f0245005e00c803904f600dc0088423024a067c0eb82c1056a00342f586ab033a03b412484fd0a1616040968016801b00442b9801900721134127800c8027067c00c80390582004415a804905ba00fc32383891436034c04480a500ba19ac06184e70b5a0c7c01b40098032075c0b54005802a003c103800505ae0342002c03d0012011403f801f03260524002805100ea0134021819f025e00fc0078207002a006401c8337071201fc0cd8483087a055c174802106fe02cc05b801300b5008627080eb0042065c02f80de803f00640b5400d8086006401c8a1b0c3a034c04481e9014a081402e4009801e081c022801500120b5c00f8055000a014400c803900360b0403f80a101c2064405180cb00ba0d1c0fb8107010e148400640098012006a00fc2db003500260218201003d001601e801b0032)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19238 : (runProg 6 (evenMask 217) (s19238,get4 s19238 0) p19238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h56 h64 h72 h76 h80 h92 h99 h103 h108 h114 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u78 := (R u80 (R u76 (R u72 Z814 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s19238 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5733 u96 96) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1203,(R Z7641 u92 92),Z1203,Z1203⟩,(R u109 Z2316 109),Z3467⟩,⟨⟨(R u76 (R u72 Z185 72) 76),Z6016,(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,(R (R Z1438 u12 12) u20 20),(R u113 Z2603 113),Z3794⟩,⟨⟨Z512,Z6370,Z512,Z512⟩,(R u103 (R u99 Z1797 99) 103),Z2965,(R (R Z4718 u56 56) u120 120)⟩,⟨⟨Z1018,Z6562,Z1018,Z1018⟩,Z2030,Z3183,Z5418⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5784 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u93 Z1287 93),(R u45 Z2338 45),Z3542⟩,⟨⟨Z292,Z6086,Z292,Z292⟩,(R u93 Z1496 93),(R (R Z2654 u20 20) u56 56),Z3854⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z6424 u108 108),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,Z1838,Z2999,(R (R (R Z5174 u56 56) u78 78) u120 120)⟩,⟨⟨(R u93 Z1070 93),(R Z6638 u108 108),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2150,(R u64 Z3267 64),(R (R Z5490 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5857 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1353,(R Z2457 u16 16),Z3595⟩,⟨⟨(R u72 Z383 72),Z6150,(R u72 Z383 72),(R u72 Z383 72)⟩,(R u29 Z1554 29),Z2753,(R Z4255 u20 20)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6464,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1924,Z3037,(R (R Z5267 u79 79) u96 96)⟩,⟨⟨Z1119,Z6694,Z1119,Z1119⟩,(R Z2188 u108 108),Z3326,(R (R Z5568 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z5978,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,Z1384,(R u49 Z2524 49),Z3719⟩,⟨⟨(R u1 Z408 1),Z6226,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u49 (R u1 Z1679 1) 49),(R u103 Z2827 103),(R (R Z4499 u56 56) u120 120)⟩,⟨⟨Z936,(R (R Z6508 u92 92) u108 108),Z936,Z936⟩,Z1967,(R u64 Z3069 64),(R Z5353 u20 20)⟩,⟨⟨Z1160,Z7341,Z1160,Z1160⟩,Z2253,Z3417,(R (R Z5648 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5739 u56 56) u96 96) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1228,Z7810,Z1228,Z1228⟩,(R u109 Z2321 109),Z3495⟩,⟨⟨(R u65 Z221 65),Z6030,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u29 Z1483 29),(R u113 (R u99 Z2613 99) 113),Z3800⟩,⟨⟨(R Z533 u12 12),Z6382,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u103 (R u99 Z1809 99) 103),Z2975,(R (R Z5087 u20 20) u78 78)⟩,⟨⟨Z1025,Z6606,Z1025,Z1025⟩,(R u103 (R u72 Z2060 72) 103),(R Z3206 u128 128),(R (R Z5427 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5807 u56 56) u112 112) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1309,(R u109 Z2363 109),Z3550⟩,⟨⟨Z317,Z6114,Z317,Z317⟩,(R u29 Z1501 29),(R (R Z2676 u114 114) u120 120),Z3868⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6432,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u99 Z1850 99),Z3022,(R (R (R Z5187 u56 56) u78 78) u120 120)⟩,⟨⟨(R u93 Z1083 93),(R Z6648 u108 108),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2158,(R u64 Z3274 64),(R (R Z5504 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5864 u56 56) u112 112) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1357 u92 92),(R u49 Z2493 49),Z3615⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z6178,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,(R u29 Z1564 29),Z2768,(R (R (R Z4298 u20 20) u56 56) u120 120)⟩,⟨⟨Z883,Z6472,Z883,Z883⟩,Z1937,Z3043,(R (R (R (R Z5303 u56 56) u79 79) u112 112) u120 120)⟩,⟨⟨Z1140,(R Z6836 u92 92),Z1140,Z1140⟩,Z2212,Z3351,(R (R Z5581 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z5988 u92 92),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,Z1406,(R u49 Z2529 49),Z3729⟩,⟨⟨(R u65 Z447 65),(R Z6252 u92 92),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1735,Z2831,Z4554⟩,⟨⟨(R Z959 u20 20),(R Z6520 u92 92),(R Z959 u20 20),(R Z959 u20 20)⟩,Z1972,(R (R Z3099 u108 108) u128 128),(R (R (R Z5368 u20 20) u96 96) u112 112)⟩,⟨⟨Z1170,(R Z7514 u92 92),Z1170,Z1170⟩,(R Z2265 u12 12),Z3430,(R (R Z5668 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5746 u96 96) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1249 u96 96) u120 120),Z7846,(R (R Z1249 u96 96) u120 120),(R (R Z1249 u96 96) u120 120)⟩,(R u109 Z2325 109),Z3503⟩,⟨⟨Z267,Z6054,Z267,Z267⟩,(R u93 Z1487 93),(R u113 (R u99 Z2617 99) 113),Z3816⟩,⟨⟨(R u76 Z546 76),Z6402,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1830,Z2984,(R (R (R Z5111 u56 56) u78 78) u120 120)⟩,⟨⟨Z1034,Z6614,Z1034,Z1034⟩,(R u45 Z2084 45),Z3211,(R (R Z5450 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5838 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1321,(R u45 Z2385 45),Z3575⟩,⟨⟨(R u72 Z329 72),(R Z6128 u92 92),(R u72 Z329 72),(R u72 Z329 72)⟩,(R u29 Z1506 29),(R u49 Z2682 49),Z3880⟩,⟨⟨(R Z694 u16 16),Z6442,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1857,Z3028,(R Z5213 u79 79)⟩,⟨⟨Z1098,Z6668,Z1098,Z1098⟩,Z2171,(R u64 Z3283 64),(R (R Z5528 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5871 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1364,(R u49 Z2505 49),Z3635⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z6194,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,(R u29 Z1569 29),(R (R Z2781 u114 114) u120 120),(R (R Z4354 u56 56) u120 120)⟩,⟨⟨(R Z907 u20 20),Z6486,(R Z907 u20 20),(R Z907 u20 20)⟩,Z1945,Z3052,(R (R (R Z5309 u56 56) u79 79) u120 120)⟩,⟨⟨Z1145,Z7087,Z1145,Z1145⟩,(R u99 Z2230 99),Z3357,(R (R Z5594 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z6000,(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,(R Z1410 u92 92),Z2575,Z3756⟩,⟨⟨Z478,Z6272,Z478,Z478⟩,Z1751,(R u49 Z2895 49),(R (R Z4679 u56 56) u120 120)⟩,⟨⟨Z969,(R Z6542 u108 108),Z969,Z969⟩,Z1976,(R (R (R Z3104 u92 92) u108 108) u128 128),(R Z5376 u20 20)⟩,⟨⟨Z1181,Z7541,Z1181,Z1181⟩,(R u45 Z2300 45),Z3455,(R (R (R Z5698 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z5757 u56 56) u120 120),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,(R u29 Z1261 29),(R u45 Z2330 45),Z3528⟩,⟨⟨(R u72 Z277 72),(R Z6074 u108 108),(R u72 Z277 72),(R u72 Z277 72)⟩,(R u93 Z1492 93),(R (R Z2650 u20 20) u56 56),Z3830⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z6412,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,Z1834,(R Z2993 u114 114),(R (R (R (R Z5144 u56 56) u78 78) u96 96) u120 120)⟩,⟨⟨(R Z1039 u92 92),(R Z6630 u108 108),(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u109 Z2121 109),(R Z3259 u128 128),Z5466⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5848 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1328,(R u109 (R u103 Z2419 103) 109),Z3589⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R Z6142 u108 108),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,(R u93 Z1531 93),(R u113 Z2719 113),(R (R (R Z4174 u56 56) u78 78) u120 120)⟩,⟨⟨(R Z747 u16 16),Z6454,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u109 Z1905 109),Z3032,(R (R Z5253 u79 79) u112 112)⟩,⟨⟨Z1111,Z6681,Z1111,Z1111⟩,(R Z2183 u108 108),Z3320,(R Z5540 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5958,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1374,(R u113 Z2517 113),Z3675⟩,⟨⟨(R u72 Z398 72),Z6212,(R u72 Z398 72),(R u72 Z398 72)⟩,(R (R Z1604 u79 79) u96 96),Z2787,Z4422⟩,⟨⟨(R Z931 u114 114),(R Z6502 u92 92),(R Z931 u114 114),(R Z931 u114 114)⟩,Z1957,Z3060,(R Z5330 u20 20)⟩,⟨⟨Z1149,Z7285,Z1149,Z1149⟩,Z2243,Z3382,(R Z5638 u112 112)⟩⟩,⟨⟨⟨(R u72 Z179 72),Z6008,(R u72 Z179 72),(R u72 Z179 72)⟩,Z1417,(R u49 Z2586 49),Z3763⟩,⟨⟨(R u76 Z499 76),Z6350,(R u76 Z499 76),(R u76 Z499 76)⟩,(R (R Z1761 u97 97) u114 114),(R u113 Z2934 113),(R (R Z4710 u56 56) u120 120)⟩,⟨⟨Z985,Z6550,Z985,Z985⟩,(R u103 (R u99 Z2016 99) 103),(R u109 (R u93 Z3147 93) 109),(R (R (R (R Z5408 u20 20) u56 56) u112 112) u120 120)⟩,⟨⟨Z1197,Z7559,Z1197,Z1197⟩,(R u45 Z2312 45),Z3462,(R (R Z5704 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5734 u56 56) u96 96) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z7680,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,(R u109 Z2317 109),Z3488⟩,⟨⟨(R u76 Z187 76),Z6018,(R u76 Z187 76),(R u76 Z187 76)⟩,(R (R Z1439 u12 12) u20 20),(R u113 (R u99 Z2604 99) 113),Z3795⟩,⟨⟨Z524,Z6372,Z524,Z524⟩,(R u103 (R u99 Z1798 99) 103),Z2967,(R (R Z4719 u56 56) u120 120)⟩,⟨⟨Z1019,Z6564,Z1019,Z1019⟩,Z2041,Z3201,Z5421⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5785 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u93 Z1292 93),(R u45 Z2339 45),Z3545⟩,⟨⟨(R Z298 u78 78),Z6090,(R Z298 u78 78),(R Z298 u78 78)⟩,(R u93 Z1497 93),Z2663,Z3857⟩,⟨⟨Z618,Z6426,Z618,Z618⟩,(R u99 Z1845 99),Z3009,(R (R (R Z5179 u56 56) u78 78) u120 120)⟩,⟨⟨(R u93 Z1076 93),(R Z6640 u108 108),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2151,(R u64 Z3268 64),(R (R Z5495 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5858 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1354 u92 92),(R u49 Z2490 49),Z3596⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z6152,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,(R u29 Z1555 29),Z2754,(R Z4258 u20 20)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6466 u108 108),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1925,Z3038,(R Z5274 u79 79)⟩,⟨⟨Z1133,(R Z6753 u92 92),Z1133,Z1133⟩,Z2189,Z3328,(R (R Z5573 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,Z5980,Z141,Z141⟩,Z1385,(R u49 Z2525 49),Z3724⟩,⟨⟨(R u1 Z415 1),Z6238,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1712,Z2828,(R (R (R Z4537 u56 56) u96 96) u120 120)⟩,⟨⟨Z954,(R Z6510 u92 92),Z954,Z954⟩,Z1968,(R u64 Z3071 64),(R Z5354 u20 20)⟩,⟨⟨Z1165,Z7390,Z1165,Z1165⟩,Z2254,Z3422,(R (R Z5649 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5741 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u72 Z1230 72),(R Z7825 u108 108),(R u72 Z1230 72),(R u72 Z1230 72)⟩,(R u109 Z2322 109),Z3496⟩,⟨⟨Z244,Z6034,Z244,Z244⟩,(R u93 Z1484 93),(R u113 Z2614 113),Z3811⟩,⟨⟨(R Z536 u12 12),Z6386,(R Z536 u12 12),(R Z536 u12 12)⟩,(R u99 (R Z1815 u97 97) 99),Z2976,(R Z5093 u78 78)⟩,⟨⟨Z1027,Z6608,Z1027,Z1027⟩,(R u103 (R u72 Z2063 72) 103),(R Z3207 u128 128),Z5434⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5811 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1310,(R (R Z2381 u78 78) u112 112),Z3564⟩,⟨⟨(R Z321 u8 8),Z6118,(R Z321 u8 8),(R Z321 u8 8)⟩,(R u29 Z1502 29),(R (R Z2677 u114 114) u120 120),Z3873⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6434,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u99 Z1851 99),Z3023,(R (R (R Z5188 u56 56) u78 78) u120 120)⟩,⟨⟨Z1091,Z6654,Z1091,Z1091⟩,Z2159,(R u64 Z3276 64),(R (R Z5505 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5865 u56 56) u112 112) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1359 u92 92),(R u49 Z2494 49),Z3618⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z6182,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,(R u29 Z1565 29),Z2769,Z4314⟩,⟨⟨Z900,Z6474,Z900,Z900⟩,Z1939,Z3044,(R (R Z5305 u79 79) u112 112)⟩,⟨⟨Z1142,Z6876,Z1142,Z1142⟩,(R Z2214 u35 35),Z3352,(R (R Z5582 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5990,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,(R Z1407 u92 92),(R u49 Z2530 49),Z3732⟩,⟨⟨Z455,Z6254,Z455,Z455⟩,Z1736,(R u103 Z2833 103),(R (R Z4575 u56 56) u120 120)⟩,⟨⟨(R Z960 u20 20),(R Z6528 u92 92),(R Z960 u20 20),(R Z960 u20 20)⟩,Z1973,(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R (R Z5369 u20 20) u56 56) u96 96) u120 120)⟩,⟨⟨Z1172,Z7523,Z1172,Z1172⟩,(R Z2266 u12 12),Z3451,(R (R Z5676 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5747 u56 56) u96 96) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1254,(R u109 Z2326 109),Z3505⟩,⟨⟨(R Z268 u8 8),(R Z6058 u92 92),(R Z268 u8 8),(R Z268 u8 8)⟩,(R u93 Z1489 93),Z2628,Z3818⟩,⟨⟨(R u76 Z547 76),Z6404,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1831,Z2985,(R (R (R Z5123 u56 56) u78 78) u120 120)⟩,⟨⟨(R Z1036 u92 92),Z6616,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u109 Z2110 109),(R u64 Z3216 64),(R (R (R Z5460 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5843 u56 56) u112 112) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1322,(R u45 Z2386 45),Z3581⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z6130,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,(R u29 Z1508 29),(R u113 Z2708 113),Z3881⟩,⟨⟨(R Z695 u16 16),Z6444,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1863,Z3029,(R (R (R Z5218 u56 56) u79 79) u120 120)⟩,⟨⟨Z1101,Z6674,Z1101,Z1101⟩,Z2179,Z3317,Z5531⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5915,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1368,(R u113 Z2511 113),Z3639⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z6196,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,(R u93 Z1590 93),(R (R Z2782 u114 114) u120 120),Z4382⟩,⟨⟨Z920,Z6488,Z920,Z920⟩,Z1947,Z3056,(R Z5313 u20 20)⟩,⟨⟨Z1146,Z7165,Z1146,Z1146⟩,(R u99 Z2232 99),Z3359,(R (R Z5603 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z6002 u108 108),(R u72 Z173 72),(R u72 Z173 72)⟩,(R Z1411 u92 92),(R u49 Z2576 49),Z3758⟩,⟨⟨(R Z483 u12 12),Z6274,(R Z483 u12 12),(R Z483 u12 12)⟩,Z1756,(R u113 Z2921 113),(R (R (R Z4693 u56 56) u112 112) u120 120)⟩,⟨⟨Z971,(R Z6544 u108 108),Z971,Z971⟩,(R u103 (R u99 Z2009 99) 103),(R u45 (R u29 Z3115 29) 45),(R (R (R Z5378 u20 20) u56 56) u120 120)⟩,⟨⟨Z1193,Z7542,Z1193,Z1193⟩,(R u45 Z2304 45),Z3456,(R Z5700 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5770 u56 56) u120 120),Z35,Z35⟩,(R u29 Z1266 29),(R u45 Z2331 45),Z3531⟩,⟨⟨(R u72 Z285 72),Z6078,(R u72 Z285 72),(R u72 Z285 72)⟩,(R u93 Z1493 93),(R (R Z2651 u20 20) u56 56),Z3843⟩,⟨⟨(R u76 Z593 76),Z6418,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1835,(R Z2994 u114 114),(R Z5150 u78 78)⟩,⟨⟨(R Z1040 u92 92),(R Z6632 u108 108),(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u109 Z2122 109),(R Z3260 u128 128),(R Z5468 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5849 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1330,(R u109 Z2420 109),Z3591⟩,⟨⟨(R u103 Z342 103),(R Z6144 u108 108),(R u103 Z342 103),(R u103 Z342 103)⟩,(R u93 Z1533 93),(R u113 Z2720 113),(R (R (R Z4175 u56 56) u78 78) u120 120)⟩,⟨⟨(R Z748 u16 16),Z6456,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u109 Z1906 109),Z3033,(R (R (R Z5254 u56 56) u79 79) u120 120)⟩,⟨⟨Z1114,Z6682,Z1114,Z1114⟩,(R Z2184 u108 108),Z3323,(R (R Z5547 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z5962,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,Z1380,(R u113 Z2519 113),Z3691⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z6214,(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,(R u64 Z1624 64),Z2802,(R (R Z4454 u56 56) u120 120)⟩,⟨⟨(R Z932 u114 114),(R Z6504 u92 92),(R Z932 u114 114),(R Z932 u114 114)⟩,Z1962,Z3061,(R Z5333 u20 20)⟩,⟨⟨Z1154,Z7312,Z1154,Z1154⟩,Z2244,Z3385,(R (R Z5639 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u72 Z180 72),Z6010,(R u72 Z180 72),(R u72 Z180 72)⟩,Z1420,(R u49 Z2588 49),Z3765⟩,⟨⟨(R u76 Z500 76),Z6354,(R u76 Z500 76),(R u76 Z500 76)⟩,(R (R Z1762 u97 97) u114 114),Z2942,(R (R Z4711 u56 56) u120 120)⟩,⟨⟨Z986,Z6554,Z986,Z986⟩,(R u103 (R u99 Z2020 99) 103),(R u109 (R u93 Z3150 93) 109),(R (R (R Z5412 u20 20) u56 56) u120 120)⟩,⟨⟨Z1198,(R Z7567 u92 92),Z1198,Z1198⟩,(R u109 Z2313 109),Z3463,Z5706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5736 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z7725 u92 92),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,(R u109 Z2318 109),Z3489⟩,⟨⟨Z194,Z6020,Z194,Z194⟩,(R u29 Z1473 29),(R u113 Z2605 113),Z3797⟩,⟨⟨Z529,(R Z6374 u108 108),Z529,Z529⟩,(R u99 Z1800 99),Z2970,(R (R (R Z5068 u78 78) u79 79) u112 112)⟩,⟨⟨Z1021,(R Z6602 u108 108),Z1021,Z1021⟩,(R (R Z2052 u8 8) u39 39),Z3202,Z5422⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5798 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u93 Z1293 93),(R u109 Z2360 109),Z3546⟩,⟨⟨Z300,Z6094,Z300,Z300⟩,(R u93 Z1498 93),Z2674,Z3861⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6428,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u99 Z1847 99),Z3018,(R (R (R (R Z5183 u56 56) u78 78) u112 112) u120 120)⟩,⟨⟨(R u93 Z1077 93),(R Z6642 u108 108),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2152,(R u64 Z3270 64),(R (R (R Z5499 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨Z87,(R (R Z5859 u56 56) u120 120),Z87,Z87⟩,(R Z1355 u92 92),(R u49 Z2491 49),Z3613⟩,⟨⟨(R u72 Z386 72),Z6154,(R u72 Z386 72),(R u72 Z386 72)⟩,(R u29 Z1556 29),(R Z2756 u56 56),(R Z4274 u20 20)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6468 u108 108),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1928,Z3041,(R (R (R Z5281 u56 56) u79 79) u120 120)⟩,⟨⟨Z1134,Z6798,Z1134,Z1134⟩,Z2199,Z3333,(R (R (R Z5577 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z5982,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,Z1401,(R u49 Z2526 49),Z3725⟩,⟨⟨(R u1 Z420 1),Z6244,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1723,(R u103 Z2829 103),(R (R (R Z4538 u56 56) u96 96) u120 120)⟩,⟨⟨(R Z957 u20 20),(R Z6512 u92 92),(R Z957 u20 20),(R Z957 u20 20)⟩,Z1969,Z3072,(R Z5360 u20 20)⟩,⟨⟨Z1167,Z7493,Z1167,Z1167⟩,Z2259,Z3427,(R (R (R Z5659 u56 56) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5743 u56 56) u96 96) u112 112) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u72 Z1233 72),Z7835,(R u72 Z1233 72),(R u72 Z1233 72)⟩,(R u109 Z2323 109),Z3498⟩,⟨⟨Z247,Z6046,Z247,Z247⟩,(R u93 Z1485 93),(R u113 (R u99 Z2615 99) 113),Z3813⟩,⟨⟨(R u76 Z541 76),Z6390,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1818,Z2978,(R (R Z5097 u78 78) u112 112)⟩,⟨⟨Z1028,Z6610,Z1028,Z1028⟩,(R u72 Z2069 72),(R Z3208 u128 128),(R (R Z5439 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5812 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1315,Z2382,Z3566⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z6122,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,(R u29 Z1503 29),(R Z2678 u114 114),Z3874⟩,⟨⟨Z688,Z6436,Z688,Z688⟩,(R u99 Z1854 99),Z3024,(R (R (R Z5189 u56 56) u78 78) u120 120)⟩,⟨⟨Z1095,Z6658,Z1095,Z1095⟩,Z2161,(R u64 Z3277 64),(R (R Z5517 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5869 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1360,(R u49 Z2496 49),Z3620⟩,⟨⟨(R u72 Z391 72),Z6186,(R u72 Z391 72),(R u72 Z391 72)⟩,(R u29 Z1567 29),Z2770,Z4319⟩,⟨⟨(R Z904 u20 20),Z6478,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1940,Z3047,(R (R (R Z5307 u56 56) u79 79) u120 120)⟩,⟨⟨Z1143,Z6951,Z1143,Z1143⟩,(R Z2215 u35 35),Z3353,(R (R Z5583 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z5992,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,(R Z1408 u92 92),(R u49 Z2531 49),Z3733⟩,⟨⟨Z459,Z6256,Z459,Z459⟩,Z1737,(R Z2835 u120 120),(R (R Z4606 u56 56) u120 120)⟩,⟨⟨Z967,Z6538,Z967,Z967⟩,Z1974,(R (R Z3102 u92 92) u108 108),(R Z5373 u20 20)⟩,⟨⟨Z1179,(R Z7539 u108 108),Z1179,Z1179⟩,(R Z2267 u12 12),Z3452,(R (R Z5689 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5748 u56 56) u96 96) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u29 Z1255 29),(R u109 Z2328 109),Z3506⟩,⟨⟨(R Z270 u8 8),Z6062,(R Z270 u8 8),(R Z270 u8 8)⟩,(R u93 Z1490 93),Z2642,Z3823⟩,⟨⟨(R u76 Z548 76),(R Z6408 u92 92),(R u76 Z548 76),(R u76 Z548 76)⟩,Z1832,Z2988,(R (R (R Z5134 u56 56) u78 78) u120 120)⟩,⟨⟨(R Z1037 u92 92),Z6620,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u109 Z2115 109),Z3237,(R Z5462 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5845 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1323,(R u45 Z2395 45),Z3585⟩,⟨⟨(R u72 Z332 72),Z6138,(R u72 Z332 72),(R u72 Z332 72)⟩,(R u29 Z1509 29),(R u113 Z2713 113),(R (R Z4126 u20 20) u78 78)⟩,⟨⟨Z696,(R Z6450 u92 92),Z696,Z696⟩,(R Z1870 u108 108),Z3030,(R (R (R Z5231 u56 56) u79 79) u120 120)⟩,⟨⟨Z1107,Z6678,Z1107,Z1107⟩,Z2180,Z3318,(R (R Z5537 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5935,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1369,(R u113 Z2514 113),Z3641⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z6202,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,(R u93 Z1592 93),(R (R Z2783 u114 114) u120 120),Z4386⟩,⟨⟨Z921,(R Z6494 u92 92),Z921,Z921⟩,Z1950,(R u64 Z3057 64),(R Z5318 u20 20)⟩,⟨⟨Z1147,Z7207,Z1147,Z1147⟩,(R u99 Z2235 99),Z3373,(R (R (R Z5604 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z6004 u108 108),(R u76 Z175 76),(R u76 Z175 76)⟩,Z1412,(R u49 Z2577 49),Z3759⟩,⟨⟨(R u76 Z488 76),Z6280,(R u76 Z488 76),(R u76 Z488 76)⟩,(R (R Z1759 u97 97) u114 114),(R u113 Z2927 113),(R (R (R Z4694 u56 56) u112 112) u120 120)⟩,⟨⟨Z979,Z6546,Z979,Z979⟩,(R u103 (R u99 Z2010 99) 103),(R u45 (R u29 Z3121 29) 45),(R Z5383 u20 20)⟩,⟨⟨Z1195,Z7543,Z1195,Z1195⟩,(R u45 Z2306 45),Z3458,(R (R Z5702 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z5779 u56 56) u112 112) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u93 Z1281 93),(R u45 Z2333 45),Z3536⟩,⟨⟨(R u72 Z286 72),Z6080,(R u72 Z286 72),(R u72 Z286 72)⟩,(R u93 Z1494 93),(R Z2652 u20 20),Z3848⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z6420,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,Z1836,(R Z2996 u114 114),(R (R Z5152 u78 78) u112 112)⟩,⟨⟨(R Z1041 u92 92),(R Z6634 u108 108),(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R Z2133 u97 97),(R Z3261 u128 128),Z5474⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5853 u56 56) u112 112) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1332,(R u109 (R u103 Z2422 103) 109),Z3593⟩,⟨⟨(R u103 Z345 103),Z6146,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u93 Z1535 93),Z2731,(R (R (R Z4239 u56 56) u79 79) u120 120)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6462,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 (R u103 Z1911 103) 109),Z3034,(R (R (R Z5263 u79 79) u96 96) u112 112)⟩,⟨⟨Z1116,Z6683,Z1116,Z1116⟩,(R Z2185 u108 108),Z3324,(R (R Z5555 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5966,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1381,(R (R u113 (R Z2521 u97 97) 113) u114 114),Z3710⟩,⟨⟨(R u72 Z402 72),Z6218,(R u72 Z402 72),(R u72 Z402 72)⟩,(R Z1627 u16 16),Z2805,(R (R Z4455 u56 56) u120 120)⟩,⟨⟨(R Z933 u114 114),(R (R Z6506 u92 92) u108 108),(R Z933 u114 114),(R Z933 u114 114)⟩,Z1963,Z3062,(R Z5334 u20 20)⟩,⟨⟨Z1155,Z7320,Z1155,Z1155⟩,Z2245,Z3388,(R (R (R Z5643 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z6012,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1426,(R u49 Z2590 49),Z3773⟩,⟨⟨(R u76 Z501 76),(R Z6358 u92 92),(R u76 Z501 76),(R u76 Z501 76)⟩,(R (R Z1763 u97 97) u114 114),Z2946,(R (R Z4714 u56 56) u120 120)⟩,⟨⟨Z988,Z6556,Z988,Z988⟩,(R u103 (R u99 Z2022 99) 103),(R u109 (R u93 Z3151 93) 109),(R (R (R Z5413 u20 20) u56 56) u120 120)⟩,⟨⟨Z1199,Z7576,Z1199,Z1199⟩,(R u109 Z2314 109),Z3464,(R (R (R Z5713 u56 56) u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5738 u96 96) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z7761,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,(R u109 Z2320 109),Z3491⟩,⟨⟨(R u1 Z195 1),Z6024,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u29 Z1477 29),(R u113 Z2612 113),Z3799⟩,⟨⟨Z531,Z6378,Z531,Z531⟩,(R u103 (R u99 Z1808 99) 103),Z2973,(R (R (R (R Z5069 u56 56) u78 78) u79 79) u120 120)⟩,⟨⟨Z1022,(R Z6604 u108 108),Z1022,Z1022⟩,(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z3205 u128 128),Z5424⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5803 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1307,(R u109 Z2361 109),Z3547⟩,⟨⟨Z314,Z6108,Z314,Z314⟩,(R u93 Z1499 93),(R (R Z2675 u114 114) u120 120),Z3866⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6430,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u99 Z1848 99),Z3021,(R (R Z5185 u78 78) u112 112)⟩,⟨⟨(R u93 Z1082 93),(R Z6646 u108 108),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2156,(R u64 Z3271 64),(R (R Z5503 u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5863 u56 56) u112 112) u120 120),Z88,Z88⟩,(R Z1356 u92 92),(R u49 Z2492 49),Z3614⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z6156,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,(R u29 Z1557 29),(R Z2757 u56 56),(R Z4278 u20 20)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6470,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1936,Z3042,(R (R (R Z5294 u56 56) u79 79) u120 120)⟩,⟨⟨Z1139,Z6812,Z1139,Z1139⟩,(R Z2211 u35 35),Z3337,(R Z5579 u112 112)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z5986 u92 92),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,Z1404,(R u49 Z2528 49),Z3726⟩,⟨⟨(R u65 Z434 65),Z6248,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1734,(R u103 Z2830 103),(R (R (R Z4539 u56 56) u96 96) u120 120)⟩,⟨⟨(R Z958 u20 20),(R Z6514 u92 92),(R Z958 u20 20),(R Z958 u20 20)⟩,Z1971,Z3080,(R Z5362 u20 20)⟩,⟨⟨Z1169,Z7504,Z1169,Z1169⟩,(R Z2264 u12 12),Z3428,Z5666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5745 u96 96) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u72 Z1239 72),Z7844,(R u72 Z1239 72),(R u72 Z1239 72)⟩,(R u109 Z2324 109),Z3501⟩,⟨⟨Z255,Z6050,Z255,Z255⟩,(R u93 Z1486 93),(R u113 Z2616 113),Z3814⟩,⟨⟨(R u76 Z542 76),Z6394,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1829,Z2979,(R (R (R Z5098 u56 56) u78 78) u120 120)⟩,⟨⟨Z1031,Z6612,Z1031,Z1031⟩,Z2083,Z3209,Z5442⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5813 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1316,(R u45 Z2383 45),Z3572⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z6126 u92 92),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,(R u29 Z1505 29),Z2681,Z3875⟩,⟨⟨(R Z692 u16 16),Z6438,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1856,Z3026,(R (R Z5194 u20 20) u79 79)⟩,⟨⟨Z1096,Z6660,Z1096,Z1096⟩,Z2170,(R u64 Z3280 64),Z5522⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5870 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1362,(R u49 Z2497 49),Z3633⟩,⟨⟨(R u72 Z392 72),Z6188,(R u72 Z392 72),(R u72 Z392 72)⟩,(R u29 Z1568 29),Z2780,Z4334⟩,⟨⟨(R Z906 u20 20),Z6482,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1943,Z3049,(R (R (R Z5308 u56 56) u79 79) u120 120)⟩,⟨⟨Z1144,Z7029,Z1144,Z1144⟩,(R u99 Z2229 99),Z3355,Z5591⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z5998,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,(R Z1409 u92 92),(R u49 Z2532 49),Z3741⟩,⟨⟨Z466,(R Z6266 u108 108),Z466,Z466⟩,Z1749,Z2893,(R (R Z4659 u56 56) u120 120)⟩,⟨⟨Z968,Z6540,Z968,Z968⟩,Z1975,(R (R (R Z3103 u92 92) u108 108) u128 128),(R Z5375 u20 20)⟩,⟨⟨Z1180,Z7540,Z1180,Z1180⟩,(R u45 Z2299 45),Z3454,(R (R Z5694 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5749 u56 56) u96 96) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u29 Z1260 29),Z2329,Z3527⟩,⟨⟨(R u72 Z276 72),Z6070,(R u72 Z276 72),(R u72 Z276 72)⟩,(R u93 Z1491 93),(R Z2649 u56 56),Z3825⟩,⟨⟨(R Z564 u79 79),Z6410,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1833,Z2991,(R (R (R Z5143 u78 78) u96 96) u112 112)⟩,⟨⟨Z1038,Z6624,Z1038,Z1038⟩,(R u109 Z2116 109),(R Z3258 u128 128),Z5464⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5847 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1327,(R u45 Z2398 45),Z3586⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z6140,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,(R u29 Z1510 29),(R u113 Z2714 113),(R Z4134 u78 78)⟩,⟨⟨(R Z745 u16 16),(R Z6452 u92 92),(R Z745 u16 16),(R Z745 u16 16)⟩,(R u109 (R u103 Z1899 103) 109),Z3031,(R (R (R Z5243 u56 56) u79 79) u120 120)⟩,⟨⟨Z1108,Z6680,Z1108,Z1108⟩,Z2182,Z3319,(R (R (R Z5538 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z5954,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,Z1370,(R u113 Z2515 113),Z3672⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z6210,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,(R u93 Z1594 93),(R (R Z2786 u114 114) u120 120),(R (R Z4406 u56 56) u120 120)⟩,⟨⟨Z923,(R Z6496 u92 92),Z923,Z923⟩,Z1956,(R u64 Z3059 64),(R (R (R Z5323 u20 20) u56 56) u120 120)⟩,⟨⟨Z1148,(R Z7227 u92 92),Z1148,Z1148⟩,(R Z2238 u108 108),Z3375,(R (R Z5621 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z6006,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,Z1414,(R u49 Z2579 49),Z3761⟩,⟨⟨(R u76 Z489 76),Z6288,(R u76 Z489 76),(R u76 Z489 76)⟩,(R Z1760 u97 97),(R u113 Z2933 113),(R (R (R Z4695 u56 56) u112 112) u120 120)⟩,⟨⟨Z982,Z6548,Z982,Z982⟩,(R u103 (R u99 Z2015 99) 103),(R u109 (R u93 Z3141 93) 109),(R (R (R Z5386 u20 20) u56 56) u120 120)⟩,⟨⟨Z1196,Z7544,Z1196,Z1196⟩,(R u45 Z2307 45),Z3460,(R (R Z5703 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5783 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u93 Z1286 93),(R u45 Z2336 45),Z3540⟩,⟨⟨(R u72 Z289 72),Z6082,(R u72 Z289 72),(R u72 Z289 72)⟩,(R u93 Z1495 93),(R (R Z2653 u20 20) u56 56),Z3850⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z6422 u108 108),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,Z1837,(R Z2998 u114 114),(R Z5156 u78 78)⟩,⟨⟨(R u29 Z1044 29),(R Z6636 u108 108),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2136,Z3263,(R Z5476 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5855 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1333,(R u64 Z2452 64),Z3594⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z6148,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,Z1553,Z2734,(R Z4254 u20 20)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6463,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u109 (R u103 Z1912 103) 109),Z3035,(R (R (R (R Z5264 u56 56) u79 79) u96 96) u120 120)⟩,⟨⟨Z1117,Z6684,Z1117,Z1117⟩,(R Z2186 u108 108),Z3325,(R Z5567 u112 112)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z5974,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,Z1383,(R u49 Z2523 49),Z3715⟩,⟨⟨Z406,Z6222,Z406,Z406⟩,(R u49 (R u1 Z1669 1) 49),(R (R Z2810 u39 39) u56 56),(R (R Z4498 u56 56) u120 120)⟩,⟨⟨(R Z934 u114 114),(R (R Z6507 u92 92) u108 108),(R Z934 u114 114),(R Z934 u114 114)⟩,Z1966,Z3066,(R (R (R Z5336 u20 20) u56 56) u120 120)⟩,⟨⟨Z1158,(R Z7332 u92 92),Z1158,Z1158⟩,Z2247,Z3413,(R (R Z5647 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),Z6014,(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,(R (R Z1437 u12 12) u20 20),(R u113 Z2602 113),Z3793⟩,⟨⟨(R Z510 u78 78),Z6362,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u103 (R u99 Z1796 99) 103),Z2962,(R (R Z4715 u56 56) u120 120)⟩,⟨⟨Z1016,Z6558,Z1016,Z1016⟩,(R u103 Z2027 103),(R u64 Z3169 64),(R (R (R Z5414 u20 20) u56 56) u120 120)⟩,⟨⟨Z1201,Z7625,Z1201,Z1201⟩,(R u109 Z2315 109),Z3465,(R (R (R Z5721 u56 56) u96 96) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19238 ok19238)
