import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s35430 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309875) (lf 828752496758816804) (lf 57349)) (node (lf 128105521160359) (lf 109956397858844) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933703852041) (lf 9298077846437966217268) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726059) (lf 1098968479434702884) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490004101) (lf 3309929) (lf 1108004263508508752) (lf 13490004101)) (node (lf 91277957943849737030778894) (lf 100060793061406) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134419) (lf 963882476215320652) (lf 14430134419) (lf 14430134419)) (node (lf 7584211049) (lf 1130534361642156102) (lf 7584211049) (lf 7584211049))) (node (node (lf 116560313360530) (lf 783720904101576748) (lf 116560313360530) (lf 116560313360530)) (node (lf 93696104730989123407855654) (lf 918826689403387944) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564376776) (lf 85221278351368) (lf 14564376776) (lf 14564376776)) (node (lf 1144050111280365750) (lf 74772159791112) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1351717) (lf 117654187327555) (lf 1351717) (lf 1351717)) (node (lf 4094009373) (lf 1144008871808598060) (lf 4094009373) (lf 4094009373)) (node (lf 1925351) (lf 1071941932995690510) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 738671708118220820) (lf 3219847) (lf 3219847)))) (node (node (node (lf 729663413244969092) (lf 3506491) (lf 1062939679261327396) (lf 729663413244969092)) (node (lf 11611234443) (lf 1080980466318344220) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 1080962874132398132) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091627) (lf 1071947981182058534) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 42334217805837) (lf 3375485) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369121227842879528) (lf 117653516173342) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16443449557) (lf 9298239989218691383372) (lf 16443449557) (lf 16443449557)) (node (lf 132507124990184) (lf 138005219033168) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 100065692762246) (lf 1080959575597277230) (lf 100065692762246) (lf 100065692762246)) (node (lf 7010591510958326464662) (lf 9371909852132142661672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827019) (lf 1130537656016338952) (lf 1827019) (lf 1827019)) (node (lf 958553) (lf 675616913140924428) (lf 958553) (lf 958553))) (node (node (lf 8412526040113556504708) (lf 98959536406556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341855) (lf 7896026214343152943150) (lf 8523341855) (lf 8523341855)) (node (lf 1908965) (lf 1130531059751780372) (lf 1908965) (lf 1908965)) (node (lf 3195149) (lf 7305649325995941199894) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1220741) (lf 3539279) (lf 1044926379994775590) (lf 1220741)) (node (lf 90671650296583557193433100) (lf 918826688060915742) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 61028331806791) (lf 963870381587415094) (lf 61028331806791) (lf 61028331806791)) (node (lf 9298240007368016167116) (lf 129752774836272) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 43433863667727) (lf 5235040284) (lf 43433863667727) (lf 43433863667727)) (node (lf 64324987412517) (lf 1135039055815114782) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215052822) (lf 1144046255204073550) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389566549) (lf 1108013062084804712) (lf 8389566549) (lf 8389566549))) (node (node (lf 1261038683465875464) (lf 1080963973643788342) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 101717107974313) (lf 8855247897879028072492) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389369933) (lf 1130512367516958732) (lf 8389369933) (lf 8389369933)) (node (lf 2056427) (lf 1062926485121794060) (lf 2056427) (lf 2056427))) (node (node (lf 127005338427527) (lf 783720896249823260) (lf 127005338427527) (lf 127005338427527)) (node (lf 14295834757) (lf 1080959575597367342) (lf 14295834757) (lf 14295834757)) (node (lf 7986798663) (lf 891797948437413910) (lf 7986798663) (lf 7986798663)) (node (lf 3522845) (lf 1044917583901753366) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3490139) (lf 1099008059235991600) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 95662746484766) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192781) (lf 9298239977124063477814) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735787) (lf 1062950677531951160) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013707411) (lf 5235040286) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 8855220874082240544808) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348821) (lf 9372081014206750490710) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 666607514862911496) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663780156267462668) (lf 1135019264605519939) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056381) (lf 9371864818334892130348) (lf 2056381) (lf 2056381)) (node (lf 8523603999) (lf 738675560569667598) (lf 8523603999) (lf 8523603999)) (node (lf 1148555360443547838) (lf 6789149494732342476814) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 57727112241161) (lf 95663954444316) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821735768159698950) (lf 9372080992216517935150) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807456308923179341512744) (lf 1130538756467507222) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3506473) (lf 6789149506826970382372) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 90119) (lf 3473717) (lf 8781478931584518651940) (lf 90119)) (node (lf 128104447385737) (lf 954875276826345500) (lf 128104447385737) (lf 128104447385737)) (node (lf 15638012103) (lf 98962489589812) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 828753601303609382) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 3244397) (lf 9076861061328427384936) (lf 1006739467)) (node (lf 131404458746023) (lf 1080963973643681822) (lf 131404458746023) (lf 131404458746023)) (node (lf 12544308438262711230546) (lf 1144026463994495052) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 7584210993) (lf 1130538759688732742) (lf 7584210993) (lf 7584210993))) (node (node (lf 1237015) (lf 918828892922937388) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 954855485617061928) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 761931) (lf 891797947497889800) (lf 761931) (lf 761931)) (node (lf 9372058511608756486326) (lf 8560117987306438590472) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88255274414891845003001860) (lf 138549404860512) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1548469) (lf 6715425586424339398702) (lf 1548469) (lf 1548469)) (node (lf 1925283) (lf 1130538755930636302) (lf 1925283) (lf 1925283)) (node (lf 3449251) (lf 9002758786880050085908) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 8560262117887677497380) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 1080981565829988380) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 9372026952319524274228) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 1107976778201088038) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11610988683) (lf 3506557) (lf 11610988683) (lf 11610988683)) (node (lf 1466419) (lf 139646433083422) (lf 1466419) (lf 1466419)) (node (lf 16443416725) (lf 116554675683406) (lf 16443416725) (lf 16443416725)) (node (lf 16175186152) (lf 1130533263338471512) (lf 16175186152) (lf 16175186152))) (node (node (lf 117659959222406) (lf 98961281540148) (lf 117659959222406) (lf 117659959222406)) (node (lf 1515577) (lf 9298239969427482083368) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 698139315498287116) (lf 2056403) (lf 2056403)) (node (lf 7852466233) (lf 738667307924226060) (lf 7852466233) (lf 7852466233))) (node (node (lf 88858040197222780681601030) (lf 117653515780124) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819292335) (lf 900815588220796974) (lf 12819292335) (lf 12819292335)) (node (lf 15906676901) (lf 1130534358286712852) (lf 15906676901) (lf 15906676901)) (node (lf 3244303) (lf 9076536757075279380502) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1543577607) (lf 3375445) (lf 9002839861568947552294) (lf 1543577607)) (node (lf 90673421238057828838834188) (lf 92365419511838) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364644900102929465414) (lf 1144014369366589494) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298226494919463764140) (lf 134150821412912) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9961593105864873598982) (lf 10939531292) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 64325524299797) (lf 6641602578033813061672) (lf 64325524299797) (lf 64325524299797)) (node (lf 135804250415303) (lf 9298122900026426048596) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664576213) (lf 1130537662727225452) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1261056277933621256) (lf 918844280247222339) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 516157) (lf 8855256905078282829868) (lf 516157) (lf 516157)) (node (lf 16980353237) (lf 1044920335097200652) (lf 16980353237) (lf 16980353237)) (node (lf 114852565098911132447113276) (lf 6789077437138304417806) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8486322021408760414342) (lf 94563234840604) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125358554317000) (lf 8855392014166615818286) (lf 125358554317000) (lf 125358554317000)) (node (lf 16577798375) (lf 972859988789911574) (lf 16577798375) (lf 16577798375)) (node (lf 3473695) (lf 1107967979624464406) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 1107986671322398776) (lf 11208417415)) (node (lf 34637904994343) (lf 1135002771930857502) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396716473473078771784) (lf 963880277192065096) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 140203907735727) (lf 1130537659237564472) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1220629) (lf 131948912074782) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 8855247895680004816936) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288983) (lf 9372081028500401651824) (lf 6510288983) (lf 6510288983)) (node (lf 7986667575) (lf 6125057697579801018376) (lf 7986667575) (lf 7986667575))) (node (node (lf 10551960965571011592206) (lf 6443089987) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056383) (lf 1080958476085739564) (lf 2056383) (lf 2056383)) (node (lf 12986944728738600517712) (lf 85221681004558) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8523849841) (lf 7969885230639977381902) (lf 8523849841) (lf 8523849841))) (node (node (lf 31338833158153) (lf 918833285130780700) (lf 31338833158153) (lf 31338833158153)) (node (lf 117661167575174) (lf 8855256909476329340980) (lf 117661167575174) (lf 117661167575174)) (node (lf 132506789388489) (lf 137999715532836) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506477) (lf 8560036937906308562980) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 7969885242734605287460) (lf 1204357)) (node (lf 1044928033423917192) (lf 1135019264605519900) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595147913) (lf 954862083492184116) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930637) (lf 91269867634726) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624254603) (lf 3457393) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260774) (lf 109957605818398) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544308438262509879316) (lf 9371900864724097204300) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7584194609) (lf 138004279394384) (lf 7584194609) (lf 7584194609))) (node (node (lf 3691241495) (lf 1080958479508570156) (lf 3691241495) (lf 3691241495)) (node (lf 105015777091735) (lf 1134999473396236328) (lf 105015777091735) (lf 105015777091735)) (node (lf 1007711) (lf 972862740790706184) (lf 1007711) (lf 1007711)) (node (lf 7986913337) (lf 8560181037701221892104) (lf 7986913337) (lf 7986913337))) (node (node (lf 125905692598437) (lf 1135039055815114819) (lf 125905692598437) (lf 125905692598437)) (node (lf 16980091061) (lf 810743596881182766) (lf 16980091061) (lf 16980091061)) (node (lf 7315726437) (lf 1130494775867523092) (lf 7315726437) (lf 7315726437)) (node (lf 3383707) (lf 7305739396888977145876) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 8707908128071660404772) (lf 9463472261)) (node (lf 59926403964941) (lf 138546787385372) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947084) (lf 8855337975369133785142) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823917) (lf 108862053597232) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13758734477) (lf 3408255) (lf 13758734477) (lf 13758734477)) (node (lf 12148170899) (lf 1144030862041055262) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 117654187327566) (lf 48934106488855) (lf 48934106488855)) (node (lf 7718199347) (lf 1108004265991782488) (lf 7718199347) (lf 7718199347))) (node (node (lf 5972877333) (lf 1080962874132160564) (lf 5972877333) (lf 5972877333)) (node (lf 3825655849) (lf 6715398563727063498796) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956932425629850) (lf 1130493675819008012) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 7047159865) (lf 7969732107153134878732) (lf 7047159865) (lf 7047159865))) (node (node (lf 88859811120685952352403462) (lf 139646432690204) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1548473) (lf 7822338317239982850094) (lf 1548473) (lf 1548473)) (node (lf 1892455) (lf 738675561106538518) (lf 1892455) (lf 1892455)) (node (lf 3473689) (lf 7969741119849947774998) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2617368583) (lf 3539285) (lf 1044936275599491120) (lf 2617368583)) (node (lf 130303739125901) (lf 810742494416699422) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523156041) (lf 9371900852629469298742) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856700463) (lf 891813891691561016) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9597722761) (lf 138546787147804) (lf 9597722761) (lf 9597722761)) (node (lf 93091568025198314593337364) (lf 7895981175048344272936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 9298239993616737894484) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461493) (lf 1130538762238869612) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 221195) (lf 1135017068199903304) (lf 221195) (lf 221195)) (node (lf 516139) (lf 900814488709169196) (lf 516139) (lf 516139)) (node (lf 6510338135) (lf 1071941932861472780) (lf 6510338135) (lf 6510338135)) (node (lf 1139548160517701820) (lf 6789140487533087719438) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 31338833174565) (lf 1135001672419213340) (lf 31338833174565) (lf 31338833174565)) (node (lf 125358554316932) (lf 8855401021365870575662) (lf 125358554316932) (lf 125358554316932)) (node (lf 16040911047) (lf 1044920335768289302) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 972859988790345750) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3539297) (lf 9076861034940148318264) (lf 1122313)) (node (lf 25841409253391) (lf 98961281417246) (lf 25841409253391) (lf 25841409253391)) (node (lf 7718215763) (lf 8855401035659521736776) (lf 7718215763) (lf 7718215763)) (node (lf 1080995317913796782) (lf 138001997496390) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3557007381) (lf 774711505823563816) (lf 3557007381) (lf 3557007381)) (node (lf 1499191) (lf 7896026211044618059816) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 698134917183275016) (lf 6510288981) (lf 6510288981)) (node (lf 140204310421719) (lf 7969732104954111623176) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1335331) (lf 139646433083459) (lf 1335331) (lf 1335331)) (node (lf 1400987) (lf 8855392013067104190508) (lf 1400987) (lf 1400987)) (node (lf 827427) (lf 891797947900542990) (lf 827427) (lf 827427)) (node (lf 8523751521) (lf 8560262105793049591822) (lf 8523751521) (lf 8523751521))) (node (node (lf 57728186064937) (lf 1135006070465789980) (lf 57728186064937) (lf 57728186064937)) (node (lf 1646665) (lf 900818887963639860) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 1130512369127571492) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457327) (lf 90165322580004) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 9002902910864219226148) (lf 1335431)) (node (lf 3154485291) (lf 131948912164892) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906121) (lf 963869282746941492) (lf 128107668906121) (lf 128107668906121)) (node (lf 59930162339885) (lf 1044926383417786406) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 26941189365801) (lf 112156629106718) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916693) (lf 9371909871923351961676) (lf 14295916693) (lf 14295916693)) (node (lf 62129454063665) (lf 138004682096720) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47832446984211) (lf 1144008871808360492) (lf 47832446984211) (lf 47832446984211)) (node (lf 100617327796375) (lf 9298113868637915480104) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810635) (lf 1062934733338279944) (lf 1810635) (lf 1810635)) (node (lf 7986815065) (lf 8707836055084459556872) (lf 7986815065) (lf 7986815065))) (node (node (lf 6641602578041397330052) (lf 1144052852273938499) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228309023) (lf 7379517380278345973806) (lf 4228309023) (lf 4228309023)) (node (lf 7315693605) (lf 891797948303196180) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 9076861015148939018260) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3490125) (lf 9076870031144286797860) (lf 10000375941)) (node (lf 33538393350157) (lf 1144052852273938460) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832738445) (lf 8855355989767643299894) (lf 14832738445) (lf 14832738445)) (node (lf 139104127590605) (lf 118757658394672) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43432789794827) (lf 4496539676) (lf 43432789794827) (lf 43432789794827)) (node (lf 16308920467) (lf 1144031961552699422) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215151174) (lf 131948912312398) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880243) (lf 1071984265065775208) (lf 16577880243) (lf 16577880243))) (node (node (lf 3825377289) (lf 1144013269854871604) (lf 3825377289) (lf 3825377289)) (node (lf 3825639465) (lf 8855220876281263800364) (lf 3825639465) (lf 3825639465)) (node (lf 8389402717) (lf 137998104920076) (lf 8389402717) (lf 8389402717)) (node (lf 1007723) (lf 6789149493632830849036) (lf 1007723) (lf 1007723))) (node (node (lf 100616656707719) (lf 92365419511836) (lf 100616656707719) (lf 100616656707719)) (node (lf 680003) (lf 9298077843139431333934) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 137998776008726) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 9076545764274534137878) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4765048839) (lf 3539287) (lf 1044953867785797680) (lf 4765048839)) (node (lf 846771849111306380) (lf 1080958476085461022) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62127843434569) (lf 9371909859828724056118) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438291503) (lf 972878684984377400) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9530605704) (lf 95668450738206) (lf 9530605704) (lf 9530605704)) (node (lf 134702322573477) (lf 7379481348182792060968) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076770979996205891734) (lf 1135024762163822678) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135041812513980596) (lf 1130538762373087342) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10478020865789331144716) (lf 963882476215304259) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564861) (lf 8855337969871575646252) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 1107970729880502284) (lf 6376054863) (lf 6376054863)) (node (lf 115457101795695841518534718) (lf 8560027918612425900046) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 26940786663433) (lf 918829986595848220) (lf 26940786663433) (lf 26940786663433)) (node (lf 47834057990151) (lf 1135002771931267118) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 1130534358420930582) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 8781623039076013375510) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740205152082650513412) (lf 3342691) (lf 8707836089169320017990) (lf 9740205152082650513412)) (node (lf 91277957943850287122169894) (lf 1135006070465789982) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430150867) (lf 1144024264971386952) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 1130531063107223622) (lf 1974385) (lf 1974385))) (node (node (lf 46732801187861) (lf 92369916264488) (lf 46732801187861) (lf 46732801187861)) (node (lf 30239992635415) (lf 7896107275837910876200) (lf 30239992635415) (lf 30239992635415)) (node (lf 729161) (lf 738675560167014408) (lf 729161) (lf 729161)) (node (lf 140204310323383) (lf 747672310303211528) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1351843) (lf 1080980466318344259) (lf 1351843) (lf 1351843)) (node (lf 1548349) (lf 9298122878036193493036) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 972862741193359374) (lf 1892581) (lf 1892581)) (node (lf 925793) (lf 6125057704176870785044) (lf 925793) (lf 925793))) (node (node (lf 101716168335525) (lf 100062001020956) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745223) (lf 7822338320538517733428) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992018976014504) (lf 1044925283906158628) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3211569) (lf 1071946878650023972) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90117) (lf 3375413) (lf 7969822192339821985828) (lf 90117)) (node (lf 128104447402121) (lf 109957605818396) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874249) (lf 9371864822732938641460) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 1107975678689460260) (lf 16040943819) (lf 16040943819))) (node (node (lf 13490266249) (lf 3342697) (lf 1108013059601662032) (lf 13490266249)) (node (lf 96218744414351) (lf 954863182198259742) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309182611) (lf 112156629123148) (lf 16309182611) (lf 16309182611)) (node (lf 62129856913489) (lf 1098987171132375110) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954862087049461892) (lf 810742501865848876) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407855638) (lf 8855355982071061905448) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564360392) (lf 137997836484616) (lf 14564360392) (lf 14564360392)) (node (lf 1144050111280234678) (lf 972852292208689160) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 29140078370853) (lf 1080981565829988419) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107757) (lf 9298239971626505338924) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 1130534357884059662) (lf 1990887) (lf 1990887)) (node (lf 3260675) (lf 7969732111551181389844) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3522875) (lf 1071946878650286116) (lf 1089541)) (node (lf 15772000427) (lf 1135023662652096540) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 1135006070466150452) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873101) (lf 1130534359494672422) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9887652997285959254020) (lf 3391869) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11216124826914795126824) (lf 6443089950) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14564368533) (lf 9372026965513663807564) (lf 14564368533) (lf 14564368533)) (node (lf 132507124990184) (lf 1044953871208480856) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 117657878806662) (lf 1135002771931029550) (lf 117657878806662) (lf 117657878806662)) (node (lf 9076653869361651925158) (lf 1080956277062631464) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056415) (lf 1107970729612066824) (lf 2056415) (lf 2056415)) (node (lf 958521) (lf 6789077436038792790028) (lf 958521) (lf 958521))) (node (node (lf 1368103) (lf 100059182252060) (lf 1368103) (lf 1368103)) (node (lf 1564855) (lf 819750796135940142) (lf 1564855) (lf 1564855)) (node (lf 15638241445) (lf 1062934734143586324) (lf 15638241445) (lf 15638241445)) (node (lf 3244301) (lf 738672807629848598) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1351813) (lf 3178833) (lf 1107976775717486630) (lf 1351813)) (node (lf 90673421238059478307651620) (lf 92364211552286) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523106831) (lf 100062001217590) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298240007368016167084) (lf 138004547862576) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9961448981879698046982) (lf 116553870237724) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 31339638464533) (lf 1144046255204073502) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038389123694614) (lf 1144052852273938510) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389566517) (lf 1130538761970434152) (lf 8389566517) (lf 8389566517))) (node (node (lf 1261056277933637652) (lf 1135007172595253302) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12416639145) (lf 9297969755648862617644) (lf 12416639145) (lf 12416639145)) (node (lf 6241755165) (lf 85221547048972) (lf 6241755165) (lf 6241755165)) (node (lf 2072701) (lf 9076861010750892507148) (lf 2072701) (lf 2072701))) (node (node (lf 6715398561535624495238) (lf 810742494416699420) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15369576581) (lf 1135002771931119662) (lf 15369576581) (lf 15369576581)) (node (lf 7986798631) (lf 1130512368188047382) (lf 7986798631) (lf 7986798631)) (node (lf 3359007) (lf 1062931982679670806) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134610055) (lf 3539291) (lf 1108015258624950320) (lf 10134610055)) (node (lf 1062952877763625100) (lf 963865983540641822) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62128917192777) (lf 9372026953419035902006) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090799) (lf 1130533261190987832) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013723795) (lf 6442737694) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 9371729708147047514152) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401685) (lf 1135039055815114848) (lf 5973401685) (lf 5973401685)) (node (lf 8523800691) (lf 6051207670890045292552) (lf 8523800691) (lf 8523800691))) (node (node (lf 34636696838159) (lf 1144026463994478659) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564851) (lf 954857684640317484) (lf 1564851) (lf 1564851)) (node (lf 17114587351) (lf 1130493675953225742) (lf 17114587351) (lf 17114587351)) (node (lf 1148555359906676926) (lf 828740400520232974) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 31339370061861) (lf 1080959575597105180) (lf 31339370061861) (lf 31339370061861)) (node (lf 118210990497927) (lf 7527091336166825705524) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789404873) (lf 747687708499165220) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375405) (lf 7305658340891777351716) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506485) (lf 9002839860469435924516) (lf 77978150488493595035746308)) (node (lf 128105521160329) (lf 963882476215304220) (lf 128105521160329) (lf 128105521160329)) (node (lf 13490512009) (lf 1080962874132250676) (lf 13490512009) (lf 13490512009)) (node (lf 62129722712141) (lf 1130504672680280102) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 80396297311661228071944203) (lf 3162479) (lf 9076870070726705397868) (lf 80396297311661228071944203)) (node (lf 131403384938639) (lf 1135007169977434142) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544200349672429731860) (lf 7896161338824648720460) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 62129856716849) (lf 118757658394704) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2080563219) (lf 94568939372588) (lf 2080563219) (lf 2080563219)) (node (lf 101717107957927) (lf 963862685006020648) (lf 101717107957927) (lf 101717107957927)) (node (lf 1007709) (lf 1130512367248523272) (lf 1007709) (lf 1007709)) (node (lf 974965) (lf 8707691939896383438856) (lf 974965) (lf 974965))) (node (node (lf 88255274414894044026257412) (lf 138546787385411) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1548461) (lf 7527082325669036064814) (lf 1548461) (lf 1548461)) (node (lf 1990819) (lf 675621316220600340) (lf 1990819) (lf 1990819)) (node (lf 3482023) (lf 828743699055116308) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 8781623046772594769956) (lf 1409392645)) (node (lf 1417261) (lf 1135024762163740700) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 9372080995515052818484) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 1130538757541249062) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13758472331) (lf 3539325) (lf 13758472331) (lf 13758472331)) (node (lf 3691421747) (lf 116554675683358) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406036) (lf 1080980466318344270) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175169768) (lf 1071975468972752984) (lf 16175169768) (lf 16175169768))) (node (node (lf 963870385950048390) (lf 98962489376803) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 31339772813353) (lf 9372026945722454507560) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728667) (lf 1130484879725854732) (lf 1728667) (lf 1728667)) (node (lf 860249) (lf 6789140486433576091660) (lf 860249) (lf 860249))) (node (node (lf 88859811120685952419553314) (lf 6442696732) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 17114325175) (lf 900815589428756526) (lf 17114325175) (lf 17114325175)) (node (lf 2007269) (lf 1098963531162615828) (lf 2007269) (lf 2007269)) (node (lf 3375385) (lf 747680004737122326) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 972868784883367974) (lf 2617319431)) (node (lf 90673421238059478307602444) (lf 1080956277062172702) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100948774286038799349235726) (lf 954863183003811894) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298240007367613317292) (lf 138005084799024) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11745222795) (lf 6442999836) (lf 11745222795) (lf 11745222795)) (node (lf 64324987297813) (lf 7379472340983537303592) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441649815) (lf 1080980466318442580) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664576181) (lf 1108015258624950299) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269787) (lf 109962102161480) (lf 1269787) (lf 1269787)) (node (lf 499763) (lf 9297978762848117375020) (lf 499763) (lf 499763)) (node (lf 16980353229) (lf 1130531059214909452) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054703836) (lf 7969669057857863204878) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8486322024707295297670) (lf 963864884028997660) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 116561924391044) (lf 9298113871936450363438) (lf 116561924391044) (lf 116561924391044)) (node (lf 15638257863) (lf 972862741730230294) (lf 15638257863) (lf 15638257863)) (node (lf 3490079) (lf 7969822184643240591382) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3440993) (lf 9002983986652628320312) (lf 13355901063)) (node (lf 26941189316623) (lf 1144009971319816222) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396716473473078755400) (lf 109957605867592) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203773485231) (lf 1107986673805738040) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1946329107) (lf 138549404860446) (lf 1946329107) (lf 1946329107)) (node (lf 9002857885867424759972) (lf 9297969753449839362088) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401673) (lf 85221278965768) (lf 5973401673) (lf 5973401673)) (node (lf 65428660084791) (lf 738665108900970504) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10551960982613777399830) (lf 131948912164899) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466539) (lf 1135001672419491884) (lf 1466539) (lf 1466539)) (node (lf 843877) (lf 137998239137806) (lf 843877) (lf 843877)) (node (lf 8523849825) (lf 8560181040999756775438) (lf 8523849825) (lf 8523849825))) (node (node (lf 57728185999397) (lf 98961281417244) (lf 57728185999397) (lf 57728185999397)) (node (lf 126457260597382) (lf 9297978767246163886132) (lf 126457260597382) (lf 126457260597382)) (node (lf 132506789388457) (lf 828752501791981604) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359023) (lf 8707610890496253411364) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 8560181053094384680996) (lf 1335429)) (node (lf 1044936279962468488) (lf 1144026463994478620) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15638143177) (lf 8855392017465150701620) (lf 15638143177) (lf 15638143177)) (node (lf 68727060930605) (lf 137999850012710) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 1071952929991475342) (lf 1135017065582231582) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12544308438262711230484) (lf 963882476886474828) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 62129722499121) (lf 129752774836304) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5838725143) (lf 1080958476085649452) (lf 5838725143) (lf 5838725143)) (node (lf 101717107859607) (lf 1144006672785195048) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608356753915930) (lf 1130522262853320712) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 974953) (lf 972852292208951304) (lf 974953) (lf 974953))) (node (node (lf 125905424130181) (lf 1144046257687216240) (lf 125905424130181) (lf 125905424130181)) (node (lf 16980091053) (lf 8855247898978539700270) (lf 16980091053) (lf 16980091053)) (node (lf 7852597349) (lf 85222083657748) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 9076626827968315326484) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3342663) (lf 8781695104366632828964) (lf 10000343173)) (node (lf 33538393350181) (lf 139646433230876) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124504285601153036) (lf 7822338321638029361206) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104396091597) (lf 138001997414448) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 918828891447050372) (lf 3441023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308936883) (lf 117654187327518) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254295) (lf 1080981565829988430) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577896691) (lf 1130538760896692312) (lf 16577896691) (lf 16577896691))) (node (node (lf 3825393673) (lf 1135006073083625524) (lf 3825393673) (lf 3825393673)) (node (lf 3825655849) (lf 7527055302971760164908) (lf 3825655849) (lf 3825655849)) (node (lf 1810525) (lf 747682759690207244) (lf 1810525) (lf 1810525)) (node (lf 13872483031964266987576) (lf 8560027917512914272268) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 100617059377319) (lf 783718697226534940) (lf 100617059377319) (lf 100617059377319)) (node (lf 12752224440) (lf 7896125293534955274286) (lf 12752224440) (lf 12752224440)) (node (lf 7449944167) (lf 747682760361295894) (lf 7449944167) (lf 7449944167)) (node (lf 3490073) (lf 8560036930209727168534) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 1062950674377408560) (lf 4764852231)) (node (lf 103915460010125) (lf 918828887084204062) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412365) (lf 963870382258569270) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438324303) (lf 1130512370469748792) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1171597) (lf 139646432993308) (lf 1171597) (lf 1171597)) (node (lf 93091568025198314593222676) (lf 774711501327269928) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798002144061571270) (lf 9372026969911710318676) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664330421) (lf 1099009161364930670) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1269907) (lf 1135017065582231619) (lf 1269907) (lf 1269907)) (node (lf 1007679) (lf 7822320301741961707564) (lf 1007679) (lf 1007679)) (node (lf 6510338127) (lf 1130534357749841932) (lf 6510338127) (lf 6510338127)) (node (lf 9335178535360133824700) (lf 7305649321597894688782) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 22542605918217) (lf 1144008871808172060) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 9298122879135705120814) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1130531059885998102) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 1062931982679932950) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2751537159) (lf 3162467) (lf 972886377069412422) (lf 2751537159)) (node (lf 34637770711055) (lf 963869282075574302) (lf 34637770711055) (lf 34637770711055)) (node (lf 7718232147) (lf 9298122893429356281928) (lf 7718232147) (lf 7718232147)) (node (lf 1144046262788374702) (lf 972886381565771846) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 5704491029) (lf 783718705078321192) (lf 5704491029) (lf 5704491029)) (node (lf 31339772698647) (lf 819747497601056808) (lf 31339772698647) (lf 31339772698647)) (node (lf 729173) (lf 698136016694919176) (lf 729173) (lf 729173)) (node (lf 140204310421687) (lf 8707601867903835865096) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 303139) (lf 963886874261880899) (lf 303139) (lf 303139)) (node (lf 2056363) (lf 9371900847131911159852) (lf 2056363) (lf 2056363)) (node (lf 843843) (lf 1130512367651176462) (lf 843843) (lf 843843)) (node (lf 1024113) (lf 8781623034677966864398) (lf 1024113) (lf 1024113))) (node (node (lf 57727649128457) (lf 1144013269854748700) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933703852103) (lf 8855337974269622157364) (lf 48933703852103) (lf 48933703852103)) (node (lf 1080992019110461608) (lf 90170356006948) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506479) (lf 972867685371478052) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204363) (lf 3391803) (lf 9076689887159191650340) (lf 1204363)) (node (lf 3154468875) (lf 138546787237916) (lf 3154468875) (lf 3154468875)) (node (lf 1044953874296258696) (lf 8855401024664405458996) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68726792233005) (lf 1130531060959739942) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 24740957888523) (lf 3449251) (lf 24740957888523) (lf 24740957888523)) (node (lf 62125695688749) (lf 1080976068271767582) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832836821) (lf 1080976068271931468) (lf 14832836821) (lf 14832836821)) (node (lf 7583965233) (lf 134150821412944) (lf 7583965233) (lf 7583965233))) (node (node (lf 47832447049751) (lf 900815593925050414) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968418983) (lf 963862685677174824) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056413) (lf 1071941932593037320) (lf 2056413) (lf 2056413)) (node (lf 7986815033) (lf 9076861008551869251592) (lf 7986815033) (lf 7986815033))) (node (node (lf 8412526040113757855906) (lf 92361661333532) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341879) (lf 7527091332868290822190) (lf 8523341879) (lf 8523341879)) (node (lf 7852564517) (lf 1130512368053829652) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 6125057705276382412822) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3539277) (lf 828753594659766310) (lf 11074117765)) (node (lf 59926672416781) (lf 774711497837576222) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906480269) (lf 9298077847537477845046) (lf 15906480269) (lf 15906480269)) (node (lf 139104127590573) (lf 138003205521456) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43433863536651) (lf 94568939094044) (lf 43433863536651) (lf 43433863536651)) (node (lf 8929043885775664726162) (lf 131948912312350) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103366625961301253300994070) (lf 138546787385422) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9224480056519836713138) (lf 1130534363923857512) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5972860937) (lf 100062001020963) (lf 5972860937) (lf 5972860937)) (node (lf 466997) (lf 7527082324569524437036) (lf 466997) (lf 466997)) (node (lf 6510321693) (lf 828747552983023628) (lf 6510321693) (lf 6510321693)) (node (lf 2072827) (lf 828739301008605196) (lf 2072827) (lf 2072827))) (node (node (lf 127005875314855) (lf 1080956277062172700) (lf 127005875314855) (lf 127005875314855)) (node (lf 14295867593) (lf 9371864819434403758126) (lf 14295867593) (lf 14295867593)) (node (lf 7986864231) (lf 828747553654112278) (lf 7986864231) (lf 7986864231)) (node (lf 3440925) (lf 828744798566744086) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 1098997064119550000) (lf 9597689991)) (node (lf 1062952877763674276) (lf 1135001672419213342) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62128917192783) (lf 1080963973644025910) (lf 62128917192783) (lf 62128917192783)) (node (lf 61029808201775) (lf 1130522266074546232) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 1204243) (lf 98966985670686) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 783718699374067752) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061472918) (lf 1144031961552781398) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135041812513849524) (lf 1108019659154571380) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10478164980977407000588) (lf 112161125564492) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548467) (lf 7822338316140471222316) (lf 1548467) (lf 1548467)) (node (lf 6376054815) (lf 1130538755796418572) (lf 6376054815) (lf 6376054815)) (node (lf 140204310388927) (lf 8781388847497343172622) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 57727649128487) (lf 95662746484764) (lf 57727649128487) (lf 57727649128487)) (node (lf 98530627489893313900199942) (lf 1144009971320225838) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266164902) (lf 1098963531296833558) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227943) (lf 9076770944255903072278) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11342520455) (lf 3178857) (lf 8781623065464292442182) (lf 11342520455)) (node (lf 91277957880799342247591950) (lf 1144013269854748702) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16309199059) (lf 9298239987019668127816) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946281) (lf 1062958374113345606) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136283283) (lf 1080956280485314600) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633258023) (lf 900812290893873192) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441764553) (lf 1130493675550572552) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204310192311) (lf 7969741112153366380552) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1368227) (lf 1135023662652096579) (lf 1368227) (lf 1368227)) (node (lf 4094074925) (lf 9371909854331165917228) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 1044920335231418382) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 738671705970737172) (lf 3162371) (lf 3162371))) (node (node (lf 92919941079177) (lf 1080963973643681820) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166964745) (lf 7896125296833490157620) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449976939) (lf 1062939682415673380) (lf 7449976939) (lf 7449976939)) (node (lf 3244337) (lf 1098968476816900132) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 286725) (lf 3391797) (lf 8560118002699601379364) (lf 286725)) (node (lf 101716168319113) (lf 1135017065582231580) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745161) (lf 954862082686828596) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943787) (lf 91269867372582) (lf 16040943787) (lf 16040943787))) (node (node (lf 900812293645844612) (lf 3359083) (lf 1108015258624950352) (lf 900812293645844612)) (node (lf 131403384971431) (lf 963870381587218462) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158293) (lf 1080976068271784012) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129856913457) (lf 1130537660177088582) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 954862087049461892) (lf 810742495423397932) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104703966975552176150) (lf 9298077839840896450600) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 778333) (lf 828747552714588168) (lf 778333) (lf 778333)) (node (lf 1112522164304265398) (lf 1044909887320358920) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 88253503491431971867082756) (lf 1135024762163740739) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8389107741) (lf 9372026947921477763116) (lf 8389107741) (lf 8389107741)) (node (lf 1892515) (lf 1098963530759962638) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 8560027921910960783380) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3244349) (lf 1098968476817162276) (lf 872488965)) (node (lf 11745452171) (lf 1144030862041055260) (lf 11745452171) (lf 11745452171)) (node (lf 15772246155) (lf 1144013269855109172) (lf 15772246155) (lf 15772246155)) (node (lf 132507057873069) (lf 1098969578946330662) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9887797121270128132100) (lf 3416479) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1369155862660497448) (lf 131948912164894) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 134704738771093) (lf 9372081008709192351820) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507124990184) (lf 1130531064315183192) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 117659959222418) (lf 1144009973803499566) (lf 117659959222418) (lf 117659959222418)) (node (lf 9076653869361651925142) (lf 1134999473396383784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826971) (lf 1130538755527983112) (lf 1826971) (lf 1826971)) (node (lf 7852597337) (lf 7969669056758351577100) (lf 7852597337) (lf 7852597337))) (node (node (lf 30239724216359) (lf 112155286552604) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564847) (lf 9297978763947629002798) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 1130533258775068692) (lf 16443613413) (lf 16443613413)) (node (lf 3162383) (lf 7969732112650693017622) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3244369) (lf 8560118003799113007142) (lf 1105927)) (node (lf 90673421184014633310388236) (lf 954855485616750622) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 61028331806735) (lf 1080963973643878454) (lf 61028331806735) (lf 61028331806735)) (node (lf 8855504637150434525356) (lf 130852286480432) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9961593097067773902854) (lf 117653516083228) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 64325255864357) (lf 1144052852273938462) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748119) (lf 963886874932985940) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564533) (lf 1130534364192292972) (lf 7852564533) (lf 7852564533))) (node (node (lf 10330573028832359645192) (lf 1135007169977540662) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 12416622761) (lf 9371756731943835041836) (lf 12416622761) (lf 12416622761)) (node (lf 8389369885) (lf 137998105182220) (lf 8389369885) (lf 8389369885)) (node (lf 8389566573) (lf 6051198666989325418510) (lf 8389566573) (lf 8389566573))) (node (node (lf 8486322024707362447522) (lf 900814488306286620) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15369674957) (lf 1144009971320078382) (lf 15369674957) (lf 15369674957)) (node (lf 6912794663) (lf 85222218137622) (lf 6912794663) (lf 6912794663)) (node (lf 3408159) (lf 1071939182068629526) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 972878680488017976) (lf 11208351879)) (node (lf 1433647) (lf 95663954444318) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502292552) (lf 9372080996614564446262) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 140203907735783) (lf 1071957876786708536) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161207443) (lf 6442999838) (lf 14161207443) (lf 14161207443)) (node (lf 103915996881045) (lf 7527082322370501181480) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401685) (lf 1144046255204073568) (lf 5973401685) (lf 5973401685)) (node (lf 8523800663) (lf 675614714117668872) (lf 8523800663) (lf 8523800663))) (node (node (lf 52228882882575) (lf 116553870327875) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564843) (lf 963864884029276204) (lf 1564843) (lf 1564843)) (node (lf 17047478486) (lf 747682759824424974) (lf 17047478486) (lf 17047478486)) (node (lf 9408965512754617893054) (lf 9076626824669780443150) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 26940786647049) (lf 1135002771930857500) (lf 26940786647049) (lf 26940786647049)) (node (lf 127008023044231) (lf 819754093462863924) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789404841) (lf 1130494776941264932) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391789) (lf 747687703466000420) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 9076626836764408348708) (lf 1106053)) (node (lf 828755251310133384) (lf 112156629106716) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668906183) (lf 1135006070466002996) (lf 128107668906183) (lf 128107668906183)) (node (lf 68726792478797) (lf 891803996086911014) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9597722763) (lf 3285391) (lf 9076897092324469669996) (lf 9597722763)) (node (lf 131404458745999) (lf 1144014369366392862) (lf 131404458745999) (lf 131404458745999)) (node (lf 102762974726248130400632852) (lf 954875277631717452) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695761) (lf 138003205521488) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5838659603) (lf 94568939520044) (lf 5838659603) (lf 5838659603)) (node (lf 135802102669491) (lf 92365419823144) (lf 135802102669491) (lf 135802102669491)) (node (lf 778323) (lf 85221278613512) (lf 778323) (lf 778323)) (node (lf 7986913385) (lf 891787498379329544) (lf 7986913385) (lf 7986913385))) (node (node (lf 99517413531813) (lf 139648916504672) (lf 99517413531813) (lf 99517413531813)) (node (lf 2072765) (lf 810743595673223214) (lf 2072765) (lf 2072765)) (node (lf 1089999768121016482) (lf 738675560972320788) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3514795) (lf 972858889278455828) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 9002983975657512042532) (lf 2483134469)) (node (lf 26941055131661) (lf 1144031961552699420) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124504285802504266) (lf 7896107283534492270646) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 139104396091621) (lf 101165472088112) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11610988677) (lf 3359103) (lf 11610988677) (lf 11610988677)) (node (lf 92487031301390908245950482) (lf 1080980466318344222) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 1135023662652096590) (lf 1761367) (lf 1761367)) (node (lf 1990771) (lf 1130534362850115672) (lf 1990771) (lf 1990771))) (node (node (lf 1543675913) (lf 98966986031156) (lf 1543675913) (lf 1543675913)) (node (lf 3825655861) (lf 9372080988917983051816) (lf 3825655861) (lf 3825655861)) (node (lf 2056395) (lf 698140415009931276) (lf 2056395) (lf 2056395)) (node (lf 860217) (lf 7305649320498383061004) (lf 860217) (lf 860217))) (node (node (lf 88859811084653856798556166) (lf 131948911771676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17114325167) (lf 9298059828740921819182) (lf 17114325167) (lf 17114325167)) (node (lf 16443547813) (lf 1130537656821645332) (lf 16443547813) (lf 16443547813)) (node (lf 3408153) (lf 6789149499130388987926) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764803079) (lf 3424597) (lf 8560262118987189125158) (lf 4764803079)) (node (lf 95119232770189) (lf 1134999473395925022) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465358) (lf 8855392018564662329398) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 135250333057072) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 131948912074780) (lf 11745222791) (lf 11745222791)) (node (lf 93089501971846011145191444) (lf 7527046293573482151976) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804250415255) (lf 1135023662652194900) (lf 135804250415255) (lf 135804250415255)) (node (lf 134706483601589) (lf 1108015261108060268) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 237595) (lf 1080973872671359048) (lf 237595) (lf 237595)) (node (lf 499755) (lf 9371765739143089799212) (lf 499755) (lf 499755)) (node (lf 138553297895628) (lf 1062934733606715404) (lf 138553297895628) (lf 138553297895628)) (node (lf 1139548161054703804) (lf 6125057700878335901710) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1384489) (lf 94564442800156) (lf 1384489) (lf 1384489)) (node (lf 125358017413252) (lf 9371900848231422787630) (lf 125358017413252) (lf 125358017413252)) (node (lf 15638257831) (lf 972859991139221526) (lf 15638257831) (lf 15638257831)) (node (lf 3522847) (lf 9076626829067826954262) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 8707908139066776682552) (lf 13356032135)) (node (lf 61026184060967) (lf 819754091852234782) (lf 61026184060967) (lf 61026184060967)) (node (lf 1728595) (lf 954873078608461896) (lf 1728595) (lf 1728595)) (node (lf 140203773452463) (lf 1130538758749208632) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3556941843) (lf 138546787147806) (lf 3556941843) (lf 3556941843)) (node (lf 9002857885867424759956) (lf 9371756729744811786280) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 729175) (lf 10402881584) (lf 729175) (lf 729175)) (node (lf 69826975031351) (lf 6789140484234552836104) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10551960982613777399822) (lf 131948912164931) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466523) (lf 1144008871808450604) (lf 1466523) (lf 1466523)) (node (lf 876645) (lf 828747553117241358) (lf 876645) (lf 876645)) (node (lf 1040497) (lf 972855590743834638) (lf 1040497) (lf 1040497))) (node (node (lf 57727112224777) (lf 98962489376796) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035945575462789254) (lf 9371765743541136310324) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 128108474212521) (lf 1130504672546062372) (lf 128108474212521) (lf 128108474212521)) (node (lf 3408175) (lf 828752495148138532) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138823) (lf 3473719) (lf 8707755005684329529380) (lf 1138823)) (node (lf 1044936279962452104) (lf 117653516173340) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14564270217) (lf 9298113875234985246772) (lf 14564270217) (lf 14564270217)) (node (lf 62129722466349) (lf 972868789379727398) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260750) (lf 112155421147166) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771155) (lf 8855401037858544992332) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584161873) (lf 138004547862608) (lf 7584161873) (lf 7584161873))) (node (node (lf 5838921751) (lf 1135001675037114412) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669479) (lf 954855486422417448) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827037) (lf 1044920334828765192) (lf 1827037) (lf 1827037)) (node (lf 974937) (lf 1044909887320621064) (lf 974937) (lf 974937))) (node (node (lf 99517413499013) (lf 1144046255204073539) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 9297969756748374245422) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 137998641790996) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 9002983966861419020308) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3375437) (lf 9076843009546522525732) (lf 11074084997)) (node (lf 26941055082509) (lf 1135039055815114780) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480331) (lf 7896125297933001785398) (lf 15906480331) (lf 15906480331)) (node (lf 139104396091565) (lf 10402529328) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 1080981565829988382) (lf 12282388627) (lf 12282388627)) (node (lf 65426781003799) (lf 1135024762163740750) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443662515) (lf 1062977065811017832) (lf 16443662515) (lf 16443662515))) (node (node (lf 5972877321) (lf 1135006070465912884) (lf 5972877321) (lf 5972877321)) (node (lf 466999) (lf 783720898397323308) (lf 466999) (lf 466999)) (node (lf 6510321749) (lf 1130494775330652172) (lf 6510321749) (lf 6510321749)) (node (lf 1024123) (lf 9002749775282748817420) (lf 1024123) (lf 1024123))) (node (node (lf 96218610196615) (lf 918826688060915740) (lf 96218610196615) (lf 96218610196615)) (node (lf 581699) (lf 918829987938271278) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 1130494776001740822) (lf 7986815079) (lf 7986815079)) (node (lf 3522841) (lf 8707610882799672016918) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617434119) (lf 3408215) (lf 1098979471933243440) (lf 2617434119)) (node (lf 130304812884133) (lf 94563234840606) (lf 130304812884133) (lf 130304812884133)) (node (lf 62127843434573) (lf 8855401025763917086774) (lf 62127843434573) (lf 62127843434573)) (node (lf 61030076637231) (lf 101165472284728) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1171593) (lf 92369915805726) (lf 1171593) (lf 1171593)) (node (lf 101716973740197) (lf 9297933724652820332584) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191327264458147414166) (lf 9372081013107238862932) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 134705544077493) (lf 1130537662861443182) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1269899) (lf 1144024267454660680) (lf 1269899) (lf 1269899)) (node (lf 417835) (lf 7896107278036934131756) (lf 417835) (lf 417835)) (node (lf 8523620447) (lf 1098963530625744908) (lf 8523620447) (lf 8523620447)) (node (lf 2089087) (lf 738668409583337486) (lf 2089087) (lf 2089087))) (node (node (lf 57727112241189) (lf 810743593928343580) (lf 57727112241189) (lf 57727112241189)) (node (lf 47834058006599) (lf 9371909855430677545006) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781959) (lf 1062934734277804054) (lf 16577781959) (lf 16577781959)) (node (lf 3309861) (lf 8560262110191096102934) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2751537157) (lf 3195235) (lf 1044943972181082182) (lf 2751537157)) (node (lf 61026049777679) (lf 98962489376798) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839151123) (lf 1080973869248675912) (lf 5839151123) (lf 5839151123)) (node (lf 1144046262788341934) (lf 1130522267014070342) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 3556941829) (lf 92369916117032) (lf 3556941829) (lf 3556941829)) (node (lf 65424767508519) (lf 9297978760649094119464) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288969) (lf 698139315229851656) (lf 6510288969) (lf 6510288969)) (node (lf 135805995245751) (lf 747672308155727880) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 319523) (lf 116559172075604) (lf 319523) (lf 319523)) (node (lf 2056347) (lf 963864884700430380) (lf 2056347) (lf 2056347)) (node (lf 843811) (lf 85221681266702) (lf 843811) (lf 843811)) (node (lf 1024097) (lf 9076861011850404134926) (lf 1024097) (lf 1024097))) (node (node (lf 57728185999369) (lf 918834384642424860) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874311) (lf 9298059832039456702516) (lf 57729796874311) (lf 57729796874311)) (node (lf 1049465172316979368) (lf 137999715794980) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3522863) (lf 1044925280483147812) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335435) (lf 3440955) (lf 972867685371740196) (lf 1335435)) (node (lf 7181033515) (lf 139646433083420) (lf 7181033515) (lf 7181033515)) (node (lf 5302231115) (lf 9298122882434240004148) (lf 5302231115) (lf 5302231115)) (node (lf 110016382146554406048989228) (lf 1062940781927301158) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 42333143932939) (lf 3187075) (lf 42333143932939) (lf 42333143932939)) (node (lf 62125695688745) (lf 1135019264605519902) (lf 62125695688745) (lf 62125695688745)) (node (lf 134705007239381) (lf 1135019264605683788) (lf 134705007239381) (lf 134705007239381)) (node (lf 111225344864161882050265136) (lf 138005084799056) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 118209782145171) (lf 95668451000366) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322663) (lf 8855401018067335692328) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810587) (lf 1130534357481406472) (lf 1810587) (lf 1810587)) (node (lf 7986683961) (lf 6789068428839538032652) (lf 7986683961) (lf 7986683961))) (node (node (lf 8412490009117514285188) (lf 94560953024540) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228243487) (lf 819750794927980590) (lf 4228243487) (lf 4228243487)) (node (lf 15906709733) (lf 85222083919892) (lf 15906709733) (lf 15906709733)) (node (lf 3457291) (lf 738672805482364950) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1155205) (lf 3359055) (lf 91264834207782) (lf 1155205)) (node (lf 33538124849165) (lf 783718697226534942) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062970472097464460) (lf 9371864823832450269238) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130307497500845) (lf 127553751547952) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 25840603750407) (lf 98966985670684) (lf 25840603750407) (lf 25840603750407)) (node (lf 1482805) (lf 138546787385374) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 139646433230926) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 1099005862830047336) (lf 2007157) (lf 2007157))) (node (node (lf 5973155861) (lf 100066497658934) (lf 5973155861) (lf 5973155861)) (node (lf 466985) (lf 810742496161595436) (lf 466985) (lf 466985)) (node (lf 6241820749) (lf 1130504670935449612) (lf 6241820749) (lf 6241820749)) (node (lf 2089211) (lf 1098955282677366796) (lf 2089211) (lf 2089211))) (node (node (lf 100617059360903) (lf 1134999473395925020) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758963845) (lf 963865983540903982) (lf 13758963845) (lf 13758963845)) (node (lf 7449927751) (lf 828744803063103510) (lf 7449927751) (lf 7449927751)) (node (lf 3473693) (lf 82468741185558) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 1062977062656868400) (lf 10134560903)) (node (lf 1062944631225090188) (lf 1144008871808172062) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395977) (lf 1135007169977778230) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438094895) (lf 1044936279022436408) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1543675923) (lf 100066497314846) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 7895990182247599030312) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 9298239994716249522262) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1103514964915290292) (lf 1130538762775740532) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10478164998020038606868) (lf 112156629106755) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548459) (lf 918828888426643500) (lf 1548459) (lf 1548459)) (node (lf 8523604047) (lf 698140415144149006) (lf 8523604047) (lf 8523604047)) (node (lf 1148555360443678942) (lf 9002749776382260445198) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 31338833174537) (lf 954858784151683100) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217785703672605851654) (lf 9298239972726016966702) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 1130537656955863062) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 9076861016248450646038) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13490004103) (lf 3211625) (lf 9076861042636729712710) (lf 13490004103)) (node (lf 91277957943850287122169870) (lf 900819985864507422) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295916691) (lf 9372026963314640552008) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946257) (lf 1130533262130511942) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 98966046916740) (lf 1134999476013858856) (lf 98966046916740) (lf 98966046916740)) (node (lf 65424633159703) (lf 8855337967672552390696) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564376788) (lf 747682759421771784) (lf 14564376788) (lf 14564376788)) (node (lf 135805189939383) (lf 8560036922513145774088) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1400995) (lf 1144030864524427348) (lf 1400995) (lf 1400995)) (node (lf 4094074909) (lf 1080958476085887020) (lf 4094074909) (lf 4094074909)) (node (lf 1990885) (lf 1130531059349127182) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 6789140490831622602772) (lf 3187075) (lf 3187075))) (node (node (lf 128104447402149) (lf 1135007169977434140) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 918833286473154612) (lf 57729259986953) (lf 57729259986953)) (node (lf 109412288176133265261412394) (lf 1130533259848810532) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3309873) (lf 1107975676205858852) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 548869) (lf 3424565) (lf 8707691955289546227748) (lf 548869)) (node (lf 128105521160357) (lf 112155421147164) (lf 128105521160357) (lf 128105521160357)) (node (lf 14564270279) (lf 963869282075787316) (lf 14564270279) (lf 14564270279)) (node (lf 9224444023324234301610) (lf 137999849750566) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1138699) (lf 3539307) (lf 9076861052532334362712) (lf 1138699)) (node (lf 131403384971407) (lf 100062001020958) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610133) (lf 1135019264605536332) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584211025) (lf 1107994370387132486) (lf 7584211025) (lf 7584211025))) (node (node (lf 116560313360516) (lf 900814494413422636) (lf 116560313360516) (lf 116560313360516)) (node (lf 93696104730989123407757334) (lf 9371864816135868874792) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761939) (lf 1130504670667014152) (lf 761939) (lf 761939)) (node (lf 1144050110474928310) (lf 1062924286098276360) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 88255274378863047984037892) (lf 131948912312387) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11658900734476825231388) (lf 9372080991117006307372) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1990891) (lf 1107970730014720014) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 6789149498030877360148) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 1107975676206120996) (lf 1409359877)) (node (lf 15772016811) (lf 117654187327516) (lf 15772016811) (lf 15772016811)) (node (lf 128656552321162) (lf 9298239976024551850036) (lf 128656552321162) (lf 128656552321162)) (node (lf 139104127639757) (lf 1130537658029604902) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9887797121271134789636) (lf 3473789) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1369155862660481064) (lf 138546787237918) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 14832803989) (lf 963886874261880910) (lf 14832803989) (lf 14832803989)) (node (lf 16175186156) (lf 1062968269717995608) (lf 16175186156) (lf 16175186156))) (node (node (lf 963870385950048390) (lf 918833285130903604) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653868811560468630) (lf 1144006672785342504) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 698136016963354636) (lf 1728715) (lf 1728715)) (node (lf 7852597305) (lf 6125057699778824273932) (lf 7852597305) (lf 7852597305))) (node (node (lf 30239724199943) (lf 5234737180) (lf 30239724199943) (lf 30239724199943)) (node (lf 2089151) (lf 9371765740242601426990) (lf 2089151) (lf 2089151)) (node (lf 1941733) (lf 1071941933398343700) (lf 1941733) (lf 1941733)) (node (lf 3211535) (lf 8560027923010472411158) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1006706695) (lf 3342675) (lf 8781478932684030279718) (lf 1006706695)) (node (lf 90673421238059478307651596) (lf 963862685005709342) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61028197523471) (lf 1135007169977630774) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007368015970476) (lf 138004682096688) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9961593105863866925062) (lf 6442737692) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 64325255864341) (lf 6420241649148895789096) (lf 64325255864341) (lf 64325255864341)) (node (lf 122610110881943) (lf 8855401042256591503444) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852433461) (lf 1099008061853302892) (lf 7852433461) (lf 7852433461))) (node (node (lf 1261056277933637640) (lf 1144014371850010678) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 101717040857256) (lf 819749696624312364) (lf 101717040857256) (lf 101717040857256)) (node (lf 14832804045) (lf 972862741059141644) (lf 14832804045) (lf 14832804045)) (node (lf 8389566525) (lf 6051207674188580175886) (lf 8389566525) (lf 8389566525))) (node (node (lf 8486285992611741450374) (lf 918828887084204060) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14295867525) (lf 954858784957300782) (lf 14295867525) (lf 14295867525)) (node (lf 16040927463) (lf 137998776270870) (lf 16040927463) (lf 16040927463)) (node (lf 3440927) (lf 1098960780235505686) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 1044936275599687736) (lf 13355835527)) (node (lf 26941189349415) (lf 1080959575597105182) (lf 26941189349415) (lf 26941189349415)) (node (lf 12396716465226540220488) (lf 918844281589432392) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507192058031) (lf 1130534360702631992) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7748434236364146507923) (lf 131952334995486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 810740298346299432) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288983) (lf 1144052852273938528) (lf 6510288983) (lf 6510288983)) (node (lf 8523800631) (lf 7969669054559328321544) (lf 8523800631) (lf 8523800631))) (node (node (lf 10551816850382935736334) (lf 117653516173379) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564827) (lf 94564443078700) (lf 1564827) (lf 1564827)) (node (lf 6510288977) (lf 1130494775464869902) (lf 6510288977) (lf 6510288977)) (node (lf 1040509) (lf 891790796914212878) (lf 1040509) (lf 1040509))) (node (node (lf 57727649128485) (lf 1144009971319816220) (lf 57727649128485) (lf 57727649128485)) (node (lf 126458200129735) (lf 819754094670823476) (lf 126458200129735) (lf 126458200129735)) (node (lf 128108608430249) (lf 90170355744804) (lf 128108608430249) (lf 128108608430249)) (node (lf 3457325) (lf 7969741127546529169444) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 891802891542118436) (lf 1138821)) (node (lf 1044936279962468516) (lf 1080976068271767580) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119310502125705) (lf 1144013269854961716) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129722662989) (lf 1130512369261789222) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 11476770955) (lf 3309935) (lf 11476770955) (lf 11476770955)) (node (lf 855780147877691534) (lf 963880277192015902) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544308436063486623764) (lf 8855392030659290234956) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 62129722695729) (lf 127553751547984) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2080563207) (lf 94564442988588) (lf 2080563207) (lf 2080563207)) (node (lf 105015777091751) (lf 1080956277062484008) (lf 105015777091751) (lf 105015777091751)) (node (lf 778315) (lf 137997836746760) (lf 778315) (lf 778315)) (node (lf 7986913369) (lf 7969885227341442498568) (lf 7986913369) (lf 7986913369))) (node (node (lf 95119098552453) (lf 139646433230915) (lf 95119098552453) (lf 95119098552453)) (node (lf 12685058221) (lf 7896017207143898185774) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 747682760227078164) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 1098959680723877908) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3227975) (lf 9076770951952484466724) (lf 2483200005)) (node (lf 24741897609229) (lf 131948912312348) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249052440094493458444) (lf 900819987475267638) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132507057823949) (lf 138001057775664) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13758472325) (lf 3383707) (lf 13758472325) (lf 13758472325)) (node (lf 12282405043) (lf 1135023662652096542) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254343) (lf 1144030862041055310) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913395) (lf 1130537661385048152) (lf 7986913395) (lf 7986913395))) (node (node (lf 3825393685) (lf 98962489499700) (lf 3825393685) (lf 3825393685)) (node (lf 3825655861) (lf 6641611587432091074604) (lf 3825655861) (lf 3825655861)) (node (lf 1663131) (lf 738675560435449868) (lf 1663131) (lf 1663131)) (node (lf 729145) (lf 738667310071709708) (lf 729145) (lf 729145))) (node (node (lf 88859811120682653817520134) (lf 138546786844700) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564857) (lf 918829986730311726) (lf 1564857) (lf 1564857)) (node (lf 1876133) (lf 1130538756333289492) (lf 1876133) (lf 1876133)) (node (lf 3424537) (lf 747680006884605974) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543626759) (lf 3490133) (lf 9076861025044543668262) (lf 1543626759)) (node (lf 130303739125925) (lf 1144006672784883742) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644899552838074382) (lf 9298113876334496874550) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856929839) (lf 138005219033136) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 95667109314694) (lf 138549404860444) (lf 95667109314694) (lf 95667109314694)) (node (lf 93091568025198314593337380) (lf 774711500119310376) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976533143) (lf 1144030862041153620) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664461525) (lf 1108015258960576620) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 253979) (lf 1080973869248479299) (lf 253979) (lf 253979)) (node (lf 516147) (lf 7527172396562072010796) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 1130533258238197772) (lf 1826911) (lf 1826911)) (node (lf 1139548161054572732) (lf 738668407435853838) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 26940786663461) (lf 1080958476085461020) (lf 26940786663461) (lf 26940786663461)) (node (lf 125358554284164) (lf 963865984212058158) (lf 125358554284164) (lf 125358554284164)) (node (lf 16577847527) (lf 1130522263792844822) (lf 16577847527) (lf 16577847527)) (node (lf 3178789) (lf 7969885235038023893014) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 9003074058645175894072) (lf 7305658333200028598407)) (node (lf 61026184060943) (lf 918833285130780702) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167571) (lf 963880277863219272) (lf 5839167571) (lf 5839167571)) (node (lf 1144046262788374758) (lf 108862053679174) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1946329093) (lf 139648916504606) (lf 1946329093) (lf 1946329093)) (node (lf 9002857884217955877012) (lf 7379517376979811090472) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288981) (lf 129752774959212) (lf 6510288981) (lf 6510288981)) (node (lf 113039213249465437307715638) (lf 738665111048454152) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 86441664369572064459407374) (lf 138546787237955) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056371) (lf 954857685445673004) (lf 2056371) (lf 2056371)) (node (lf 827459) (lf 1130504671069667342) (lf 827459) (lf 827459)) (node (lf 1040481) (lf 1044913185855504398) (lf 1040481) (lf 1040481))) (node (node (lf 31339370061833) (lf 1080962874132037660) (lf 31339370061833) (lf 31339370061833)) (node (lf 126458200121478) (lf 7527172400960118521908) (lf 126458200121478) (lf 126458200121478)) (node (lf 132506789159081) (lf 891802896575283236) (lf 132506789159081) (lf 132506789159081)) (node (lf 3440943) (lf 891802890870849572) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 8781541981979301953572) (lf 1204359)) (node (lf 1400875) (lf 6443089948) (lf 1400875) (lf 1400875)) (node (lf 15638012041) (lf 9371900851529957670964) (lf 15638012041) (lf 15638012041)) (node (lf 68726792429645) (lf 1130522264866586662) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 7453250302387237781643) (lf 3342711) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 963882476215304222) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311307530389) (lf 9298122895628379537484) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584161841) (lf 130852286480464) (lf 7584161841) (lf 7584161841))) (node (node (lf 30238650327059) (lf 1144008874291871788) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802102669463) (lf 8855392010868080934952) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810643) (lf 1130531058946473992) (lf 1810643) (lf 1810643)) (node (lf 974905) (lf 8560262102494514708488) (lf 974905) (lf 974905))) (node (node (lf 125906229502117) (lf 1144052854756982908) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309039) (lf 9371756733043346669614) (lf 4228309039) (lf 4228309039)) (node (lf 7852630117) (lf 828747553519894548) (lf 7852630117) (lf 7852630117)) (node (lf 3227913) (lf 9003056024455457079316) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122437) (lf 3457357) (lf 9076861023945032040484) (lf 1122437)) (node (lf 59926672416805) (lf 1144046255204073500) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980237) (lf 918834385984782390) (lf 13758980237) (lf 13758980237)) (node (lf 132507057627309) (lf 16844980272) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 25840603750411) (lf 98966985793588) (lf 25840603750411) (lf 25840603750411)) (node (lf 16308953267) (lf 1135024762163740702) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 1144031961552699470) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 1130533264412213352) (lf 16577880275) (lf 16577880275))) (node (node (lf 5973155863) (lf 1144013272338382900) (lf 5973155863) (lf 5973155863)) (node (lf 3825639465) (lf 783720899605282860) (lf 3825639465) (lf 3825639465)) (node (lf 6510321741) (lf 85221546786828) (lf 6510321741) (lf 6510321741)) (node (lf 1040507) (lf 9076536751577721241612) (lf 1040507) (lf 1040507))) (node (node (lf 127005338443943) (lf 92364211552284) (lf 127005338443943) (lf 127005338443943)) (node (lf 614467) (lf 8855355985369596788782) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 85222217875478) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 9002758787979561713686) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764917767) (lf 3424599) (lf 1107986671322202160) (lf 4764917767)) (node (lf 130303739076749) (lf 94564442800158) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 9298122883533751631926) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438291535) (lf 138001057972280) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1155209) (lf 94568939094046) (lf 1155209) (lf 1155209)) (node (lf 134702591025331) (lf 6715398561528040243240) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061571222) (lf 1080981565830070358) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513980628) (lf 1108016360619688046) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 33537050976269) (lf 954875276826345539) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558540946620442) (lf 900814489917128748) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338079) (lf 1130537656284774412) (lf 6510338079) (lf 6510338079)) (node (lf 8523800687) (lf 7969732108252646506510) (lf 8523800687) (lf 8523800687))) (node (node (lf 31339370061863) (lf 819750793317302300) (lf 31339370061863) (lf 31339370061863)) (node (lf 56630687948871) (lf 1080959575597514798) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781927) (lf 1071941933532561430) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 8707836062781040951318) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4899282953) (lf 3309923) (lf 8560262136579375169606) (lf 4899282953)) (node (lf 91276186993368266130636814) (lf 1080962874132037662) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 102158438002440724053245970) (lf 1135017065582428232) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1144045712696983726) (lf 1044943975603830854) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5704687637) (lf 92365419511843) (lf 5704687637) (lf 5704687637)) (node (lf 65424767508503) (lf 900812289685913640) (lf 65424767508503) (lf 65424767508503)) (node (lf 794713) (lf 698140414741495816) (lf 794713) (lf 794713)) (node (lf 140204310323415) (lf 6789149491433807593480) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 417827) (lf 116554675683395) (lf 417827) (lf 417827)) (node (lf 9224227824150015983770) (lf 8855401020266358947884) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 106994141370981130044981282) (lf 137998239399950) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8389533793) (lf 675621311187435540) (lf 8389533793) (lf 8389533793))) (node (node (lf 89464347826474012186542088) (lf 100060793061404) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 44535120453641) (lf 918833285265195060) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080992019110232232) (lf 972867689868099620) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3178801) (lf 1062939679261065252) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335443) (lf 3473723) (lf 1044925280483409956) (lf 1335443)) (node (lf 11745468587) (lf 116554675683356) (lf 11745468587) (lf 11745468587)) (node (lf 7181279307) (lf 9371909858729212428340) (lf 7181279307) (lf 7181279307)) (node (lf 110016824881924623227781164) (lf 1130533259983028262) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 42333143932933) (lf 3219847) (lf 42333143932933) (lf 42333143932933)) (node (lf 62125695672361) (lf 1144026463994478622) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510599237781) (lf 1144026463994642508) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507192107241) (lf 135250333057104) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118209782145159) (lf 95663954616366) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968320663) (lf 9298122875837170237480) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 1098963530357309448) (lf 1827027) (lf 1827027)) (node (lf 958569) (lf 6051207673089068548108) (lf 958569) (lf 958569))) (node (node (lf 8412526037914533249156) (lf 95660598870044) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341871) (lf 7822239238048180518958) (lf 8523341871) (lf 8523341871)) (node (lf 16443580645) (lf 1044920335634071572) (lf 16443580645) (lf 16443580645)) (node (lf 3522827) (lf 6789140491931134230550) (lf 3522827) (lf 3522827)))) (node (node (node (lf 11074183301) (lf 3457359) (lf 972868784883105830) (lf 11074183301)) (node (lf 59926403915789) (lf 900812289282998302) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523139655) (lf 954863182198456374) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104127393965) (lf 138004279394352) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43433863536647) (lf 112155286855708) (lf 43433863536647) (lf 43433863536647)) (node (lf 29140480991253) (lf 139646433230878) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511405016791359471638) (lf 1135039055815114830) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852679221) (lf 1130537662458789992) (lf 7852679221) (lf 7852679221))) (node (node (lf 5973155849) (lf 100062001127478) (lf 5973155849) (lf 5973155849)) (node (lf 12416639157) (lf 810742497369554988) (lf 12416639157) (lf 12416639157)) (node (lf 6241820701) (lf 891797947766325260) (lf 6241820701) (lf 6241820701)) (node (lf 2056435) (lf 8707691942095406694412) (lf 2056435) (lf 2056435))) (node (node (lf 127005875364007) (lf 1144006672784883740) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369674953) (lf 95663954706478) (lf 15369674953) (lf 15369674953)) (node (lf 7449927719) (lf 1130504671606538262) (lf 7449927719) (lf 7449927719)) (node (lf 3490077) (lf 972859988790083606) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3440987) (lf 1108013059601662000) (lf 11208302727)) (node (lf 1062952877763674252) (lf 918829986595848222) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62127843418185) (lf 1144014369366736950) (lf 62127843418185) (lf 62127843418185)) (node (lf 110620845065368920025317422) (lf 1130531062167699512) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10134659219) (lf 112155286855710) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 783718700582027304) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 9372026971011221946454) (lf 1777753) (lf 1777753)) (node (lf 1135041811574325428) (lf 6124985639985762959368) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10478164998020038606860) (lf 1080976068271767619) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548443) (lf 8855355984270085161004) (lf 1548443) (lf 1548443)) (node (lf 6375989279) (lf 1130485979371716622) (lf 6375989279) (lf 6375989279)) (node (lf 1148555360443678910) (lf 9076536752677232869390) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 57728185999399) (lf 963865983540641820) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217821732469624815622) (lf 9372026949020989390894) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584161833) (lf 1107970730551590934) (lf 7584161833) (lf 7584161833)) (node (lf 3326247) (lf 747687701318516772) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11342520453) (lf 3228009) (lf 1044953867785797712) (lf 11342520453)) (node (lf 91277957943850287122137102) (lf 918834384642424862) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16309215443) (lf 9372081006510169096264) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946225) (lf 1071965573368102982) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 116558232961156) (lf 1144006675268616232) (lf 116558232961156) (lf 116558232961156)) (node (lf 93694038668630720082395158) (lf 7822338313941447966760) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311374647496) (lf 1130494775062216712) (lf 119311374647496) (lf 119311374647496)) (node (lf 1144050111280365782) (lf 828737101985349640) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1466531) (lf 1144030862041055299) (lf 1466531) (lf 1466531)) (node (lf 8389107765) (lf 1135001672419639340) (lf 8389107765) (lf 8389107765)) (node (lf 1876131) (lf 1062934733740933134) (lf 1876131) (lf 1876131)) (node (lf 3195139) (lf 7305649324896429572116) (lf 3195139) (lf 3195139))) (node (node (lf 101716168335497) (lf 1144014369366392860) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333810761) (lf 8855355988668131672116) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960235) (lf 1071946881670430756) (lf 16040960235) (lf 16040960235)) (node (lf 3277107) (lf 7305739405685070168100) (lf 3277107) (lf 3277107)))))))
set_option maxRecDepth 524288 in
private def p35430 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37cc03c81350276008c8bd8fa31f0210242d083cf079a0fb423c84a7086e133c29851cb8e2a409a8e4c7b90f89471e1138376a38b46848dcc72f203946862e5840d07d5072e810901f201e0ed402691a1235e01e43cd8799104e219441987dd03960bc48da8fe52372400418a8313204e45e47d151b9a03e46e48dfc1331f45469e02091a6a37301348d780790f3221943ee81cb05e246d47f287fd237247028dac1750b8a06ba0e5c04d235e01e43cc88650ffa1f743cd882710661e5444f877f076a46d47d181cb1fca05d42e281af07be06b47f8811904ca09ac0058f55010e033a8dad1bf200246d47f291c38b9a43e28dfd1bf23831c5c81351bf8b92133438291bd8d6646ee3919024839717340bd81caa37317340bd831f0397072c1328ff1236f1a4415251af8046009c8d751b58b8a0ed43cd882710660f7c8d9c4ad024946c603c812d004646be7c084a30b42469e20983cea3434074397900123423f942e690f9234d468680e91a3234e1cbc8008317234146b63909024a34304ec8d051ab84d606b28d4c3b502ea17140d783df05e212b438251a7826a3e8a8d2c265019d468e80785c502ea40740269027233620c443287dd035e0bc417e813b1f4646868668f80a33f20c48c581aca33b00e4889519b876a170425783dea33312841e75197801a005c8cac4a301fd464e38f9024a3231334280518f8b9e463638f90e32049040e0068017094a0b8c081518b90ca1f72263c713204d13162e787090b0e19da003c4c7098a14c2002d11b10f500060348fe500d6403c2e280631eaa0004002800704d606b43ef882710660f7c25684af024a0c5c8135189804e3e0406f8413203a04fc80083170241448e13681ac89b7102c89144d989b2147c26d518780da434a8c2c47909ad460e35985ab0b1946062d584a1224945fe17e915ea2fb1cc4392900105c640928bdc029004a3cba8bcc5c1096e0f7a8bbc8650f3145d602e8084a2e7175403083eca2e3167c2fa516f809e0224005515f82ea457a8b6c2650ce545ae0ba826b035a030c8b4c7db22cf22543d4516589960fb28b1c011001a04828b0c00d0245457e2dc8055035d42fe03690bea2bb13241f341298a3614541d58760824b04a400b81248dbf05e401d81988db7037c07e464b8dbe15f436d46478c9615ec32348a7914e1f9e44987e6a2b716bc0d051598d661b628abc3a90641455606f8122a2a7209c44151518b4e42c20c3c173005a08fc0c3514f81be040a8a6c0df011a0082383c6b30db91c0e38185830e0d452e0bd85d7039545261d290c890470d5c41488229027226c409447b88f61aea8a3c17d04420082898c04d2261451617a81aea28717141eec3b507b945061da805907bd44fe0bd85d30b1944f633a8792a2770fdc896513983fe174c02f81c68fa301e43e8889f0f291fee44a87faa26f17840d6867510f544d644e87f6a25b44848968078a267446c4215131876a0f74897c079105644b644e8792a2571c34750512988060fd46855127843e0a3a426c89b1099449620a9123806e0f3a35bc58d0e7e1adc2985121876a05d43eb882b035e1ba41ef511f882617c244cc5c70be51e263c48898a23b1f3c88dc89d105544660b98186a22f0a3c33851158da61d3a889c0df01fd444639e85630df61d82887c75f062a0a5a886c14f073204440b5510b829e0e74060816ca2131b3c364858ca20f17fc88047638e7a0e9c3b15105897a440e85c87c68ea3152c3a851018e761d3c3a886b30b4a1632080c1010022041a87fc179006a16b41708205033d0f2e02083ca8f03002c3c0877e8c07180c21347af91361eba87ec3ad0ec943ee2d083c8a1f305ec1898201039143de2ca8186a1eb0eac3af5083856e0dda840c547087941a602090678952040a832d08120ca419c38c9068a103420483f871d21054206398871b210143ce26583eea1e3037c09347658e7a1d92877c17900860082876c40921c143ae10f8258911722744454d819b06360429850e9a1ca21f2873c5af00860f32872c89f0fa1438e3598704a1c3172c1f550df81c20dda85dc03f05ce040a04bc155012d1f0e85d87c2a1bb155c2af8b66970f1dd45c350db874a0eca865d0cb0f85112e22590d98f161f2286bc73d0ec543562ff866ea1a717641f550d18bae0722867c17b0395433606f8120a19722bc43350c9843e0a52863c329076543162ec83eea18705ec2ec81ca8f4722543d1483d915e20f2444c8951111203635986d68f1f1e3c40650c18e761d4285fc5d9039142f64338853915e214a41fc7b910d11e2e3c5883e8fcb22943f250bb915e228285cc78910ad42de1c590a8a16b201c44d87ba8ebf1cf43af50b38bbe060c7fa50b18bfe190a2fcc21f052117de2fb85790bf142be2bc857b0cdd42b63c688a891231e2c44850ab82fa05fc1bb50a9843e097a853c35d05211ee645287b8a14b06341c78258900b229440250a389c611bc24650a185aa426a84fc06b07d54276157909b843e0e3c1bb5099829a15140ae47918f22214c25e509784fa0d5418148738b560f3a33ac89d0fad19ce33985810ce91fd63c787f48efb1df443985768fe3224c3f847eb915e1faa84ac0df0041228e45288a2a12722bc3e15091916a1f2e43787ca915b22bc45647bf871e096a3c6c78d0f7d423e30383710a61) (ReplayFast.packedGroup 6 0xfc480f88191eaa09ac0d687d70fb6227444a87f70f5244842f885c72046111c063808923c120660e588190e2f3f948008ff103ae016400083f1203e01c410685f70b4219e42fa85c70b92408c813826d237a45120e5c7170396407238bc001203e0fec8e88eee839740040e58fa3203e400400083f10e2e3bbc1018085006604bc7c04717826640020e5c1cb0e2e409a40cc0d51ddd1dfe457881906ad072e80f85cd02f600041f884cd063e07241018eef027213fc2518f808003407c0e5800100ce3d540308eef00d63e8c0368fe5008a47747f8840d0b9607648d8879910ca1f748d585c322ba409a000c1cb203e403c577800100be3f9402d8f551fe209ac022805d1f4617140ba820b076a1dfc80e84b107be20c443287dd03620bf481391fd8b9247328f0c0d71e5d1dfe02f8fe500b63d547f8805d1f46035c797877f232e3e028d7c58f094644923bfc0dd00561dfa000d01f0396403c8fe8fe50b8a3bbc57791e11fe2018c7aa804503b246ac3eb889d0f2601e48d78001203946ae0ba81d9235547867778fa3026a40748d791fd201e3f9402291e1240701e42e283b50f361e64413886510661f741ef81152369480635986fea3fb3bbc0348fa323fa47728ffc44723d647e28fec0691f46003400b812d232a3e02577d1fd200201747d18aef026e4072577c05f00ba106403d8fe520023e8c1798aeea3db12c48f651fd9dde46e4800800d237e04e47c084a3222546fe8df9000a3f716742ff869f0c8947e62de844707b947b61da81dd0b8a47b48e9c2f32369072e0e58eef203e474c8fbc5cb08220faa8fac17b217d47ce8b480c6a34701648d151f1871609628e9c1cb1dde407c8e9841723b7082c8ebc037010945be11d90208eff171402c8175076a0224135916f0f0e1e143bf882710ca227c41987dd0f4e0f7c0d8811b0185474e807900123a647c420c901d026e3e8c06b8f2f01aa3fc47aa91d723b547c6042803300623e04797812f1f4603547f88f5523a2476e7f281d723b5474e1018fe523a63fc28f6d0f907bd474e0e6900123da3e8c06b91d31e5d47be25184fea3db171402c83b505e646d43ef80d701aa209c7978f55106602248b5811307bd47ae06391e5a2ce20ba8f1c5c90be5475e0bd85cd03920c7c8eb51d3a3a6476e2e2805902ea0ed41358089035a1f643ef889f104e1dfc41983df095a45540918f8101b600ac0054aef9fca400406a8ff11eaa075c1358aef15b2455c1d491d986d60a3a8dcd1b92001474e06a8f54a26b44d43eb51d18b9a080c8e6c41723c9471617981ae887300f421c51bb899a0c5c09251a985c6129436e51a3a33643e48a2c175228946862568702a3171c2c81251658b9645928c4c49f0a0545962069164a25b1614010511f876a0bf48bc91b521f3462c41845718b3a00f4204843988760f3218ec439086e14c20e5d01f03960c748f1831d039a163c2e685f523b2400487c8fa3082647722b7c04d23350c7618e856f23424622267c6b506ed0c762b5912d0ade468480e8571063a3f9402584ce863b15bc2e5817b23a647142b7431b86360c741bb456f8ae215ac807804d0ade17342e385c91fca408c8d191af00f21e6443287dd239a06b22b7d00f223e15bc8c4d1cb203915be026912d235e01e42b78fe523763fc22b7d027009a15bc8d780790f36209c41991791f4643e438bc7172001447e807912d223e40748d491891fc9473e0d691bd8fae22743fb82a4a31301342c78ff1237601e409a802322f63e8c21d9189079946ee2b8856b0f3221943ee81ad04ca09b4811869f235946a60bd91d3027e407288fc04d225a163c2b8856f0ad646bc03c879b0f32209c43288330fba0f7c25691a91fca06b48de911ea35305ec8e991bb0d664744382512da1da15ac807804d235217342e48fe5204e468c8d7912ca35301348108597204a15bc2b591db203a473c3cd88271066466c81386b32351473e03c813f026a04ec01190011f463e0417186daa35315bc2b5879b0f32209c43288330fba0f7c8d484ad0962473c7f251db809a46bc20984a100f21e6c413883307be12b427f41cba03e476c0e54875913e21d42bb51e982f607228f3c5cb081247962d085f4911f20c432f8865111d476e8ec900123b6478e7f291e183b23fc28efc4a905c61b728edc5cd21f23e8c8ed91dd826a40728edc12d1f02469e25185a1234d47660f78ff08397407c87681ca899f133c3cc88650fba06b48de82650b963fc413691ad204545162e19144a3af1c7481351d3a00208048e0c315039146f634f91cd204546b62ff86708cab1a7c2e386708397407c32a81caa24319e41524655a01e16748de900123823f9432a8023004e45ec8d78f81203a10ec1e884a9235919562e28175009a474c0d68265076a01e489887950f361e4c44f8827113a21d44199121204e17248d485870d5a15dc32a902323ab1a7c33851d3809a0ed43ef87d7104e2274419879307be01e427691af2039470602683b502f6173487c82011f46072418a902722f21c54415901d113a1e4c8d851bd809a1cbc80e91af00f21e6c3cc8793104e219444e88330fba47047f285c52242409c2e491bd23514706397901d2382474409981391f463e0426690f0a3a30c7c8df51cf8e0a0c7c7d141cba03e43b40e551cd84da3fc2267c5cb1bea)) (q (ReplayFast.packedGroup 6 0x1f7a04acff1000e403c000809507f21f7e80f901c812b3e8c8078001012a3f940ed911f204e1f7c2c785932326409480e84a90d6645f436e47dfa01e00040ed85b7076a220c41387df236a04548ba44398b4e10e284ec3a9213947164378820839307fc02f817b2272174c14282890391470600380010b26460481251bf8e5640728d8c05f03fe43ca8d7c8270fbd46260ef9188839307248d4c30b06ed464e8d78006a03f46048c94883800216dc441901ea26f05d41368685226d45d61ef883110ca220434b85e08faf00dc20a9174812b001c04a81ff00be43cc3eb519f8e624072868c17b063e4342002c0050bc1463e06a8006a03f407c2f042dd82f60c542eb81c4820f0b7408350f382f643ca8b7d16f2045212e452884a90bf0ed442f518d8bae0c548714007800e3fc28c5c6810bc106be0ba81aea31305d42dc91c4a2f705d48fc8275233d45be8c78000800f42fc00351238082008285fc72b00013bbe0bd90be90bf12c41ef40e382ea448a04ac7a92001001e04a901d22f63bbc80e8007012a45bc7c08139200204b47d187d700d6175418b83b1068e049c87180e305dd215e28988571136217a8bdc4c90fad45be80e87a9200245bc04a47d78fae409a8b7c00122de160c2bc85d52352409c3869024a2df465c8b2c40707d542fe18990bea2bb16e48d545ab80ce0fba04ad01d0f52400400080951f4646ec26340958f52400404a8fe5201e3bbc026800107fa07cc88f9027025a3e048c983cb8d6616ac8ef4095a01e3bbc026800107fa16dc1da800703e605ec3d49001079612b41ef883110ca1ff404a8fa300d20c4c0e481c30ba60994811868505490256000900f1dde01341e587a9200205ec003812d1f02025427d8041232e041c17190250e1a409c879c5d723810f2e3d483cb2001407e34b80008f531cb400040078002177410887a91f4601a4003882b8bb243ca003c0010bba08543d48fa304223bbc80783b50b6e0ff402680071be612b427d83df105622743c9915d1f0237d602091129be70c4c0924007809a00041fe85b7076a01a40bd8501095a0f7c415889d0f2645747c080df009a37d46f99189000e407c011917b012200828aec04d00020ff40f99153804e01e284fd191204d4086440879990ca1e6403c489780da43123d4ceef025a3e0400085dd042a01042518345020d0f2e00084c70f52000204ac001201e0ff42db83b503e6225c25683df10622194440909f004645ec25183cb079e10ec2c780952041427e000900f0b6e0ed41fe84ad07be20ac44e879303e601e280fc0010b6e0ed41fe81f3112e12b489783de9e5f1e4c03c4897800213fc25291928faf1c4c00047a98bae0c548c6449b8f36454c2f04103a2a61e6a04ac68f0bc1000680f80950b9600041f881030e2e3bba24bc799054621943fe443780d6459221ac4970a61040e80f80950b9600041f88103203a04d484f8fa28207126c8138095086a10dc0358fa3025a3e04081918a893700041f8901f012a172c3d28fa3093647723d2c06b09a20fb224dd01f012a172c24d80008a8f151c2554435812a407c2e5800107e210d438bc06107d51bbe1f883ea886b10d42d0901e89370fc48ae4435812a10d480f85cb00020fc410685f4886f025400083f121c2407a21ad01f012a172c00083f1039701b41f54095812a011480783b5203e10d4777805d00be016c7d18fe51eaa05d42e284370b8e1724811902704ea111c25b82fd039510de21a8eef086e407c10591cc886f403c04a84351dde017c7f285c500b63d5402e8fa3008a0ed480f90011fe2075c8e987df104e20cc21b85c70b92408c8138447096e0f8221bcff1012a10d4777805f1fca01747d19001201e016c7aa804503ae09ac8e987d7113a1fdc21b800107e2407c2fa859d236e408221bc095086a01ec7774435812a0114006900f00020fc480f8df51be60fec80e85a1234e0f341e78f810a8e10d42d885cd0b8e3f9481181751fe20764136812d035a3e8c3ed8063112a3d543d48447018e02247978437240d10d6807800107f6407404a800d203e16841f883cf079a151c8d38f81008a37d46f985f50be2073433c849b04023fc47f285c5025a3e8c0318f5504d646ac3eb889d0fee0a8c9038437086a45bc797449ba01e025438b8069237d072e0d890f907c10256807800107e2407c0e58095203a0fec8ed8eee884f22743d2409580020fc480f91db01290c463a2861e812b00041f88ff11dde407c2d083110b9a3f942e39023234e3e040968fa3012a16046fa8df30a06003c24d83c7084e481a04ac1d91bea37cc1e683cf0a8e481c21a90210cfe0252188cff11dde46c480f800107e216842fa82011fca17c433c81cd009a025401e8f2f01b2004c008800f1fca171433c8ff122c646ec09182f10622409c25691b50fbe1f5c413889d112e1fdc0678265054608ec810869f20460a4411387570b1a1ab437740958b8a01346fa8df3079a0f3c2a39207086e10d47979021047602547aa826b2356481689a82a2812b48143eb889d0fee0254904c0cf04ca0a8a903c0070a0148162e291e182ea46d40d682f104ca04848e7c01b019d46c680f91a71f0204b47d1512182ea473a0e5c1cb201d2bbe01980849033128427f41cba03e16840e587171dde3f948008ff103ae171402c81750002) (ReplayFast.packedGroup 6 0x20668a1881907e63fcc0eb8fe6a2873ffc1f99002a21f3e941f98fa09be337bc6f88530824f00dc0934095812a3d348b5900f0b8a20bc4198825235e119c14e81b090333f8c7ff81d71fdd032602990d1105e459c06280c9011209ac794413da0263f8c0ed8fee824f0174000813d07d2049c04281cd0406082c7f68fe11ea23ffc2e2805104d6110c887412780ba021402e83e9027a000440c80d7024e07fc7a88fff088631a427685012005049e0e681272286110c8bd917d8a023d5a8bdc56722b713b46375143a0263d4c7f18fef113a16e40289142a02b404c7a98fe31fde22742dc919f0cea21ec2f085910872405240cc1cd00ba0fa409e8001112a45ec8be81ff01ae456c2219013103240648dd870d2035443e0d687db22ce031c04480d71e55049e0e6910f024e464c8dcc5012275049e7ef812722d643dc17890f0a32713dc8c94127812a0ed47a78fdf1e5205d4807916b011200ac41982f10f0e036c09351798852119a8add17b22f2443c1fa80951fd2456c7995193a3263d647a98f4d0d3246d68b9900ea327464c23488430cea446c8da9013201e3fa28dad19f1fc602548d5c5b707b9467e028826b0b7206b28c9c89d0d323fa444d916aa31f209423443ed8ba20fb28bed00507ea3ffa8bdcf5907ea3d4a8bccfef07ea3fd28bac5b70d320f748b9d13308d145be7ab83ff1eb104f6280813ca2d7403c87c9024a2d31c8c7ae514384d64482888c2a5226a06a209ec001222201741f4808501ae07341019143027a45a4221872f1ead45a6634913b09d231aa09ec3e922aa04f28a1c00122860fcc04a8f571fe63cc47f3915d8886456e13580890b8a423a8a1c72f2021443e7a98f2d01123f8c7f7826b00a2443c06380df22ce049c3ed82f10351444602e80850a020ca41078125063e444209ed011027a3dfa89dc0951eae3fcc7f391398b8a09ac457c8af201d44de214842b202a447e2d383cca22b00ac3c05111a22240a438d902ea2231c743989034a21f3fbc7a98fe31efe3cb40ba826b00a200ac04480c70f4e459c3ed81a9035a0bc42b9812701b61e02885c20f1126225287bc0951ef63d147bc90d3a1a2171413588aea13f110c2208f5aa11f031c8b481ac912b225480883f5205122be41991af035922964528ff503ae3fa2452c1df03e23f7a44fc5d3038d22767f786992025226e1788124912b0ffc1f99012912717641f6488d8b960fb22e1c5c32275221e028916a910b0eac88748798b72427a43bc5bd22f521be02c91ec90cb1d048474863808e457242ec04b2355216e02c911e909f0ed48bc484780b2474a422c17321ed20a639d911482bb05340ae4167829e059a0b6c14f02d91d2639a8748831705cc0c5418582e606120c4c1730311057e0a6815e82c305340b04159829a05620adc14d02b505be0a7816e82d7053c0b54169829e05a20d8c175036106a60ba81a887bf0ed41ef41ad82ea06b20d5c17503551d6639b875887b70ed41ed43e1876a0f82045c82901151f3641487cc8f8320a43e047b590521ed241cc86f109d209e43788388f6721bc3d94787904e1e1a3cdc8270f351e16432878490632194418478391261e0a41bc893106d201e44d88069037229440d479f914a1e7a410c8af10412076457881c901f22bc407479d911a1e721c3c895070d209644a88448f43227c3d0477b913a1dea2fec8870bf9208644285fc8aef21e42bb481f90ee15da289c8630a25207642d8512903721742894477908e11da1c3c825070d0d5e4108356900320741ab47ff903e0d5a3cfc81b06ad0ab640082ac8f3b1ffc156408b8f3e022a3c1c79d0115002e3c1800a8ef71dec00547858f0a002a3c3c787001543462e280592187110c1ee50bf8ba20f9a813c05323f1409602c91b48adf0fec2b7502382f2456a80ec17b227111ee39f847a830f16640c3500f80b2450a3a8c73b0ea140062af910a81cf054c07346bb8e7e1aea114c17d04511d7639e875c8ec31cf43b041c782f6071a0e2c17b038906860bc81a0833f05e40cf419b82f2066a0cec1790339070e0bd81c28c0f1d04303474f8e761d3a3a6c73b0e991d2e39d874a857705fc15d419982f206623a9c73b0ea53f9603490d08f4b17543d24f5580d2470a263c3ab2221098e03690c2812b014c02c8f4c800f0dac1b2832280030004807809500a6131a000c00704c60002263d18f1ea9098e13184c720393e8e0ff8eee84c7098c00087310e321c948009027204a13442ea8883862e438a131c0071fca017c7d1826300ae403c2ec83eb0002408c80080071f46098c02b900f081e467a131d023000e3f9402f809511061764377425d84ba0d741315023800e3f9402f9023203a434c85f8094a1a7001c811901d1fca017c7d18057201e42fe2ec840f07d5408e7f280072362472a7f8c40b07d53f967d18fe51fe242fc80e48618a260d5c8e288609fe3001c02a80950002131e3d484c6910746e40038095000247043d490270b6a407c81188831fca3fc484fc1db226d407e20780611f0317441f54883881e018486947a9881e13248b94095800e000480780950f520fc41fc901d23024094386909e8f5300048df8ff100021ea426347df8bfe19023d4d1c10f52400404a8001201e16dc00391b1099a0c5c7f281db226e45ba04ac001000e3e8c04a8f810262))) (q (q (ReplayFast.packedGroup 6 0xfc400080c50886014c40c91b101ae211c81a8f330b8202241ee882f22ce031c132901d206609bc7fa4847818a00ac40c80db082a0004221805307e216dc1ee882f22ce035c8d888471e62022479480c71e9a099480e4f319e621c6479b4f4da0721c648154847908e3fca047c2510c02023a40cc02b082a20627a2c3a30765206606280530002110c06d805f00560fc440c90291fea020c06b8f3301123ca481985d3038e47a413280c722ce20bc1ed919b096240d418f8fa69e53014c813826f23d52066062802b00a6000422180db00be0fc42db83dd105e459c40c8f290ba6020c06b81c704ca031c04487311e553ca6000844300a600ac1f885b707ba20bc4128c6908231a643418ff8818b036c0158f2909be103c20880c523621c4c80d40c580563ca420784df018a1042794c0db1e5246c4547901320221c6480d4f2d856e11ea794ca8f23853c9e113858c824f049c1ee465f84de197a547c0db00be4312047c08f04511046208901308324042208c40f082240a2423c7310e323fb48d88ffc88d7075c42340db81b600ac23584151ead11ae06d802b0e56105c7ac40db8056036c23584151fcd11ae0158a8f0002036c7ef83f1082e3fa4029844308d531a62b3846881b700ac20b802b07e22a3c00090d1105e459c029844301b609ac09e80c703b6022406b8f3281b700ac06d84151fe5036e01583f1151e00048688833235e3fd402983d301b647948c48fed09be1c643928ffd1ff60f2c8ee40dba1a220b40ba8053076a017406b8f29011245540918f7b01b64452547c02b0816105c809872b151d30b63958ff495f3171c2ce869f0be52a3e20a840b20212066814872d20051f861d583768f4f17441f7445980aa46220fbc81d0f6d06c6041802a827b014486940958bfe460a015c02b00be02548eb820303fe3d643968f50812b00ac02f91430056017c04a91d6824f44cc23340958002049c22c802b012a013c02f889303fe04f422181b100fe14040fb9005200611ae2db869907ba20bc27b918e83ef04dc09790291f061c9c439902c83633fb409b81b081f703ec07341b19fea3fb47f991810e4e3fea09ed013018b1cb47ff409580be475c0ff8501238100ae22c8127000204f48c9802b1ea6025484f85c7018a4732064c4f708d503168c98f531e9a17147a38055039a082c7a888470fba20c41ef84b11eae13fc0978f45094a45a204ac02b1e9e04f48c98f53024e3d1c22c8001222202541788a7c805704f42ee8459024e01c40008a8f10320ed4221805301923e6c7ef8af701ae3c9c04481b103ee1f843d98af9018a1e9c8b3882f07ba0f6c2ba84b1021a1e04015814895f30224029844302260f6c4179167104a031c14e9179221d06c609b812f1fce469c7bc40c990320004221812708b204f454790d1106646bc57c80d7019231a42e28053096e046c0d8826b1ffa16844464af9a1a220bc8b3805308863e7413580c70112035c78f48198002049c22c813d151e464c7d08fef01ae3cb40448818951f07341058a8f0886480457c8fe1025e04dc87b91a722752be6029913923be3fb2547c20b039a464c7d08fe31ffe013c8174a7d94fa2a3c0888c2c94fb04540898a7c827b1164093813d1e8e3d347ac8f4f03b645ec09e81271e8e3d6403f8af922f931c60d790f907bd2be60988f4510e61c947ae489d905e446c412887b23e5221e25183ce827b11640938001237622748f280d718e2110c8098fe31fde3cb409e85b901122be4089888698e347940278af7027a40547f48f271fbe16dc044869907ba20bc8b38825018a031c2338113053210a42158c7116aa00dc7f58631079940561da804f02ea405c86880c9105a20cc088810b235e06c413580b71fea3ca43c0802300563dec4398ffb0e4a47bc7f9489da37611640938001039a45ac22190131fc6405444e8fef1e5a16e48cf87db0cea209443d85e10b2600dc80c9137230211ac27b9010a2d7479402781cd00fe035c8f691b907b620bc88d882510f645ac7f48fdf0b6e1a648f9c4670bc210a48fc516ba2d6044406451b9896246e28f6d0131fc63fbc79685b9011222528f2cfa1088647b28eecff302623dea8bdcaf9022628fa8b7c26b0359450e10191d688b3140422c51118852443a817c2f3205d443e01b85a1079940be7f7826b0d36444280bc5b90b8a404a44ac26b211d1166000889508b245bc7ab919307e63d4a44ac03700be224c042820311291166000812708b246ec44a910f0b42082c02780d723ba45ec044888d10320fcc2218fe7205e171413584b7018e47941f048198b4222340278fe304d6206480d82fd03621f6c8b380c7202e442e2e385f4911b17242fa48198b6217d222cc001024e22348879143009e20648ee80d722f6022422c83f308863f9c13591f3108d1166044804f1fc60bcc13581a90fb6459c3fd80c708b20a92446c03700c222348858084a403014c7cf8f9b1f3a075c89c51f98b1e0f328f6d1ed1f35405609e9014a3db01447d08fa71f3a076c89c51df85e645aa8eecff307e63fba8edcbbd02362e728e9c5c92401472e361900a914b22948028fe103b63fb28e2c7cd0a25470e80990110e623ffa8e0cfa51f4e1cc47cf51bf81ba00ac0448780a02f1114221901690e712a443951bb80c20fa28c9c061111945ee79683f31e61) (ReplayFast.packedGroup 6 0xf4c02690f707ba44c441780230052009c41290371f3216bc8428683000a119c24f85930852106c84684a507a1038e2548f56800b16cc3418441000900e60ff8f1b01c641f444a908b01c641f483184d90072413c42f90848073422c071907d0b7a07fc78d803909b23b447668065221640dc01490f8a217010c06350f9a26243de22090849e8f07fc78d8401234e421a071c03900ce43b2063c1fd1e8d021e2df80e28073418c26c908b03fe3c6c7ba804704de43148389133221619d488d842721ee413c2e6820121a6031c04380891e8643e483e806d23ea071c1878295043e44dc01c80b308524214345902f00f2119c4128796a26f3dd4862907103fe3c6c8459063221619d487b904f1eaa4062885d0c520e244cc0ff8f1b008e13643c9807903fe3c6c7ac907d202a3e648d3910b210d44ce0ff8f1b004600a401390371f32445610385a322230b7c0cf4fffa34e3ffa885c401210943e67ac9026a1ef16fc42e509d858a4272869c445210943160ff8f1b027e04e484391a71f3142fe03590e0a03f16fc012901ea13b166c0c450398b7a3d6e0128f5aa06b10843035033855e0c92817c1ff1e360fdc8f3907ca057172c2049170a03f09d480ec079203744f40d64f5b888244c226cc4d91eb642240ff8f1b20c607640f781e5209e41c481b8f55007e40661298fdca02f172c20685f4a02b07fc78d812d02763f7421b9086a02707fc78d8f55086e40468388fff827e421a7f5c5cd0be93d460e681ff1e363b4476685a3033e3fa47ee8f5100d23d1a7f4c1ff1e3604cc096907105be3e627f2c40907993d6e0ff8f1b03e6418a7acc1ff1e3622561fb908489b307fc78d84d9206e079483144d983fe3c6c44a907109b23d4682781d920c522560ff8f1b03de418a26cd063039a07fc78d81f32112168c7aa819f1fba0b7c129c12d1f31080e16d825283ff035c26c808309b20734101907103fe413c83188951fba015410590890b72081481b8f43005a08d442287cf0cea45bc7ba805b035a09b484590e510fa3d447c0907d210a22be34c83f50bc113668428f4309b222bc7ac8037082a02127acd063008a018402f805b20fa413c8ae8f74915f418c26c8037082a021402f904f039e076c81b90890b4617dc2fa85c70d4d22567a184d90fae080c83884d920c60734102820b03fe40dc844904f0b2a08d42dc8fe30fa643943fd887d210a1a642f082a307e20fd4136907d2116132c85f42039fd2421426c8fe5083222bc83180d51eea3d6c7f58203209e014444a80891eb13fae06a8f7509b2035c7f587d71fb93fae7a180891fca421426c84191eb6418c7f488af009e2254827805f15de04bc7cc4fe99fca418c7688ecd03c6075c81b8fa3209d001600283dc9fcb1cb484448af89b222bc84485b30b6e422c80f907c915f136420c85b1115e413c10191710e464232457c4d9083217144574fe3805a08d488c4fa780aa0bcc0d74fa1899646ea7a8c4d90b2646048464b558b5a067a26ccb5508162d540308f5109b240dc7afc03501093d761c790a89ea3136481b82092112421c102873120e12d5626c9037210e41f47d0908907f2035c5aa81cd03f6413c7a89063027a42125aacf5f09b240dc01a8f5d033e0e3c5aa4f5d9f42136481b85ad1eb92d567af90a9210e41f47d0908907f22d5426c9037006a418c7f1904f1f4e3d427f1c05f01093e9e0ed826b15b13e8683e90871f420fcc8424fa19ea2421426c90370412168c5aa907d01ae3e827d1c209006a017c7a34fa18886418c7a180891e52442c8454f5f96aa41f426c9037006a421c83180d51eea421402983f308863d7c84482091f37168c0ce4f5f8b6e1a641ee882f104a45e48734f5da1123d5e843872521193d4606a8f7496ab105c84484d9206e421c392908d0e6243fc8384a8fa1ca21f42f044d981aa421483184d91fba3d5c7ba908709ee0174547805100a6413c83e85d91fe12a3e02e8b551ea2110c2228a8f20f93d465aa805d210e418c7ae908921c241f41f9813d1ea22bda7aed08720c60ffc34c917508d241f44218675233e413c3988fa320e1136606b84d89eb7110c4574b55a0c60fc4205841720fa4224221917489b3060484390631e86097411a8f5b09b204c47cc44d9a10a13640308037210e04dc8388873211a0214105872521111366084908720fa136425883f316a93d6e8318f43046a060412e8109210e102c20b808320fa136484484b103ce2b427acc0d71e853d5e0f381cf03c642248278f5520e1094e12981989ea712c41f983de9ea3080c8274f4d8d3242127a3c5cd0b4647a40e3819f213a067279bc5af033d3cce1b2825e9e6316bc0ce4d6380c247da634c03503312a3e7c0908a915f41f403090e0913f16e40f081ac913b2044181485f8b8a01641368441115d211e31b86a4893f16dc1fa889d07b910d614581c98ba6433a0d8c28b113d036e24f8434818b015c42f402b818a036c01583f100022a3c7a981b11e8e015c6348f571e6246c47af884f105e20940e48f5b213e211c7a741c99ac635841d881c89e6303146348f570e5e3d42634c415005506c606280db005606c47f28f5f082a3d5c6348f550e3a3d42634c0c501b606c401584151eae3f947af87191eb1031606284170055211e3458c6890331a6c23345c18f82057a062c0db0056)) (q (ReplayFast.packedGroup 6 0xe42e3804108120f3c24c84a70a4243841f3806b09ad129e09385a1008210241e784a71fca026421e412783fe3c6c7cc81270511094e1618184824f3e64093908904a6418a18cc5af2285094e00b904f03fe3c6c0f080271eea011c8cf87dd22ee072e4458078824f07fc78d8027002e413c7ba8047024e40dc0e9901520fa1714831916f0fba45dc44a8078824f418c10385a30072171c0ff8f1b004e005c8278f75008e076480a907d0b8a21742fa87dd07e21e6200bc1ff1e36005c844812720e23d547ee8253002e422409390711eaa072a172c03f2229072e7ee81ff1e36469c3974127802e43148444017824e07fc78d80390ba6005c7cc81cb018e0a2609c9070839707fc78d80172031041e0968fdc818f01a418991e8802f041c09381ff1e36418c0f98f750072174c0238ed11d9a005c03480df038e47a4144828506260c641bb9071018e40dc014859500f21e54872909d0312423415e9068818f00fc17286da802f041c09381ff1e363dd483180471fba005c0e580c7004600a479b9036818f07fc78d8f75008e418c0638127020e3f7400b81cb03e601e43ca90e5110e40dc020902f108a3d0c11581ff1e3607cc08080fd00364214059869907762bf2443c10703fe3c6c7ba804720c6049c7ee8017039600fc79b41cba11a164c0ff8f1b03e60af40e5879521ca419c0c48886a0cf42340ff8f1b0052221e81b82df0e4e41c20e5c1ff1e3601e40148fe9206d041e01c85d303fe072c78d40179fba07fc78d801705c604cc83840178082005c83340e1807e16b4173819e802f3f7409381ff1e3600e42e98ed11d9a004400b80e1038e47a41448285064a0ddc08384a50e5f04d4843465f90aa12e2093c0390ba6049c83e806d0e5643da1edc407110d049e0ff8f1b20c607cc7ba83db210e3d3409343db83fe3c6c1fe85b71eea011c84587932236197a063c0c70e5e0f6a093c1ff1e36011c86990370b6e0ff489c8429210a110c09351658e4e423289cc1ff1e36180c25190851f32110c0139130a11707340ff8f1b00f200a409f9139206d40be2ca8fe28c0716bc02183d081230244301472f8bba1aaa1edd0890402431483842038e5e421a063c67903fe3c6c7ba90630406422484283db018e40dc0f28039218a41c42e983db038e099489981ff1e36011c8179164818f3b4476681ff018e00ec06c43dba18a41c47aa8fdd03fe3c6c023800d00da41f422183db03ca3d467a8903687b707fc78d83f7226601e43c9911b07b612b4258908708261402810c1331fb9080e396820285770fbc2658731210d080e0ff8f1b03e619e401c85d3008e3b447669071040607148fa91e905120a1483e8017001a434c81b908b06ee0b5415d857d033d080e83881ff1e3607cc33c80390ba6011c7688ecd061e0c2c8108265050a06f41bb820322ce010c81b5167804607fc78d81f321a641f41f583f122c9080e83881ff1e3607cc023908b20fa0fac1f88203206e00a48b2c0790f2e1fec152420383fe3c6c10182db1e8606648ae822b092d44de3fd82a2a11707fc78d804721a640dc101908b1e85434e2db83fd21a54086185830f0072174c0ff8f1b008e071c00a800d00da41f41fe85b7204240dc869c0292187165424d50219da23b34810908b1e86080c89b508b8b6e07fc78d83fd004a44c42219084a04306640ce82db0af608a41bb4f5b8c0a08a232fd0c32109072e1f883fd039641f224fc5870af61b7201cc0390cbe3f74869849f1e8613640ff8f1b110245dc8ae8f7500c6459c0ff8f1b09b2127c7a190d320412a3e2ca85b30d0a2a3c7f14039a1161364869803921123d6c81b85950b66462a8aec025008e01e27add08b00724224340915d210e45948bb888121a6127c7a1908b007242242d984d903fe3c6c2f0858f0b264214021908d1eb6128483e8407079d45768b287930cea422c26c81ff1e364574827804b010e418a8aec0392112422c8ae916522ee2204869908b007242242d984d90bc2163c2c987310086423483882e103f2067a777c1f91ddd459632f8fdd03fe3c6c8b2804522cf012c026904f20fa20ac84381ff1e3604ec09f8f9920e20c4c8665165a1a607fc78d849f1e86009426c80788cbf434c0ff8f1b093e3d0c01284d9009201e432f903703fe3c6c02490d3093e3d0c8458039211216cc26c90851eb644ec83e858f0b264234021916520e21cc484384072331459632f90370072422424f8f43210a010c0ff8f1b2116136486980492276164c846858f0f2619d4170819f03f2418c043904ea2bb1a14831514380860f3a810c025204144ee01285b30d06126e24d80788cbf00e4844859503fe3c6c02490d3093e3d0c012908b0b66136432f8078a1a700e484481ff11163c6a24fc039211207fc78d849f1117100c842465fa2ee22048c5456d83fe01e478d449f893e13640ff8f1b01a63dd4023807901a63dd48458039211216cc26c879322ee222c44090630d0a17842b690d30cbd44e60fc9070a26f09341bb50f7a2ca421a24fd08b210a127c22280d31ee9127e01c9089004607fc78d8029206e009c7cc90f7211a164c24f907d211616cc26c86830bc221fc41284670852439c2039087026a04fc7ee90712217037c87cc2df01f943de2d78f5789520b9c1e880b10341127e8458039211216cc26c81ff1e36) (q (ReplayFast.packedGroup 6 0xa9c11a86ee824f038c0939037040e41c40ff8f1b057604e47cc42bb81c6049c103907103fe3ffc78d42898072005c10181cb20fa038c09381ff1e36008c0148027004a44cc81b8f991e8641c40bc81fd234e02347ac904f210e21bc7ee80632129080e1f8810709b207fc78d820300f2038c209908703fe3c6c89982888407038c204907d0f2619d4443911b210a104c84383f1020e049c26c8017040641c4100904f0b8a40947a982ba910f041c26c801700720994145904f0e5f17140d6420381c6104c10142bb87be0aec7ee46ef910e3d0a2b6c7d11fc50aee17884ad1d95041e07181ff1e360124025804d1fba413c809907c81c700e40ff8f1b21121cbc81b80e3008a0124025804d1fba413c83e8eef0ba60aec83840e3a0c6038c83e8ed11f3200e42e8801700ce07fc78d83ef020e4224071907d1da23e6484286990e5e40dc01c85d1002e019c37781ff1e36009c2b687970ff6136484387250e62010c846907105c231c2768d0891da21cb48384ed18e5e40dc01f908909b20b7c8318ed110fe1fec34b8c709da34224093872f206e07e482785b920c6038c83e8f4d211200e42e8801700ce1bbc0e5872f206e13640ff8f1b0bc2164c203908d210e12a485d80df026a3f72638d02304560a9a071c1ff1e3631c401180271f3200947a1872f206e422476882df0202128c0714ed18e5e40dc2d7908920e21c9c7ab908c98e307fc78d908907fa16dc2b687930cea446c63883de9d9f019421a4ecb80c6473c0954c71895a1cbc81b812703fe3c6c6388ecb1fba3b3c0fc9071027245547cc4ecf89b2413c44d90249d97049c26c81ff1e3604cc08a9071204a07e48274c7189b2005c0328063209e3f7444ac1152049222e2ca80290f2a1e4c8728675108a062444f837b04321fb23ffc0290fa240ba397c1ff1e361cbc83e804d211213648318f4d21a51cbe00b87ff0e5d15b626c856c8fff422401c85d1002e019c37781ff1e3600a40c0812709b2418c817821504221f5421a9177062601e40248fdc8fdb16e4025889f0fda06ba093c12720c51fb6155839704fa0a363f887fe824f09cc0ff8f1b0072005c0d8904f009613640939037005201e43ca90e5051a072c4438f43205e1024844428d911641f444a828d0072005c0d8904f0b8a09cc0ff8f1b024e40dc014804b09b202d43268ecb1d9e01e43ca879321ca19d488c8189204a06b41bd82ab072e08643cf87ed04fa0a6c86984132111222e83e8039002e06c482785c504e607fc78d8127206e00a402584d9210e01e43c98675223640941ef80c5111522561468127206e165484490850826421c01c80170362413c2e2827303fe3c6c014804b09b201e43c98675223640941ef8f5311170bc425681251fb9221e0698016851b049c81b8039051a42242e388870b3645c484648878072418c00b81b1209e07fc78d804b09b209cc0939037005221ce03c879521ca3f8c397c0d31e850a3609390370072005c0d8904f03fe3c6c02584d9210a0a3413984d90d2a2bf2146c67921a509ce00b803907e2072c7ac907c8397019c7c04127807207fc78d81cb024e0fc47c0889520f9049e0e58039024e41f47c0840704e63e64070908d0072049c83e81cb1f020a344439088851b00fc0ff8f1b081a44548084289827e41c2139c1cb024e41f401c85d107de07fc78d813b210e041e2658106824f072c00b872f2112168c144812704e60b6c021819d21de451c046825e84e71cbc84485a304e5049e14481ff1e36049c7cc872f2112168c01c85c7002e072c0bc8ed11d9a00440cf82d505c20b6c083801b01ca1aec2c6860506ee0a34067428983fe3c6c09382891f311f8e20985f4824f1cbc84480390396005c0d8904f007e445409380df0b8a07fc78d804b09b2048c86684ad05e231c2397c1ff1e361cbc83881391f3203848b2472f8072005c0d8904f0b8a072c0ff8f1b0096136424c8fe905be3f747cc91e103fe3c6c0138039002e06c4827804b09b2129e3cc87dc893316bc139c043033d072e0ff8f1b002e018c7ee81cb211204b47cc80e10e3e42320e5c00d0b46005c0318fdd1fd2067a0d8c0650361049e83881ff20423c6a00bc127002e413c0ff8f1b1eea011c7658ecf0082126439784a7210e469c8448873206e00a40e58595005216e402387950f26439433a88450312218c44f81af05560dec13882730efe1f8c1234873802e413c09380410e5e129c84391a72112128c7ba85af0c060f6c1e7842920fa0fc484290d1088620bc412869508cd1cbe0938017209e07fc78d81d303ba078481b9071222a4222253c1270e5e42248428f47094d1cbe0ff8f1b080a129e2538127008207fc78d8f75008e01e409a813f00523f74838910b206d129e00b904f03fe3c6c7ba87930cea129c844886320c5129e3c9911b024e010400b904f1eea42147a390d120fa10244398721211912660938041093242243978873211a129c443c725210d129e24c9089024e01043978873211a164c00b904f0b7207fc78d81e11eea128c1e785af206e221c3ec84a6910f07fc78d802521ca062415e81008e5f0fc400b904f03fe3c6c7ba8499211216e40f0915d0f2619d4253c85d20c512667ba81ff1e3600940938041002e413c8d39087093241f42e283fb210a110c89881d31ea112662d08127234e) (ReplayFast.packedGroup 6 0x39bc741869308560c428f0c1e50b323f8c3ea91770fa61e8c11d856d22ba0024052842b1aea39bc20481caa26b07942cc8fe30fa61fec3d1823b004644d405280090ada0fc42cf85c7047617c48eec679054d470e8e18e6f080239ca8e1c3f707f63a2a89ac1e50b32008c2158041226a0fc4204856d009a39ba89ac42b085243ec2508d9d02763a2a815c2c302a6055481590ef047601c41af837104be14bc28e9135087a000406c869316be17bc0e58b4f07ee37ba89ac42b000140ae815823b00e20d7c1b8825f0a5e14748be91b9087a00042158acca0570b0c4328b3382aa0a2c067486580e20362161c09f06e20d9c1618291166621940f280430b75219659981cd06e20d9c1618291052a1474292852f0a56219404f801306be097c1b69135238633c411d90cf03ce078c68a8d050b9a16847aa90f30b1a33dc69186bb22e240ac2098d0909aa343425b844116c9470e1b883670586035414a513581aa346a599c2c304ca027c59991c3226a466601b8cf0a26b19fc11d82a30ff243940c390cf808600dc67c4b3386e20d9c161829104ca027c011917d22ea16ec2cc91190fa61fec34882a2920b0c4c8b146599b3204e472845bb8082363424dc153027204b46f58db106260482161c09f06be0dc412f917d22ea2ccc33f91dd058633e40e3849b226a378a24dd17d23ba0b0c0e38cf906be0dc412f809f166619fc8ba80230b76126c8678659040237ac09c861c8cb333e410a83131b6204b430ec0411b19126e2d885d90b9a37bc6fc804d0b220ff424d45bb82aa2b1c13780cf1ac1071e67c81cd237207cc0e385cd1bf10b0e8ee917d058607348dc81e503ce071c2e68d1485870b0c1af837104be027c8be8b330bf645d433f8599030e1f4c444861d08561fec8e78155019e35d2161d1dd06be0dc412f809f22fa2ccc8ba851d0a4a14bc2958865004634bc678859903ca44643e7867523320b0c699804b010d0b0e2fd867f1a5e166401181e52232439443e87cf23c235242e68201219e34ec697817300260d7c1b680410b4234a4174858d05861ab44828b2f0efa16ec32c8d590de62d128f0c5b30bc20ff42028d3f1a8e010441591df9a5204b4696519986be0dc412f815523322b1a8eec037013d473e13782a2966745d46ff8b33238700dc68d4b339aa2008c0f281870fa61e8c6a8852f0a3a10f474b842b0a5e149428e852b02aa2ccc52980a5016e033c6c0513584da16fc02582a3226a06b28ccc26f019e349a8bad19922ea35328ccc235047637ea8c9d19304de09ac71051938a5e149428e852b1aca09b46c0518f82aa033a8c4c0cf1ad1027e1af837104be14bc28e809f1c8234dc8be843d1bce08fc0c9842b1c6945f60a9815521dd183e0a981550c1d027e8c9815302aa027c11b823b203b43bc697490982aa033c132901c8c1f05e4010419382a605544848020813f464c1af837104be462429781530a3a055487780210b0a242c8cc843d12124704478918f010623c41f888bb0b1216142c5815302aa064c488860f08aa350c68680011cde027c8be51c1a362105c8dcd1b9039e079467e51b99bc6076467c51b1a362079c0ed8de2a36337e40e78e18a33305540a980210afe14bc28e9198a3270d7c1b8825f231214bc0a9851d02aa353470e802102f215fc6fd8235039e23c44859193233310f41e6519386be0dc412f852f0a3a464c21e8908a32716242c2858b02a60554041819312221154749518f87d6462e2058409042146260a9815502f600828bec04d0ad945e60a98155120200828bac2371a5d45ae0898168905315241c88828a2d302840af41938bde08440bc8021032616328b3c6230c5e16328aac4530a6e02840af871722a9459629d8c70a2ab14dc82751438c5a18842c6434d8d961b442c6424b8b0615e436e424584960d341225139846a0b4a14bc5630ec10a4e14b8365052544ce14c8219048d445633490c4a2171b843b050f7836643860038290a18b0eb486b4c7f8ede1dd463f50bb8bae0712859c48101cd42b61c690c0a13b01940e150958ac61d8a3fac37b03060ce4169427d818209f43fa844c9e8703a47a15091853e42ca846c1b5037a0d1a845c759212205ba844c0c11ffd421e3f9827ca10b16a40cd47f38f961fca83ec1a504ed058683190ad02c141c60d98290a0d313bc246506784320a6c12350638c3615043a4504f883a10c281bc631204318942c65019815a02a40105015831a0832809c521087921462d383ce8f1f0b443c78850a023149c21e4fff8732156c08d86e902de0c0c7f4c8130f8d3f762e981c49f3319a41d682911f03019414a4f7590ea20b27acc1d320813d5e0de80cd051d3d463e088509e9b157c060816e9e8f16a40cf4f438d7a0bb2180c1a506013cde20e844c9e3701940104eef8c6e02c412f4ed1a1b21132642c5d507cd31c6078815c910f0bbc1b5825a90e70d9412d486f874a0a5224ac4950a6121062e681c48feb1fd44204717906e1ef2377c5d50e2d13662d6819a85771ee43d64289a16a0b4a139c03f0331080e0d9828e83ff168c0cd412796d232140508a18820f01ac1f440e38b4600e601a819c802f005c0ff8f1b09b2041c13982890072049c439906280730aec101803901c6171c2c785f08577418c09384d903fe3c6c33c8273020e0a2403c87970ff6))))) (q (q (q (ReplayFast.packedGroup 6 0x40bc3ff87d3008e01243fd82a304ca08f48c78d5c8b6b19e40f98d4707db361c7f58d2f0b2a00a47979177110217842d985b5080e354438384c907d93cbe03c80491e5d3fae0f98d8702a605540bc8021007e34a40968f2f847a34b26c3c15302aa43bc6978d3f19db0134869487980b221e25acc08912b7111c79443ef89920fba482c1e7205d22f63958d1119e2026c04f837102a60d7c0aa90ef04b233e411a859503ce40bc54790e51a3621f42ff88bd0cf217842da85b70b721c7c3968d231a1233f468f8d050992463245ec5a702a605543228d0d0d322d6448888b7877a00823f6c0410db51c1e0f98d591c061ffc547804b008e3b5c7148b331b0d163e2c785d30b9e38a22c7ced70bae38821e7c04d07bd04ae2ff913e814b07546f3409b814a026c3958e3c814b026c71e80a502560f3c01b8d00879f07b40fa81e11bce38b4702803f1b2624142c7412b813638f4052812b006e34042018e34847b054c26581228257029401b809b1c7a029434a823d004638e4680812b079e01e234ac5950086379a1e7c79521ca1c4c72683cf0046010c0208de71b26062415e82cb0e0e39221e7d0e50046010c6f383cf0311187e0ca82588257054c026804b009238c47028db7099604ac18f83131c9a1c6c716423d8b4e027a052c0a51c71062e0e681f503da38b48888de6814b026c71e8ced1a6e027c0a9814b02aa38d4010817902f615fc6f38e05005a16542dc81d5014a062c2f0887d10f62204872867522ee44640c4823d045e0f3c4289125080e3404718903922ba1fb21e7c4a30942364c1658e48831715fc1f8840307ea0f3c6808e3109421ea4724870d1c99029604d8e3d0d2a38d204dc15302aa029404d802082e347843a7409b831638e41af837102f20964052809f0b3a34dc71a81791bce00b4766835f06da469c2098d93079e128472482ef0b360b2c45e890301361f8c45b88bd02f638140bc8de702e2073430f81891a021f5406a8d6901d601443c2418b9a6e05e46f3802d02f60294766809f031607344ad83f12316105c7188d01009a3fac797495b82f20d7c1b882590b3a34dc2f88e350a4a0d9c34f90d70ace2324486898d01421d9c4ad86331311062e26f818b1a02029476691cc9fd705ec70280590b8a05e46f381530cea446c062919b07be36dc72684ad02560c5c1788e2d03a240920c5cd3702f2379c016817b1c0a01c40e9804b03160fc406c840923ca38c2766c15302aa44b21e1c27523fd0c4614880ce814b008c04f859d06be0db402180370082379c6808d93014a0c4420983c31c6a187c70285f10bea080471682e91d8e1284325863321f53b1e3918e4891131a7c2f8461f8096187c71885c507ee44c422189091ad1187e21b858f825a36da1e1cd931a020dc41b381550b62171c2e685cb1c8a38141488e31009604b46db83c3095a458c17890250fba20c41f0844723110f0e0a98122831738e471a856708022bea052c1cd03d2074c7168e051eaa17346db87e3026238e204fc09f0316010c01b8de71a020c4405281cd03da074c71e8e050b42104c7f540a5813e062c7208d370622010c6f3823f006e340401181870fa61f543d19177078638f471a842b0806029400480788787010c02084131a6e39046f3823f1b260d7c1b8825f0a5e14741b6843d1c6a43ec21584a11c920bbc1658b3a862300dc68080411b2604ec71c418b813e062c6a68023008600dc02091751bf634646d181e506220f0c09d8ea7025a37542c78eb5108a1f3c33a81530272458c0918e6105e2132c1898e7b204a38722c7c023025a375421b8e7b009a01e41fb8e92878707943ca90e5223206142c7859b057a3b1c1e1813b1d4d0f0e1af84a107921d443254311806e34640218dfb03ca01046d1802307860f0418887950f26439488d9119030a40bc2cd82bd1d6a3b1c20484131cf63a9c2b786dd0d663b32188c3f100f204ec0268ea7080e39ea161c2c316b5062e04f803703150b0e07989c68317062c04f8311058646622ccc08901490b0e688823b06be0dc412f852f0a3a10f4686842b0ace2d720c5c35f06e2097c04f82c30622466411d80230a5e147401b843d1a1a1a4c21580d9219e16640208cf521d22d3c0e5818b1a121f4c1fa88891a2a187c87d84a10e8a347a874c5990826101c68a8d0903ce16dc45790e9030d062e2cc81810476061c0c581cd2372079c16585d31a2a45c468f51e18b3e17c2188c15302aa43bc1888d430d2601c404f802322ea34bc2cc81e523c245d488c8d2ea3cf01340aa80cf051634cc0ec91e58b8a24224e1d1770ff90c46188823b00e2027c4e1842b1d1e010c34781f3000240bc8f0c7d30ff60a8c132918f01b1270e4e1852f0a3a10f418880710586027c011835f06e2097c0aa80d923c23a3c73781f303960fc4067828b1c22012c2dc8908a3c308ec8f0502b87e2100c0e58e76938714bc28e843d062208ec04f835f06e2097c4e1902b23c31a4c89ac6ab16bd40ae026815302aa3a3c34781f321a643bc00049c3809a10ac74780430d1e07cc8698000862308ec161809f00460d7c1b8825f0a5e14741b6902b030205cc2cc81e51fc61f3c89a843d06220ed4026856d07ee3a6c02082ef1b3a0b2c4e18b3b013a03ac3bd4311a26a07942cc8fe30fa6222411d8071004647841f880d90396) (ReplayFast.packedGroup 6 0x79402691310ad615b21e0c42923f605540a990ef0b3a14bc292851d0a560f1c6f88e7f03ca08d40c98acf07821fe42f791c321ca0f247f184a1116d0f1e21491fb06ce149486b815502a643bc1fb83c1046a02846ff8659143a1d5c0e691b90b6a43cc70143c182aa054c877890b16a200842f7841307822b3c5b181e516ce13bc6fb4171809210a404d823d1056253404f837102a60d7c292836702aa33c468490ef04b233e48fd802d046a346c34584411216008406c90d70082033c5b68cf505221d5c0b88feb1a46078c8798d048093054c0aa8049078e43bc67c43c781360124678882b1a1208f44a6809f06e20d7c292852b030208d412c83c7039a078c8dc8d051eaa43cc67b84dd1a4612dc57c8b650882346a1e3c35f06e2060412c804919e2026c11a809f047a20ac4a6859d02a605c467a83c70d3e171c8fd80410be20eec07f43c79a12054c0aa8d1b0882242c891417186be0dc40c0825919e2026c11a802d1056342411e894d06ce055407481711a361a2c2208acf1fd60c4618880d882e30d7c1b8818104b233c404d8235013e08f4415894d0b3a054c0aa869f0b8e47ec2f883bd12220082053c59d02e1012604f809b047a20ac4a6859d0a5e0dc40a9835f0a4a1474295815500920fc41fb91c31a7e469c8778d9904b237c40f28235014e064c73f81718bfe1a7c2e381710c85064e0aa868b239e0a8c8d28d70814f00943fc87a121ca029c07881848093026c11e882b129a054c0aa80491a7e064c0f2901c858711046a8419382a6055480e804d013e167404d837106be0604014825900f21e4c3cb911b104a071c6a8869f23f62ccc69990d10b8a242469340498092026c24d81e506be0dc40c082590c3a20ac1e389c703262d3c06c804107822d6c16184351b310f1e1af83710302096404d823d105625340a98155078e008448385ef12231a6c48848b78b363a0a1e3c35f06e2060412c809b105601041de83c7138a2d4c06c843501e6366221ac1e5004a055402690390ada01e42b5879521ca0614067890901f2363c6d381b3086918760a9815511e22b3445b8aca8937026c11e882b129a027c297837102a60d7c292851d0a5605548be82591be219648dc817b093618740104659809a00942ce903900f237fc3c9869f23f6446c59986589ccb14941b3869f21ae3b4c8e98ed69bd717342f941c78d1611042334049804a026c11e882b129a054c0aa823500921e4c88d81c721de14bc292851d0a5637c46f5804d0cb208047aa90f31b62213c7014659809a46e473241c780921e4c88d809b046a08ac012809f047a20ac4a6859d03de071c32c903922fa37fc34f91fb166639966f190d10b8a24246b04b338b8e054c0aa817b00420ef42f84659846a054c0aa90ef1bdd071e415804d1bde183c01f8b328093026c11a823d105625340e3804d009601247068def1b82183c7aa803f0cb12cce09c8d98838f026c11a8025047a20ac4a6807903b207bc0e38e0d1bde39447aa82e5108737040968d98838f026c14f81ef03b208d411e882b129a027c0a98155038e119c421911b07ba16f48778de31bfe40bc6f541c78136076411a815302aa110422190ef1bc637fc0e3828b1ac12a3e6ff8e6505ca369a4a6c15302aa35245478d491a2a3a3c73b815302aa2534599804d07ee00940aa81e5207201e42b68eb90f2a15ac3d085991af62424067828b1c312cce02683f7004a054c0aa90ef1bf2079411a80790ada1e5c2b587fb2262110c22a92091af520ae11e8b3321da34540aa815302f600840208d9f025a3744415813b1d4540be1008af89fd733d40e682011a0a094c3e98f2f8ff60a9a755c079227a021a6c3c0411b392d666ce81391ca92cce87683d3047a026c0a981551a9234547478e19004a07640258b331d7243bc6fc80d9205615b42b589089667012c0ec815302aa1a2c13680870fb61fec1518a8f846a25368778df8917b054c01f90f88e5707bc72e45bb9a6638847068b591ac916d60f281ef1bd515be10085f282e30d7c28e817087df00a40128d2e87db0134897856e847b0fb411e83f107de34341fa8f2f1a110fbe11e83ed07e2100c1fe8f2f1cdd0fb60a9815521de08f41f8809b07de33c468d8cf91a1a1a1411a81e7205e0fd41ff87d31a1234443fd82a304da33f444984c907d90fbe0a98155080a07cc20183fd1d16350c74b80011cde1a1411a902f0fa61fec151826d1c2205ec41580211b8a01040968d9c87db1c4c691423d813622f40f9872b047a351c6a1869907d908f60aa815321de026c45e81f30e5616d475583ef205e2a3c59987d51b0e45dc34c823d1d2d0fbe04d88bd0b6a3aac1f781f30e5617740a981551bee000434c8407129a2bf401085bb04213cbe0e580d88b6b00940f981550b6e013489887ff000240e479743ef813622f40f9872b02aa19e42da802507de45f475585b7009a33b4898800108823cbe2218dff1ac22424067828b1bc53aae0f985dd0a5e149428e852b1be21ffc547804b008e012473f8e0d1ae237040d88435062608521f7c8bd01361cac2da815302aa0fbc59990ef1bed2cce0f987ff151e012c0238eab1c2a2ccc6bc43ef813622f42ee83ef0d511c1e2c3864887df054c0aa85d121de1c4c1f78706847b00948ae80790096012411e8db3166635726c3c1f3046a)) (q (ReplayFast.packedGroup 6 0xa3c13589db175e028459a47d38ef6346404c805f013d1dee05a809910c915ce297851d087a0fdc2018e7b1d6a16847f28427801a027a0d4c3f70806100473d8eb5086e3a9a08bc2750b7e111484740c382ea109c33a81ad0352030c2b981170ef51f3e06680088f4715840b647a180b6027a3a3c067231d1ab61fb902a8cb345d411f8de68cab16440f085e08c3b38d474b860f810e38422fec52506ce435a2ccc49b03b238442208e0c893738d42208e30892f046c3768dde88d739140ec8e2088bf38f41fe8e30887f2bdc56c80c1147d10d66bd83f51ae10fae1e383c9888a110c73f43c78a5e149428e852b1aea36042208d708783110c56d43879af6076c6b2431182a6465217cc2f91c0a07cc70c42f983b2078471e42c9880639ba162c06501b1094e229844c847307bc704419387ee40e20c3cdd5030b04cc7304157801200341b8835f1a020614679806700ca018c6848cfd19ee055c0c9825f0472094c0c382071a0a11ac16287da830f00240068d01030a33cc032815706be0dc40c9825f047234646788cf9030e1f4c162c7fb058a33c468c823b0a5e1474686843d0d2610ac5af42c599e2346411d91dc84a700240068d01030a33cc032815706be0dc40c9825f04723464678823b00ce342467e806319ee28ec7cd8cf9030e1f3c33a8111204908e60e68f9b2371064e680823903261a2468d419382ae00240c2819319e508e60ab8009030a33cc0338d0900ca33f42e28063008a094c11c8cfd1a02346c136912084a7167467e8d091a0200341b8852506ce07348dc819d15f2346c148826d04a6172444685f307e218d468690d708822f148da876b1785064e2e381928473055c13383f1047109a61369205010d099e2ce85c7111108e6686815700120614679806319ee019467e80671a12340442d885f1a46346c2e481938d3e17fc066867082af00240c28cf300ce34240328cfd0b8a05d41da806319ee33ac6788d010032052c68a81db032609a413682671a3634341fa885b1a46173c16286090bfe169c8c1858d1a3e1ab42c988af10fa21ec43f90e510ea19d488d890508d640948078cf91a0a0be421f88bd0bfa33d4411823902ae0b243a38386858b34546868d010d3233c4297837106be147412f8d19087a08ec2159134832733cc0328cfd1a0234540ed80671a1217140318045003206b43ed86750ff621ec0c98d19019a094c1628d0d03b61714457885f0b26346c68f85ff0b9e460a162cd0907ea3432129ccf719fa3424292836706da14ac691832709ba12dc17e8ba0832708ec34782a2830b02d406c417182a6009c1f790f91a5100b626b91ba80130024016817b047900b60c9802c8137102c0e5407f8a5e149428e852b1a7e08d46f8402d80fe0d7c1b8917d04b2002404d809f06ce0a3c0c2825323260b0c8d882c5005a08d416589050fa61e8c2d3803702e2020c1e684290b3235c401b8ecd1fe10b2e6bd826b1c310b166f1826b1ac10b0e2ff865484a7026c0c2836706e20a3c03f835f22fa096400482530b0a240411a8ff11bdd094e004823d82a6055401b8020830b0d9c1b8828f00fe45f4004809b1a7e34cc6938d2f039e09ac0a98155006e3b3401083eb010623ca03fd17d030a002404d837102a60d9c0aa8193051e08f46998d271a5e073c221826b15b6247403f8020847b0dc40c9835f22fa09640c280090136027c1b38371051e08f40a98155006e3b34010858904a6464c8ea91b1058a020c48382c312950b1647888f5058708d42218d6084a7246c04191c111e508f60a98155006e3b340108589047a47548c98901123a08d484f423d86be0db41f883f507e621446fc8ea30942128c11a8ebd1b3e0bbc16589028327035400441858012054c0aa818502f200d401041859c22350c004809b06e20d7c1b38259000208d40e780d5051e35d41358ac700fe45e20b8c15302aa23c40104127806a183a051c0d5051d00261b8836702aa028c18880091a1a20ac1e0809b1a8608f44a6837102a60d7c0aa817b22fa0964093820122462d62093c001046a39bc09385cd02f6054c292852b02aa00840b88f5521e613746e28e9f096e2b420b8c001046a39bc026835f06da39540b883f122e23a6c17582c5159105c611a80790f2a43941298d86824f07940f780011caa0b947aa80a79b3a04b46e240a38012343404f809b047a20ac4a6859d0d3e028c0e681d91bd63842051c0a3013e17fc04d823d1056253434f85c70ce200246868e6f009a0f041b88367014e0a3c8f28e10814f027c2ff809b047a20ac4a6869f0b8e19c414580d8814720ac04d823d129a027c1b8815306be05541f880a721de0962024c1d90b8a44c2004c04902e20f04093845508a2026c214823d1056253404f852f06e2054c1af852506ce1474295815521de09648fd82c3078e37c473f81e5046a064c22287f90ffa35c43d090e522ee033c0c28079052200240bd80a3004203c40208d98878f14bc292851d0a5605540268441088637fc6c081e5046a033c03c8265092d0b0e1618d3e8783054c0aa90ef07dd049e0b8882b024e34fc1fb809b047a25341e085bd1aa2479c06c43c1a26207640f281ef1a6634bc69d82e51eaa477a093c171004a026c0248429047a20ac4a6809f06e2054c1af815521de09648fd83c1024e1a2c22f8dff1cfe) (q (ReplayFast.packedGroup 6 0x15bc0528009001a067c29283670a562be444690d7067e1c0c1f187e309a91656235856f039a0294004800d1f3616740cf803302ae05e41b6852b0b2a39340f781d91cd638a417085cd0d761662235c033039a15bc0528157001201a4035806315f201dc2358009008a16d40ec8d371ad209d404491ff1c6116d62dd8e048b3316742da4595839a15bc052803302ae1494295877b0b9617342e384dd08d616643ab85950a01166628e852b0ade00cc0e680a502ae1dec2e6823905ca1674004800d033e0b8425585c708d61d5c42885958b8e17342e58033039a15bc05281570bc60d9c292876508d616542cc8689198108e63d082391c091e860ec81dd1c591dee2b781cd014a00240068f9b0b3a067c1af8367076605e42ce836d0a560b8435d85b5a04217ca052c03b014915be2ce8033039a14941b3852b08c615bc6808cf903c634147aa8cf715f2346c16e90d71a1a348c3ab85b5202e342426e877a8b6b348c38a8d108adf00cc23181cd0ade379c2da8f550b3a14941b38af905ba37fc86b8e030eae1e8480b87151bed1e8670180011bfe36c429785250a3a14ac26e8df10ef712dc2208cb68adf07340f481e51c5a2be42b782dd86e20d9c16e8f8121e515be1b3852515f2435c726856f0e1639222b7ce4d1eaa17342ce856f22e21a7c72287570b2a103438a8e388b2b39147268db70a4a14ac71884dd093612dc65b4463a37238146f381d31a010f2625487251c0106a62e991ac814b16a412b819c806700cc02e81648067118c1e48033062200cc05281cd0ae6021402d80610b2a396472a8e2d1ada382472883f3035115ce03e816488c7118c2ce80a5039a0d7c292836d0a5600c42b98419010a016c02f806123020bb40cf877b23fa13723bdc02b0ef6078c763477b9c5a073c7044573814a15cc2cac0d70012017c2ca81371b66075c6db45959c72075c70a45739b76365c0988e5888c7118c0528e5d079238f40eb8e1888c702941e484631c0a077c716446383e2076c70443c980be0592068c0d100110f0e13a8447024f476c53040a5839a02940b2805f00ba36cc6db81db039e37446d8812701c508f60df8326814b0294018c00d006200220c2c35f0a3a191c32285a50e9d059606b8008814b05940e680a5010a08f40bd8184814b169c08481cd06e214941b3852b00b6017c030828f030a029457c888d09ba00ac1c381cf232638446b28e0d1c520f240c343878a4a042429584dd06ce0dc41478e351ad238c47028e451c9a0f2413a8187896e2ef2052d1b10149061620b91c1014b38f40528e0482cb07341b8852506ce16a487f819f033a0b7c12b800900b6017c147812702ca17fc0c286370ce6058c3b041858a3a14ac8738603082a12aa0b2c00900b6017c0c3818500c20d9c1b8828f070e01f488f863702c90e1e00480451a6e38f47188e051c8a02241fa83c2830f0e1c6b44185830a38d20b2c387232605940c2ce1103b63a3a0b2c3c917822efc2318ba882c7173c3384127882e443c31b85f68233058c0b28860813f027c74940c381861e4a04fc119013e035c6a641199a32061404f8d4d007a049c6fd8e4103ca04646bf8047005201e43cb87fb030e39ec34d84271c3a09ac152442782a605540bd806d0041061e0938dfb005239040f281191afe011c03c8797104a055404f8d4d007a0dc41af825b016610a4221881882971f4488c412782a6055487781271baa109c7204127830e39ec0a581271c3a042408c8d7f03523902213c1871cf6052c0938e1d00c601746bf8d1903b204f20d4c37106ce02d4221826b00de0a3c03e8ba8830f01ac6ea80671afe018468c80450296049c70e837106ce061c720828f04d6076456c8407026a3a9a0c3cd7f1baa052c0938e1d013e353401d81cd030e3ad40998e611c8209ac43186990fb61f743fd9177054601e4115802720460b7c6d141879baa35fc70e837106ce0db420482071c820a3c730832104d60bcc5cc414b829634640c2c403080206a475a8ea71baa469c213414ba2fa0fc404f8d4d0076018473d83f51d6a08247cd80b1221d049e0a58d1900be049a0a5c14b02a605541fb8e7b00da43ba0a5d17d00ca017c03680691afe34646ea814b1c82061c68c818505ca109e0968da2830f346475a81f31cf63ad42db8d1908862bdc898841b004e465c6d1414b83f2061208cc09f01a6353204fc0990ef635fc2b987f90f42346404f81d91c81027e0a587a11a321dec6bf8099084e3ad404f8025009601e43c9911b0cea1e540ba852f0a3a026421e806700c639ec6ea8187076a171481283df040e046c08c8a41133602743c044278f423464012804b00f21e4c88d867502961dec6bf815302aa16e40d790ef00ce018c73d8dd5022a0f7a0a5c7a11a3200943bd8cef029637ec2138eb5080607b42ca87fd1c3a012c89d80790ffe222a3fec77b1afe0264032809e884f1dec6bf8099084e1fe670e80650011109e6fd85730f4234640e984268ae71e8468c80990ae5109e3d08d1900961684012877b1afe14bc28e8099087a01e43c9867522361fe421383cc8ff310242098e7b1d4e17148128f5307be06b41788dd5095a099476547d383a601e23d0c77b1afe02643d0477b81321dec68c87d3088639ec030809e8fa71f4c70e80b50a5e147404c843d06e20d7c1b3825f1c82) (ReplayFast.packedGroup 6 0x381402580230066027c1338e450ae234dc04481171c69062e2c780671ad20f8c2138e050096008c019809f094e38e420682671c8a407c0c58d370fba0b743cc44a78b1e01ac253458f8046027c2b88008894f04d46db43e3801a00f400443c98f2a1e4c872911b07ba15ac2de91191bfd0616069800882e30d7c28e83e30cdd031602581a300f21e4c33a911b010e18748688e7e808f080480b4023813e031401183f10871008e0628023008e38f204ac17900760082023c033013e054c0aa85a7007a10ec21c83d1016608ac12b8df90052011c70c817b084e008473b804500ca01a403c8d7b1ba21e543c990e522364464813884f0b363ae4760858f0129011e0148071009601e43ca879321ca19d488c856b0b3621740d68ebd1af6099425087470835008e062803d018a027c21d8171084e008c062803302aa02cc1158185108a1f548bb80790096011c0698d64830b027c0aa80b304ae109c0198de71bc6012c03c87930cea218c0c2889e804705c4062809f02aa008c01480270b4e10ec21c83d10166101c12b8df7079236320c2c2c904ca1d1a0b8c0c500e2027c0b885ff030a129c0118029004e10ec0aa80b304ae36342d3843907a2128c20d44a7894e00f4019809f02aa39bc02680790f2a439421d80b3045621142cc44a7807a00cc253879500f2013402380d31ae1129e87280710066027c29785250a3a14ac0aa85a7087610e41e880b3083612841158257108a37c4700804d0b6e164c03c8103115d0616019809f02aa38c402685b705ba01e43ca917721ca2204253843b01661a542f086790309129e019809f0456095c4228de685bb055416e42c5908a44741ee4171818a05c40bd82c50b2a129c73f85b30d0a00cc04f815302aa00f4010856f008a430a253c033013e055402685b7226201e43ca90e50b7600f4253843b108a08ac05945bb8066027c342844119da00f42ccc43b02aa02cc12b80008b2b05ec04f815302aa008c0018029094e15bc4ad8f1b059115be29785250a3a14ac0aa846b1be1129e0aa846b1bfd0b260aa846b1ac10b160b880c50066027c0aa8e311c8a16dc16482c505bb008c25342c99c6205ec032831102a60554011802082e30314019809f02aa05c402585b9059238c472288771ad20b7424d9131094f00a46f3846b8876095c05942dd809600340118908859305c406282c91cfe00cc29785250a3a14ac74b813d01a63602164c04b0066027c0aa8685010e09a43ee822b22ee01e40118239887602ca0b8c0c500e200cc04f8e051c1a3884026868519da378c2d480a504ae00ec10981a105c2389470885930009031601980090472219403280c5059205c46998e0d1c4240e47084171806600244328065018a08e4164817100c60b7401280271a6e34fc696846b1aa234a443c81330b2634ec1e58d5485bb16e40048045006601e43c98675113e0b741368e310623126c89842dd8012011401985b900f21e4c33a81af05e2446c1b380630a4a39fc6eb885b07be3b5c25690d70e0505c600480451c7a352470c8eb9004a3aaa062c171013e17fc004886500c6019411c8033094e1f3c0628e771c32374442d81631d81031611c8865094e00240318045001a00cc16e87dd22ee20c403c8025004e34fc6968d29062216dc0628d4685bb00cc11c886502e2129c3e7809f0bfe00240318065235a058c16e8e0d1b8245fc74342dd801221940318065008a00cc23582dd004a01e43c9911b0ade1a647088dc510b63a7a2b7cdb7109e3932253c6ad1d1e0ff47374171813e17fc004886500c6019411c8045094e15bc06681708adf002400c809f0b4e1632253c6790066173c16e8e771a7e38346e08e6f1d0e009420184a722fd0b76019846b004a15bc16e8e191ba2216c760456f8b620ff467680790f2645dc88d88810bc2164c2b78db31b8a170c6ef456f8b62213c0628e031d623b6c09984a11cd60b84125446b9a9234b46998d5907fa216a0b8c00910ca018c006846b004a34b409981711a7511ae0198009008a08e4432806500c611ac2b782dd1c32480c6e8456f8b06027c33c85ff0012018c0328045006614941b383fd0b6e01e43c991770cea446c440867707be17843b085930d6638946ed811522bd11ae73b8d3f1c1a37047378025080601e43c9867522fe3a1c38f86b31d05117e1af851d07c7440429283670ec10be638f8d84812b025475e42c985920ff416ec3f71d1d0b261648e76858b117c7188d691c7a39142d98447226108e60048071030d062e2df8087035a09d46b4418780ce0362061cd751b8a350c7088187004a022413580c2830f01e48ae8170818f38441358d748067027c0e6823900660be41f180a5001201b40e6823900660f8c0528009058a0be4032806906e214941b3852b031607cc73b8dd11af611ac06382dd052a3ae426e8ec104de061a235ce7708863a3a0c5c23900660be40e683e3014a0024034818a87c70f8c71e81ed1bcd0f8e0f981e51bf100ce11c8033039a055c6808d15014a079c67c40c78472073417c85d3058a031c0c581f303ca37446fc85a9014a0024006819f05be04b46cf418b847207346db8e3d03da379c2d480a5001200340c5812d1b250b1616281f503e638b2162c72b1c7908e60e6856f014a0024019815707c60b1411c43e38b2a172423581cd0b3a)))) (q (q (ReplayFast.packedGroup 6 0xd6404fc63704bd0226032914a80ff18fc3a8407b875a19a43af406b8076095c0d04069860e0d3c18240318096227a017c05d21e1008e27c84f722b5000e04f8003005e055c03d80230ae23422011c07b005e000c686803119e6008c6888d0102ae00cc04f81530a4a14ac0aa83d308860fcc09e8cfd02f600f421c802100d233dc26a84b115422c2c2f781b9036a01ac8ed407b805e000c0118157013e01ec20d843880f7000c0178d0d1a2a340434c803119e6055c019809f02aa01ec2138cfd04d6467c3ed843b0ff602cc11582a280f700f40ab406b84ca09bc1358d1b035233f2018c00300d600be017805b01a100be1b383710046059402f828f00f60184019802f1ce638e46bc8e1504d60f04745402f805e059402f807b00ba0184292852b004613541b38371051e0fc4019809f087200c473780c51b8a12c456e4031808a0fc4019809f07e60ffc6b88d3f1c1a39dc0448267022e39fa017c023006605941b8852506ce14ac030807d00be017403d828f09aa2b648bd8db71b6609ac6ae4023805e008c0308164805f030c20380238046000c01780a6804705940188023005e00cc04f835f06da017c02d80c9018e38347378d71233e09ac34c87db0ff60a8c2d39181224a10e4115807f094606740d0820505d9031e011805b018e460417c40c7806600bc01180c906ce017c1b8805b051e017402280c7076a00cc04f83f51c2237142d39125087205d48cf84a31a861f648df8d9c81930d9c02f837100b60a3c7188e351ad20fd4063c07b087d008e0118e770006345471e803306e20d9c747816500be016c0638435051e0b2c221807b15b500be2b9802e818f017c02d8e19027a35ea017c3f10046000c01981571a023424686802f19fa04f40698cf2818b031c71a402f9a2a34242db817b07e200cc04f815302aa34342d3803d087600841e880b3008a0194251822b04ae33cc67a8cf9088600bc16240238826008a035c0d302ad008e011806b018601ec2fb40c38006029e04f843902ad01ae053809e8047000c019809f06e214941b3836d0a561a7c86b80230b9a17242f2829100d600240ab805b00ba137419380c323260e1c6db40c3947a2b8c56e849715ad008e04f8023014f10e40044023813e10e404f859d0006055c03d85f48007000c06191c3013e000c06183f1004601c421c91a70012036403180a707ee210a061c0710186061c00440c380060fc4035c439013d019e3ab8ba68007000c0c583e30046027c033806b1cde030c1888def0052031473f868b02f600cc04f815302aa10ec01080b3008a019411580791ae21e5c1379136818b027c0118067018617340bd859d0bfe1a7c21d858d02e21902061c00300d6019c1f1809f018606042b740c380d6000c706804b0316019c04f8023006637bc01480790f2619d40438e7f0bfe1a7c2e380d306e20d9c88b406b80ce008c2b8809e80cf01c4004818700660f8c0c580030012019c06280450032027c011859d00e234fc01280790f2619d406c80651c1a021c73f85ff0d3e171c11c4067808a39bc213806b00ce371406181331ca90316214800900e203240c38009008a000c0c580230066027c69f8267004a01e43c987970cea209406240c98852002402280030316008c0198409082634fc739802500f21e5c412869b019103160228e7f0d16021c2338e0d00ca0faa001c3e30046054c0628025004e000c1f78d29234e0b946a38d3b0542041417380dc8543008c00180c5004a009c69491a71a8e0fbc1728d3b095203763948d548007027c01183e3018a00a4001818b0b3a00cc06e80010876034c164813d08863ca46f18dff02f617342ff869f047319bc16e864081bb027c1f1815508d5031615080dd009a0f4c0c583e3004600cc04f80c50622034c03c8793223608e41e383eb204e3a5a11cc04d006601e404f8155079208ac11c431183fa0292062c0d3081a0f4c89883c707d6031470842a181ba027c011859d0bfe1a7c15086410162190a150c0230b8e027c34f85ff01ba16741b8836702e219c4069913f051d05c62e3869f0bfe162c0b840dd813e008c004801901ba17fc34f85c702e20a8216ec5ff08bd0a8604f802301ba16742e385ff0d3e013401980790f2e1fec0c58643045619c413282a081bb013401980790f2619d43ca8009076a062c011852f0a4a147429582dd062201a4232856b0aea16f46a88d811bae15b4044878101ba04cc54744658a5e149428e852b226211946c084431d2d119622084471ae90b7602680790f2619d4004806505ba1194220860e88cb013403c879322360024032840d07be018c33a8e21112a375a206c5bd0b8a3882188c3d30b6a464c39742dd809244c42de8e208317027c011859d031639142e384651111062e04f82dd031638c420680330b7a0c4216ec02505ba34da232c023082638d404f818b1c62103402680230b3a00cc1af851d1c72126c0048d370032009481c807907da39143cb8e4d0bfe1a7c2e388252202159c320842908ca110c33880cd1ad1126e71a809f07c6062c718840d009a008c2ce80710066055416e843b016608ac12b8de700f20fb43ca87931c9a439488d85c9223215ac2cd8f5322620f7c7248db7093612b43598e45110639942f985ff227e0832206c3f71c69062e0c583f10b1e019c6b483e3084e) (ReplayFast.packedGroup 6 0x5060a0816a8d6f175435b4d7581ee428a6b8c72f0dce35b63e388130e8d35a61cc83a118bd359610c837b0f3d1d1e155832d0e8d35861bf87489abb20141684add865a0b42160c7e50f3e0b04121456d8ada32745bf861519c515b656e86110ad92b7656e8b7c8d6b1ad41f14d5987260dda3e1c5eb0f85355612c85ff1aa316a43204d2386fa348c6384d4d8c5218ec1ed4d49a3920b126a3c32d0605350e3638ccc9a7f085c12c457589da15d269dd0b505892ebe1be80f1175e0b1269bc6351a672d643a64d2f856e0c8a241c4830d75206637388189a5b0cb41664d298d7a1d22693c0f7143d01fe1c9807e841f05e40bd820e99eb0d541548cf49a4703e45ad4d1f8226050a68dc5ef0d55346635987009a2b18248564d118a921d3a686c549199534261c6874e8d8b0e8c1a183b28aef1afc36285769a0b1b1c16845b58b9616320abd0670b6a055a680c6090a9242b2356cc210eda30920aac3a10ac20e940d9834302aa1f2c45a83b306b60d7419186ad052105561a183a10ac21e8c0b580b5021205540644cfda0022d9a67cc399101e424c17f8167034633de05a828e82ab0dac0aa49c5938a1eea049c287012533d619181a304f133ce14781a305fd33c63d9880a99df0ad41bb419f8b46067a13fc6090d5509ee13f835104f533b62cf85f30b061b62167c805059d33ae2e6806498e30df429f80f902b90f061cc83c0975f1eec40382cc96c7046c2ad83031fd205aa5afc2170efd2d6e85a82d0915322a43c682c48fc715141c287e301852d6612f825b007700ec5aa4b538dce1ba466d4b518e5e2d3e8e4823887c719ac1f1419da2260672599c561074205aa3d1c3a10f452be60ce803505d12b8e27c84f318d92b7630d8c9a95b722443e44ad9822a04445594ad18b0e16043824acfa18a1d7c2b18acd8bae1c12565c17d02f60a423b2c5630ec9256e8298fed047e3cea0cec2e912b60672564c1b705252b1e3a091c6951f0e2486d44778e7e11da51fc295051e174c8f4409381263d6a51ec4f3198914c623c84ab09f610e2240c4810a6128ee3e389c58f5e050a4adc2e90b5a0bb2453c8a70e91253610c890092971db455f491d8eda2e02413c55b09ca209a48dcc5b098e335a0a0c7c70f5e0502488c8b50eb108a61148376921716d4123490984320902483c53f01e613cc2494905872e0e7c62f49018ca214aa47ac1eb20811f8e3e087e291e30e9c1d948bd873a0e7c55f46a18b4a167c35047298cc21ca245bc7bd0fce0912457c2190fce090244fc6e908de04162ad810485770aec0a448958a7e2252444c8891fea3d647824889911207840f68fde912b03cc0ae42d986d60b6412d487390e60eca449c73b071e0fb412d851d05c21d4a445cb230eda2c9a3eac38f05aa1f52444ceeb03aa3bd243ec0f3214521de1e88603007a0962432c33515e5218e40782fe90bb217462f4861871e1b4431d874c90bb1db462d484f957e1db455d484583de07cc0ec90448ffb1ff43e34843870a4262415c5cd0429209e23781049047158c86248218bfe0fb240cc6e518a51ffe1a283b28ffb1ebc0a347f98dc20a5a3f4cfc70e8a3f0a3f1c8ab0e911f6638587488fab093c1bb47d18f9e341c0f88d168f9f340c71781f51c7d1f0e2f2858c8f6b38bc70381dd1a051e861b582588f3303cc3cc479d8be622642e4875e8f333d448514783901e1eda3bdcfdd21761d7a0e4c05f039114d61d685348e8f0444181472f8ac2443232ac65518b91cae1c886328e53188c81a46ad8dc219343ac4695831a097229ac66d0cd614d2344c63704b9198e04c815e8c6718cc3a84655964a06945ec464382fe14f231fc21f075a19a403d84a90bae17e230ec5152025184e1b182e88c1f1d0411183768b7f1f0c3a445bd82a60ac484d430984ee0d5418445bb9ec6427481d45b58fce1ef22d9c9e1034a26e22ccc55f221916562ff825a8b1f400465c4575822a050a2b9c36b06ba0dc424d457198a6044c543456f85661aea2b6c61316b915ae2a08545141914f615880208a6b0e3c84d90ab05661632295d001073a421a258c6690d510f6e37c83da89530a440328294845310842118228894f0eb439e86f90de6126e8558f2706ed125e01d8f9a80cb01948f4447785660dda235c57d0af21c12232c3772156088c2c643ed871e0fb222fc19704b910fe01e83d0886b1ed442c41c380be070a213c21f071e000c8508258881b024c11443ef832a09721f6c25b07d70b541bb43e38cda1632130c2d504c10f6e379858c879304440b343c78cd640d21e0c11b0ab605aa1c3c8270fd10db610f825a8623198c333858c81a30e9406843078b721952182c38122a90be61fd83ec85cf14d4834400587ea001216ec5b7115d0b2e2ad916a859316843f142c586fa31c2156c05122dd0a8639c882082ef0ee423b415182ee0ab2045c1510115099e0a8878284af05dc3ce42398702055a061c3850185080e02c872e83730e0c831404180820f6a0d4c1db233d015e02b884e80d716a4035418b80863cc2071c20901c5061e20b910e80db01b444941718086408a0abc54322d105560d99156822f0e6419a811102ce1f243e387f11026425a082d10502d503762ad811302d5034685383b281930ea410140c7883a14f428940c585220a540468f1a818715140af40a786ca)) (q (ReplayFast.packedGroup 6 0x1641018e59010e099425684c51bb113462dc87410e7a015602a8fa722fe06b40438e671cda0994751409b813616c474f409b839a07ec10287f708b219d439f873d0136028c0d481af05e224446c085d509a21c226c0d11b039a19d404381af05e206a4296873f0a46146c39e85291d621c242e780d51b013ac625683df1d2703546b94911840a24446b7c0d51add24460e687f70cea451406a8d88814707340fd82050fee116475a89111d261d041b983690e7a173c0518676922324447584e9383f608147494eb583f608147058e8f1cd7175474f409b813639ac04187a49cd707340fd82050fee116433a8eb501aa39aa75ac1fb1c1e014c758c0d51acd026e0e681fb040a1fdc22c8675013603547358e0f00a6359a735c1a900b235ca5ccce1300b239c204dc0d501351cb604181ca8137026c0e681fb040a1fdc22c872d10fe1fec33a837306d20a3c5cc8e6b0352362417a8d6e9cd7384c0e6869905492e660d38e6a81370dbc1b481fb040a0c8c0e687f708b219d43a083730e7a026c1478b991cd606a41368eab1b0539ae3a0873d1ace09bc7558e2281370dbc1b481fb040a0c8c1b98e6b1732026c1484b9981062e62735c1cd03f608143fb84590e821cf41328e6b1c5609b476c8eab8ba219da735c2051cd63a9e38d87191cb5116633a84591c0d39ae2078fa088b338bc22c8db90e7a1c6c72787311c761ea42668e331cd61c0a3fbc20504121fdc71f8e2f0e4e392c39891811c753a5e3418e330ba2391a3fbc87b040a07ec10481cd06d20dbc3968e5f1c363a5c73c80590fee1b8442d91450646374c3ee8831236639623fbc20903f60734102887b0e5a3a5c73c81791d863aac2e787f71d4d3aae70d8ebb10be3a42753c7410e7e16323fbc209039a07ec102887b0e5a3a9c3fb85a9236e3ada753c2091d8607ec70d87410e7a09941368ebb1d47173c33b4e9f8e821cfc0bc85af0b193a5e10481fb040a39fe70d8e5f0e820dcc296873f06ea148c1b4851b06de05e42d7840b0d6e163476183230ba20bd41488ebb04da2e62396c7410a5a0dd4291851b02f21cb42d786b71cfd1cb674b872c9d3716dc2dc8e0e9d2f1d0439f81790b5e16342e78e7e9d27382c747c71b1c5539fe73f8e8b8e621c647364e7f9cfe396c73691811d0f1c347344e7f8e4e39fc741c71b1d6539fe8c0871b1db91cb63968e530e4e1cc474291811ce91cb673f872d1ccd39fe2db86850bc2164c73f885f1cae1cc474691811d3939fe7058e270e62460470b4911a23619d40d48e23204e383a1cfc561073e400432e87cb122139ee07989c5112939de31b86a6929b03044a645358e7a14d2739c111221a0cb451d403b85c200ea577c05d15dd39be34582689cd70bc48124e6585e219d48124e5d804a39723e9c0290fa539860258e5d83b201e242bc857098539662e291409cab099410148b7830622da6bfcd7f184139460c183371fd9369e6d38c2083d307bc0f48ff690e70e2c4394e4d874e0e241d94e4582b6390641f85689c130e2470483b29c7b0e343a64261871e0dac1304e39908647240b54e35858a472406e4e31871a18ca716c3ad0ebd172e2e583e69c53189c81a4e2581823b42480c0c112010f1e11383c68ad714e42b5448386fa459215cc2b909052b2e1b880030c120d7c12f4119829e0462062cacb0189170e02c85c29bd737ac3e248459be221126edcddb10cd38861c0815e802b005400680b29c3b3c040e9903c9c3315542ab85511571385625082ec9c2317642c6443f887610fa293c5270a3212aa706c3910ea538261b1835905d538160e781e51df11f3e0bc8e048e0f222416d8e3f1a060784703447d8e0e1f3a07dc47d01f51f4603b8146893b0acc24e47078fa207bc0f98e5e83bb1c1c0ee4e0582fa096a701c609000537fe3748fda9bf703cc0a14df9873a2e9a16cc38f05b137de1c8834d0ea521167f9903f03a63c0a383c8450e0e076c0f88ef68e0f211477e81d71e1115f62be87069be337c477d81cf1de137c60f281d91fcd379e0bc8de6856302bc01040fb856203ea01cc5a9007137be29c853b0a6e284224ec6cd08f5125624e849488cb0e3c2324deb8f72057a6f3c17b0419378e839907f07fa3c4a443c38f110d10fe2d3843e9a5f0eac3798d2e87d7432c0b542db85b60faa3f0c73d055e1f820fac36b06ba0bba0eec1dd207641040fa8ef483bb077478281df1dfd07760f081dd20a1377e2d1888c9bb7424c886453da15614f41bb45838b0615e436b4301872e0c026ebcfbf1e0604b47c644b98aa212e26ead1c9078109c61ce814f04e122de0508615116e08e26e8d0090eae40320abc0a10c2a055a6e2c1a51f5537061e08c189b2f044c276839d1b2d36ee1ce80dc9b670a646d946458b4a19126dbc077152136ce10c82789b63060c14f8f7a9b4f0cdc5914d158a3a34540194da384e63e2a6cfc54922121d3a6cec4f302861eac3d6880f0f720c0c1a588949b3313b40898d9794760372691c6c71a4509c6849880f0efe059c13882fe9b270ddc185828e8ae32b642b84d6d873235b26c7c59d216135ee2d686d89a8735ec6a18c229af71b0c6bd4d8d8b520682616cc2d1fe5361e60884e518312d8e1cc8b629b0b05340a789aa99f3044467c4d2781e2349a6bfcb2303062df26bdc6c1182135e626c90850e99) (q (ReplayFast.packedGroup 6 0x26c0fd81af060e07ec04d80310fba45dc33a887b03520ff40d788311cb212b40258e5d027a026c0e683e1013607ec0e6873d0682134438185930e1a0b7475043e187c20b742c98d5700d63b221f0ce9500d635120d4c0310cea21ec04d85b903f6073439f873b03520f840e5ce9f0b5e1d0429683750a46146c0bc80870b263a1475786b70e323b720d4c0310cea21ec3ee9177013616e40fd81cd02f206bc2d78e9f010e012c2c88593081e392c7428ec90806397420384391aad021e04384030bc21a6474b40878e8214b41ba85230a3639c474e86b7225500c6025809b039a00c41f8840307fa38dc0d480871d3239c40e58d76881f164c74e43078e3e392a0d7c73f0e760f82018c09b03f600c4081c73f0e761c7c1f08e4a811b393c3578e4a8063012c04d85b903f6073404380311d321a6404682e105be3b546d48593004e037e2f081031cc1023602580870352360c2d785b9035e0bc43a0852d06ea148c28d873d02f2037c76c86b71d020b1c72e8d5300d63b14183887b2236396408a8dd900c60232163c7932236468472c40df8096021c39f873b0e1a0b1a046c04b00d6023476290ef060e037c4408da922ee454a018c09b03523a7c0188265039a16e402581af03f61cfc39d85cf081e116472e84c5099604f438684d109aa01ac6bd8d5689ab1cfc39d8d7b1d9113462d787410e760b840c68ec91aae10ec32444cb813607340fd85b9009606bc0d48e9f0b9e103c018826508b2131443d911b0dd23962262c04b1cba0bc46c48ea11ab61a6403c80271b5e0b7c0358017060e21ec88d8e59095a04546f0806321e111662dc873f0e761cf43c991772236220472c86730cf21784374859307c23b72207ce9f0b9e174439f873b1d121c3474283e185c235ea163cd7b1da904f634783068137026c0fd8207005a345c70d804b1c7e0734748813d1d76021c34587dd04d245dc1158079004e368416f8170827b07ec1038e910136386c0e687410e7e1cf40bc813d058e17442c6866f0b521aaa163ce9f040e39e42e28e3f005a345c02581cd02f2173c761885b1ba6010c1638e610f2619d488d8e59035e12b444d42c780c600940138d4b229a368209ece1b1c7e1d041b983690e7a0a3c6be8677027a174473c409b87e207ec103802d1a2e0b1c04d83cd855a39e204dc31903f6081c70d802d1a2e073428d8529040a05c417082df013612aa163c1fb040e386c0168d17039a374c1638e79040a05c416f812d1b410b1e103802d1a2e0ab61fb8e90854b19fc13442059d3e174475d822b009638fc134868b1d2100be73c81cd00f20fc41fd8139063200bc75241fb86c20da41d941ab8e821cfc2da41a1804a009c69540558b5e1cfc39d8054820f3a7c2d787410a5a0dd4291851b02f21adc2e8871b1db219ec00b40678e761c347538e690942160a02cce150631015625086d6805f128c6d0402d83f6081402a83f100b200bc01686ef00ce0dbc1b483210a461cf429484d50e05019e1f887a90632460403380418082394a033c4a323020fd472b87271b5a04bc6ee402d80b20154102802d054a46040338e6d0e4e3b72033c71b1d0d01063938e84805b00bc02a83f10a4614a4016802f00c200d41b9852d06de14a40bc80d701aa025c01080e70b5e0102017c05507e200bc033809b8996041a033c36f06d207ec102805507e200bc3d2832306e61cf474f85d10522026c70b8e3b1cb63acc75682f504da019a04dc02f00aa0fc410287a500b208241ff9064805f016402a820503f6073401781ab055900be1f8802f0632133425181a0805f0da41b7809b064600bc15281a187e200d41b9836106de16bc1e6918105da068477782c707ea3a8438d8e56858f0d841b782ed06d20c8c7298e331c1e3a246cd8e851ce20bd4163869917d10a9615282ad9cea0ffc73842a587f2028e7418e5a8137026c05181ab87f20fd474640a39ca61cc473a409b9d361cf404d8e331c1e3a7c2e78e810d0a09b438182f1237a06aa04dc3f10e7e1cf41fa86ff006a0d841b785790b9e13fc71b8b991c263a643429181094609a4176822b0341016610281fb0412073439e8e5f1c3638fc04d8e7900b2171405182f105ea3b0c74f85cf1d76021c3ee88310e0612b41f084411d21028e0518e1b1cf240943ed87fb1c7e0da41b783231d3e173c75d826d1d221a2c15240a39cf238fc70d837306d23a4406a828f1afa09ac2218b9c8137082471f81fb1c3601541f882050136028c136826b1d76072c6be40a381aa386c72f8dd305e60dbc1b4832106e60a3c05187410e7a3aaa04dc20903f6386c1028e5f00aa0fc43a0837306d21cf41b787a51d860c8c17a809b01aa0a3c75580a39d2235f475d84451739026e1048e3f03f6386c136826b1d761cb46be405584120154051809b1cf1028e02a8209039a1fdc33a81fb1c3638fc88d873d00b2171410190251cb2021c156826505e2244425684c51d75026e10481fb040a015473f8e3e80ab1fdc88d8675040a07ec0e6874106d21cf41b7845901360c8405185b90352103c02a873f0a461cf42948dbf1abe016c2688de11cd6370c26a80590e12021c2e78dd889a3373c29185290dc20bd48d184d70356370c13687a71bb1103e0d485b909a236fc6af8d811bc20bd481281ab1b8609b420781cb1bb1360639e87a91b86) (ReplayFast.packedGroup 6 0x381c71580a503420be470b82dd0e36382a081c02d0932177422c8e9f0b9e001415282051c9e1c6c0818e2e840b01441028e60854b17742d7802d004e068405280171b4a1c6c01f8e62840b00b40c5822b1e5e1e5a0d0c5af005a00940d0803f087906be74f85cf005a1264692871b1a0e0b840d740059d3e16bc01681790c12001426282ad1a2e1a3410282a51a1508166818d1706e60da403385d119fe1a9468e829103b60812152c02d031618241b9836104be014474f8005098a0ab468b868d0b22340c2d8873b0e7a0f4c26b8cff054a076c2e785e11a4a21ec05883cc89af131400282ad1a2e1a343048e9f0b5e1d0439f873d227e175c3528d1d1a4a135622084d18eae3302156c02d031618241b983610559132e2438caa898b00b40c5860906e60d8412f80051d3e16c402885dd00ae171c2e684c5054a02c40c344c9888611046c142a59a16340c68e8cff0bf61104136888f201d001630482a5000910f66a58d5b0e3634f2152c02d03160dcc1b0825f1d3e1aac2f180b121cd023672381d91c45001600280710c1200b40c5822b1d3e02340fe84c5054a106c21e42a58a4614a42e385c90b9a134c26484cb054a38ec7198e4f088212bc65944cb8a4614a42698e0f1c2e11040d58cb2854b012c0ec82a48993148c29484d31c8e3a0476c8ead1c4607642578b1c898b1a4c33e8e3f0b8e391a046c00500e218242ee868d011a10f62d78051005a14b428d852921ce0c6457e843d08fa00ec01f8546811b1a342ee800500e200b424c85af031605e420d8067011a1164262408d8c1200b4046818a84ff00fc2554005805a001413f818b0c120dcc1b0825f01a60f8222cc07106e60dd41b4847d03e61c1a13fc459082609fa046c37306c2097a002c459080e104c03886091d3e16c4016818b00a20dcc1b0825f0d4a001434984c903e6076470d85d708fa00ec04644c9805a062c262cb0f01622c0c2298b22811b39e475f8ebb1d860ed40268597088217ec35783dd12d63dd2002c45908261824352802d03160dcc1b0825f080e01c474f85b1093201441ba83691c66391c71f83b5009a11042fd867d0b2200141ee896b08fa1c1c416803b0bae023443a44598c1200b40c5852d0a36439c058843c81bf07842dc869901bd10e613683fc827b1c343928d25027a344a207c7250e6239a21fec1d90096406c73043e18e820dcc1b4873d0cde19cc2e9828e879f1d0439d8d5080a7014c22191aa879b446c33a83b502ea409472c86eb0dda1df4596860d160d0f0e39e8eb723a6005a156c0d704bd06ee42f8ec4835712bc715409fa17a15a202ecb2b0ece2ca201fc03f222101461f890e700a200b41f885f700ba125c1b083731ddd0176016818b06e60d8404f405180ba01440dd83cd1a2d01760dd80512252343c1fe8e7080a306ac0dd83f1005a062c2d78e9f21ce08ac1b4837300b6017c147805d06c21cf4777867300a239c46b98e0f1c663a0422282ac80a30da41b9828f0e7a19cc1f88051024e36d46dc8dc71abe376422182ad8d1609ac5e041278a460da41b9828f0e7a19cc1b78529024e38fc6b58e071c8e172419384dd0785049e39e8673024e384c6b38e2308861a2c1378bc0824f1cf433981271aee360c345826d08822f02093c73d0ce6148c1b4836f0a5209ac0fd8ebb1d321724221832709ba049a0fdc26b0a4614a42238a611782044c3458bbd1d22223426e405187ea38dc6bb8e1300a23a620d5c3f1035506ee1f881fb00c206ea102c26d15c10186016806083f707ec0fec05702f216bc0338e1b005a062c71f81d9040907ee1f8840506321c4c29181790a361d0429683750b5e1adc75984a10e3e3b720fcc7410a5a0dd4291851b02f216bc18c86b709423b643868ed4837705e42d785230a361d0429683750d6e349402b8d171a1e0fc418c83ff1a2612840d7c70d1a41010668e8cff06e60da41488d0303b601020d5c02d1ebd014634281db00a209a2030c0611ebd015e0bc85a3035501061368ad680631c9c74e402f8bae394c0208e78805b00bc01881f903fa05e401685ad00ce394c73c8e9f0bae010638d8e88805b00c401685d91d3d00b60208609005a00bc01881f91ca604cc6e1813f027239d46cd852d0a36128c301919d08790106017803103f205e402b85af0082019e3a0873f1c21015e017803103fa1d0439f81791cf23adc2ec85a90b1900b6017803103f207f401687410e7e05e468b8d071a1617642c685ad0e4e3482017c03103fa00b40178d1703f2341c74f85d70e363492017c03103fa019c156803103fa019c71f81f91cbe01341e987410e7e16bc89f8ebb00ae20bc41988250f3600bc0138da1035e04fc75241af89463a443018429038d015e033803103fa3a7c2eb8ec30e821cfc2d7913f1d7606ec0db85b1079e409c02b84ad1afa3b2c6e9402f806207f40fc802f1cbd019e0188e9f0bae019c39387310e363acc02a8edc81371a643418e4680cf00c474f85d703f2019c736403183f6026c01881af0e3e389a09ec73f0e7a04f2183c52302f216bc28d87410a5a0dd435b8e2b035e1c3471342dd9c2606bc713859307fa013474f8043000a0b74711887b1102173c88d91771c56015c03c8db5004e364416f84a3229d00c601681fb0062026c0d7871f1a4106a634c8d0e827b175426486fe8063)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14a426d8603224a010489f85d70136211c269803f162e2c3c58e80610882138c73a403f8a4616bc01284db224a14a474f80410bae134c016818b005e177430187410e7e44fc423809b00ba015c66380671c8e3ab40f88e6721fe00fc76a84871b51019e2d7802509b6017422084451d25015e291852909a6015c0f880610882394c73a8e89096637cc6e1405d8a4616bc01284db224a14a474f80410bae134c016818b005e177430187410e7e44fc423809b19660174030ce811db212bc756405d805e16bc01284db224a180c74f80410bae1d0439f913f0a4614a4269809b005a062c2ee88471966015c0f8873d198232ac24c805d037e311437684e31d6501760e18bc104de0cfc6b740579c66393c2578e3a8083180c2d78025224a136c01785dd1d3e00b40c5837306d2010404d82910bb6211c02e80571c66381c7238e3b03be11047178cab21fe00fc72584871b29017639d873d16562c3c570865d1d5a20343928ed480af00b40c5802f0bba180c0208847013616bc01284db224a076c02f8e0f1c2e388c87f803f0882389c2658d908083180c2d78025224a136c01780051d3e00b40c585230e7a14a42e784d300823aa471d8e171d6618dc34c81db163a1b9459540418a4616bc01284db224a14a474f85cf09a6180c0178005005a062c020805d00ae038401f840e8083148c2d7802509b644942948e9f0b9e134c301802f000a00b40c5873f0e761b5c020405d8a4616bc01284db224a14a42698603005e0014016818b0e7e1cec24386d700b9017e0ed81f11c15015e6cd8d951b4a36bc02b8d9080bb3a147648e4b1dba389c02bc6370d3212bc0ed8b1c80831c947648e4b0c6e1a6458b8cc703b606ac707402f804a001474f802d0b5e062c28d8529005e010420b84151d6e3a9402b90ff007e3afc2558da10c06121c31b805d00be03541f0405f9c3638fc1b9836905223aec345826d179101767528e790e821cfc2918529227e175c75d8ec309a611042578ca680af009402084171c7e1054752802f1cf23a7c02880571cbd0106012802f000a3a7c01684990b5e062c021805106d20dbc873804100ba39f473c8e331ca618dc2e385c90b9a3a0474483231c1e1a2c17a8c3080bb0dcc1b0805d15de021402d805f1dde049c1f084c91b6a36fc6dc81d715ed01761b0852306de14a4176918100ba17242fb84d30c6e0f0c731871d1d51017672f8e3f1d4a015e02b8e1b0bae1c74761405783ae468c42f8ec30b9e3aea020c31921ce0094017802d0b5e062c021837306c20da429490ff007e151c3eb808500b6017c777828f07c217dc70d8e3f1cf2374c6be81fb1d7500be2058060804b16bc016805d004a00fc017804103fa3a7c2d880511cf2366c2e385cd004e38cc74084391c1d0106017802d0b5e009401f849905c2017474f85b1031608ac02887410e7e05e40208e851b36164c0138e3303e61a6406f80871c1e21fc89f87fb1d020a8c8e7812d04ca35cc6e18313213901060bc85af00ce00941838e9f0ba2026c0168499005e05e42d780670bba1164291851b0e8214b41ba86b7004a0b8402e80050b62062c115805100960a9403c91771102072c2f084070b2607e41348e4a805f00b424c802505c201746858d2100ae04f468b402580ba3a7c2d7802d0e8214b41ba852306d2146c1b78179004a342c683805700ce1adc2e88d1719fe0c8c69282f50081009602e8e9f004a17342ec802e804b0174016818b04563a7c01281fd1cf238cc7298e0f0b8e07bc0258e6f1d01009602e80051d3e16c4028802d0bba11f408180a5020e35047198e531c1e00941fe871b04da3a242e78e80820f177474f85b1005a062c11585af00a21d0429683750a46146c0bc86b70ba2026c0d081071c5e399c21c8e0a820f3a3c025871b1c9e09a476c4103805a062c1158e9f1cfa390c7318e1f0ba2041c02582691d89023604d8afc80bb040c3a0873f0b5e023489f8e9f0bae173439e86a90326017475d8ec30d16135202ec02d0e761cf404d81f300b9064e354873d1c7e391c727809b09a9040e3a0873f0b5e023489f8e9f0bae173468b8d1d1a4a026c22086a90e7a1342046ce9f0206023468181a90d16345c2e38d1c811b040c33c80051d3e014401681930d321a2c0d78ebb1d8a388c0468204835f3a7c2d88051005a1cf42e38eb71c3602946a5802522da0ff20c9c04d020619e40028e9f005a1264028873d1c86381c0528d39004a064c71f809b08b201e43c986751caa19ca0c9c5c70d0e391a081c0051d3e01440168103037606bc7218e3f1c0e02942e38d391c8e064c22087b5201e0b944178d95104a04ec2338e3b08520b1a0d7c0511d3e040c0dd8005005a06bc2e385cf1d6e386c76180a503b206842e141af809a3a7c2d88051055a386c71181af088207bc1ee8e0b105e0b944128d91038e04ec2148e17058f104c87342ad800a3a7c016805103b2217c7628ebb040b02942e482051db200942e141bb86e60da46818cff1a2e171c1488d1d088209b45d485e31781040e02881030376340c67f8d1d03b6217a0ddc5dd07a63a7c2ed8005005a1264028873d009a11640d782ad00f2009410280a50376390a156c7931cca0b1a102cd3910be354a0d7c005005a387c71180a5032634d2081c5dd000a3a7c01684990b9e06bc22c81031c3e) (ReplayFast.packedGroup 6 0x16260bd8179053206940c18fde87bb05941d383a5124a245c49b81d70baa0a6414d88ff1326175c1d7820f8b12162c10780d507b9175e1d383a5124a245c14d8993126e0e8c4a3832d0222007c00c8121075e00747a445d5874e0e8c4a3832d0222007c00c8121075e3eea2c8c1650746151c00f83a3003204842c583a70b0a1c043738111066a0ebc7e645478ede24f200ec01f002603f42bf817b0b1605e400e826b1f0e41242a386d91c6202cc7f082351e71075e0eb81650d7a0e9c1ac85910e9e15243b789370d8e25f22c8c6bd125a1b1c688897483af05941d381d7132e1dbc2c841d7874e1b0c0eb45c58cee1a9a0b2c1650e7a17142e9c7750ece26322e2c1650e761cf40f7c9970ede26220ebc767126d0596009817d003205fc00e8165071a0ddc00180090c121d44059416583de075c0be801902fe0ec40b241ef83de24543ba890c83df075c0f7817d003205fc0b2c16506ed07be1c481d703de035c2bf858b02f21b6423185c50ba608dc3918f2a8ba718240bc872312b517160bc823f04761c8c7f6446388c608fc11d8ffa88c73cd411b8f3c83af118c1d88de70b5a0e240eb45b9834a3eb2231c1ef0afe05ec0be858b02fe05e41bb83b308c616b41a183450db216e43a285911266250c47585570e4239cc07888ce8b73007c00980fd02f239246d58e01046e151a0f7c00303de42aa2dacf891f1e076c7cb45af9fce076c8144597a00e414c11a8f3e83df05ec009801902f2165c0e683b103a207bc20b808483df0e242cb81d78b6a0ec41c4817b02f2075c19c827f1dfe074c81d41d782f605e42d7827f03ae07bc77445af803e004c07e817b0306073c0f285471dbd165e2cb85ad071201c42d785b50b722624041853b12a203c416284f506760aea2dcc5b50eea15142c888a91ac116d64998775125916be46787751191165e0bd81790b2e16b647e877511f1165e1d8820c8b2705f40bf838b0f9e380c1bb4591925a1b0c4c4458396b6210a2a3c90301e222ea295c5570ac2157c65e45298556351a290c6210a52435c28a852121820d74303452986b20d9486085190c0d148e1ed90f48a371bdc1b744ff88aa3cda26dc0030c12196226bc29502560a3a26ac9c510851346271889e88fb11f43db44cb844e38a2264c59f1019131621e876089671bdc378858c895720a4626448d8c9a0ab218cc21f21920a3c854831904b1121e51d816a88fb424c80044679c4a4002081c53f01f2040a12ac113104d093e127825506ed0bde2e486b90b190bce17b82f320850bd67e482f51f55116623591e2887b173c88390c0887311bc2a884ba87d7155c1f58568881f1c143f086fe8817081c6ef41278712049a029c3f522e6014a1fec3fd1ee6110c83d43fd888211147b443e1965e2cf40608a5087bb379c3e143cf800a0f3c68381e319f50f3e00281e503de37b21e1c005078637a469c823f1c85012e02587d2879b235446c829911ad0f0e00283cd078637f21e6c237046a353a1e1c23b1a610dd6079815a86df0e9c3b24161870a02840b0436986d60d74174424583060912158c0ab05610c662d4812a802300448b0430f905213f2163c3a3058d07ee1d381fa860f0e942fc42e58c6a1a9a16ec38111290b1e19f903283d307a47fb900703de3bca0f4c1e91e16079482941e983d2078c7834269874203720e8c8a503a2078c0f381cf2089074613481d111e90ab61d3875e840b0dcc10242a58c921a9a151c0011c0a387213fcfe11fda07647764269a0760754828405f8712017a02bc4f100ad094e8718760840b001412d41fd870208ec0af41578702055a0fdc38d076506ee29d81ba83f30df473d41df912a03cc15d4067875a019a0e5d09310ce13dc2b441c78f1621b42b441c386ba23c20ddc569107e120a0d7d0cb0ad106ae1ce8e348353045473d41a18662060c1558bae83270cfc726414b883a0304129413da002107406084531da1049e30983b2820f0e4c31a874c820731c47a8848c81c301dc0a440df8432028e060852a81371154827408d8a92021e31a90ac80cf19a414a40618c6a0db202fc33f1e890176155832f0dd22d8a02cc0b502d1015e0798e4480ab079c0e7904c80a30e9489340418716436a01fc3451c9900c610f838b04b500be18791a8805b17fc3008294804b0134014814a800b00940028e8d1d3e00b424c80311cae0b8474e87250e1e00ba018c71d0e6200be75085c91d2100960128005005e3a42012c025005a12641b0836f0826469c02c402f804a001472b805500610096002802d09320b8474e802f1d3e00942eb912a805f3a7c01285cd000a3a42012c0051d3e00b40c580251d22171c20990e71cee17da012c025000a00b4750849905c21c3474e4025805a12641708e9f0b9e17242ea800500a238dc7388e9d1c263a4474c859310f10016016818b008601441b983610e761cf4012802f000a1054873808500b63bbc1f0809b18fa1d9c63d4005805e3a7c02080570bae01740168051007e015c74f85cf005e17740c5805f000a0eec423808c80bf00b439e8b130e761d9c58840059d3e015c2e785d5005e1774002805f0d520f3a02fce7d08823b1202ec05f1c0e077c7174057805e0104745802f0146010601f80250b5e00b428d852921fe09fa01fc02f0bba0094016818b1d3e16bc3a0873f0a46)) (q (ReplayFast.packedGroup 6 0xcbe1978563074e1d82197c6fb127e1bdc163898b0d6e0edc32f89770a7e42541c384b3065e24bc1c8886105d610f4487874d0a960e04304895d014210cc2e0883a865f1adc29f837d05561b1c19780f90f1e12421c3c6b712ee14fc49f8387125e10be155832f1a450e1e330866b123e25a44c386050bfe1d6c163898b0e7a1adc1db8391087a1d343a8851d12ba0ddc22a82d9121e0e040508615085e0e1c83346858cc2148232fc2c70d0a262a163c6b70a8a1cd40a683b9076e1c9c4c084ed0e0224fc4b48559103a1a6432f87b702121b8416382c5125d1c0639a86b70a8a1c9c4c084ed029a1ba4380865e8d331adc2a28735029a1cb438a86988e5b1adc2a28735029a0ee41da83b710ad124635b83b901f21242393c5630d6e151439a814d07720edc3b98987222a25a448f88e52002157c8e246b78d6e232a35ac14f07720edc39b86b489874364227411b82360f0488184c28e47139c4c246b789ee1ada38ec4e709de25ca28dc6650a351c6e2a98453038d1c664b683b5076e1c1e2a984488d6f232c46085530e0e23141dc83b5076e1c6c46985630ec61c641d3864d0ec21dd43bc86f70de2234446684cf071a0f34384874d117e230c35e845309121adc224471b8ede232a38cc8cb0a6614e41ee88d0838f0ed41db81c708911c1e383811311711c1e465870711711c262a483dc8e0f0ed41dc8551097621643e6814f02d60d4c34c85370a7222fc4688e310ef22332382c77913291c062ac89688dff08d416646ef929e252471889528ddb239422988e08dd7069403446d781ee1b5a32fc3b9076a197a36ec65d0eb1112e1ce844a8db310840bd41f7908615140fb469987720ed434c46d78d8e123a344c16b220612ea32fc6890cbd1b4e02e89fa8d6f20f442446b58ac22072225c0c108951abe31988e88d4b1b1c08146998d12215425d4693906e10ca225c3b5076e157c225816c8927053c1dc83b70ab613b440d885509251a3e1dc83b5023612ec42c87cd078116be079848a89270ee41da81130975123e24785070925015602a85ae812b087c1ad82b504b60254854468b858a1e0c2944689876e0ee440d46878b3e172435983170c02220c36e8d190d0b1524262465987520d0c87b45f38c6e42da205c40b0ec10f361d3838d0a960f3218cc3ad0bf1004e00983188ba7004c32c43cd80260f321eec01307b9131600984c48a8f004c2a344cb8026132a291c0130a4512ce00984b2887b004c21e42b180260ac22d6c0131bed16360098d9e8b0b004c6a643e380260f8a1edc01307b515fe00990368623004c18844cf8026450a1a6c01322cd0bae009834c85d3004c80c417f802644220bec013220105ee009858c8043004c0104179899e1d3a009c01302fe1cec0be81cd0b0a15fc0bd817905d60ebc2f981d0802705fc174801285fb197406f41ef81a60a3a0bfc013071605f43e7860900660bf40f74131826204ec772417d8b5a004c1c587cf0c12000c17e868502f605f40bf817903de035c17d83af041907be2e981ee8b5b16b439d801305d60ba41d388fb11fe1dc447c468582fa05e48f8801286db0d0c191419183220db2341cfdd21761d7233fc1950c8519f62a0841d0a2519ee2a4859f0b3a1d2a337c2e116a919660a9901915950c661d4821f051e06f439d8393063240640a98cee86330e4c39d83a9043e2b2c841831889c30ea41b582b709ad10e62708438849f00141274165873205921bac53f06e905862a181608c270a6c4a642f782fe0bda26dc09909b5180e34f8d8e8c03167c8ac437386ca0dca2fdc0051f4508161b082048bc300146f245db800a33ea2ecc0051bd10b061bd82c08baf0ea46c945d5869e33d2184c3970611164e0bf86b48b230eb4567458b873235c22bac3350ae9162600287d485b7001416d457387321d1a1b9c3730ae5132e2b190fd099612ca2a3c56309661d82268c7790ede2caa262c56307bb0e341d383cd898a1d8a174c39305d10e56058868885fb05f40bf873d074e0dda17dc73b1ab10bce179805085eb0eb41bb42f381a60962175c59300250ba631a87ce80c30e4c03040538886014a119c5572219083e27b8ae282cb04442684145822239ea090c1110039007e3dd884d120d00762798e7a803303541084013841e00740b283a507460e9c1ca83590b0a006400f858b0e02004c48b88ef124a0514090817b05e60d141ee88fe828b23bc0a7821902f605fc0bc829911fe0d146f3808305d201c4175895501d2044419a84f91f5a3e7c7e68dbd028a0bec11987af1001004e2c58165074e0e8c2c28701041e00741d2839502f6006400f8013068a048417a83cd0ac20bf447986e702223ee4135826d21150bf60bd81790dce04447d481cf1f710bd617a86e705f90f760d281111f550bf60bd90431f92069408888d885eb235437381111f910bce1ee82f305ea3eea179c2fd05e640ea1eed05705e63f22175c019003e0482009c0130ede1d9c4c44013803a05e40b2835902fe0ba417586d30026007c07f420f82ca0e8c1d38547128d075e8059055046e41ba00ec165075e05941ee83a511b2235c0eb88db074623742c488d5003e00641d388ef0242164414d88e7065a16142c5820f0e0200743738f648b230e8c46e832d074e05ec1d7903b0b0a3eec82a82fd1a32415a1eec59107b9) (ReplayFast.packedGroup 6 0x309a3c7c7790eea2ca215bc3970d1502560de809522fa0dda04ac2b7037e0252264c2db04b103fe26480ff110d1e1e29d80568e630dac07391468c8346b43204369831a0da485246418e6219c22d1c25f0b521902278c2130b4608320eac4f11441015602a8ff3207e075482c4785a17e134a016c3a5043e0e2c85b85a9005a19020a9c15321bd1e0e0818c0a8b53097c2d482588f0315dc315477da21a2e723b2c2ab01e22b7227ac4f507d51d762b191148c53158c314863b0a6a12cc87e475b8ede32ba3abc76f19a51d2e0798c908e8f152c2d645f187c6132a2d1c5a30be112060a984808e63088c12f42f58e7a087c17a406380c64332396c5350189047608f811d00411aee0c687be8c7b155c54a462b8c7a18ac0bd447f88fe1aea391c63521510ad615a82fa86030ccc180471d834a0bfa38dcfdd21760dba38cc7750ef22b02383c76f0eea2b12382c77914511bbe3b78c1e8ddb00bc2bb831105211ae63bc8c548d6f1de45bb46b58ef22ad2357c7790ede337a34cc4f714791a3e18886a68d1303c4603465f8dc201a2312c63b0c5205ea303c31b0d722b322e0c76f19c1124e2498b648613155c18445878a42149a184c553154109ee0d2827b0612193437082ac8aef1cfc841409f813e15da005c09f001514fe04f87868a4f027c40f4521813e1e12183c09f0f0108060d980c901aa084a032c609000616741c58041043e4524183862504021734032817b0e7e00ba28cc399022203cc71c45138d7a1fd227fc545058912e61dd85010a4d103e23b840e89272c2c0c18c0689131de466e43b98a7628aa1dbd1c909050ed62af8cb0865f04441f543058dc215ca04ac57f01290b1e2af81c683ef1fc414041c78ca2030480090d909fd046e19b81831ba1040e6b6910c813f07dc3b7811b0c9a027c35b853b020612e47188963058e42b42a484890e3625c2081c1c7074e07dc3bc811b0c9a027c1c681030d6e14ec47486af0cca198446f842d0a8e2384376871d0e0d071e1d381f70ef2046c3268103038e151c330866b12da0cbc49041c783ee155c3bc811b0c9a027c35b853b060a260c71886650cc22564216896708a61c740e3430583ee1adc29d849303ee139c1a9811303ee155c1dc83b50d11046e08181f7060a0edc25c83a7055a151c29186e10ef223a44c1811b12810ede1db82ad060a027c1c6876309df14540be844b8b921aa21dbc1f7013e38c43b789630d4e0b1e35b81f70a760edc3048635058d0c1604f81f7089612e43b182ad0a2a158c56890ad0b0a1824313877903ee1adc4af896d060a244a25cc4b90e0a07da25cc76f03ed112e2c08587013e38c426785211c7a42b435e85190a92181c111844b09ee07da244c1f70ede13bc4bf444b83ee1dbc35b81f70a760ee44b1897f123212247a88238813f07dc396851308961a644bd84ef013e19843b182ad0ac62b4432f81931269112e0fb87750a261cb404f86610ec6158c35a867903ee1c8c225845308ae17041dd86ee813f07dc3ba872d0d6a144c04f864d0cd2248c476832f83ee154c1da83b7065d027e0818513074e151c4c281f7013e159c35a85530a4623b43478944813f040c28983a70a8e07dc35a85530d6e14ec0a683b9076e12e40e385690c9a219c156881d0dc21cd404f89848a2707dc34c876f133112e60fb8103074e151c3ba8722820707dc27b8102885b0e342c64103820610b4289844b83ee1ad42a986b70a760ee41da876f0eea2664476844b0ad2248c433807b222a214c370856309722612289c42d020615ec2bc86b703ee14ec1c6862d0a26163485686bd05d614543b7853f12fe1d8c4b2864d0e0f154c0e3453f83ee1dbc35b853b07720ed41db8489109220f432f89390ec624a43268706885b1cb408186b703ee14ec1db876f0ef2265429f87311a1238f428a86090ec610b43268835107a1c62398c57b0e5a15e41c6858d03ee1de44bc82eb0cbe24c2396c1f70eea1de44c841038e5a040c0fb877912d91cb608186b50e4f18b428987018b3e1aaa35ac96f0d331dd40fb410383ee116c22984570a7e040c2e0862f0eea1bbc349c5e90d5517060fb877512c1040e2bd85790d6e0ee41c68e310a26163435e82eb12ae040c493453f83ee257c3ba8991071a152c31c90c08a2718b471e44c38a9205fc3a5409f8d6e07dc29d83b9076a027c25c411b83ee15441dc83b502350cbe80080c109850b1e48c80a104721a4c3de41f7858e263c39b86b7029a0ee41db89690aba07dc4ae8543065e144c3db87cd11ca400439782c5123e24fc497848b867e2a3a0fbc2c7131e25a42ae87370d6e05341dc83b703ee03a4078892f0712122c4c58545065e144c3db87cd11ca030c3d1876920021cbc04c80b5130e247c49f85f302aa0cfc1578af901b107de163898f12d2157439b81f71316122e718848b130d07de35b814d07720edc0fb448b858e1db44c7432f858e263c35a88e4858f0b1c4bb832f1302139435b82c712ee14fc19789810772197c49780f30916212442985c100be24fa32fc6b707721a922e0c6e907720ed42768115097d124635e8d08886b15243a7874b06b618e431383db0a4611ec1f142c7858e262c19789810d6e0ee41da89690ab220a4472892f022613b4078833b097610d40a1443380f619a437c86f3099e1a9a1c3c47f0add))) (q (q (ReplayFast.packedGroup 6 0x143c1f68c4509022da2287c4c70ac61c2417d850f04721edc8498595a21a3112287cb4116e210bc5a443e58ac61d8c326813d073a131c3bc83e487db158c1d387610dee1bc4262851d105a189411183ec87cb13dc40f83ea85f7158c1d387610dee1bc4262851d0ec6131c384838d0c4a165471e42e78aae0b9c2308c2918c603c473942e78aae0fac0dd811117d905de037876f0fba01bc06d876f02ee092e3bc8a3682ef0e742ab81771052017c27b819502220fac23082d919a506563bc8c6282ef155c0b982c50f6e424c0bb84f7037505de230867282e71de4614406f81b601bc08cc5630ec61c9c2e6406f81b61dbc037801f14ba26c411c80a10f7a1eec3f38837100e213408c8a7b10522ac4079817300ae143c286843105ce1824440417388a62aa208cc381071a03c40b98ab10a9243043a786090d7a44cc3a6811882e71b1c21787f502332a343628a4e803f0234083863513622ac435e801f1552154c22987870132065200fc9b1156229ec00f82c480df1dbc03784f70aae21548498867016f15a42298a1c80df0e742ab80db0ede01bc05b882900be13dc08c910d02220cd43e284870f7203cc11c8b728233155c5a68c510b8a015a05bc557016e04645a2848117d904662ab82c50f6e424c80080bda21a312205bc38d0d8a02dc5a28aed04320e0414c83710c12092a05bc38d07460ecc194839d0aae1cec25680f1058a0df43db87bb21261ebc403816d02d602d405b80bd021613dc0a4807101b2092c304808f00061ed41bb84cf055216c46918baf05a205cc01486bf0a7e027c0bb8739083e087408c424ba15a38f42a4824a80df0e742ab80db0ede0234083863509ee092c037811107d6114c3ad82d9866a1e5a037c86100be02342ab838d18a203cc037836510ed01be31a810705b21b2c430805f010e14741c6873b07660bec2328329068a19c41718487038a097408480ad01ae034c859914707ca01ba447cc170f2f03cc24345c588a63122125c24b093e1712341c7750ef2328206dc0db0ede1f542b183a70ec6131c3b0864d0dc21dd427b8a11190e30ec54e900101820e5c0888117066a1a2c3e38c010f5e204c1c4814700d20ecc0ec834516090dc611c80a11215036e06d83710e3115363ba877917050dc606d88010ac60e9c3b086e1098e03fc1c485570eea1de4630910d02220cd43e383b310260d1403481a5165103fe2ab87750ef21e5c63040db81fe036c3ba84f7135e2a9c11c814b8aa6114c72040db81fe1c1c2b187630b9a052c1c488f1068a1a0c3e980db0eea296a06dc73d0c62065c22f825b0122035c1b886ab0b3e17a444384f7108a036c28143bf8eea2a2a0a5c14b10ea15341df87750aa62daa2a6c77513a10efe3ba84f716862dac22981ba8297131c383413d8aae04f207fc76f01fe22a41df83890aae13d42b183a70ec61d84478815b0c9a1b8419483450f8a1f243e387b90f16204c11c88c3022201a40d2814b136d13d62ab88bf113612065a7910c877f22a444785570ac60e9c3b187610c9a1b840ad87c50f921ee43c582391186040c0a589ea82b7155c46440ff8ede22a445d83bf02b6153427a873d0ac60e9c3b185cd0ec218c40cb845f015a0244355848101fd13d62ab889b117e13dc88681110f8e1ebc3ba83351bf633521dfc3890aae22e45c3910d0222158c1d3876111e21f1c3708329068a204c03481a50eea2b520adc39d0aae056c44d85630ec6173432683bf1186443408887c909ea1e2c0a58a0091871dd44fe415b8aae230c2b187630b9a18c40cb86d508be221c04c80e902b61edc84988c9a0024434462c775188d230e1ce88bf02221dd427b83eb1183114c66148bf8eea319245dc8a9111e155c2b183a70ec221d437088b902061dd45a148b98eea2d2a43ac56310ea1d8a454c4c700be223e44d888f113d22960dd845310d9227e3ba8c2a91371dd451c488f858a1edc849900110d913d622e84f48fef0cc4375469583063dea0cac25d0d2a06543fb48838a7614cc6f784c51425220635e8e3c90ff2a6c22d8a948aab154c2aa8aa890f72e4c24189e290eb21d42e6487994e2120c4d3445f8c62117a43ac38b0c6223c41a385eb0d5521b63ba8cc280df036403782e890bf275c11c8b3090b7295411c89a690b327ec11c8b4890af27fc11c8b4c90ab287480089b09093178c354484794ba08e44d8476593b608e459a467395864004660459582c619cc2ca818d093d19f639a867c8e9b0df43b246d789e61b5a391c3930e4515be3428391107e0bac28b874d0c5a133c259856e84f303c471c427784f2111413b483f87220bac3a7483b873220c627b832e905b218425940578a6e015a413c2230a8d015e050805690430e44368874c812b087c04a46838ac6131c34146718b120b843a645958b2a19c240fc1111889173633087ce838b07147ee85cd0d4520363ba8c6090031de43b7877519d11fee31b8d1a8fef0e2c31a810704be09741b2866f076508162bf82048fc31dbc3ba8b2c8fbb1de456147db8bd605ea3ebd10d174d1f563ba8ca487db08141c583ed07651f4e3ba8a4c8ce70e2c339873d074e0ecc0b18347044620823e7c3a70a8d1f0e3b78bde8b2b088c2ca47b5874615da3d3c7750ef22f7214bc7750ef233420b1c67302c60a5a3d2d0c10e9a152412547978206) (ReplayFast.packedGroup 6 0x233c22988dc91cf1dbc44f48cf87d606ec1d08399119e319246ec76f198516be4d685af15590abe22988dc833b0e240928011055e0cfc362819c91cb1af42a48d0880af015c515450f90ce21a484987b90a1d0cbe229832e91b31ee43ba88d88e3b0e5c38e48e18e7a0eb42de821f071e019c7cc80cb0ba60ba430f853c91bf16bc54148dd88c232ca175c107010e1a1417585150cca1d8a303c21f07160e9c39e8669063217f43af860705e9236e4d182c514d9236661384831469143e45d90010a1d235e1c5821f051e175c0de85d28b5f11bc2d748d58d8e35d2469cb8d01e2276a45dca15058a301a441c453196d21fe4d882c514f51c76198871c907713a468f4245853e09123a5cba1221a298a31ec8690f720b1445d8a7a8b8b2e3c0dd89de8a1f26a41628a7282ef114c65a41538dd21baa07ec5530c7901be0a980fc80771dbc037803b0a1e21fc3ba860502ee1de465085b119460e642e2450f8ede01bc01d86730076220c0378177107616c20bbc4c70a1d01be01d876f110601bc3ae8a1309ee2a7c2ab88d30eea30f46528335073204440bb874b090d234e037875d00762a7c2ab84f70eea017c6528c03071a01840bb82c501e21b145b08c910f762c1c36388070fe9224e4d282c514dd211e3bc8cc090630cd41bd82ab01ee34123eec76f0fb91efe3b78a5c8f070d1486d46678cce2b2206dc76f01b51d4e3b78b868e5b0e9421686bb0cce1bf4193829300b3042402c46bb905210b4314c1bf036e0d1a0eac6671091064622988308297032c0668020812b001404a40b7875a158c862866b0a8e1d84378866d0e76087c1c980b70c4a064469940b787260eb410f85bd016e14740018acb0c1202b43df8753018a065c36583e2816f0eb410f86291eba1efc05681970e59015e1628239168500ee037803b016e1c643b787dd0ac6131c3848779135a07545528aad0e4e154c2298056816f14dc3ae870700c21dbc27b884702962aa201dc7750a6e01bc2ab803b016e1dbc12584c70f0e114c27b87790ad2376c4fd40b78aae14dc3ae80ff00c21dbc27b87830d7602da3c1c75d00c2274c1c6805f0d8a27cc4df8d79030628742298000840f114c2b440ff8ede28e201dc5570eea01bc1d28537007603fc1c683b306521dbc44984f70ef2081c3c18829118215a42298b69188a32ac0a2c38102892306433886921261ee48868858840f155c10348b7853e22da449c06f0ede0e941c683b30652155c27b8779040e1e0c1f68829032a334c42bc11107321e5a3c1c06f0ede155c1d2853710ae114c17385630ec23114370878285cf14dc0ca839905cd215e2ab81bb0ad2376c5f44207898e017c61481bb08a6330207fc557074a20042b190c5098e1d8433586e1096603fc103854d04721edc849910d0e471de463042078712087c0cb85a704b502f63bc8c7a8077155c29b875d0ede00ec03084f7040e1aec2b4845316da08e43db909301791aee433886921261ee48868856840f13dc030838d0eba155c29b86bb00be1b143dd87b9100e21a42b4845316da303c58980f10fea1af4363874f0a9232ba01dc75d0aae13dc01d8b8709ea017c4528c2a8077155c29b803b118215a2030c38d21b60e9410f810700c218d43918b59040e1aaa0eacac30ac61c241f681d4884f16f444986090c76000c213847705d2033426b48d1858a08e452847238c6a224a35dc05f119500ee43487b9058a219c849910d043e234463288bb00c21c8c31a81070d7600ec54748d1919a233e02f8c2a919b004c069872291970b1411c8b44919304441cc82789177219c43490930f7244341628bec9063118455247d7843e43ac56585a9000a1bb214dc397034a36ca13ec29b04320e7420e865104f901be03787d70ac60e9c26387610dee20c45cd87790eea2edc5dc856f0e122e2c5d8842f13b1217e3bc89e2906301bc3eb88bb1062131c17d88cb09ee232429b855710be15a2465c8bb00de114c2308bc091931de453348bb906204643eb48318fae01bc29b84c711721dd45d28bc30732114c418485f90ce21a484987b9221a217a45cc77514d11f5e03788b90a6e1f5a45cc76f177522a63bc87c28faf01bc3b784f713ce29ac3eb845317891f5e2ab85690376219c5cb909300be1f5a440c7750ede2f82037c06f0a6e22043aa8882910301bc29b853b10ef1dbc50948558ef22ffa416c7751539207e3ba8a108f6b1dd464347878ef2286239cc77916e11c9e3bc8a588d7f1dd455344818eea286a06dc779170901be06d806f0902131c08c85b10c0a0e5c2e281190ce71de454d46058ef2283a2e2c5570ac61c2427b82d98ef2044416c8c8e8b631de461c448180de1dbc240850f8ef2328a240c76f00de284c3b780db00de13dc54f8557073a05dc3a5848100be30f40888335090d120660182c50f6e424c8008c8882ef0e34414808d0a92300c5b0874f01e20b1435e8e730f7630f440386c50fea2c1a09ec05f187901be037813d02ee0f963bc89ac82ef04f40bb80db00de1de41f28563074e1d8437b84c50a3a1d8c1c6873b02c646b43028e3d06ee0b5c0fd43e58ac6131c38481d5955a29dc2178a88827b05dc2b187630c9a036c263870900de0e7409e83e503aa0cbe2308a1883ab1de40ea832f13f50f960bb85630ec6193409e8557098e01bc06d83e508c2)) (q (ReplayFast.packedGroup 6 0x1dd424441538076007c40081c31c32054c357830908c21dbc5618a37071a0b9a184c537061215a443487b9049608e406d43098a6e1f7408983a107d5054e00f87dd0076007c40081c302a600ec40084610d5e0e4c0e1876f146e0b9e0898309032a0b9c0b2882919a50c261d1805f076605cc19482b78906072e07889c4838713a435741539c321abc3ee8537022615a41f58867073a0e841cc9093059602d40ca80131151022e30d838306e1015e1c588f080931994424401f803e070c02b803b024a0e9c1c488f106520d1404581530d0a20a427e81cb09d2154429b877b00921074229856910ce21a4435909310961ebc15b8309022a37246e68fbf1f62051c40d81d908de2912184c8df13450ade1e0900110762e7c07989d6809313a40248a8114c2290c152c11502eb06947d8404989d2154429b81131f7e3ec40ba845d054a0e6488684870f8e1ebc85c8147004e0764024843916110a965ce89f7187e06b61ce879682a7022c01d81ad071223c41a283a7024a1dec0a986bf11721f4c1df8453034a04547d7415389d214dc089815308a60fac1ce8399040f1dd45d24153822615441a288c5221a1f1c40981530eea2f0a0a9c3290eea054c58841758ad20fac433839d21261df2045c38911e20d141d3803b02ea1a1441484f709fa022c0e5d1150cd201ec28a844b107d022e194877b01162a145508a63148e114c0d2904a81170c2429b81cb08a606bc04541cb942a310442b8ca682eb00ec18487bf02ee05d40d6c607054905de3ba8ab682eb114c29b81cb011740043a540578386007c01d805703f605f410384e90aa20ca429b8347039a0adc20e84530ad2219c434886b10e2424c40788530f721ebc0bb88db0dd215d408a84bd098201a40a3847507ae0f641ea8175004e01e43ca8793060e19d40d68397043602ec294808b013a268215bc3e1134e2a045308a710dd2045415b43e187c227dc02e89ea87c3044c1f08399221a38d424387c501e61ee4602808d09210f865f281ab173905f60fd838d0d0a4454334807b0a2a0d1c0be824d8bca1aa2103c3090a6e081c27b8453142a1a246208aa11ce6301a0bbc4e90aa244348008b890376275a02bc03b00ae05dc12682a58cd201ec568846b0549093627485510a6e171422984810d7e199c07881ab1ce62e7202bc17700ad070e00f803b00be070c1c681fb0d8a0ca4219824d0aa213a40948d7907c2114c249876514c2234c3dd87af1075124e249885b14e2290c52a89a70f7a0df40508183053222ba249c113073a037424387c50f721f9424889c9136e27ac0c1829904320dec121842b04811246078823916790f86274855103f60ca429b856910ce21a484987b90926107428783e111a2267a1f0c4e90a6e15442b488690f72219c849814f02260374165834906a62074237849113aa08e41f04491837627044ee89b303061524134c49104d1143e80088d11342266c2e0899c892721a43dc886721261d946dd887882531a140438635020e04a438083da849b10cc0fd8329071a1b1429b8309040e13dc2298a1511761a245508c0716162ef43db87bd0f760df41ce90930fce1ebc0b68149016a01c406c8099049a2d942498299121109361c686c503f602340438d37020e093427e8129231a2112103c4f70a1d070e29b817700ae070c22984810d7e199c16280f10f761ebc3b541c389d215442e285690cd2219c43490930f7218f416580b500cf019c44281c280af14dc18487bf00ae1ee443484f7040d015e29b877500ad1efe3ba8cb482ef14dc1c5860711e20ca40bb84e90b8a114c24086bf0226199c07881ab09aa2f0a333c7751819171627485510ad2219c43490930f72171431e90010eea27940dd8b948c7b1dd453c82c5135d17162748551090221e40dd80dd073a2e320bbc53709ee1dd40bb850f86121714287856889eb086414c8242859f02d433342698ad20fac434834f059d007e01d801f04d213d43b782690c7a20a402f84fd033a1c0c3df89b1144a05944ff47bf89d214dc3df82390f6e1eec84987af109a21f45588a8d01e615d243ec11307823f6c628870b10f91efe3df8b7302ca2d3231ec2691c3218f42298a1d0c7a114c29b88cb0f761ebc403884d10fe303c1c680f1067623542ba883b15622a342a486c50e9e144c527487f8f7e2d14078876b867620ea31ec38d09d214dc2b488690f7221fc46581130c7a274c4f986c5137e35e42e0c183000113d629b838d0ede2dec5168ab9070208e405087b70f7a1eec84987e7100e08cc62c86c516420cf402f8c1f030603c45d782d306aa1af412486091c7903fe07f876b113509a63a9859f1c321c1c2e0826900be13d2134c76b04d22d3c07f45c189d214dc2e0889b114a227a2e0c76b074203fc71a88e68b3f1dd42e0401f919e00ec44180870a9200ec27e84f70a6e1dbc00f8635010e1524083803b1c3214dc089888f024a3f5c03088dd2126219c2b4842b0d563c942cf80ad07a1223e08980870a920e4c46683a300be0ecc194888f144a279c4f9839d01ee121a447c113111e0d241ce8e7b1799223e0898e35111d220e27b8e190a6e01843b78a2d15722f541ce888307d606ec0888c1f00be3162467c03b119d18f62b483eb0c7a0e644ff48dda21a37e406e48cf8eea03fc38387750b82044c2748e190a6e) (q (ReplayFast.packedGroup 6 0x157c1cc82ab221a1f143dc880505821bfc0ac43e78a860ad41f38c430ac60e64088910b0d150916122858c88bb117454c458d97fa0ad460442458756131c1c686c51af209146498b0106924244646867b0f39091630a823901420ad43de8b0d0fce091228dc9ab13da146c50689f9074e055c50b855f02061b8415687610cd6145485686451a11146e4f68a0d142e0e3422a86c51af217044dc44358a0e12ea1e3c3c7086a189c31c86c907c6148a265c8291995027e04f87328583053407882ab058111be54c846f1769130e28d8a74878f0f1c21a84c30d9e19b429143878996189c31c85f109661b2c1c344cb8a9638341e387470da219b426542c1900a1ee40ae8159059a0b44285823f045e0b022adc66b0cda16321dac55b076916b64f08613142d165656f8613161916166e08be68adf2f3c3098cb08a6f189c31c83da8a6b2a1c2ba8ab28a530ddc14283268a372e443098c088a2318e43a344e585fa32e213ec4e51cf5055e0ab827c887b10f43b0450f98a6166465844efa3b20c9a23ec47d18850f4e1e9844e89c70d8c26bc36b0566135a267c69f052512ae0c18af289270bf450b44918f6e424c67e448d935627e450f8165144d12261a48b6e86e31a14261817f0c5a0dc426742e785ce302223ac51b0add11be3098c82818b0e4c10f825b21520eb439e85bd032e0314336866b0a6a14742d6427d93c2273413e8a1688bb295c15a8aa287cf2d9c65883e71885055e22e8157056a2efa22ecb67058e2cda20fc21f07260eb400980d3019a06142d490a90aee0f8c2c290f487d314440b542a182ca017466588291841087620f864f0c16087415043e79baa08e21b8c3db1e590d2623784e30d4909f622a855f04f90cbe1aa8280861f1f3433e406d80da0f9a184c75d0c0d0b9e23e8238856b150c30a80a104721c5c04d40cf843e0ea415a406d8ba201b414980cd07d1003600680ce84f7030413d42d98fde09a640987f683b713a40d6c1130395012601d8371003e0124302853b01fa15442748673022606b41348855105216c41cc82d8835b00ec00f804901fa04f41b8867309d2181429d81ad00be21520d6c1130612072a07ec7791929012601d813d06e2007c07e81fb0652073c0248a0b134a281c4ec84e902260e7480084870f8a1f940d689f5069205944f48829141106b61c6805f02521b144f489c7136a03dc1bd821903060a645048d010485012601d813d06e2073c0fd8329003e03f41d382e7024a0124414830f068a0bac27b845d065e06b47df41cf8d0a0e3488a866909de01ea0d6c32f0ef63ec40d6847503b2076c0e78ee71faa038c7d244759482059457f41ad94fe2e6c0d68c3288bb2a5c61a88571915012629d813d03f60ca4342803b003e05f422e84e9065e072c5378bf717c60e640b283eb17f2115c216804917dd0b9e29d81fb065203f4342838d00be04a421986c51af2117427484750226072c5fb8b8b16762b941ce8299090e037c173864d0a92148c3508d0888eb07ec1948a5314be29bc4498a4106f603c43dd81830532201c7bd82d311ca040222eca97176632045fd8d4920010f8619b81ca86e30f841c4803b003e04f41b884e90aa237bc341805f11e204941978329068a11743da8775153a2c141cc83c10dd20fac3e387af102642e40a386eb00d213045dc81d9088219a47e2446186aa1b84246828088bb1dd461d4453865a072a1f0c03b003e0f841b841cb83960b121f0c4e91bde207c41681130eea3004134c26905890dc63ba8c9686a7141c3c8434981e201744fa432f822a044c53f42af8af20aba173c0f101e62fe2157c6650a4506461eb83d90b0d019e3348066827b04f40c8424b86ba032209ec01f049621dc17382af10521dbc648816502790b9e3b78a9e855f044c274876f1806120c134c0f106762712125c76f0fa9064601d801f0ede32620b9ce7b1825054e3b78172805b1dbc125401f82a6007c016803b03221de401d82e7055e09a42298557065e0d24414805f0b2a1f143dc88590472059439c434986e20c2619481fa84d3044c2748557029e0e3429b856907d6219c460834906a60c244e78787083a207423786c5144207ec02f89bb0a920ca44f7818304d10c2629b856910d21ee41f08895047220a439c42af80760b9c3bc85570a6e28a45bb84f704721ee443482af0ad10b9e17381918d6a1de40c889ad09d2154429b8569037621a453b884b105216ba173c7790a6e07ec173830908a6044c274855706520e341d3832f06e220a4430833f068a13f43ce81250b2a372c7ea87c70ce21ebc7d28fbf1076079c0798b1686e3114c1b887bb0f5e20ec0788c0a8613044c2748557065215a41f5886710d20d241ce839921261ee416580b508ba27ec1848e7b0955117619f801310f50b9e3bc82e688970edc11942e789ee28a429b82af0aae15a40dd88671836424c02f910d0d7100b600f8153005a00ec17381c287c314dc2b488690f7206ec11c8b4085cf153438c82e707c110e63ba8a3487c3044c27485510a6e15a41f5886907321ee411c88c300be1de446c437188c2114c29b832f058a302a184c9fb058a2fa2016c03b03860e9c39e802d05cf114c2308775197d00b638c811309d2154429b83eb0ad20d241ce839910ce21a43d390930f72010416580b511ae00b433188c28387) (ReplayFast.packedGroup 6 0xd4c2a490ad0e9e188435e817f05a21fd41a78af31b32314c2628c430a5640040b682cf17450d4e4fc82390f7621345f3835318950c9e08a84a485cf304460c8d8703510b364f0842f178d0a8e5198239193d09166678abf18be03dc2798111106233c40a1410f82421cec1c68e3107461b146bc83b305ce10cc0878b3f15a6295c5ae89cd170234542a183a10ac20b1471a87b70f762dd4849884d0f4602d42eb836b044e1cb436b8b6e821f10cc1c683a307660ca46c286c51c620bc439d824512562b9c4f68a7517fa309468a83810472150c39b83a10ac21edc84980dd0f462ccc60c80b5021e042c2eb8c09042e0dac113841d01721dfc396881d0d6230440a884f30a4201d40ef4245871a0e8c1d983290d8a38c439d837b048a34540c182cd0a9242b43a785a50c421af436486ed085a1aec188836b0526035415181d50d522234193810906e203c4169880b0f1a1ecc11c814309f2319a1b8ca0d142e114450142cd848a060c1bd838d07460ecc1948e311a4e0dc419f87bd0f761f9c40382cd05a60d5435e8e3d0c12092405080f919190dc6693837b0652287c36382d3101620e436b424588660e341d183b306521b147188a491372091459380f10f6e1eec1d085611b32424c426816d163602d41a98b150a9242b43a785a50c42138439643538d8e241a173c121071a38c43628d7905ce2cfc59b8a5716ba27342a1849105890b9e7188353172227b453a82e717f90d4e1c683a307660ca4718837b0996060c1b8854906a642b43a786090d7a124c07882d31012202c3f3878d047213d45da449393c228cc4d5829909250dc608083710532278407c8bc689970e343628e3115be292412287b72126400458643719a4e1a521a9c685055e0dc2150c70b0f8a1ee4402913902b108f6078814306a6072a090c23d02420a846728b7d0996017c11e44cb98b628bc55d872f0f8a1ee416e84ca847b08f40908c5b18420a842b78ce4847b04841d1855b1646308419d8b7d054233941c6873b145e2aec07880f9074215846cc8ccb19ae15242728bd7076634543a790ad0d7a169436487f51006424c0b5816d021202d42eb84e1047a0dca272c29909c9156e0908c21054233942ad857598b615be2c58aba8ab70e3436242a182420a845918b7d145e0e042ad882919960cf455d801d0222044c48d455b82420a845918b7d145e0e046108d7f067207ec1a38abb098e03c466b81131b3213b41a7814319e20b32150c121145e0e3436281fb18b60d1455d82a11842335c2178d0d098914d657382ab15e5146e196835089872efc0d28b0c897b27e45798c4b07020cf400e44bb97b6317c0d28b26894b03c427685750dd21564229835386a61eaa07cc6c701f231c40abd0b50fe904860908157123908f637e823c82af055c090894a82af1db4252812102ae317c088833514660e0400e8829199d12960ab81210eda317c6128a3301e214ac237d10d020639cc3e2870f097911765d1858b17210d4619d8be682af017c0ab433f85ba08e4646415782421db40ab4245960208e44dc4157871a28cc61280f102ae327c2a587510e9e1b1431c9085164e36c414f8183212204042528ff323c608fe38a8ffc82af0ad465e4121847e048452b83a7139a20a45b780f302ae2d1c1cc811102ca2dd42b187610dc20cd46ce41579052295c1c8833f098e1b1427e8b75033a2b4c2768113067a3f2a090c23f048a20a409089ab15560b7407987bb0f5e14d42b183cd08b9048611f8829074e09141a88563212a0f343b0864d0de2055c1f181fb10420ca41a2860908de0e0425d82b518860484654446f941a27e450b89b908aa157c14f85df0d3a2b6c886415782ae11ba25dcc37191a1226088833500390d4612281250ae208fc414848d09fa07ec194834506a2111e276869886a30e0473d8fbf053e2c52122c23f067e07ea11fc2450a9608fc52b8b3f079a34244e6854f16ce1af41a88b470a3644321a8c9cd01e20df42a58d090d7a13145ba838d0d8a2b4c19b8351166e0f1c2444351a0020a7448087c506aa357211fc2450a960d4411f8a7517ce0e342628d090222130c0928c190b0a1af43e38789066a13b40b286e918221ccc2ad86970d023f1211fc54b098a342435e823f13562a1c078874d19e214d211fc54b1a121af41e6854f098a111c287823f0975143e2878c530a371f1425ec8050e9912ee621805d1961111e4fc8a270dd2040a1a8c2450a960d4453a89ed071a13141c086c50986306457383c7022630446c3833d1cf50d46122854b06f6146c1c690ad1a121b1430486bd1af20d4452480f1053e0cdc0c182d31012202c3f3878d04860b7410c8aab078e29921a8c54b1a121af48568609071a1b1426280f106a20f1c0808db1163608fc586435181e20dec2b78595053e0cdc0c182d31006202484987e701ba0d44121423f8abe0cec078837b022613b46cc81cb02860d3c28387ab0f5a1ec484988530f72201444882cb097a12ec0ac82cd05a2110c2238235047e1c3434e451b848a152c4d5838d098a42b436285ad0c4e18e44dc8d79078e148c44c829f030613f46164245848a2d7452b8b3f139a43742a181fb058a0ca43db9093221a2d1c2638b7507cf044c160c4ed0395091628d858d048a0e9c22e83e705820cb461b42c181e20e041f38c83186e))))) (q (q (q (ReplayFast.packedGroup 6 0x2de4538242813f42041e286d8801f3c546f183f91e190036007800c802b020403e80208027005403f8012811b375c0988f77026a3b82037c0ad07dd004e009801507261cec037821f151e0e94213406f802a004c046806f013e004c03780b7002a023441480bf010e145c28a80c7017626ac5328abf14922aac55189050dce157432e8759116222cc3dc8813112a0d2c18040bb8a5644343e588b50f8e204c0888d6901761b9c03483030eb216cc261834b0cba00745e340c793f22e8c61b8a871896317c62189050a5603cc27981f90cba0e7c0609001083a121c37087c902121e2c1e984dc817f213c42e888b022235a405d872f0eda1b9c3e3826917ad02ee5198ccf097603cc279801d02860d2c43187aa816f0054046882910c20e4c0fd83a707da0bac030877b0f3a19c427e80b7088e01545248b1502ca2c6a05bc4fd15e6111c02a408d872606341a283b31c1221cc1b286cb214a0234312409f867a2192046c0d71056405203ac365104d01be02f801280c31474292843d0bf9004e00a807500c20e4c009806f17ce308453a83350eda309405b8c190dd205945b18c1105521c2429282f480df02340098075002a018404f810d0a3601d41d28015043e327c62f8cbd064e150c155806f19b5027e4fc824514650236009851b00ea005405b8571011a027c5438aa3064e2aca04fc3b501e2027c02e81031ce61c3c287409f986e031c629408d93f226ac02e8a26802701d400a8013019a032c2e980cf0042087c1c982e904b2063c24c4075802a01d404f808d017e02ec5c88be7184a27b46088a75120a0cd427980f30222158424340bb802a023405f851b020e042c05d8905002a02340838737010e14cc31a8393021e0aac0ae410f8a662a1c23e82c48177005404680bb020f046451940bf810e14541c986350f4a041c43a83a704a5027e04f86ad00ea02fc086c76d0ae9042e22e8a64817f01d428d809f17b628cc64f8c5f120a150c1558a3306fa2afc16281110f6e424c1f48270817709144fc409f80ea00540fd82fb065215c40be809f01e2071c2a1810b039613b45594075802a0e4c03a80bb0c6a023408387a5093e19dc17240bb80ea1ab403a80bb19361db464f40bb80ea213c0be8543058a1edc84980bb0eda163c5eb40bb80ea0482037c2c50f76201c078837d002a0e4c39d8baf1a460b440c08ccf0d7a096412d8549015a01bc2984075802a0e4c0fd84c70d8a04a4194817d00ea027e5fe8b91021e308203ac0f1038e150c08582c5157629944718aa314922acc3db87bb083a115432885df09da156441e821d0f5e1e2422684490396052405f80bb07ae054408680750a7e027a0e3cbb51532365c649410b8a860f9c085417d941a28bc4f089ab058e285a0aec0f106fa05345d7815d03021edc5af825a821f043c53a4151895e12dc0a1412197b6339465e82c7193d043e1638c08821732c41da8bcf19ae071c64940c78a860b0205cc0c1065d0056090810f072218cc0878121002a20a45b78a5700be2d1c4e680f302220e642798165066a121c5ba856108ea2e02027c52b221900560e7810f00be20a41518381002a32346258aab0a8602846f5872e802b048408784f305460e04414805f039e0e4419f87b70f7a424c45687e7002a0cd41cd86e70e5e077c54c80a1009e0e9486d834514922a8c6db855d03aa1d6432686a70952182410b824703ca0922027c1cf073622b4532824d15450056151810f10520cfc3db88ad21261f04279838100be073c39b8d8507220af449d8a87186e0e843d18b33016a013c08580c70dc605f45d183a521b60ca41a281df15e6310c0388075017214840a880d90efe005410b8a3e82fb424c1a840c7821e017c54383a10ac224ec1c087371b0a0e443ac82cd1746436c19483451886077c579817d018e195c32980b900ea18642388586859b0e7c62142a3821e20a40e78d85072226ac5068a1f09e6017c4fc86e702220cd41d085610e6e2ccc24387c70f9a1ebc4098789028e01a415190db068a285c4dc80c703c2121439942a393c20e7c50b41f98eaa2064092857109fa1c0c7ed84ed06a5073e087812100be20a40e78475157e333c62f82e71465073e087805f105204942b884fd039e333c62f870309e62d4c7ed41cf8242043c02f8571105207ec0e78329068a07e4246833f097a0e5c1c087b7003a424c66280dd155509362ae86dc83f329945ed8ba308ea20a45e78165178d05f620e85610142150c11c87b70f7a424c45688370f461d6422284308233317c2178cce821f048408c8a57021e2d1c59f81f902fa162c5c041f98232043c5a38a5702222cfc1968b6f09e607e44e6417fa3922cca08cc2cf024238c41c6810f023215243a786bd02fa05fc4f68a7517fa2d44612417f82fe09143a688031016424c3c6872f04722a620bfca33054642d43a6417d8a9242b4310838d0e9e05fc0fd8665049a0d1a08cce31023205f416689ed14ea3044173c38109110b36122833f0f6e1eec84988070e5e1d343638aaa848b162c4d5417d984a0cb412241198202361471881fb02fa0ca408c848d15b204941c0833f05ce1e3415582cd1a4e08641cb8d8b06ad0d4e34c84fd103215c47ed42cf8242043c1674351a002310a167cbe706f638c461b8a87071a0d444fc80f104721edc3dd9093100e) (ReplayFast.packedGroup 6 0x1ec2358177096217242fa83bb0eea2abc52d89af15160e040d4402b809213dc15e808f0056015438c8389074a094c1d9805f0f1e0ca4173811104661f1c3d7814700ee1dd405e4055872200ac414875104ee0af404783910ea2152c01588290a061d3c129848b0bee0e941d982e10e76182400182d706ee0b8c02a819d011a0ba4141806d108a01f434d82a315f901f66f18a7d1fa101562fb83910ea2152c3a786cb1052140c16682bd011e0e1c3ee802d0aae14ec17284d10ad201548c3828302560ff43b7884680570eec15e808f00fa0e443a8854b0e9e189c41f802b0d9609b40db808304e2084a03ec2bd011e1c6414b8389074a122c126402b844a020415e808f015601f432180d70316005406a80710722152c3a783a50766122c19482e3032a13f40ce802b01ce1f7435780db0226058c11a8f24832b0af4047838721661f7408481470f56424c1198b330329089615e808f07120e9424582250e320a5c126c24d07320b9e3bc880c844b0af404783a507120ecc39d87510a961d3c30482d705c60b840018377044a13f40ce80e7087e036404682831be21342112c2bd011e0e941c4873b0ea2182400183b30a961d3c16b837705c20b8c194848b070e1f7406d802d0aae14ec1c082e50ad21344173869b05d2034c11290b3021239ec3ab42e988760362173c3810a76155c10b82e70132036411280b5050642cc0848e7b02d21f143e387e50f5e090c0a3875b03a6116c6268cd30dce2114266904285cf0e044858e2085cb219c849823303831dbc0ca40e7874a0e241d9854b0e9e0f7416686cb05ae0b8c28f83e301ce070415882258156005406c80cd077a00820c2c0cd030902ae11280cb084602ac04b42d1819a135a0e0c0cd03810b3e1c08e7a859b15e42bd8510838321bc14981c106e50b1e1fb9076854b145c80842a388ae2c3a13bc03710a107560ea834d0d261a3a138c2e1042109b62f385ed02f5094e1c487828253087c1c7861e81fb0c3c083408f80be03f40908271022613a42568125011e0124094870303f2094c25683bb0a0237fa129c16504d104a602484ad024a09c408984e907120e9c094803f0ef6094c151815b1b963ec47df826d04d63f647a586650126034c23b809e84a70e9c3bd84ad024a0e7406e87c70f5e044c27484fd1f62058c4788329028e07641294129895a0494138839d01ba1f1c3d7811309d20e2409483a700920e240ad83b31f7e0ca41a281470f1e1dec0ec8fb082b70eec2804129874e0e74274824d052d023e07e812104e220a40e3808f027a03f427481290241023e256882909fa049413880490e760e242a5875100fe342431383a709d2044c6e5839d01ba1f1c3d7838911e20ca416b814706ee01c4047815a84e3017c02484ad024a0b1c3838719074e00fc3bd82a509fa0a8c3ba8a8b154e09c45268a5b072e045440a81a504320a643f882771f5d0a96274877515160a9452642c7809220a471887dd074e0e2403084ad09fa1cf409284e91c62152c03f87511a12189c478834505ae1dec1bb840d058e3d2c7d8826b02c50b1e08a82c18ef22a22151c637007e02c473b83bb0d56117c33285f484e32a2c526811504931ba43fb416389ee13f47df415b881a036207ec15b01fa058c0e381210b3e071c0bb839d009208740c9803f07120e9c058863708be18743558761111a0eec3ba82478d3233241248c5682c703f40ad8121038e058c02f81250b3e017c1d3803f0ef61dd45bc8c57163e0444114c2991b8908763ba8a2a82c7071c0bb40fd82b603f40e1807f009103f607e801f8852007a07ec12102b61ad407e821d0eee058c5bc421d8eea33720b1c6130eee32d207ec0fd1052152c68486bd02c61adc34c8779048e331a0b1ca291396184c50a415b843a04840b1805f0452056a0fcc76f117d056e01d8e3103f2056c07f853b077631fc27b81af0489056e01d8e3102b506be2ab900108ae06ba0adc0ff0ea6056c3e287b905ba09a63ba876f19a9094e3ba8af5163209244de424d8eea0544391824981e6155c08890c7090d058e090803b0712058c27b812910522002094c389100200b42a581290e9e1af412382490c261d5a124ccab0ee232ba123c0f305ba1eec426848e82c700ec1d38563079a131c84a876102c61bdc21085ff02b61f143dc81510a76091c14b9081013202c4710854c848f0b741ba854d01321902122c76f10d9037e14c80de843b00ec10e8e310e0e08a601d85630ec6173431785a10d55087638c803b0a9613143ee41fd84320a6483e41f9871e18dc08c41e58a7214ec4d741df8cee171c35541dda0021f143dc81fd01bd073e29c83b8824304843ba8779172a2e4c0e3ce31009104861c481c700be012471888b9110223c419481cf0a76155c3ba84f7174a2f0c0888399090e0fac090845707762eb20e7c77513c9071e3d388a91052217c024853b00fe152c2628d090d7a1de45e48b3917a21e6416e418f803e2ffa0c6c77513e105f60e88c6903b9057622084c082a31de421c41438eea2c42098c52d045104a61c8807f0c66036a090c0f31795046673b8eef0d56088c2e38676821f18bc355410d89320e52068c66901a1042e15583971aca227204fc34d013d041e1ce8f4c819f0dcc14840c78ac20e843858758817f18048ac85a50d4502ee84281ff0d45)) (q (ReplayFast.packedGroup 6 0x11c268813d00fe0cdc01680db02ee14ec0d081c0808f023c02381fa811f018402388010f1e02340ce83a70ac60b9c3b082ab06561bdc378803b02a214ec5d781a103021534315887280c3071c02382bd003e01842cf87e101fe00ec19b848301e2043409887bb0ea61ebc0c180011efa159c08083bb029201dc63f4061803e023c03084c70eea2c7a030c08f0fa6155c0a1801f031e0184241875d0f6e424c8008233040d023e02388f106ba0d6c02b83a7057a007c0d484c7043a073c04781830672012427b81310e520f8480181090a020c940a283da8353011c02b82bd031e06a43ae817da12a1c6c2e685a102f906a629d801f011e1dd40d08c56831f0e9c00f8481118608740ef85530ff2040a023c2bd003e0ca4023834702ee1344263818e82ef06741c68177027a01fc2a5802d01b61d3c1be848301e2060c35e828882ef067426381730092120c078807f0a961eec1118176833b2004263808c831f1de458e418d803e1ae20bbc01f0d6d05ce00f870482db007c35a408d803e070a023c329057a023401d83471c62043409884c701fe1d4c3f087070a760df40c1848301e22ebc2ab80010f6e1ef43dd8355069e159c84987e70f5e05b40a480b500e201dc06c8c7f01320eec0a28241020209140f981d91f0a3e0c2218f79008e3dfa046c01f011a167c090ce310279023615e873d074e023403d86690bfa0d1c07386f3061a0ec407bc49b0d4e1674354408d803e0124718821d011a03dc08a83b72001045600f87be81ef007c0bb408f803e1dd45bc408d803e1dd45e94061963e291c4648af0803f0634047801f005a20041d2853b071a0ecc194802b0fba076c0a9401f8ef2007c047818d005627bc605818f14ee0654089807f03f62d04194838100c213dc29d83c717d20e641f5845703f901862738172803f1de404782bd075a12b407b801f09ee04541c6806103f615243a790c1011a169436483e3055a4634148829306d60dcc06a84a70b920d1c0b88210822b14ec047818d033a1c64089848307c21edc3c790930d8a06cc165835d19ed007e07b853b031a139c090838d03f60ca408a86c5035a007a08ac4e70a7606b408a412186920a5a07bc08f057a0634256815107ca0e34273805d13f6012420f83c70d8a273c6bc810109fa28844dd80f703063e0a08ac1151511023e3bc8121031a00b404781530a761f0c0d587dc8243023c0c681a9035e0e3436281e50242012403f87510a6e0ab4326877914ee2d0460580df15d107963bc818d035206bc1c686c503ca14ec27b801f0356044c1f08ae0803f007c525848301e201fc2a587bb0e4e088e68488070a2507961c6885f07ca012403f87510a6e1e1c156864d0ef226ec06f89ce835f023c0c681510f4e065429d81ab0e3106a6047818d035204840f280490ef213a429d8a7717d2302c0b281af182607f61dd8bf2832b1de40ca41e58ef227ba0d4c18d0352120c07881150f761ebc3b582c083530f943bc86d2833b0b9c0a881158a7604520cac775184d04562748114831b071c0ca84e9031a03fc29d802b11ce0b1407881150f6e1eec0fc90930f5e1c1c08982cb10760f8405a83290fc2092c86d418d809213a403d86690dc21aa4353802b0b920d34379819d031a07f429d81130eea2fac606839902ca0fac60a845704490676274855103ca044c08188c3067608f20cac08f03520124053c38b033a3bbc0588637072a029c111861d0d560ecc20581948353023c27480491c62091c0c6812103fa0e7408980dd0f8a1f1c3dc90b90eea2d0c60682dd035208d2123c0491c6213a412381130eea0cec12682b713c9093619d87750226012471884e9073a03746cc87c701e203dc85c8a23090206a41dd8a04848f012471884e90aa2077c0dd86bf08ae1dd41a48a9307762aba11acc15044b0eec5fa41e589d207940ef8115077d084e3ba8aea83fb1dd453c41df8eea26ba0dbc34d0d4d045608a8452803f007c54d41a98aa2115c1ea843507d5023620f83ad0726087c03090c10e9e0bd4046863b0b26164418c419d8ff604320cac63703be39da062c73d075a04a42de80c50296182431d84e30006426a0bec1cd02f905e61d490e082c7157c233415d872e07f20a2c62f0d2504c6086818a80cb1a7c0324129815a04a2030c35f00c104ae2ab83b481cf160415740bd82422e42047c2bd011d023639f817880fb14bc098406d8aae1552015c02b057a023c036804880431cf41d685bd071e02c40108acb05e900861c7821f016202ac094825f0b520b44010406d871e087c1d28a8f01622b2c264402b809213dc0154055882e0362015c06d00aa00ac39582bd011e094c02f807d017a044c073808d03f1039e03e838921b60ca402f825304661f1c3d78147011a1cac3f0870300ee12740ea8c7e817b167c046c07b096211ac2e483bb0be901f61c490db0652017c129872b0eba0eec3f081f918fe044411980770ff901b602a802b0e5601f425684fd00aa044c015872b057a023c1c490db00be0ca4092806d0cd201ec7e88fd90dc21dd4089808d1186313c1678b4a811b044c2ab8399046609543e38cad2172057203ec02b057a023c1c483a521b6017c194806d0eba08743ba8c570732091a036c0ff0ea609a40a281f880ab00ac39582bd011e1c1c01f838921b6017c19487070eba) (q (ReplayFast.packedGroup 6 0xa2c05780ab002219a40728035007a061e301833d023a060c80687132009047616780818ece0b3201ec1090cd2039401e81e901ae0204224810d04660b940c680a108a23d0201ec1090cd2039401e8337059e186c172403d821219a401e80e58582092c15b82e7028a43741d08278807b00f403f895a806b066436f803501b1004607281990336004426390ae81cb191c1f481e7030e07a2057c109049a0874138825b09fe1edc8498b33044a019c3b9820681570ea42458007089601041d9835b064606cc0df828b035a19a4055832506c20d7c0ea80af23ae0362057c0af056204740728565063907561dd83a907660d6c19181b30916001c2258041037e06b40988325071a07520efc1e503be09f41a441d5881a192c0f581d505c2083c281902d03c6416a0f5c47f0572048a0d6c3b306b60c94191838d03161fb422184c7112e115419b81eb0582092c15b83510a8a03c40d68f93095e3e420f5d15103d5115616784538ee6036a221d0d5088607ac16780db0ed20b320f5c337088a060c72881e91efa1a440f5444385820a8c3b4814483e30cdc22141eb81e206820f3c1e703d63fdc0f8903083d707ac0f1905c83cf414c83681e7200d112e1d48f5683e7414c83681e703e6401c01a8f0a800f0a140034449866e111606b844380fe394221ec3a909dd10ee26381508113084410a8315011110962f287da826f109409b8f9f026a3bb209bc137027e3b8a212cfa5200604cc7784405821a1b0c0bb42e18a06083c83540f381e60b8216cc2d902b910061fd83f51e2d0fee00782c707fe0fcc78842c788061004163400f801e378c20283fb20e902a60608ed1020d025e11080a9012e10942d144398676366221ac013078d08f611e8505039510ce27c87d088631ba419f442f80260b02070c33701c110b63b981a088530aac0788d2c8407004c06083cd038615142af84ff0f6e424c8868203098e0704213c33b07cd0be60c682fb018202f2101c30101820e6a0c4c33b065223c41c483350725042e1dd8648815b16842d386aa80970e3c1bb853d0cfe02b41ad87a0805306ec80081f8804b0fec01481d30096166c17c80250f2a1e4c87286750312080c085902487570eac1f19070803f007c6934371803e0dc2211c01f0a69108600f84c2883f007c25d4013803e004a206c01f1a85014e00f80528817007c6d343fd803e35fa1f7c01f0ae10fb600f8d8487d7007c6b443e9803e15b21f2c01f11790f8600f865487bb007c62943db803e24ea1ebc01f166d0f4e00f8a64879b007c5ec43c7803e338a1dfc01f19390ef600f8a308773007c64143b7803e11a21dac01f19890e6e00f8ba2872b007c4fc4393803e2f9a1c8c01f186d0e1e00f8c2e8703007c62e4375803e317a1b5c01f18d90d9600f8aaa86b3007c6254357803e2f1a1a9c01f19990d4600f8b748693007c658433f803e31ba19cc01f15650cae00f8a26864f007c66b4321803e336218cc01f15210c4600f89aa861f007c54c4301803e2a1a17dc01f14e90bae00f8aba85d3007c49542e7803e2cfa172c01f17f90b8600f8c1085a3007c60c42cf803e308a166c01f18490b2e00f8b468583007c5bf42b7803e295a157c01f16cd0a8e00f8b7c852f007c5b74289803e23da13bc01f163509c600f8ae684db007c56f4269803e2b4a12dc01f1491095600f8af2849b007c592424b803e2732123c01f1465091600f8a028483007c4634235803e2832119c01f13d908be00f8a1e844b007c5934223803e2c5210ec01f1371084e00f8b00840f007c59141fd803e2bea0fdc01f197507e600f8cb883cb007c50b41df803e32a20edc01f1885073e00f8b0c838f007c5da41c3803e27820e0c01f179d06ee00f8bd6835f007c5df41a9803e326a0d0c01f145d067600f8cca832b007c62d418f803e2a8a0c6c01f181105f600f8abc82ef007c63b4173803e2afa0b6c01f19c9054e00f8c9e82a3007c6734149803e2f6a0a2c01f1701050e00f8c74827b007c63c4121803e31aa08ac01f18cd043600f8bf081ff007c5d540fd803e2d5a06dc01f18410126304863100060122058c21f1aaa42a204ac73f0e8205ea047c4f10bed02361ac8f3280ff165c11b823b1e5501b600f84ab168d018600f8cbc80b302c42f94049843e0ea42bb8311043e0ea42bb85f9037e02542bf825a808f087c1c590b715961e0201dd1c909fd00b60a780fc805708bc3cf401f803e00ac02c802d032a054c02483cd0ac6036a016c059008e00ec400813d071a152c362802d0e9e07041be848301e21af4155832d16b500ee030806d098a152c01d406d808e01841c686c500b205b40b9844b031901861d38059011a06740a8856305ce120c3b087b70dc2203c2b9871880b300ac02c808f00b201fc0158115038e018202cc10d0242043407f84830f6e424c02c876f0eea050c5f0405980fe0e940368707046607e4362834303660d6c1ae832100b20a3a0a1c70720020912086c07f022a071c0864115a12a00ec2e6810f8bd6043a086c07f003e087408a855309061edc849877509ee06ec22b8c730bde1aa43348bd320022ada06dc779183501fe023802b00fe023e4738e310076007c377407f838e00ac0238213008e01fc02b802b00c21d74263817c80ff011c0158061098e0d1a030c01f0eea3072023c061011e) (ReplayFast.packedGroup 6 0x19342f485f905221224353822702160d4a020c013070200ec12683890222436c47883cd02a21cbc3e388130dce1fda01dc0130702094c01f83cd02a21b9c1cf81fa805310d401d819505d604441cc8029008207e2023c399029e1dfc10b8cf88083157c13c81a08053036c01d81950082081c198802880830e2421a834507660e9c0084029807606541758399086a06841c280410712081c0148011003a06740fc855f02d61f143e387b90f5e204c2198143009204940234049886a030c04c801310460eec05881a904720a8a023c2070076065419386e909da01a40a381d903c23f2422c8fc08053081c1758041007606540dd8029064e36ec3e38813049100a60dd803b032a0bac21a804100220e9c2b187610dc21bac40b87cb0051010601d819502220baa01ec3ad07c6033a01dc01300be036c1e381a106760af42a28011098e011a01ac03b200100c63b38144805f1d9c030400f8ece04f2004c00f07f60b1c2008f0e800f00f40038031001201240178035015500be10f8041089600ba01ac6c30ece03c411280350289012600380090916020201ec007001200463b9876702d9001e0088009000e122c37d803d085a15143b9804785d6036c1f38326807b00f402080070df61be4379803100220024009848b01a219a4033831f017e06dc05d80d30ad6011c10e825b04e20f9c13b40478ad6012402382b706a20f9c1734047808e0bec16882e5022602847914049849608cc023c183239500f61d280070df21bcc39e830d007a19a41d885fd01ed00f60098007062a00f400480cd085900c61a181b309160e941d9804106ba032406a817104190046245801100370cec19e82708023122c008833b05f5004619480110916055419d82cc802306cc00380d10df21b140d98d2f06ba03241d5820101aa17b404740098026122c167833b0026002412683bd09160b3c00386e102fa05540a886fb064213b4089823c8013004c1de848b059e001c0e680f1066e0044018803d058213640ff82730336006c2da8009081a0f141e388b7077d00f600383a50716087c02885f901a6032c2e790b70b52011c02487de806300140de831522fa006c160838b043e0c6a00dc1cd045642140ff82730dbe06640f98f1d04763e2a008c48b00260b3c19b83bd01e205f40e6800700220c7c0df831500360b0401e8183078e3e7c7be811302020c8437a803101ae1124795834d01420efa018c1371dda13ec03b81768037001c18a81bd0716087c12c85d30636035c1e78e2e8023004c00882c10716087c17940118916004c16783bd01e205f40e680070456060c00883c7053e00f418b8f9d02261db421d83208023122c00982cf03060cdc00481d104fe3fb406a80d7099e01fa004c48b00260b3c0c18337077a03c40be837d000e03e41a980090526019c32685cf02a2031c1d081590472366404c83bf06421bd404f400980260ec4003830d09160b3c19b83bd01e205f41d280d5030a2b1c0048377050e1a9c354859d0b92148c1b981510dea0e846cc8320801317842ec81d90bb5001e00980310916001c1a18009078e0044160801b015f1db40a84011878e0934167822b053e060c0b890911ffa33b43858ffa8013001c00980310686093424582cf06520e941d8817d077a01ec078837d02a20e846cc8321002200bc16080af062618a418580e101ca193414280c702b208e404c83bf001204242bb834c818f1edc3dd88ad100e031c3fa410980120f0c29440e580260b3c14a82270d4e004c12682c101f20d4c354859d021617d2070c3a5030a0a2c1418ac70d4e1aa42bb859d02f502be009824d059e03e41a980f100f6054405780b50f461f143e387b9100a1ebc11c87f5077e0eec0bb872101c102be1d08561087a04242438b330e421f1440287f4805f0ec41d2821f005e07bc3eb4011823e0042018c48b000e039404080af0a8a0e141a1832901e213fc3dd87c1100e22ac018402f837e0ea410f838b0ba615dc102802e80631d9c36182250fea0b4c3a481450302182401840e5815e001c03d801b019b0d0c194848b08a603c4361838510861eec403877301b60ff416940b386721d9c2638172815f10b403d80ab8ece091a00dc21f07160ea422585d30aee001c39e82ad0bae0f8c06985a88023001c245908d019a10f2003c0070916004c008801b059e036c3b482ad0599006e0088013000e122c00d80410cb20ea405583c707fa0bac205854509fe2ebc3db82a9069e424c19280dd02120c9c599836f02d902ae07886590ee600f612682c1066e0a7c6d18e508037004400381a100360ab4123401b80261da41de40118026001c0bc81bf037a19641d4848b00821d7c1d980bb06b60de41ae832510de042406986a70c1200440db81eb0d7a006c16782fb04660b342a285bf1665006e00980e50036087408d8246803703c400d8151044a00d60ab84fe8037046c126801b04b5004607280b30022093410e825b044a006e078852b074238e2008c33703063cac6e882470142054a003c3a90916001c225804107660d6c1c68323064a06cc1458109015e02ac0088669006a039401e86db030e006c059c2fb04660b94166817f0471006e19b81f1088a060c0598eed00023df400d813b003e03c4091900309f60dc201ec48b075201041d9838d06b60c9408483230366)))) (q (q (ReplayFast.packedGroup 6 0xdc7f6812f1f3a1c448c88ffc806f01bc77591d11fbe00dc20c80671fde082c16480850b8e016c7fc82931e9e427c13a81ae80df01bc00040758026192a037c0671fde104c0674067886e3e746b18eeb025a469c7bd4045873a01f200ec3a30ba9003e1c5839b06020e7433c8025075e03741ca87c50a8a38d43dc83930186019c04c832901ae07141f68679004a01bc15e825f04ba098422f822100ea19bc16f812507de025401e8385001e011400e80f706b1003e33c8025038a025401e812b034a14641ab800f01ef12e484040959f6a1d147db40458256085c39a83db07360e541c881db07ba0e741c28e39005a400407580ef08da11cc3e287310f721e7c02280c304ae0274005400f825644343e287c90f8e1ee43c587af1026025403b800f028d025622f8acb0cf2009403786ab0d4e178c326809507a203ec24e80150dc2036403486eb016a00f421081c70382030c20e84ed089a051c21581d91f85035e33c8025043a0a241368255039e0e141ce81110912157c80082231c721f143e380e901d603bc3dc87af217200cc061809904be01d413b84ed0dd202e40a383d9018e01e41dd879504260274183406781ee0ebc1c5806701ae1aac3538acb04c2171c307867680cf0e2c08c805f07d603dc1a2838b00ce026412f821701f2052420f837502221a9c06c864d016a059c3f9828081f319e43b3802480cf017c07b83450cf2009419487670026091c20f83750a56019a07bc05f0716436c02b83b3011a02640798679004a02ac33c80250082030c3db9093200200ba079c08102e503961c28383049501e61f8807881c30fc41db40db87e20f7a007c4f9001d034e275800e81a30fe400740cf87ee003a066c3f5001d032e1f9800e8193100c00740a987fe003a053c55f015100b62af802c80b3016405340b7870602da04ac09508c903162cc81ae817f40040e7829b055d01468c284790f0900a60788399022200a4282846e80530cec01d81cb0e1e1a2a008c029018a1dcc05f80510022004c0be801306520ef416780f1068e001c26383cd1b2e0c8205fc0130ee605f402881fb0abe0ef416780f1018a0d0c05f40c580261dcc0be8011074e01441de82cf01e207ec2af83b3071610bc0628007017f0e0408187151ce5014600883a707121ffc009877303f6004c3b9817d0022017c1c08111077a09342af910d0f921f1c3f8881300a202fc01083cd053a09ea028c013049a0cf40be83810222157c88687c70f5e10cc00787c50f720ad416e8051077d031e1ea800e818b07ec30983cc815f03c41cc81110a5638e2008c6790026004405740bf8ee610ba04fc09f0799021e29985450a86021c1df40bb858a03c415d407780ee003a004c41b0012003a05cc4c10a1a12fa058c1910a42113c32d852680fb03c421c400f848a01f4086801302ee13fc3dd8807001e0e1c202874c801f003c03e810d048a004c0bb84ff0f6e424c00384c701fe0c646dd833e801f004c007817680fb02c433c805f004a003c058805f070e0c641cc8111048a19e40128545070a062401f812103fa157c88687c50f8e1f9445187af102601f43a487210e16051c18180690dd60d540ec81d301fe090c31f80fc80fb0914058867900be00941c38389063204842af910d0f8a1ee406180990f8e204c1cc81111c7203a41c2848906d600fc0fe860900fa03f4470803304be03fc03a84310fed01f63048245016219e402f8025070e0e2418c81210abe44343e287b9018602641c283a709120dac1cc8735029a08ac11c8231022a1e7c15490810c3a445403e40b1802601fc0bb401f803e03cc11940a1883a058a04fc09f07361b0c0e185450075027e02083d3098e070c0e08545084d0176119839500ba0c4204dd00103b5025e12a826d039e108c12d908904ed023e1ba80818ece1db4012407f8ee600a203dc37d0b05012e16981ed0e6500ce31881970daa221a010c1290e7a0eb42de814b043e0a3c0628021071e238404b804b089643240588099034600a40198a8f065201ec3b981fa80f701ec3b9817c80f7157c03387730701019e1cc8111221a1f143e387b91026030c17f83bf0696150c0af403391c200a4094873d075a16f40a5821f051e0314010838f012e012c22581b5219202c404c81e5046a0ef410e83950622150430883990066026c17a883505520cf408880668097174c0254067a126203c67980b502de01262af81e480831d9c0a4403d872a06940e14025804a004c0be403b9a761d32012c02900260e0401d82cf004a162c0a8402580260b3c19682ab02220e640a783bd03f603c41be855f1ce6050488681030f8a1f243e386e10f7220143c5881300f60ab4162874d08520bfc101864d0a12142c012844e8077004c1c08111073200ec126803d008205440fd855f221a1f243e387f110261aa43268669079a0f8405c871c80830e642b0872f0f9622d437387590c9a1aa201ec01300820e0401d824d066204441d783bd009205440fd855f221a1f1c3d7843302ee178c2f4803d0dc21ba415685cd064100f60098111066207ec2af910d0f8e1ebc219817710260ef41cc87f700d20c0c1e681a3069619a4184803d09121a9c2be805187760d4a024c01307020cc408883990ac21cbc37387c70f961ebc40988b508661fdc03483030eb205dc1e681a30696) (ReplayFast.packedGroup 6 0x5406c80e9016a210c3db9093101e010c0b48069008a00b202fc6a9055a1724353859d212a001c568817b003e004c0c483ef024a017c02b857d0776018601185011f95017e84a8007024a0fbc3548347041617bc03e804b8046140402e4045834a096a021c089060100b606283d2803b4434083854f0842197c3b0400b861e0ee40888106800f017c003801d0026009c1f280bd002e002c27f87b7005e424c4569001019205ca005c017003a02f4005801300ce001c013817d02a203c419d80a906f640041cf82a105f900762638045002e15141c280130326001c013801f001600741ce803501ba38d408987c50f8e0b9c0c687b9114642e411c82e500860eec326801b03ba1f6200ec4c7008a005c2a283850026064c003802700160adc05982fb067613b427f86c301e202ec3db87bb0f8201ec04f80710fd6201c45580430fea0b4c6b0864d04b6060411b86090686085400e860103ad002e178801300c2001c02b8193098e0e2c01386c500b2005c1f68329008a021c1c28735001602cc12d82fb031e0c3c276855909fe1b0c078841d039602ec3db87bb103a12d440387890095002e39a8385073a00d406e81ab02261f14172818d005a1ee423980c30132027406e87c70f5e09c417487c5022613b46cc80ef01d6051c03880730016036412b800d0f3e02ac69f403585a200d41a4406180be0182064c0130191018600b8059010e02f416287b7115a424c0098007004e0f9403080a90193157432e90010eb205f437280b2817b004c08e4061802e004c003802702e6054416684ff0f6e424c80080608013084413180088163346c1a340ab9e8e067c35540a9805e07ea01cc0e300721aaa053c3990791028e0c78dbb069102863b38152813f0c3c15b86c302c1026e1c5821f151e0e9416d90ea810b017c1e9839b0103157c08887fd221901f684a8c850559013628080230099007e03e8193003e01fc1f7812509fa111c0c48fca803f0ca403e801f010a01fc0c9834509fa111c1f78125002e039473d8fbf1fa202040ef8365076a0a5c1ac829907821ba41ab87c70cd242e47ec8441017101f6042874300fe103427e807c803f026c03f812507de021427e844706120e9c0c4801709aa0e1473d801f06ae0d6401f80810ef605d204dc0850e8601fc27e8193081a01f6223807c810b01fc022c013064205f433c80250326001c1678027008a005a040c25b04aa1224111407f8ac61d8c05685cc80df1b0c217404d809a3c6202ecfcf1fa2033c773404d819e41e2024cfc11f7a02a47df404381ce43d437981b6807b026422f817a8037031c06980b8802f005c1ca8013077a006c0e18311007a08cc08883350ece091c02487ab00ba44343e38813002219a43ae803f1c5a0cac092821d0dc205942768069045e051c0d180fb03b2074c02682930086052a02ec54f222a0042024c399212601240b5403d802e0af400d81c300260ef402e832b0102091c3ae807e8037005c188801300360ef200bc0170021006e1ce8395010a1d9c19a8247074e0794060855f20021f243e387f11026006c10e803f0466017408187f90655006e1ca8265007a1bac230871c802f005c125800703860c441ce8013077a09043b3805f00b201bc1238233046a15ac10e801b098e0dfc36181e5065604ac20e80c1200213b408984390f8a1f243e3802d01da03d4451878b0f5e11cc3a481470c12185c306807301621a9c10d82670c9a10ac0504017800e070c188839d07da004c1de87350706086400b82350ece017c1238233098e1b0c19d81e5065604ac6cc80c1200213b408980f50f8a1f243e387e511461e7c3f8878b0f5e0aa415f814701361824311862f0e92090c29185090a0e0a6432680a7089e04142e18280813740043e387890f921fc40608219073a0e8c35386ab0c9a177405182810e660a640d186e106da087200bc00700260ef405581c300260ef430d8311013622840dc801700260ef4370809f0d8608ca04fc1e50182017c01f8395043a044416c40178386004c1de82ad0e161c7c361801704660b0c01f905f0532087204dc1e521264004188408981360e6a042c39502220c4203ec64b003e04047ca40758532060c000406f87161b12033c0310581016e2d5800880a7014c02d8f6f01963daa02dc0a901a23d9a029cf6d1ed203347b8403781020892013c09f017900060138ff3047e000477580271fe604fc7f6813b1ef6014c7fa8725006d014e0008eeb004e3fcc09f8fed026a3e7409d8f7b00a63fec171868680a7009c3908ff2806f0f2c7fd40018002105c01b4001804e3fcc0298fef01960002029c001004e3fcc0548d631fe9013601384ed1fe500de616802780b6105477580271fda04cc09c8f9d1ef6128c6fa402780b6105477584071fde013401b8ff50b6e019c25684fb01b620cc8d7879b00de014c013821105163b3c04483411ffa1c3403a8ffa804f3bac026805b006e06c47ef8889044640941788347002609343608ffb05c63dec013807880a700047a7805301b21a3421f8ff680df016c20a8eeb080e3fbc02680371fea16dc25680db105e209400084111ff211040704067806e3fd427e84a10e3e3fea02dc05b006e3fd477580c90001016e01b8ff5000203347f791810f523fec3868ffc806f01bc7758419234e46047bd8ffb0002)) (q (ReplayFast.packedGroup 6 0x2e00a80010cd2004c0028027000e003c005827105f2006419981a5068e0b9c14c85ba8017003c00a80010cd2001c0068013000a009c3268679004a006400b856b0076002c0374019800a00040038018801f003400a80010cd2004c00280270cf2001c012839307221b0c0078019868e015a007c54104aa0b2c03682190c360a6405b400d802a00043348013000a009c003800d07260164165800f026201d412a400f8002001c0068017002a19a40098005004e0c041ce81db0abe0e4c33c8025021e17341f78278801b00540008007001e062408785cd07de049400685ef0b96008c280806104160172006c001003e0054007810f000e19a400285cd024a0fbc02c86ab001a056c004c013004e006406c806b0011006604181c92376008c029804904d63ec2006c6ab000e001400a80010cd23b3c0068d8d0031003e00080150cd2001c7ee80050312003c1a38013004e025c1f781250b71003e03f8000800b00540008661000a02b43e7400b84320084005823901161edc14c87eb017e096a002c007002a19340008669000a00fc00e8189002e19e4012800f003600a40168b4f038d00a610c80210146002c800808b0532096a010c7c50f921ee43f882390536084a00ec30105960e6c0ed80df04a9003e0008007031200fc00280150cd21934007801b856e0f5c157835104d20e641e080c1211206943e4835503ed003e000803f002a19a4326800f067209dc1a480df0381003e000801f000e062401f80150cd21ba4276800f035e09b404283bb00ed003e000800707de049400a8669007e3f741cb800f01ba08a412d400f800200fc00a801f0c9a1f243e387f121720a6c05c81cf0776031a002c00f002a0004334800500360f4c0d280ad002a00043348007007e3f743328661003e19e401285cd02f60fbc09286cd012a3edc34f871f1f65003e0008e4d007e0e9c00f8017071e005433286610cd219e4003802500861f143dc80c310860264074845f159617340bd83dd05661b34022800e803700140008007031239341d3801f002e0e3c00a86650cc219a433c80250732044400e801b035e00b42af87c51c721ee407480c3006602642e6817b159604940e082b30d9a1ba427682ef00d202042c481d90fd100760008017002a198433c8007004a204440b87b90f96030c88680990256117c3e7401b822200140008007031200fc1d3801f002e005433286610cd219e4012801d0dd61f1437087b9093a00f406140058002001c0c4803f003e005c11580150cd2193433c802504b6095413681cf0732044406081070abe1f1c71c8813217203a407780330b9a09dc37484ed00d2006c08b8081034e0a9c4e180788003001c0108001002e023c0798679004a04441f580150c9a00bc295910d0f8a1f243e387b90fe2204c71c80c301d20264565809b008203040028037068a0da2002c1a5065e1c72000c679000e00940108001006e005c2a28389068a0ecc1b18253008200c404780f302220fac00a864d005e14ac0ee8e391e8600aa000c679000e009401880210712023c00a81cd067a000486d80411fba069414c903a8003000433c8007004a00c404780f3002e151401586090d56001404c8e2100521eda015c679000e009400b85450706023c0798749114200a6849804e800b001400081cd0cf2001c012803100420e2400a869f00520b5c015402988c600a4830402b8b8e005c1d78031011e03cc08891711a3200e43f1802b0c360494050861d054a102420984d2807300c41e184db06ee024c02a402b9e3e3c8411b87e2800b07340c54001839a19e40038025006200841c480150e8a000c000800505aa00ac1d78377012600e406c402b814a125c3554001802e1af40148001000e008419e808f01e619e40128111071200ac15482ef01d2017a015c007067a19e4012838301e60fac0a7808f002a193439a802b00820a6c10c828c805719e4012838307d6053c39a83a5008e14ac3db910d018600ac3e240298cf2001c0128383011e03cc010811107120fac0a78735002e14ac8868e390f8a03a43dc82ef01860aa4116879e8043001c079808f0cf2018c01240158cf2001c01286a70d52182400a80f3011e008401b802900c702f405780168053044400b83850a8a00a407488430f8222ac3a4833500bf1c8426a40298a8a0e141c4834507660d8c09382ed04121af43f187490132228406c9093016a029a010c029000e005433c802500420e240e6808f01e604441f586a70c121aa41d78017070a151402f804100ca14ac8868e390f8a03a43dc88a301861d2404c86bd00c633ac148818b03e9018e30480030b3a138c14980d90bf60bba02fc007002a005c01483af0cf200940108389067a023c07983eb0d4e004c02f80c10151017e0d28545070a044430480030026029c3e287c90f8e1ee445187f11026210c3a4815d05fe03a435e8067055201162c482ee8053001c00a8679004a00841c4833d039a023c07981110d4e182435483b321b60d8c0208841002e06941c285451f5a411c81d826f014e3d843e28063114634a41764021811e03cc05e8029002d005600f86a70c12000c354859d0cf2001c0128013074e0ab43b19095002e1b8456882f70b92153c0bd86b303120fbc092805f01f600fc1c48e4d0bea103c1dd864900421624110825105de) (q (ReplayFast.packedGroup 3 0x172c105804a8007002c00380150002007c006800f003204941f781890cf200942b58017074e19a40098005004e1994326800300361a7c00484df0a02072c041839305f60be41688397014e3ffc3e4835505521fc4127828103460842004c00901aa016a00dc00b000e0054000801f001a003c00c812507de015c00286ab1fa602c42e5820b0099006633087cf0c62158c330873d0d5617ac2f784250a8e12cc1b18367011a11ec02880910929003e0068015000219a40098005004e19e40038025074e005c2b5800f01e2027c0d584ff006a1edc2b19093101e1d841828042801f005c172839305f60be41738b4f014d) (ReplayFast.packedGroup 1 0x22001c00a8001003e0014006800b001e015c00c83ef024a000c30486ab0162)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35430 : (runProg 6 (evenMask 217) (s35430,get4 s35430 0) p35430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h76 h80 h88 h96 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u72 Z811 72) 80) 96)
  have u78 := (R u96 (R u80 (R u72 Z817 72) 80) 96)
  have u112 := (R u96 (R u80 (R u72 Z823 72) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s35430 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3560,(R Z7514 u104 104),(R u1 Z3 1)⟩,⟨Z1024,(R (R Z5149 u78 78) u103 103),Z1024,Z1024⟩,⟨Z1836,Z5623,Z1836,Z1836⟩,⟨(R u113 Z2714 113),Z6390,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3799,(R Z7801 u104 104),(R u72 Z180 72)⟩,⟨Z1174,(R (R Z5250 u79 79) u103 103),Z1174,Z1174⟩,⟨(R u109 Z2122 109),(R Z5790 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2845 64),Z6588,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4314,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1382,(R Z5385 u112 112),Z1382,Z1382⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),(R Z5982 u88 88),(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,⟨(R Z3047 u124 124),(R (R Z6821 u88 88) u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z883,(R Z4675 u112 112),Z883,Z883⟩,⟨(R u29 Z1508 29),(R Z5502 u112 112),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2511 113),Z6154,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3320,(R Z7207 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3595,(R Z7541 u104 104),(R (R u65 Z34 65) u97 97)⟩,⟨(R u93 Z1076 93),(R Z5174 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),(R Z5643 u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2762,Z6434,Z2762,Z2762⟩⟩,⟨⟨Z267,Z3873,Z267,Z267⟩,⟨(R (R Z1222 u8 8) u32 32),(R (R Z5286 u79 79) u103 103),(R (R Z1222 u8 8) u32 32),(R (R Z1222 u8 8) u32 32)⟩,⟨(R u98 Z2176 98),Z5812,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z6624 u104 104),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4407,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1407,Z5407,Z1407,Z1407⟩,⟨(R u109 Z2319 109),Z6020,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z6920 u88 88),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z934,(R (R Z5060 u78 78) u79 79),Z934,Z934⟩,⟨(R u29 Z1569 29),Z5526,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6212,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3373,Z7311,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3688,(R Z7572 u88 88),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1116,(R Z5199 u79 79),Z1116,Z1116⟩,⟨Z1983,(R Z5681 u103 103),Z1983,Z1983⟩,⟨Z2781,(R Z6474 u88 88),Z2781,Z2781⟩⟩,⟨⟨Z320,(R (R Z4159 u78 78) u103 103),Z320,Z320⟩,⟨Z1316,(R Z5308 u79 79),Z1316,Z1316⟩,⟨Z2214,(R Z5834 u103 103),Z2214,Z2214⟩,⟨(R u60 Z2958 60),Z6666,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4499,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1441,Z5439,Z1441,Z1441⟩,⟨(R u45 Z2337 45),Z6068,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7011 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z981,(R Z5088 u78 78),Z981,Z981⟩,⟨(R u98 Z1753 98),(R Z5562 u103 103),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u49 Z2589 49),Z6258,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3458,(R Z7337 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,(R Z7679 u88 88),(R u65 Z118 65)⟩,⟨Z1146,(R (R Z5227 u79 79) u103 103),Z1146,Z1146⟩,⟨Z2044,Z5703,Z2044,Z2044⟩,⟨Z2815,Z6514,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4223 u79 79) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,Z5336,Z1348,Z1348⟩,⟨Z2243,Z5862,Z2243,Z2243⟩,⟨Z2999,(R Z6752 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z696,Z4615,Z696,Z696⟩,⟨(R u93 Z1488 93),Z5480,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2398 45),Z6114,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3260 u128 128),Z7096,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z999,(R (R Z5110 u78 78) u112 112),Z999,Z999⟩,⟨Z1791,Z5586,Z1791,Z1791⟩,⟨Z2651,Z6288,Z2651,Z2651⟩,⟨Z3514,Z7490,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3568,Z7518,(R u1 Z8 1)⟩,⟨Z1031,(R Z5158 u78 78),Z1031,Z1031⟩,⟨(R u98 Z1847 98),(R (R Z5627 u103 103) u112 112),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2734,Z6406,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z195 1),Z3813,Z7835,(R u1 Z195 1)⟩,⟨Z1192,(R Z5254 u79 79),Z1192,Z1192⟩,⟨(R Z2157 u34 34),(R Z5795 u103 103),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u64 Z2849 64),Z6596,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z512,Z4334,Z512,Z512⟩,⟨Z1386,(R Z5390 u103 103),Z1386,Z1386⟩,⟨(R u45 Z2299 45),Z5994,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3051,Z6833,Z3051,Z3051⟩⟩,⟨⟨Z907,(R Z4702 u112 112),Z907,Z907⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5509,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2517 113),Z6164,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3333,Z7224,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,Z7546,(R u1 Z38 1)⟩,⟨Z1091,(R Z5179 u78 78),Z1091,Z1091⟩,⟨Z1924,Z5649,Z1924,Z1924⟩,⟨Z2769,Z6442,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z276 72),Z3878,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1254,(R (R Z5291 u79 79) u103 103),Z1254,Z1254⟩,⟨(R u98 Z2182 98),(R (R Z5818 u103 103) u112 112),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6636,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4439 u103 103),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1413,Z5413,Z1413,Z1413⟩,⟨(R u109 Z2323 109),Z6034,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3068 60),(R Z6947 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z957,(R (R Z5067 u78 78) u79 79),Z957,Z957⟩,⟨(R u93 Z1590 93),(R Z5543 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2555 113),Z6220,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3385,Z7318,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3707,Z7585,(R u1 Z90 1)⟩,⟨Z1120,(R (R Z5203 u79 79) u112 112),Z1120,Z1120⟩,⟨Z1998,(R Z5686 u103 103),Z1998,Z1998⟩,⟨Z2785,(R Z6482 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4170 u78 78) u112 112),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1326,Z5314,Z1326,Z1326⟩,⟨Z2223,Z5841,Z2223,Z2223⟩,⟨Z2978,Z6680,Z2978,Z2978⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4555,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1468 29),Z5450,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2361 109),Z6078,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3183,Z7057,Z3183,Z3183⟩⟩,⟨⟨Z986,(R (R Z5094 u78 78) u103 103),Z986,Z986⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5568,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2603 113),Z6265,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3464,(R Z7341 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R Z7710 u104 104),(R u65 Z128 65)⟩,⟨Z1153,(R Z5233 u79 79),Z1153,Z1153⟩,⟨(R Z2055 u8 8),(R Z5762 u103 103),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2822,Z6524,Z2822,Z2822⟩⟩,⟨⟨Z459,(R Z4239 u79 79),Z459,Z459⟩,⟨Z1354,Z5348,Z1354,Z1354⟩,⟨(R u12 Z2249 12),Z5871,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u60 Z3009 60),Z6793,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4631 u103 103) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1492 93),(R Z5484 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2457 u16 16),(R Z6122 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 Z3266 64),Z7138,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z1003,(R Z5118 u78 78),Z1003,Z1003⟩,⟨(R (R Z1813 u97 97) u103 103),Z5594,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2666,(R Z6356 u88 88),Z2666,Z2666⟩,⟨Z3533,Z7495,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,Z7532,(R u65 Z21 65)⟩,⟨(R Z1038 u88 88),(R Z5163 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1854,(R Z5633 u112 112),Z1854,Z1854⟩,⟨Z2748,(R Z6418 u104 104),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z227 65),Z3829,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1196 u88 88),(R (R Z5272 u79 79) u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2161 u34 34),Z5801,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u64 Z2855 64),(R Z6608 u104 104),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u12 Z518 12),Z4354,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1392,(R Z5395 u103 103),Z1392,Z1392⟩,⟨(R u45 Z2304 45),Z6002,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u60 Z3056 60),Z6850,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z922,Z4715,Z922,Z922⟩,⟨(R u93 Z1533 93),(R Z5516 u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2523 49),Z6184,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3341,Z7239,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,Z7552,(R u65 Z62 65)⟩,⟨Z1105,(R (R Z5185 u78 78) u112 112),Z1105,Z1105⟩,⟨Z1948,Z5668,Z1948,Z1948⟩,⟨Z2773,(R Z6458 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u72 Z289 72),Z3882,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1286 93),(R Z5297 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2198,(R (R Z5823 u103 103) u112 112),Z2198,Z2198⟩,⟨(R u49 Z2913 49),Z6646,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R u12 Z569 12),Z4455,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u12 Z1421 12),Z5419,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2328 109),Z6048,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u60 Z3072 60),Z6952,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z962,(R (R Z5072 u78 78) u79 79),Z962,Z962⟩,⟨(R u96 (R u80 Z1644 80) 96),Z5552,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨Z2575,Z6238,Z2575,Z2575⟩,⟨Z3436,Z7325,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,(R Z7637 u88 88),(R u1 Z100 1)⟩,⟨Z1131,(R Z5209 u79 79),Z1131,Z1131⟩,⟨Z2031,Z5692,Z2031,Z2031⟩,⟨Z2797,Z6498,Z2797,Z2797⟩⟩,⟨⟨(R u72 Z380 72),(R Z4183 u78 78),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1330,Z5321,Z1330,Z1330⟩,⟨Z2235,Z5848,Z2235,Z2235⟩,⟨Z2990,Z6684,Z2990,Z2990⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4582,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1474 29),(R Z5465 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2383 45),Z6086,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3208 u128 128),Z7084,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z991,(R Z5100 u78 78),Z991,Z991⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5573,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 Z2613 113),Z6270,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3489,(R Z7370 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3764,Z7725,Z141⟩,⟨Z1160,(R (R Z5239 u79 79) u103 103),Z1160,Z1160⟩,⟨(R u45 Z2089 45),Z5775,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2836 u103 103),(R Z6572 u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z471 12),Z4254,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1360,Z5357,Z1360,Z1360⟩,⟨(R u12 Z2255 12),Z5954,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3037,Z6799,Z3037,Z3037⟩⟩,⟨⟨Z830,(R Z4647 u103 103),Z830,Z830⟩,⟨(R u93 Z1496 93),Z5490,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2494 49),Z6134,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u64 Z3272 64),Z7152,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z1007,(R Z5125 u78 78),Z1007,Z1007⟩,⟨Z1818,(R Z5612 u112 112),Z1818,Z1818⟩,⟨(R Z2675 u124 124),Z6368,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3540,(R (R Z7504 u88 88) u104 104),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,Z7536,(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),(R (R Z5168 u78 78) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1864,(R Z5638 u112 112),Z1864,Z1864⟩,⟨Z2753,Z6426,Z2753,Z2753⟩⟩,⟨⟨Z247,Z3860,Z247,Z247⟩,⟨Z1202,(R (R Z5280 u79 79) u112 112),Z1202,Z1202⟩,⟨(R u98 Z2171 98),Z5806,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2859,(R Z6616 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z528,Z4367,Z528,Z528⟩,⟨Z1400,Z5401,Z1400,Z1400⟩,⟨(R u109 Z2315 109),Z6010,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3060 60),Z6864,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z930,Z4731,Z930,Z930⟩,⟨(R u29 Z1565 29),Z5522,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2529 49),Z6198,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3357,Z7285,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,Z7562,(R u65 Z66 65)⟩,⟨Z1109,(R Z5192 u78 78),Z1109,Z1109⟩,⟨(R u98 Z1968 98),Z5676,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2777,(R Z6466 u88 88),Z2777,Z2777⟩⟩,⟨⟨Z315,(R (R Z4123 u78 78) u79 79),Z315,Z315⟩,⟨(R u93 Z1299 93),(R Z5302 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2210,(R (R Z5828 u103 103) u112 112),Z2210,Z2210⟩,⟨(R u113 Z2934 113),Z6658,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z579 12),Z4467,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u60 Z1428 60),Z5427,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2332 45),(R Z6056 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6960,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z970,(R (R Z5083 u78 78) u112 112),Z970,Z970⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5557,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),(R Z6248 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3452,Z7330,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3724,(R Z7667 u88 88),(R u1 Z104 1)⟩,⟨(R Z1142 u88 88),(R Z5218 u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2036,Z5697,Z2036,Z2036⟩,⟨Z2805,Z6506,Z2805,Z2805⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4198 u79 79),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1342,Z5330,Z1342,Z1342⟩,⟨Z2239,(R Z5855 u112 112),Z2239,Z2239⟩,⟨(R Z2994 u124 124),Z6696,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4599,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1484 93),Z5469,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2393 45),Z6094,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3237,Z7089,Z3237,Z3237⟩⟩,⟨⟨Z995,(R Z5106 u78 78),Z995,Z995⟩,⟨Z1783,(R Z5579 u112 112),Z1783,Z1783⟩,⟨(R u113 Z2617 113),Z6280,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3500,Z7379,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3774,Z7777,(R Z164 u8 8)⟩,⟨Z1170,(R Z5245 u79 79),Z1170,Z1170⟩,⟨(R u109 Z2110 109),(R Z5782 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2840,Z6580,Z2840,Z2840⟩⟩,⟨⟨Z478,(R Z4294 u112 112),Z478,Z478⟩,⟨Z1374,Z5376,Z1374,Z1374⟩,⟨(R u60 (R u12 Z2262 12) 60),Z5974,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3043,(R Z6810 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4659,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1500,Z5497,Z1500,Z1500⟩,⟨(R u113 Z2506 113),Z6142,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z7202,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨Z1017,(R (R Z5133 u78 78) u112 112),Z1017,Z1017⟩,⟨Z1826,Z5618,Z1826,Z1826⟩,⟨(R Z2680 u124 124),Z6378,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3546,(R Z7508 u88 88),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3563,Z7515,(R u1 Z4 1)⟩,⟨Z1025,(R (R Z5152 u78 78) u112 112),Z1025,Z1025⟩,⟨Z1837,Z5624,Z1837,Z1837⟩,⟨(R u113 Z2719 113),Z6394,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z186 72),Z3800,(R Z7806 u104 104),(R u72 Z186 72)⟩,⟨Z1186,(R Z5251 u79 79),Z1186,Z1186⟩,⟨(R u109 Z2128 109),(R (R Z5791 u103 103) u112 112),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2846,Z6590,Z2846,Z2846⟩⟩,⟨⟨(R Z509 u76 76),Z4318,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1383,Z5386,Z1383,Z1383⟩,⟨(R (R (R Z2294 u76 76) u112 112) u124 124),(R Z5984 u88 88),(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R (R Z2294 u76 76) u112 112) u124 124)⟩,⟨(R Z3048 u124 124),(R Z6822 u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z894,Z4679,Z894,Z894⟩,⟨(R u29 Z1509 29),Z5504,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2512 113),Z6156,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3323,Z7208,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3596,(R Z7542 u104 104),Z35⟩,⟨(R u93 Z1077 93),(R Z5176 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),(R Z5645 u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2763,Z6436,Z2763,Z2763⟩⟩,⟨⟨(R Z268 u8 8),Z3874,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1224 u8 8),(R (R (R Z5287 u79 79) u103 103) u112 112),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u98 Z2177 98),Z5813,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6630,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4415,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1408,(R Z5408 u112 112),Z1408,Z1408⟩,⟨(R u109 Z2320 109),Z6022,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z6921,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z936,(R (R Z5061 u78 78) u79 79),Z936,Z936⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z5527 u112 112),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u113 Z2552 113),Z6214,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3375,(R Z7312 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3689,(R Z7576 u88 88),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1117,(R (R Z5200 u79 79) u103 103),Z1117,Z1117⟩,⟨Z1984,(R (R Z5682 u103 103) u112 112),Z1984,Z1984⟩,⟨Z2782,(R Z6476 u88 88),Z2782,Z2782⟩⟩,⟨⟨(R Z321 u8 8),(R Z4163 u78 78),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1321,(R Z5309 u79 79),Z1321,Z1321⟩,⟨Z2215,(R Z5837 u103 103),Z2215,Z2215⟩,⟨(R u60 Z2959 60),Z6668,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4506,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u96 Z1444 96),Z5441,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u45 Z2338 45),(R Z6070 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3158,Z7029,Z3158,Z3158⟩⟩,⟨⟨Z983,(R Z5089 u78 78),Z983,Z983⟩,⟨(R u98 Z1754 98),(R Z5564 u103 103),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u49 Z2590 49),Z6260,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3460,(R Z7338 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3741,(R Z7680 u88 88),(R u65 Z125 65)⟩,⟨(R Z1147 u88 88),(R Z5229 u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2047,Z5704,Z2047,Z2047⟩,⟨Z2817,Z6516,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4233 u79 79) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1349,Z5339,Z1349,Z1349⟩,⟨(R u60 Z2245 60),(R Z5864 u112 112),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3000 60),Z6765,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z741,Z4619,Z741,Z741⟩,⟨(R u93 Z1489 93),(R Z5481 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2420 109),Z6116,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3261 u128 128),(R Z7107 u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1000,(R Z5111 u78 78),Z1000,Z1000⟩,⟨Z1800,Z5589,Z1800,Z1800⟩,⟨Z2660,Z6350,Z2660,Z2660⟩,⟨Z3527,Z7492,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3569,Z7519,(R u1 Z18 1)⟩,⟨Z1035,(R Z5159 u78 78),Z1035,Z1035⟩,⟨(R u98 Z1848 98),(R Z5628 u103 103),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2737,Z6408,Z2737,Z2737⟩⟩,⟨⟨Z218,Z3818,Z7844,Z218⟩,⟨Z1193,(R Z5256 u79 79),Z1193,Z1193⟩,⟨(R Z2158 u34 34),Z5796,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2850,(R Z6602 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u12 Z513 12),(R Z4338 u103 103),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1388,(R Z5391 u103 103),Z1388,Z1388⟩,⟨(R u45 Z2300 45),Z5996,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6834,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z908,(R Z4703 u112 112),Z908,Z908⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5512,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2519 113),Z6171,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3335,(R Z7227 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,Z7548,(R u1 Z40 1)⟩,⟨Z1095,(R Z5181 u78 78),Z1095,Z1095⟩,⟨Z1940,Z5652,Z1940,Z1940⟩,⟨Z2770,Z6444,Z2770,Z2770⟩⟩,⟨⟨(R u72 Z277 72),Z3879,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1255 29),(R (R Z5293 u79 79) u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2185,(R Z5819 u103 103),Z2185,Z2185⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6638,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4449 u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1415,Z5414,Z1415,Z1415⟩,⟨(R u109 Z2324 109),Z6036,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6948,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z958,(R (R (R Z5068 u78 78) u79 79) u112 112),Z958,Z958⟩,⟨(R u93 Z1592 93),(R Z5546 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6222,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3432,(R Z7320 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R Z7605 u104 104),(R u1 Z91 1)⟩,⟨Z1121,(R Z5204 u79 79),Z1121,Z1121⟩,⟨Z1999,(R Z5688 u112 112),Z1999,Z1999⟩,⟨Z2786,(R Z6484 u88 88),Z2786,Z2786⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4171 u78 78) u112 112),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1327,Z5317,Z1327,Z1327⟩,⟨Z2224,(R Z5843 u112 112),Z2224,Z2224⟩,⟨Z2979,Z6681,Z2979,Z2979⟩⟩,⟨⟨Z618,(R Z4558 u103 103),Z618,Z618⟩,⟨(R u29 Z1469 29),Z5452,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2363 109),Z6080,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3205 u128 128),Z7061,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z988,(R Z5096 u78 78),Z988,Z988⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5570,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 Z2604 113),Z6266,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3465,Z7346,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,Z7715,(R u65 Z129 65)⟩,⟨Z1154,(R Z5234 u79 79),Z1154,Z1154⟩,⟨(R Z2056 u8 8),(R (R Z5763 u103 103) u112 112),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2828,Z6526,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z460 12),(R Z4246 u79 79),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1355,Z5350,Z1355,Z1355⟩,⟨(R u60 Z2250 60),Z5875,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3015,(R Z6794 u88 88),Z3015,Z3015⟩⟩,⟨⟨(R Z747 u16 16),(R Z4633 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5486 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2490 49),(R Z6124 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 Z3267 64),Z7139,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z1004,(R (R Z5119 u78 78) u103 103),Z1004,Z1004⟩,⟨(R (R Z1814 u97 97) u103 103),Z5596,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2667,Z6358,Z2667,Z2667⟩,⟨Z3536,Z7496,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,Z7533,(R u65 Z22 65)⟩,⟨(R Z1040 u88 88),(R Z5164 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u98 Z1858 98),Z5634,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2749,(R Z6420 u104 104),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1197 u88 88),(R Z5275 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2162 u34 34),(R Z5802 u112 112),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2856,(R Z6610 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u12 Z519 12),Z4355,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1394,(R Z5396 u103 103),Z1394,Z1394⟩,⟨(R u45 Z2312 45),Z6004,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z6856 u104 104),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z925,Z4718,Z925,Z925⟩,⟨(R u93 Z1535 93),Z5517,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2524 49),(R Z6186 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,Z7246,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,Z7553,(R u65 Z63 65)⟩,⟨Z1106,(R (R Z5186 u78 78) u112 112),Z1106,Z1106⟩,⟨(R Z1949 u34 34),Z5673,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2774,(R Z6460 u88 88),Z2774,Z2774⟩⟩,⟨⟨(R Z298 u78 78),Z3883,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1287 93),(R (R Z5298 u79 79) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2199,(R Z5824 u103 103),Z2199,Z2199⟩,⟨(R u113 Z2921 113),Z6648,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z573 12),Z4462,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u60 Z1422 60),Z5422,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2329,Z6050,Z2329,Z2329⟩,⟨(R u60 Z3076 60),Z6953,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z967,(R Z5074 u78 78),Z967,Z967⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z5553,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨(R u49 Z2576 49),Z6242,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3437,Z7326,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R Z7638 u88 88),(R u1 Z101 1)⟩,⟨Z1138,(R Z5213 u79 79),Z1138,Z1138⟩,⟨Z2032,(R Z5693 u112 112),Z2032,Z2032⟩,⟨Z2801,Z6500,Z2801,Z2801⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4187 u78 78),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1333,(R Z5322 u112 112),Z1333,Z1333⟩,⟨Z2236,Z5849,Z2236,Z2236⟩,⟨Z2991,Z6690,Z2991,Z2991⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4583,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1476 29),Z5466,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2384 45),Z6088,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3209,Z7086,Z3209,Z3209⟩⟩,⟨⟨Z992,(R Z5101 u78 78),Z992,Z992⟩,⟨Z1765,Z5575,Z1765,Z1765⟩,⟨(R u113 Z2614 113),Z6272,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3491,(R Z7372 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3765,(R Z7769 u104 104),(R u12 Z149 12)⟩,⟨Z1165,(R Z5241 u79 79),Z1165,Z1165⟩,⟨(R u45 Z2095 45),Z5777,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2837 u103 103),Z6574,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u12 Z472 12),Z4258,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1368,(R Z5358 u112 112),Z1368,Z1368⟩,⟨(R u60 (R u12 Z2258 12) 60),Z5958,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3038,Z6801,Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4651,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1497 93),Z5493,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2497 49),Z6136,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u64 (R u60 Z3275 60) 64),Z7154,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨Z1008,(R Z5126 u78 78),Z1008,Z1008⟩,⟨Z1823,Z5613,Z1823,Z1823⟩,⟨(R Z2676 u124 124),(R Z6370 u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3542,(R Z7505 u88 88),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3591,Z7537,(R u65 Z28 65)⟩,⟨(R u29 Z1056 29),(R (R Z5170 u78 78) u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1869 u104 104),Z5639,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2754,Z6428,Z2754,Z2754⟩⟩,⟨⟨Z255,Z3861,Z255,Z255⟩,⟨Z1205,(R Z5281 u79 79),Z1205,Z1205⟩,⟨(R u98 Z2173 98),(R Z5807 u112 112),(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u64 Z2860 64),(R Z6618 u104 104),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z531,Z4382,Z531,Z531⟩,⟨Z1401,(R Z5403 u112 112),Z1401,Z1401⟩,⟨(R u109 Z2316 109),Z6014,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3061 60),Z6876,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z931,(R (R Z5057 u78 78) u79 79),Z931,Z931⟩,⟨(R u29 Z1566 29),Z5523,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2531 49),Z6200,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3359,Z7307,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3679,(R Z7567 u88 88),(R u65 Z67 65)⟩,⟨Z1111,(R Z5193 u79 79),Z1111,Z1111⟩,⟨(R u98 Z1969 98),Z5678,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2778,(R Z6468 u88 88),Z2778,Z2778⟩⟩,⟨⟨Z316,(R Z4130 u78 78),Z316,Z316⟩,⟨Z1304,(R (R Z5303 u79 79) u112 112),Z1304,Z1304⟩,⟨Z2211,(R (R Z5830 u103 103) u112 112),Z2211,Z2211⟩,⟨Z2942,Z6660,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z580 12),(R Z4493 u112 112),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5434,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2333 45),Z6058,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6971 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z971,(R Z5084 u78 78),Z971,Z971⟩,⟨(R u98 Z1749 98),Z5558,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u49 Z2586 49),Z6250,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3454,(R Z7332 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R Z7670 u88 88),(R u65 Z115 65)⟩,⟨(R Z1143 u88 88),(R Z5220 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2038,(R Z5698 u112 112),Z2038,Z2038⟩,⟨Z2806,Z6508,Z2806,Z2806⟩⟩,⟨⟨Z406,(R Z4202 u79 79),Z406,Z406⟩,⟨Z1344,(R Z5332 u103 103),Z1344,Z1344⟩,⟨Z2240,(R Z5856 u112 112),Z2240,Z2240⟩,⟨(R Z2995 u124 124),Z6702,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4602 u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1485 93),Z5474,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2395 45),Z6096,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3255,Z7091,Z3255,Z3255⟩⟩,⟨⟨Z996,(R (R Z5107 u78 78) u103 103),Z996,Z996⟩,⟨Z1787,(R Z5580 u112 112),Z1787,Z1787⟩,⟨Z2626,Z6282,Z2626,Z2626⟩,⟨Z3501,Z7381,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3793,Z7778,(R u72 Z173 72)⟩,⟨Z1171,(R Z5246 u79 79),Z1171,Z1171⟩,⟨(R u109 Z2115 109),Z5784,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2841,Z6582,Z2841,Z2841⟩⟩,⟨⟨Z495,Z4298,Z495,Z495⟩,⟨Z1375,(R Z5377 u112 112),Z1375,Z1375⟩,⟨Z2270,Z5976,Z2270,Z2270⟩,⟨Z3044,Z6811,Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4667,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),Z5498,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),Z6146,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3317,(R Z7203 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z1018,(R Z5134 u78 78),Z1018,Z1018⟩,⟨Z1827,Z5619,Z1827,Z1827⟩,⟨(R u49 Z2682 49),Z6382,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3547,(R Z7509 u88 88),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,Z7516,(R u1 Z6 1)⟩,⟨Z1029,(R Z5155 u78 78),Z1029,Z1029⟩,⟨Z1838,(R Z5625 u103 103),Z1838,Z1838⟩,⟨(R u113 Z2720 113),(R Z6402 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3801,(R Z7810 u104 104),(R Z191 u76 76)⟩,⟨Z1187,(R Z5252 u79 79),Z1187,Z1187⟩,⟨Z2146,(R Z5792 u103 103),Z2146,Z2146⟩,⟨Z2847,Z6592,Z2847,Z2847⟩⟩,⟨⟨(R Z510 u78 78),Z4319,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1384,Z5388,Z1384,Z1384⟩,⟨(R u45 Z2297 45),Z5986,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3049 u124 124),(R Z6823 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z904,Z4687,Z904,Z904⟩,⟨(R u29 Z1510 29),Z5505,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2514 113),Z6158,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3325,Z7209,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3601,(R Z7543 u104 104),(R u1 Z36 1)⟩,⟨(R u93 Z1082 93),(R Z5177 u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1917 109),(R Z5646 u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2764,Z6438,Z2764,Z2764⟩⟩,⟨⟨(R Z270 u8 8),Z3875,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1226 u8 8) u32 32),(R (R Z5288 u79 79) u103 103),(R (R Z1226 u8 8) u32 32),(R (R Z1226 u8 8) u32 32)⟩,⟨Z2178,Z5816,Z2178,Z2178⟩,⟨(R (R Z2889 u88 88) u104 104),Z6632,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4418,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1409,(R Z5410 u112 112),Z1409,Z1409⟩,⟨(R u109 Z2321 109),Z6024,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u60 Z3066 60),Z6925,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z941,(R (R Z5064 u78 78) u79 79),Z941,Z941⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5530,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u113 Z2553 113),Z6216,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3382,Z7313,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3691,Z7582,Z88⟩,⟨Z1118,(R Z5201 u79 79),Z1118,Z1118⟩,⟨Z1987,(R Z5683 u103 103),Z1987,Z1987⟩,⟨Z2783,(R Z6478 u88 88),Z2783,Z2783⟩⟩,⟨⟨(R Z322 u8 8),(R Z4167 u78 78),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1322,(R Z5312 u79 79),Z1322,Z1322⟩,⟨Z2219,(R Z5838 u112 112),Z2219,Z2219⟩,⟨(R u60 Z2961 60),Z6676,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u12 Z589 12),Z4507,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u96 Z1450 96),Z5442,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u45 Z2339 45),(R Z6072 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3169 64),Z7039,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z984,(R Z5092 u78 78),Z984,Z984⟩,⟨(R u98 Z1755 98),(R Z5565 u103 103),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u49 Z2591 49),(R Z6262 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3462,(R Z7339 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R Z7705 u104 104),(R u65 Z126 65)⟩,⟨Z1148,(R (R Z5230 u79 79) u112 112),Z1148,Z1148⟩,⟨(R Z2052 u8 8),Z5707,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2818,Z6518,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4235 u79 79) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1350,Z5343,Z1350,Z1350⟩,⟨(R u12 Z2246 12),(R Z5865 u112 112),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u60 Z3005 60),(R Z6767 u88 88),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z742,(R Z4623 u103 103),Z742,Z742⟩,⟨(R u93 Z1490 93),(R Z5482 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z6118,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3263,Z7126,Z3263,Z3263⟩⟩,⟨⟨Z1001,(R Z5113 u78 78),Z1001,Z1001⟩,⟨Z1811,(R Z5590 u103 103),Z1811,Z1811⟩,⟨Z2661,Z6352,Z2661,Z2661⟩,⟨Z3528,(R Z7493 u104 104),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,Z7520,(R u65 Z19 65)⟩,⟨(R Z1036 u88 88),(R (R Z5160 u78 78) u112 112),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1852,(R Z5630 u103 103),Z1852,Z1852⟩,⟨Z2742,Z6414,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z221 65),Z3823,Z7846,(R u65 Z221 65)⟩,⟨Z1194,(R Z5257 u79 79),Z1194,Z1194⟩,⟨Z2159,(R Z5797 u112 112),Z2159,Z2159⟩,⟨Z2852,(R Z6604 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u12 Z516 12),(R Z4350 u112 112),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1390,(R (R Z5392 u103 103) u112 112),Z1390,Z1390⟩,⟨(R u45 Z2302 45),(R Z5998 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3054 60),(R Z6848 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z920,(R Z4706 u112 112),Z920,Z920⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z5513 u103 103),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6178,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3337,(R Z7231 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,Z7549,(R u1 Z41 1)⟩,⟨Z1098,(R Z5182 u78 78),Z1098,Z1098⟩,⟨(R Z1945 u34 34),Z5666,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2771,(R Z6450 u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u72 Z285 72),Z3880,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1278,(R Z5294 u79 79),Z1278,Z1278⟩,⟨Z2189,(R Z5821 u103 103),Z2189,Z2189⟩,⟨Z2893,Z6640,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z567 12),(R Z4450 u112 112),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u12 Z1416 12),Z5417,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2325 109),Z6038,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z6950,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z959,(R (R Z5069 u78 78) u79 79),Z959,Z959⟩,⟨(R u93 Z1594 93),Z5549,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2557 113),Z6224,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3433,Z7321,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,Z7612,(R u1 Z92 1)⟩,⟨Z1127,(R Z5206 u79 79),Z1127,Z1127⟩,⟨Z2001,Z5689,Z2001,Z2001⟩,⟨Z2787,(R Z6486 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z332 72),(R Z4175 u78 78),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1328,Z5318,Z1328,Z1328⟩,⟨Z2225,(R Z5845 u112 112),Z2225,Z2225⟩,⟨Z2982,Z6682,Z2982,Z2982⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4574,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1470 29),Z5453,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2381 u78 78) u112 112),Z6082,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R Z3206 u128 128),Z7082,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z989,(R (R Z5097 u78 78) u112 112),Z989,Z989⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5571,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2605 113),Z6267,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3467,Z7351,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,Z7718,(R u65 Z130 65)⟩,⟨Z1155,(R Z5235 u79 79),Z1155,Z1155⟩,⟨Z2083,(R Z5769 u112 112),Z2083,Z2083⟩,⟨Z2831,Z6528,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z462 12),(R Z4247 u79 79),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1356,Z5351,Z1356,Z1356⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z5907 u88 88),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3018,Z6795,Z3018,Z3018⟩⟩,⟨⟨(R Z748 u16 16),(R Z4635 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5487 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2491 49),Z6126,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 (R u60 Z3269 60) 64),(R Z7145 u104 104),(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨Z1005,(R (R Z5122 u78 78) u112 112),Z1005,Z1005⟩,⟨(R Z1815 u97 97),Z5597,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2670,Z6360,Z2670,Z2670⟩,⟨Z3538,(R Z7501 u88 88),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3577,Z7534,(R u65 Z24 65)⟩,⟨(R Z1041 u88 88),(R (R Z5166 u78 78) u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u98 Z1859 98),Z5636,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2750,Z6422,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1198 u88 88),(R (R Z5277 u79 79) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2165,Z5803,Z2165,Z2165⟩,⟨(R u64 Z2857 64),(R Z6612 u104 104),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u12 Z522 12),Z4362,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1395,(R Z5398 u112 112),Z1395,Z1395⟩,⟨(R u109 Z2313 109),Z6006,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z6857 u104 104),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z926,Z4719,Z926,Z926⟩,⟨Z1553,Z5519,Z1553,Z1553⟩,⟨(R u49 Z2526 49),(R Z6188 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3352,Z7275,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3671,Z7555,(R u65 Z64 65)⟩,⟨Z1107,(R Z5188 u78 78),Z1107,Z1107⟩,⟨(R u98 Z1956 98),Z5674,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2775,(R (R Z6462 u88 88) u104 104),Z2775,Z2775⟩⟩,⟨⟨Z300,Z3885,Z300,Z300⟩,⟨(R u93 Z1292 93),(R Z5299 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2205,(R Z5826 u103 103),Z2205,Z2205⟩,⟨(R u113 Z2928 113),Z6654,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z574 12),Z4463,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5423 u103 103),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2330 45),Z6052,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6956,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z968,(R Z5079 u78 78),Z968,Z968⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5554 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),Z6244,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3439,Z7327,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3718,(R Z7640 u88 88),(R u1 Z102 1)⟩,⟨Z1139,(R (R Z5214 u79 79) u103 103),Z1139,Z1139⟩,⟨Z2033,Z5694,Z2033,Z2033⟩,⟨Z2803,(R Z6502 u104 104),Z2803,Z2803⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4190 u79 79),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1335,Z5325,Z1335,Z1335⟩,⟨Z2237,Z5852,Z2237,Z2237⟩,⟨Z2992,Z6692,Z2992,Z2992⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4586,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1477 29),Z5467,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2385 45),Z6090,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3211,(R Z7087 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z993,(R Z5102 u78 78),Z993,Z993⟩,⟨Z1770,Z5576,Z1770,Z1770⟩,⟨(R u113 Z2615 113),Z6274,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3495,Z7377,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3767,(R Z7770 u104 104),(R u12 Z155 12)⟩,⟨Z1167,(R (R Z5242 u79 79) u112 112),Z1167,Z1167⟩,⟨(R u45 Z2096 45),(R Z5779 u112 112),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2838 u103 103),Z6576,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u12 Z473 12),(R Z4282 u103 103),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1369,Z5361,Z1369,Z1369⟩,⟨(R u12 Z2260 12),Z5962,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3041,(R Z6806 u88 88),Z3041,Z3041⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4654 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1498 93),(R Z5494 u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2498 49),(R Z6138 u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z7165,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z1009,(R Z5129 u78 78),Z1009,Z1009⟩,⟨Z1824,Z5615,Z1824,Z1824⟩,⟨(R Z2678 u124 124),(R Z6372 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3543,(R Z7506 u88 88),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3593,(R Z7539 u104 104),(R u65 Z29 65)⟩,⟨(R u29 Z1057 29),(R (R Z5171 u78 78) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u45 Z1873 45),Z5641,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2757,Z6430,Z2757,Z2757⟩⟩,⟨⟨Z256,Z3866,Z256,Z256⟩,⟨Z1208,(R Z5283 u79 79),Z1208,Z1208⟩,⟨Z2174,(R Z5809 u112 112),Z2174,Z2174⟩,⟨Z2863,(R Z6620 u104 104),Z2863,Z2863⟩⟩,⟨⟨Z554,(R Z4390 u103 103),Z554,Z554⟩,⟨Z1404,Z5404,Z1404,Z1404⟩,⟨(R u109 Z2317 109),Z6016,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3062 60),Z6906,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z932,(R (R Z5058 u78 78) u79 79),Z932,Z932⟩,⟨(R u29 Z1567 29),(R Z5524 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2549 113),(R Z6202 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3366,(R Z7308 u88 88),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3680,(R (R Z7570 u88 88) u104 104),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1112,(R Z5194 u79 79),Z1112,Z1112⟩,⟨(R Z1974 u104 104),Z5679,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2779,(R Z6470 u88 88),Z2779,Z2779⟩⟩,⟨⟨Z317,(R Z4138 u78 78),Z317,Z317⟩,⟨Z1307,(R (R Z5305 u79 79) u112 112),Z1307,Z1307⟩,⟨Z2212,(R (R Z5831 u103 103) u112 112),Z2212,Z2212⟩,⟨Z2946,Z6662,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z581 12),(R Z4494 u112 112),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z5435 u103 103),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u45 Z2334 45),Z6060,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6979 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z979,(R Z5086 u78 78),Z979,Z979⟩,⟨(R u98 Z1751 98),(R Z5560 u103 103),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2587 49),Z6251,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3455,(R (R Z7335 u88 88) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R Z7673 u88 88),(R u65 Z116 65)⟩,⟨(R Z1144 u88 88),(R Z5221 u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2041,(R Z5700 u112 112),Z2041,Z2041⟩,⟨Z2807,Z6510,Z2807,Z2807⟩⟩,⟨⟨(R u1 Z408 1),(R Z4206 u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1345,Z5334,Z1345,Z1345⟩,⟨Z2241,Z5858,Z2241,Z2241⟩,⟨(R Z2996 u124 124),Z6704,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4603 u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1486 93),(R Z5476 u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2396 45),Z6106,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3258 u128 128),Z7092,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z997,(R Z5108 u78 78),Z997,Z997⟩,⟨Z1788,Z5582,Z1788,Z1788⟩,⟨Z2628,Z6284,Z2628,Z2628⟩,⟨Z3505,Z7390,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3794,Z7789,(R u72 Z174 72)⟩,⟨Z1172,(R Z5248 u79 79),Z1172,Z1172⟩,⟨(R u109 Z2116 109),Z5785,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2843,Z6584,Z2843,Z2843⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4306,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1380,Z5378,Z1380,Z1380⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),Z5978,(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,⟨Z3045,Z6812,Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4670,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1506 29),(R Z5499 u112 112),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2508 113),Z6148,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3318,Z7204,Z3318,Z3318⟩⟩,⟨⟨Z1019,(R Z5136 u78 78),Z1019,Z1019⟩,⟨Z1828,(R Z5620 u112 112),Z1828,Z1828⟩,⟨Z2705,Z6384,Z2705,Z2705⟩,⟨Z3550,(R Z7510 u88 88),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3566,Z7517,(R u1 Z7 1)⟩,⟨Z1030,(R (R Z5157 u78 78) u103 103),Z1030,Z1030⟩,⟨(R u98 Z1846 98),(R Z5626 u103 103),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2731,(R Z6404 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z194,Z3809,Z7825,Z194⟩,⟨Z1190,(R (R Z5253 u79 79) u112 112),Z1190,Z1190⟩,⟨Z2152,(R Z5794 u103 103),Z2152,Z2152⟩,⟨(R u64 Z2848 64),Z6594,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4330,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1385,Z5389,Z1385,Z1385⟩,⟨(R u45 Z2298 45),Z5988,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3050 u124 124),(R Z6824 u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z906,(R Z4695 u112 112),Z906,Z906⟩,⟨(R Z1526 u32 32),Z5508,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u113 Z2515 113),Z6162,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3327,Z7216,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R Z7544 u104 104),(R u1 Z37 1)⟩,⟨(R u93 Z1083 93),(R (R Z5178 u78 78) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1920 u97 97) u103 103),Z5648,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2768,Z6440,Z2768,Z2768⟩⟩,⟨⟨(R Z273 u8 8),Z3877,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R (R Z1227 u8 8) u32 32),(R (R Z5290 u79 79) u103 103),(R (R Z1227 u8 8) u32 32),(R (R Z1227 u8 8) u32 32)⟩,⟨(R u98 Z2180 98),(R Z5817 u103 103),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6634,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z562 u76 76),Z4435,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1412,(R Z5411 u112 112),Z1412,Z1412⟩,⟨(R u109 Z2322 109),Z6030,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3067 60),Z6946,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z953,(R (R (R Z5065 u78 78) u79 79) u103 103),Z953,Z953⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5531,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6218,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3384,Z7314,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3706,Z7584,(R u1 Z89 1)⟩,⟨Z1119,(R Z5202 u79 79),Z1119,Z1119⟩,⟨Z1996,(R Z5685 u103 103),Z1996,Z1996⟩,⟨Z2784,(R Z6480 u88 88),Z2784,Z2784⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4169 u78 78) u112 112),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1323,Z5313,Z1323,Z1323⟩,⟨Z2222,Z5839,Z2222,Z2222⟩,⟨(R u60 Z2962 60),Z6678,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4510,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5449 u112 112),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2360 109),Z6074,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3171 64),Z7054,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z985,(R Z5093 u78 78),Z985,Z985⟩,⟨(R u98 Z1756 98),(R Z5567 u112 112),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u113 Z2602 113),(R Z6264 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3463,(R Z7340 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R Z7706 u104 104),(R u65 Z127 65)⟩,⟨Z1149,(R Z5231 u79 79),Z1149,Z1149⟩,⟨(R Z2053 u8 8),(R Z5756 u112 112),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2820,Z6520,Z2820,Z2820⟩⟩,⟨⟨Z455,(R Z4238 u79 79),Z455,Z455⟩,⟨Z1353,(R Z5347 u112 112),Z1353,Z1353⟩,⟨(R u60 Z2248 60),(R Z5868 u112 112),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3006 60),Z6772,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4627 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5483 u103 103) u112 112),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u64 Z2452 64),Z6120,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 (R u60 Z3265 60) 64),(R Z7137 u104 104),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨Z1002,(R Z5114 u78 78),Z1002,Z1002⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z5593 u112 112),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2664,(R Z6354 u88 88),Z2664,Z2664⟩,⟨Z3531,Z7494,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R Z7531 u104 104),(R u65 Z20 65)⟩,⟨(R Z1037 u88 88),(R Z5161 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1853,(R Z5631 u103 103),Z1853,Z1853⟩,⟨Z2746,Z6416,Z2746,Z2746⟩⟩,⟨⟨(R u65 Z226 65),Z3824,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1195 u88 88),(R Z5271 u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2160 u34 34),Z5798,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z2853,(R Z6606 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u12 Z517 12),(R Z4351 u112 112),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1391,(R Z5393 u103 103),Z1391,Z1391⟩,⟨(R u45 Z2303 45),(R Z6000 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3055 60),Z6849,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z921,(R Z4707 u112 112),Z921,Z921⟩,⟨(R u93 Z1531 93),Z5515,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2522,Z6182,Z2522,Z2522⟩,⟨Z3339,(R Z7235 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,Z7550,(R u1 Z43 1)⟩,⟨Z1101,(R (R Z5183 u78 78) u112 112),Z1101,Z1101⟩,⟨(R Z1946 u34 34),(R Z5667 u112 112),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2772,(R Z6452 u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u72 Z286 72),Z3881,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1281 93),(R Z5296 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2197,(R Z5822 u103 103),Z2197,Z2197⟩,⟨(R u49 Z2895 49),Z6644,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4451 u112 112),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u60 Z1417 60),Z5418,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2326 109),Z6046,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z6951 u104 104),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z960,(R (R Z5071 u78 78) u79 79),Z960,Z960⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z5551 u103 103),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6228,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3434,(R Z7324 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3713,Z7625,(R u1 Z99 1)⟩,⟨Z1128,(R Z5207 u79 79),Z1128,Z1128⟩,⟨Z2003,Z5691,Z2003,Z2003⟩,⟨Z2791,(R Z6488 u88 88),Z2791,Z2791⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4182 u78 78),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1329,(R Z5319 u103 103),Z1329,Z1329⟩,⟨Z2233,(R Z5846 u112 112),Z2233,Z2233⟩,⟨Z2989,Z6683,Z2989,Z2989⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4575,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1473 29),Z5464,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,Z6084,Z2382,Z2382⟩,⟨(R Z3207 u128 128),(R Z7083 u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z990,(R Z5098 u78 78),Z990,Z990⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5572 u112 112),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 Z2612 113),Z6268,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3488,Z7363,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z139,Z3763,Z7724,Z139⟩,⟨Z1158,(R Z5238 u79 79),Z1158,Z1158⟩,⟨(R u45 Z2084 45),(R Z5774 u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2834 u103 103),(R Z6570 u104 104),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u12 Z470 12),(R Z4250 u79 79),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1358,Z5353,Z1358,Z1358⟩,⟨(R u60 Z2254 60),Z5935,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3025,(R Z6798 u104 104),Z3025,Z3025⟩⟩,⟨⟨Z750,(R Z4643 u103 103),Z750,Z750⟩,⟨(R u93 Z1495 93),(R Z5489 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2493 49),Z6128,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R Z7146 u104 104),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨Z1006,(R Z5123 u78 78),Z1006,Z1006⟩,⟨(R (R Z1817 u97 97) u103 103),Z5608,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2673,Z6366,Z2673,Z2673⟩,⟨Z3539,(R Z7503 u88 88),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,Z7535,(R u65 Z25 65)⟩,⟨Z1042,(R (R (R Z5167 u78 78) u103 103) u112 112),Z1042,Z1042⟩,⟨(R u98 Z1860 98),Z5637,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2751,Z6424,Z2751,Z2751⟩⟩,⟨⟨Z244,Z3857,Z244,Z244⟩,⟨(R Z1199 u88 88),(R Z5279 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2166,Z5805,Z2166,Z2166⟩,⟨(R u64 Z2858 64),(R Z6614 u104 104),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z524,Z4366,Z524,Z524⟩,⟨Z1396,Z5399,Z1396,Z1396⟩,⟨(R u109 Z2314 109),Z6008,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6863,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z927,Z4730,Z927,Z927⟩,⟨(R u29 Z1564 29),Z5520,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2527 49),Z6190,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3353,Z7280,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3675,Z7559,(R u98 (R u65 Z65 65) 98)⟩,⟨Z1108,(R Z5189 u78 78),Z1108,Z1108⟩,⟨(R u98 Z1957 98),(R Z5675 u112 112),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2776,(R (R Z6464 u88 88) u104 104),Z2776,Z2776⟩⟩,⟨⟨Z314,Z3923,Z314,Z314⟩,⟨(R u93 Z1293 93),(R Z5301 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,(R Z5827 u103 103),Z2209,Z2209⟩,⟨(R u113 Z2933 113),Z6656,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z575 12),Z4466,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u12 Z1427 12),(R Z5426 u112 112),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2331 45),(R Z6054 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6957,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z969,(R (R Z5080 u78 78) u103 103),Z969,Z969⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5555,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),(R Z6246 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3451,Z7329,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3719,(R Z7641 u88 88),(R u1 Z103 1)⟩,⟨Z1140,(R (R Z5217 u79 79) u112 112),Z1140,Z1140⟩,⟨Z2035,Z5696,Z2035,Z2035⟩,⟨Z2804,(R Z6504 u104 104),Z2804,Z2804⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4194 u79 79),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1337,Z5328,Z1337,Z1337⟩,⟨Z2238,(R Z5853 u112 112),Z2238,Z2238⟩,⟨(R Z2993 u124 124),Z6694,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z688,Z4595,Z688,Z688⟩,⟨(R u29 Z1483 29),(R Z5468 u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2386 45),Z6092,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3216 64),Z7088,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z994,(R Z5103 u78 78),Z994,Z994⟩,⟨Z1782,(R Z5577 u112 112),Z1782,Z1782⟩,⟨(R u113 Z2616 113),Z6278,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3498,Z7378,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3773,Z7776,(R u12 Z161 12)⟩,⟨Z1169,(R Z5243 u79 79),Z1169,Z1169⟩,⟨Z2107,(R Z5781 u112 112),Z2107,Z2107⟩,⟨(R Z2839 u103 103),Z6578,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4293 u112 112),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1370,(R Z5374 u103 103),Z1370,Z1370⟩,⟨(R u60 (R u12 Z2261 12) 60),Z5966,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3042,Z6807,Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4655 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1499 93),Z5495,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2505 49),(R Z6140 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 Z3278 64),(R Z7176 u88 88),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z1013,(R (R Z5130 u78 78) u103 103),Z1013,Z1013⟩,⟨Z1825,(R Z5617 u103 103),Z1825,Z1825⟩,⟨(R Z2679 u124 124),Z6374,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3545,(R Z7507 u88 88),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3594,(R Z7540 u104 104),(R u65 Z31 65)⟩,⟨(R u93 Z1070 93),(R (R Z5173 u78 78) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1879 45),Z5642,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2760,Z6432,Z2760,Z2760⟩⟩,⟨⟨Z265,Z3868,Z265,Z265⟩,⟨Z1214,(R Z5284 u79 79),Z1214,Z1214⟩,⟨Z2175,(R Z5810 u112 112),Z2175,Z2175⟩,⟨Z2867,(R Z6622 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z558,(R Z4403 u112 112),Z558,Z558⟩,⟨Z1406,Z5406,Z1406,Z1406⟩,⟨(R u109 Z2318 109),Z6018,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6918,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z933,(R (R Z5059 u78 78) u79 79),Z933,Z933⟩,⟨(R u29 Z1568 29),Z5525,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2550 113),Z6210,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3370,Z7309,Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3684,(R Z7571 u88 88),(R u65 Z69 65)⟩,⟨Z1114,(R Z5198 u79 79),Z1114,Z1114⟩,⟨Z1978,(R Z5680 u103 103),Z1978,Z1978⟩,⟨Z2780,(R Z6472 u88 88),Z2780,Z2780⟩⟩,⟨⟨Z319,(R Z4155 u78 78),Z319,Z319⟩,⟨Z1315,(R (R Z5306 u79 79) u112 112),Z1315,Z1315⟩,⟨Z2213,(R Z5833 u103 103),Z2213,Z2213⟩,⟨(R u60 Z2950 60),Z6664,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4495 u112 112),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u96 Z1440 96),(R Z5438 u112 112),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2336 45),Z6066,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6987,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z980,(R Z5087 u78 78),Z980,Z980⟩,⟨(R u98 Z1752 98),(R (R Z5561 u103 103) u112 112),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u49 Z2588 49),Z6252,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3456,(R Z7336 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3737,(R Z7676 u88 88),(R u65 Z117 65)⟩,⟨(R Z1145 u88 88),(R Z5226 u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2042,(R Z5701 u112 112),Z2042,Z2042⟩,⟨Z2810,Z6512,Z2810,Z2810⟩⟩,⟨⟨(R u65 Z434 65),(R Z4219 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,(R Z5335 u112 112),Z1347,Z1347⟩,⟨Z2242,Z5859,Z2242,Z2242⟩,⟨(R Z2998 u124 124),Z6751,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4607,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1487 93),Z5477,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2397 45),Z6108,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3259 u128 128),Z7093,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z998,(R Z5109 u78 78),Z998,Z998⟩,⟨Z1789,Z5583,Z1789,Z1789⟩,⟨(R u60 Z2646 60),Z6286,(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3506,(R Z7489 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3795,(R Z7797 u104 104),(R u72 Z179 72)⟩,⟨Z1173,(R Z5249 u79 79),Z1173,Z1173⟩,⟨(R u109 Z2121 109),Z5788,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2844,Z6586,Z2844,Z2844⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4310,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1381,Z5383,Z1381,Z1381⟩,⟨(R (R Z2292 u76 76) u124 124),Z5980,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z3046 u124 124),(R Z6818 u88 88),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4671,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1507 29),(R Z5501 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2510 113),Z6150,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3319,Z7206,Z3319,Z3319⟩⟩,⟨⟨Z1023,(R Z5137 u78 78),Z1023,Z1023⟩,⟨Z1835,Z5621,Z1835,Z1835⟩,⟨(R u113 Z2708 113),Z6386,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3559,Z7513,Z3559,Z3559⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35430 ok35430)
